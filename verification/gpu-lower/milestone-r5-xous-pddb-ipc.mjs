#!/usr/bin/env bun
/**
 * Milestone Round 5 Track 2: Surpass Xous (`https://xous.dev`)
 *   - Kernel 1: `kernels/os/os_pddb_basis.nssa` (`os_pddb_basis_exec`)
 *       Lean-Proved Plausibly Deniable Multi-Basis Encrypted Dict-KV Store (PDDB)
 *       with Duplex ARX-Sponge AEAD + Dual-Superblock Atomic Commit + Overlay Resolution +
 *       Constant-Step Panic-Wipe (`PDDB_LOCK_WIPE`).
 *   - Kernel 2: `kernels/os/os_xous_ipc.nssa` (`os_xous_ipc_exec`)
 *       Lean-Proved Zero-Copy Xous IPC (`CreateServer`, `Connect`, `SendScalar`, `Move`,
 *       `Lend`, `LendMut`, `ReturnMemory`, `PageAccess`) with Fail-Closed Ownership Enforcement.
 *
 * End-to-End Verification Pipeline:
 *   - Stage 1: Compile BOTH kernels via `noble-lower compile-store-world` (0 Clang/LLVM,
 *              0 C11, 0 .ncore, strictly `<= 4,096 B` single 4 KiB W^X RX page each).
 *   - Stage 2: Independently prove BOTH kernels down to exact loader-view x86-64 bytes via
 *              `noble-pcc verify-store-world-pcc --independent-kernel`
 *              (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB stack + `leanchecker-paranoid --fresh`)
 *              + 1-bit ELF `.text` tamper negative controls (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 3A: Live AMD Zen 5 `bun:ffi` `PROT_NONE` guard-page fuzzing (`5,000` calls, hi+lo)
 *              on `os_pddb_basis_exec` + Plausible Deniability Indistinguishability Audit
 *              (0-hidden vs 2-locked-hidden bases, 0 cleartext leakage, Chi-squared + entropy)
 *              + `PDDB_LOCK_WIPE` 100% RAM zero-wipe check
 *              + 1,000-iteration Mid-Write Power-Loss Crash Fuzzing (0 corruptions).
 *   - Stage 3B: Live AMD Zen 5 `bun:ffi` `PROT_NONE` guard-page fuzzing (`5,000` calls, hi+lo)
 *              on `os_xous_ipc_exec` + full ownership checks (`-61` Move UAM, `-62` Lend RO write,
 *              `-63` LendMut sender suspension + `ReturnMemory` restore, `-30` forged `conn_id`).
 *
 * Writes committed receipt (zero host-local paths):
 *   verification/gpu-lower/receipts/r5-xous-pddb-ipc-receipt.json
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

const PDDB_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_pddb_basis.nssa');
const IPC_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_xous_ipc.nssa');
const RECEIPT_PATH = path.join(
  REPO_ROOT,
  'verification',
  'gpu-lower',
  'receipts',
  'r5-xous-pddb-ipc-receipt.json',
);

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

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

function readU64LE(u8, off) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  return dv.getBigUint64(off, true);
}

function writeU64LE(u8, off, val) {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  dv.setBigUint64(off, BigInt(val) & U64_MASK, true);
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
}

// ============================================================================
// Independent Pure-JS Reference Model 1: `os_pddb_basis_exec`
// ============================================================================

const SIP0 = 0x736f6d6570736575n;

function refPddbBasisExec(disk, io, op, arg) {
  const opU = BigInt(op) & U64_MASK;
  const argU = BigInt(arg) & U64_MASK;

  const a0 = readU64LE(io, 0);
  const a1 = readU64LE(io, 8);

  const isFmt = opU === 1n;
  const isC = opU === 2n;
  const isU = opU === 3n;
  const isPut = opU === 4n;
  const isGet = opU === 5n;
  const doWipe = opU <= 1n;

  let rc = -2n;
  let nPasses = 0n;
  let spB = argU & 3n;
  let spK = (a0 ^ a1) & U64_MASK;
  let spGen = 1n;
  let bestGen = 0n;
  const boff = Number((spB << 5n) & 96n);
  const bOk = argU < 4n;

  if (doWipe) {
    for (let i = 0; i < 64; i++) {
      writeU64LE(disk, (i * 8) & 504, 0n);
    }
    rc = 0n;
    spB = 0n;
    if (isFmt) nPasses = 8n;
  } else if (isGet) {
    nPasses = 4n;
    rc = -4n;
  } else if (((opU - 2n) & U64_MASK) < 3n) {
    rc = -90n;
    if (bOk) {
      rc = -38n;
      if (isC) {
        nPasses = 1n;
        bestGen = 1n;
      } else if (isU) {
        nPasses = 2n;
      } else {
        const pr = readU64LE(disk, boff);
        if (pr !== 0n) {
          spK = readU64LE(disk, 8 + boff);
          spGen = readU64LE(disk, 16 + boff);
          nPasses = 2n;
        } else {
          rc = -30n;
        }
      }
    }
  }

  let bestPrio = 0n;

  for (let p = 0n; p < nPasses; p++) {
    let run = true;
    const putP1 = isPut && p !== 0n;
    const isEnc = putP1 || isFmt || isC;
    let curBk = p;
    let curPrio = 0n;

    if (isGet) {
      spB = p;
      const gbo = Number((p << 5n) & 96n);
      curPrio = readU64LE(disk, gbo);
      run = bestPrio < curPrio;
      spK = readU64LE(disk, 8 + gbo);
      spGen = readU64LE(disk, 16 + gbo);
    } else if (putP1) {
      run = rc === 0n;
    }

    if (isPut || isGet) {
      curBk = (spGen ^ 1n) & 1n;
    }

    if (run) {
      const base = (((spB << 1n) | curBk) << 8n) & 1792n;
      if (!isEnc) {
        spGen = readU64LE(disk, 752 + Number(base));
      }
      let s0 = (spK ^ base) & U64_MASK;
      let s1 = (spK ^ spGen) & U64_MASK;

      for (let w = 0n; w < 30n; w++) {
        s0 = ((s0 + s1) * SIP0) & U64_MASK;
        s1 = (s1 ^ (s0 >> 16n)) & U64_MASK;
        s0 = (s0 ^ w) & U64_MASK;

        const wom = Number((w << 3n) & 248n);
        const dam = Number((base + BigInt(wom)) & 2040n);
        if (isEnc) {
          let ct = s0;
          if (isPut) {
            const pt = readU64LE(disk, 256 + wom);
            ct = (pt ^ s0) & U64_MASK;
          }
          writeU64LE(disk, 512 + dam, ct);
          s1 = (s1 ^ ct) & U64_MASK;
        } else {
          const ct = readU64LE(disk, 512 + dam);
          const pt = (ct ^ s0) & U64_MASK;
          writeU64LE(disk, 256 + wom, pt);
          s1 = (s1 ^ ct) & U64_MASK;
        }
      }

      const mac = (s0 ^ s1) & U64_MASK;

      if (isEnc) {
        writeU64LE(disk, 752 + Number(base), spGen);
        writeU64LE(disk, 760 + Number(base), mac);
        if (isPut) {
          writeU64LE(disk, 16 + boff, spGen);
          writeU64LE(io, 16, spGen);
        }
      } else {
        const stMac = readU64LE(disk, 760 + Number(base));
        if (mac === stMac) {
          if (isU) {
            if (bestGen < spGen) bestGen = spGen;
          } else {
            const eom = Number((a0 << 4n) & 112n);
            if (isPut) {
              writeU64LE(disk, 256 + eom, a0);
              writeU64LE(disk, 264 + eom, a1);
              spGen = (spGen + 1n) & U64_MASK;
              rc = 0n;
            } else {
              const ek = readU64LE(disk, 256 + eom);
              if (ek === a0) {
                const val = readU64LE(disk, 264 + eom);
                writeU64LE(io, 16, val);
                writeU64LE(io, 8, spB);
                bestPrio = curPrio;
                rc = 0n;
              }
            }
          }
        }
      }
    }
  }

  if (bestGen !== 0n) {
    const pc = (readU64LE(disk, 128) + 1n) & U64_MASK;
    writeU64LE(disk, 128, pc);
    writeU64LE(disk, boff, pc);
    writeU64LE(disk, 8 + boff, spK);
    writeU64LE(disk, 16 + boff, bestGen);
    writeU64LE(io, 16, bestGen);
    rc = 0n;
  }

  return rc;
}

// ============================================================================
// Independent Pure-JS Reference Model 2: `os_xous_ipc_exec`
// ============================================================================

function refXousIpcExec(ipc, io, op, arg) {
  const opU = BigInt(op) & U64_MASK;
  const argU = BigInt(arg) & U64_MASK;

  const a0 = readU64LE(io, 0);
  const a1 = readU64LE(io, 8);
  const a2 = readU64LE(io, 16);

  const coff = Number((a1 << 5n) & 480n);
  const ct = readU64LE(ipc, coff);
  const cc = readU64LE(ipc, 8 + coff);
  const srvPid = readU64LE(ipc, 16 + coff);
  const connOk = ct !== 0n && ct === a1;
  const cliOk = connOk && cc === a0;

  const pIn = argU < 16n;
  const poff = Number((argU << 6n) & 960n);
  const st = readU64LE(ipc, 1024 + poff);
  const own = readU64LE(ipc, 1032 + poff);
  const bor = readU64LE(ipc, 1040 + poff);
  const cid = readU64LE(ipc, 1048 + poff);
  const isO = own === a0;
  const isB = bor === a0;
  const st12 = ((st - 1n) & U64_MASK) < 2n;
  const ownRw = st12 && isO;
  const isSt4 = st === 4n;

  let rc = -2n;
  let chkErr = false;

  const opM1 = (opU - 1n) & U64_MASK;
  if (opM1 < 8n) {
    rc = -30n;
    if (opM1 < 2n) {
      if (a0 !== 0n && a1 !== 0n) {
        const sIdx = a1 & 7n;
        const so = Number((sIdx << 5n) & 224n);
        const sp = readU64LE(ipc, 512 + so);
        if (opU === 1n) {
          if (sp !== 0n) {
            rc = -1n;
          } else {
            writeU64LE(ipc, 512 + so, a0);
            writeU64LE(ipc, 520 + so, a1);
            writeU64LE(io, 16, sIdx);
            rc = 0n;
          }
        } else {
          const ss = readU64LE(ipc, 520 + so);
          if (ss === a1) {
            const nt0 = (readU64LE(ipc, 768) + 1n) & U64_MASK;
            rc = -66n;
            for (let k = 0n; k < 16n; k++) {
              const candId = (nt0 + k) & U64_MASK;
              const candOff = Number((candId << 5n) & 480n);
              const candTok = readU64LE(ipc, candOff);
              if (candTok === 0n && rc !== 0n) {
                writeU64LE(ipc, 768, candId);
                writeU64LE(ipc, candOff, candId);
                writeU64LE(ipc, 8 + candOff, a0);
                writeU64LE(ipc, 16 + candOff, sp);
                writeU64LE(io, 16, candId);
                rc = 0n;
              }
            }
          }
        }
      }
    } else if (opU === 3n) {
      if (cliOk) {
        const sq = (readU64LE(ipc, 776) + 1n) & U64_MASK;
        writeU64LE(ipc, 776, sq);
        writeU64LE(io, 16, sq);
        rc = 0n;
      }
    } else if (((opU - 4n) & U64_MASK) < 3n) {
      if (cliOk && pIn) {
        if (ownRw) {
          const nst = (opU - 2n) & U64_MASK;
          writeU64LE(ipc, 1024 + poff, nst);
          writeU64LE(ipc, 1048 + poff, a1);
          if (opU === 4n) {
            writeU64LE(ipc, 1032 + poff, srvPid);
            writeU64LE(ipc, 1040 + poff, a0);
          } else {
            writeU64LE(ipc, 1040 + poff, srvPid);
          }
          rc = 0n;
        } else {
          chkErr = true;
        }
      }
    } else if (opU === 7n) {
      const ok7 = connOk && pIn && isB && cid === a1 && 2n < st;
      if (ok7) {
        writeU64LE(ipc, 1024 + poff, 1n);
        writeU64LE(ipc, 1040 + poff, 0n);
        rc = 0n;
      }
    } else {
      // Op 8: IPC_PAGE_ACCESS
      if (pIn) {
        const rwOk = ownRw || (isSt4 && isB);
        const in3 = st === 3n && (isO || isB);
        const roOk = in3 && a1 === 0n;
        if (rwOk || roOk) {
          if (a1 !== 0n) {
            writeU64LE(ipc, 1056 + poff, a2);
          }
          const dv = readU64LE(ipc, 1056 + poff);
          writeU64LE(io, 16, dv);
          rc = 0n;
        } else if (in3) {
          rc = -62n;
        } else {
          chkErr = true;
        }
      }
    }
  }

  if (chkErr) {
    if (st === 2n && isB) rc = -61n;
    else if (isSt4 && isO) rc = -63n;
  }

  return rc;
}

// ============================================================================
// Statistical Indistinguishability Helpers (Plausible Deniability Audit)
// ============================================================================

function byteStats(slice) {
  const counts = new Uint32Array(256);
  for (let i = 0; i < slice.length; i++) counts[slice[i]]++;
  const n = slice.length;
  const expected = n / 256;
  let chi2 = 0;
  let entropy = 0;
  for (let b = 0; b < 256; b++) {
    const diff = counts[b] - expected;
    chi2 += (diff * diff) / expected;
    if (counts[b] > 0) {
      const p = counts[b] / n;
      entropy -= p * Math.log2(p);
    }
  }
  return {
    counts,
    chi2_uniform_df255: Number(chi2.toFixed(3)),
    shannon_entropy_bits_per_byte: Number(entropy.toFixed(4)),
  };
}

function twoSampleChi2(countsA, countsB) {
  let chi2 = 0;
  let df = 0;
  for (let b = 0; b < 256; b++) {
    const sum = countsA[b] + countsB[b];
    if (sum > 0) {
      const diff = countsA[b] - countsB[b];
      chi2 += (diff * diff) / sum;
      df++;
    }
  }
  return { chi2: Number(chi2.toFixed(3)), df: df - 1 };
}

function countU64Occurrences(haystack, needlesU64) {
  let hits = 0;
  for (const val of needlesU64) {
    const needleBuf = Buffer.alloc(8);
    needleBuf.writeBigUInt64LE(val & U64_MASK, 0);
    if (Buffer.from(haystack).indexOf(needleBuf) >= 0) hits++;
    // Also check 4-byte halves so partial plaintext leakage is caught!
    if (Buffer.from(haystack).indexOf(needleBuf.subarray(0, 4)) >= 0) hits++;
    if (Buffer.from(haystack).indexOf(needleBuf.subarray(4, 8)) >= 0) hits++;
  }
  return hits;
}

// ============================================================================
// Main Harness
// ============================================================================

async function main() {
  const tStart = performance.now();
  const nobleLowerBin = resolveBin('noble-lower');
  const noblePccBin = resolveBin('noble-pcc');
  const cpuModel = getCpuModel();

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r5-xous-work-'));
  const oleanDir = '/tmp/noble-r5-xous-oleans';
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  const libc = dlopen('libc.so.6', {
    mmap: {
      args: [FFIType.u64, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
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

  function compileAndVerifyKernel(ssaPath, stem, pinsCsvIn) {
    const elfPath = path.join(tmpDir, `${stem}.so`);
    const witnessPath = path.join(tmpDir, `${stem}.witness.json`);
    const binPath = path.join(tmpDir, `${stem}.bin`);
    const tamperedElfPath = path.join(tmpDir, `${stem}.tampered.so`);

    console.log(`\n=== [Stage 1] Compile \`${path.relative(REPO_ROOT, ssaPath)}\` (0 Clang, <= 4096 B) ===`);
    const compRes = runCmd(nobleLowerBin, [
      'compile-store-world',
      '--ssa',
      ssaPath,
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
      `compile-store-world failed for ${stem} (rc=${compRes.status}):\n${compRes.stderr}\n${compRes.stdout}`,
    );
    const compJson = parseJsonStrict(compRes.stdout, `compile-store-world ${stem}`);
    assert.equal(compJson.status, 'ok');
    const art = compJson.artifact;
    assert.equal(art.fn_name, stem);
    assert.equal(art.call_site_count, 0);
    assert.ok(
      art.linked_text_len > 0 && art.linked_text_len <= 4096,
      `${stem}: linked_text_len ${art.linked_text_len} B MUST fit single 4 KiB W^X RX page (<= 4096 B)`,
    );
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len);
    console.log(
      `[Stage 1 PASS] ${stem}: text=${art.linked_text_len} B (<= 4096 B) | stmts=${art.stmt_count} | frame=${art.frame_bytes} B | stack_bound=${art.static_stack_bound_bytes} B | ${compRes.wall_ms} ms`,
    );

    console.log(
      `\n=== [Stage 2] Dual-Kernel PCC Proof: \`${stem}\` (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid) ===`,
    );
    const pccArgs = [
      'verify-store-world-pcc',
      '--ssa',
      ssaPath,
      '--elf',
      elfPath,
      '--witness',
      witnessPath,
      '--olean-dir',
      oleanDir,
      '--independent-kernel',
    ];
    if (pinsCsvIn) {
      pccArgs.push('--require-pinned-oleans', '--expected-olean-blake3', pinsCsvIn);
    }
    const pccRes = runCmd(noblePccBin, pccArgs);
    assert.equal(
      pccRes.status,
      0,
      `verify-store-world-pcc failed for ${stem} (rc=${pccRes.status}):\n${pccRes.stderr}\n${pccRes.stdout}`,
    );
    const pccJson = parseJsonStrict(pccRes.stdout, `verify-store-world-pcc ${stem}`);
    assert.equal(pccJson.status, 'verified');
    assert.equal(pccJson.verified, true);
    assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(pccJson.fn_name, stem);
    assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
    assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
    assert.equal(pccJson.linked_text_blake3, art.linked_text_blake3);
    assert.equal(pccJson.linked_text_len, art.linked_text_len);
    assertPureAxioms(pccJson.axioms, stem);
    assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
    assert.equal(pccJson.inclusive_resource_verified, true);
    assert.ok(pccJson.independent_kernel_recheck, 'missing independent_kernel_recheck');
    assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assertPureAxioms(pccJson.independent_kernel_recheck.axioms, `${stem} recheck`);

    const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
    assert.equal(Buffer.compare(verifiedCodeBuf, rawBin), 0, `${stem}: verified hex != raw .bin`);

    const pinsCsv =
      pinsCsvIn ||
      Object.entries(pccJson.authenticated_base_olean_pins || {})
        .map(([mod, hex]) => `${mod}=${hex}`)
        .join(',');
    assert.ok(pinsCsv.length > 0, 'missing authenticated_base_olean_pins');

    // 1-bit ELF `.text` tamper negative control -> `E_PCC_SW_BYTES_MISMATCH`
    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0, `${stem}: could not locate raw linked text bytes in ELF`);
    const tamperedElf = Buffer.from(origElf);
    const bitFlipOffsetInText = Math.floor(rawBin.length / 2);
    tamperedElf[textPos + bitFlipOffsetInText] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedElf);

    const negRes = runCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      ssaPath,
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
    assert.notEqual(negRes.status, 0, `${stem}: 1-bit tampered ELF MUST fail closed!`);
    const negJson = parseJsonStrict(negRes.stdout, `tampered verify-store-world-pcc ${stem}`);
    assert.equal(negJson.verified, false);
    assert.equal(
      negJson.error_code,
      'E_PCC_SW_BYTES_MISMATCH',
      `${stem}: expected E_PCC_SW_BYTES_MISMATCH, got ${negJson.error_code}`,
    );

    console.log(
      `[Stage 2 PASS] ${stem}: VERIFIED | axioms=${JSON.stringify(pccJson.axioms)} | lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms | tamper=${negJson.error_code}`,
    );

    return {
      art,
      compRes,
      pccJson,
      pccRes,
      negJson,
      negRes,
      bitFlipOffsetInText,
      verifiedCodeBuf,
      pinsCsv,
    };
  }

  try {
    // ========================================================================
    // Stages 1 & 2: Compile + Dual-Kernel PCC Prove BOTH Kernels
    // ========================================================================
    const pddbBuild = compileAndVerifyKernel(PDDB_SSA_PATH, 'os_pddb_basis_exec', null);
    const ipcBuild = compileAndVerifyKernel(IPC_SSA_PATH, 'os_xous_ipc_exec', pddbBuild.pinsCsv);

    // ========================================================================
    // Stage 3A: Live AMD Zen 5 PROT_NONE Fuzz + Plausible Deniability + Crash Fuzzing (`os_pddb_basis_exec`)
    // ========================================================================
    console.log(
      '\n=== [Stage 3A] Live Zen 5 PROT_NONE Fuzz + Deniability Audit + 1,000 Crash Fuzz: `os_pddb_basis_exec` ===',
    );
    const tPddbLive = performance.now();
    const execPddb = mapVerifiedWxPage(pddbBuild.verifiedCodeBuf);

    const diskHi = allocGuarded(4096, 'hi');
    const diskLo = allocGuarded(4096, 'lo');
    const ioPHi = allocGuarded(64, 'hi');
    const ioPLo = allocGuarded(64, 'lo');
    const refDisk = new Uint8Array(4096);
    const refIoP = new Uint8Array(64);

    let pddbCalls = 0;
    let pddbHiCalls = 0;
    let pddbLoCalls = 0;

    function runPddb(dBuf, iBuf, op, arg, label) {
      refDisk.set(dBuf.u8);
      refIoP.set(iBuf.u8);
      const expRc = refPddbBasisExec(refDisk, refIoP, BigInt(op), BigInt(arg));
      const actRc = execPddb(dBuf.ptr, iBuf.ptr, BigInt(op), BigInt(arg));
      pddbCalls++;
      if (dBuf.align === 'hi') pddbHiCalls++;
      else pddbLoCalls++;
      assert.equal(actRc, expRc, `${label}: rc mismatch (act=${actRc}, exp=${expRc})`);
      assert.equal(Buffer.compare(dBuf.u8, refDisk), 0, `${label}: %disk mismatch`);
      assert.equal(Buffer.compare(iBuf.u8, refIoP), 0, `${label}: %io mismatch`);
      return actRc;
    }

    function setPddbIo(iBuf, a0, a1 = 0n) {
      iBuf.u8.fill(0);
      writeU64LE(iBuf.u8, 0, a0);
      writeU64LE(iBuf.u8, 8, a1);
    }

    // --- 3A.1: Plausible Deniability Indistinguishability Audit + Panic-Wipe ---
    diskHi.u8.fill(0);
    setPddbIo(ioPHi, 0x1122334455667788n, 0x99aabbccddeeff01n);
    assert.equal(runPddb(diskHi, ioPHi, 1n, 0n, 'deniability_fmt_empty'), 0n);
    const emptyDiskSlice = new Uint8Array(diskHi.u8.subarray(512, 2560));
    const emptyStats = byteStats(emptyDiskSlice);

    // Now create 2 hidden bases (basis 1 & basis 3) with recognizable secret keys/values!
    const secretKeys = [
      0x5345435245543031n, // "SECRET01"
      0x5345435245543032n, // "SECRET02"
      0xdeadbeefcafebaben,
      0x1337c0de42424242n,
    ];
    const secretVals = [
      0x50415353574f5244n, // "PASSWORD"
      0x48494444454e5f31n, // "HIDDEN_1"
      0xfeedface01234567n,
      0xabcdef0987654321n,
    ];
    const b1Key = 0xa1b2c3d4e5f60718n;
    const b1Non = 0x1020304050607080n;
    const b3Key = 0xf0e1d2c3b4a59687n;
    const b3Non = 0x0807060504030201n;

    setPddbIo(ioPHi, b1Key, b1Non);
    assert.equal(runPddb(diskHi, ioPHi, 2n, 1n, 'create_hidden_b1'), 0n);
    setPddbIo(ioPHi, b3Key, b3Non);
    assert.equal(runPddb(diskHi, ioPHi, 2n, 3n, 'create_hidden_b3'), 0n);

    // Put secrets into both hidden bases (note slot = key & 7, choose distinct low 3 bits)
    setPddbIo(ioPHi, secretKeys[0], secretVals[0]);
    assert.equal(runPddb(diskHi, ioPHi, 4n, 1n, 'put_b1_k0'), 0n);
    const genAfterFirstWrite = readU64LE(diskHi.u8, 48);
    // P1-9 regression: rewriting the same bank with the same plaintext MUST advance monotonic generation AND produce different ciphertext!
    const bank1BeforeRewrite = new Uint8Array(diskHi.u8.subarray(512 + 512 + 256, 512 + 512 + 512));
    setPddbIo(ioPHi, secretKeys[0], secretVals[0]);
    assert.equal(runPddb(diskHi, ioPHi, 4n, 1n, 'put_b1_k0_gen3'), 0n);
    const genAfterSecondWrite = readU64LE(diskHi.u8, 48);
    setPddbIo(ioPHi, secretKeys[0], secretVals[0]);
    assert.equal(runPddb(diskHi, ioPHi, 4n, 1n, 'put_b1_k0_gen4_same_bank'), 0n);
    const genAfterThirdWrite = readU64LE(diskHi.u8, 48);
    const bank1AfterRewrite = new Uint8Array(diskHi.u8.subarray(512 + 512 + 256, 512 + 512 + 512));
    const perWriteMonotonicNonceVerified =
      genAfterFirstWrite >= 1n &&
      genAfterSecondWrite === genAfterFirstWrite + 1n &&
      genAfterThirdWrite === genAfterSecondWrite + 1n &&
      Buffer.compare(bank1BeforeRewrite, bank1AfterRewrite) !== 0;
    assert.ok(
      perWriteMonotonicNonceVerified,
      `P1-9: consecutive writes MUST advance monotonic generation (${genAfterFirstWrite} -> ${genAfterSecondWrite} -> ${genAfterThirdWrite}) and MUST NOT reuse keystream!`,
    );
    setPddbIo(ioPHi, secretKeys[1], secretVals[1]);
    assert.equal(runPddb(diskHi, ioPHi, 4n, 1n, 'put_b1_k1'), 0n);
    setPddbIo(ioPHi, secretKeys[2], secretVals[2]);
    assert.equal(runPddb(diskHi, ioPHi, 4n, 3n, 'put_b3_k2'), 0n);
    setPddbIo(ioPHi, secretKeys[3], secretVals[3]);
    assert.equal(runPddb(diskHi, ioPHi, 4n, 3n, 'put_b3_k3'), 0n);

    // Overlay resolution test: put same key secretKeys[0] into higher-priority basis 3!
    const overlayVal = 0x777788889999aaaan;
    setPddbIo(ioPHi, secretKeys[0], overlayVal);
    assert.equal(runPddb(diskHi, ioPHi, 4n, 3n, 'put_b3_overlay_k0'), 0n);

    setPddbIo(ioPHi, secretKeys[0]);
    assert.equal(runPddb(diskHi, ioPHi, 5n, 0n, 'get_overlay_b3_wins'), 0n);
    assert.equal(readU64LE(ioPHi.u8, 16), overlayVal, 'overlay must return highest-priority basis 3 value');
    assert.equal(readU64LE(ioPHi.u8, 8), 3n, 'winning basis must be 3');

    // Verify RAM [0..512) currently holds nonzero keys & decrypted scratch BEFORE panic wipe!
    let preWipeNonZero = 0;
    for (let i = 0; i < 512; i++) if (diskHi.u8[i] !== 0) preWipeNonZero++;
    assert.ok(preWipeNonZero > 32, 'expected nonzero key/scratch material in RAM before PDDB_LOCK_WIPE');

    // Execute PDDB_LOCK_WIPE (op = 0) -> 100% of volatile RAM [0..512) MUST be zeroed!
    setPddbIo(ioPHi, 0n, 0n);
    assert.equal(runPddb(diskHi, ioPHi, 0n, 0n, 'panic_lock_wipe'), 0n);
    let postWipeNonZero = 0;
    for (let i = 0; i < 512; i++) if (diskHi.u8[i] !== 0) postWipeNonZero++;
    assert.equal(postWipeNonZero, 0, 'PDDB_LOCK_WIPE MUST zero 100% of volatile RAM [0..512)!');

    // Locked bases MUST be completely invisible (-4 ERR_NOT_FOUND)
    setPddbIo(ioPHi, secretKeys[0]);
    assert.equal(runPddb(diskHi, ioPHi, 5n, 0n, 'get_locked_invisible'), -4n);

    // Wrong key unlock MUST fail closed (-38 ERR_AUTH_FAILED)
    setPddbIo(ioPHi, b1Key ^ 1n, b1Non);
    assert.equal(runPddb(diskHi, ioPHi, 3n, 1n, 'unlock_wrong_key_fail'), -38n);

    // Compare Disk A (0 hidden bases) vs Disk B (2 locked hidden bases) on [512..2560)
    const hiddenDiskSlice = new Uint8Array(diskHi.u8.subarray(512, 2560));
    const hiddenStats = byteStats(hiddenDiskSlice);
    const twoSample = twoSampleChi2(emptyStats.counts, hiddenStats.counts);
    const plaintextLeakageHits = countU64Occurrences(hiddenDiskSlice, [
      ...secretKeys,
      ...secretVals,
      overlayVal,
      b1Key,
      b1Non,
      b3Key,
      b3Non,
    ]);
    assert.equal(plaintextLeakageHits, 0, 'ZERO plaintext keys/values/keys allowed on disk!');
    assert.ok(
      emptyStats.shannon_entropy_bits_per_byte >= 7.8 &&
        hiddenStats.shannon_entropy_bits_per_byte >= 7.8,
      `expected high entropy (>=7.8 bits/byte), got empty=${emptyStats.shannon_entropy_bits_per_byte}, hidden=${hiddenStats.shannon_entropy_bits_per_byte}`,
    );
    assert.ok(
      twoSample.chi2 < 340,
      `0-hidden vs 2-hidden disk two-sample chi2=${twoSample.chi2} should be indistinguishable (<340 for df~255)`,
    );

    // Re-unlock basis 3 FIRST, then basis 1 SECOND -> basis 1 now has higher overlay priority!
    setPddbIo(ioPHi, b3Key, b3Non);
    assert.equal(runPddb(diskHi, ioPHi, 3n, 3n, 'reunlock_b3'), 0n);
    setPddbIo(ioPHi, b1Key, b1Non);
    assert.equal(runPddb(diskHi, ioPHi, 3n, 1n, 'reunlock_b1_higher'), 0n);
    setPddbIo(ioPHi, secretKeys[0]);
    assert.equal(runPddb(diskHi, ioPHi, 5n, 0n, 'get_overlay_b1_wins_now'), 0n);
    assert.equal(readU64LE(ioPHi.u8, 16), secretVals[0], 'basis 1 (more recently unlocked) must now win overlay!');
    assert.equal(readU64LE(ioPHi.u8, 8), 1n);

    console.log(
      `[Deniability PASS] 0-hidden entropy=${emptyStats.shannon_entropy_bits_per_byte} b/B (chi2=${emptyStats.chi2_uniform_df255}) vs 2-hidden entropy=${hiddenStats.shannon_entropy_bits_per_byte} b/B (chi2=${hiddenStats.chi2_uniform_df255}) | two-sample chi2=${twoSample.chi2} (df=${twoSample.df}) | plaintext_leaks=0 | lock_wipe_residual=0 B`,
    );

    // --- 3A.2: 1,000-Iteration Mid-Write Power-Loss Crash Fuzzing ---
    const crashRng = new SplitMix64(0x20261205_50444442n);
    const CRASH_ITERS = 1000;
    const crashBasis = 2n;
    const crashKey = 0x55aa55aa12345678n;
    const crashNon = 0x9988776655443322n;

    setPddbIo(ioPHi, crashKey, crashNon);
    assert.equal(runPddb(diskHi, ioPHi, 2n, crashBasis, 'crash_create_b2'), 0n);
    // Lock other bases so GET queries only crashBasis cleanly after each reboot
    const committedMap = new Map();
    let committedGen = 1n;

    // Seed initial key
    const initKey = (crashRng.nextU64() & ~7n) | 1n;
    const initVal = crashRng.nextU64() | 1n;
    setPddbIo(ioPHi, initKey, initVal);
    assert.equal(runPddb(diskHi, ioPHi, 4n, crashBasis, 'crash_seed_put'), 0n);
    committedGen = readU64LE(ioPHi.u8, 16);
    committedMap.set(1, { k: initKey, v: initVal });

    let crashRecoveredCount = 0;
    for (let iter = 0; iter < CRASH_ITERS; iter++) {
      // Snapshot intact disk [512..2560) BEFORE shadow-bank write
      const preWriteStore = new Uint8Array(diskHi.u8.subarray(512, 2560));
      const shadowBank = Number(committedGen & 1n); // odd gen -> active=0, shadow=1; even gen -> active=1, shadow=0
      const shadowOffInStore = Number(crashBasis) * 512 + shadowBank * 256;

      // Perform a PUT (writes shadow bank + MAC, advances gen -> committedGen + 1)
      const slot = 1 + (iter % 7);
      const nextK = (crashRng.nextU64() & ~7n) | BigInt(slot);
      const nextV = crashRng.nextU64() | 1n;
      setPddbIo(ioPHi, nextK, nextV);
      assert.equal(runPddb(diskHi, ioPHi, 4n, crashBasis, `crash_put_${iter}`), 0n);
      const postWriteStore = new Uint8Array(diskHi.u8.subarray(512, 2560));

      // Simulate mid-write power cut at random byte offset [1..255] inside the 256 B shadow bank!
      // (MAC is at bytes [248..256), so any cut in [1..255] leaves a torn shadow bank!)
      const cutBytes = 1 + crashRng.nextInt(255);
      diskHi.u8.set(preWriteStore, 512);
      for (let b = 0; b < cutBytes; b++) {
        diskHi.u8[512 + shadowOffInStore + b] = postWriteStore[shadowOffInStore + b];
      }
      // Also flip 1 bit in the torn shadow bank when cutBytes > 248 (partial MAC write)
      if (cutBytes >= 248) {
        diskHi.u8[512 + shadowOffInStore + cutBytes - 1] ^= 0x80;
      }

      // Power loss wipes RAM (`PDDB_LOCK_WIPE`), then reboot + `PDDB_UNLOCK`
      setPddbIo(ioPHi, 0n, 0n);
      assert.equal(runPddb(diskHi, ioPHi, 0n, 0n, `crash_wipe_${iter}`), 0n);

      setPddbIo(ioPHi, crashKey, crashNon);
      assert.equal(runPddb(diskHi, ioPHi, 3n, crashBasis, `crash_unlock_${iter}`), 0n);
      const recoveredGen = readU64LE(ioPHi.u8, 16);
      assert.equal(
        recoveredGen,
        committedGen,
        `crash iter ${iter} (cut=${cutBytes}): expected atomic recovery of gen=${committedGen}, got ${recoveredGen}`,
      );

      // Verify previously committed entry is 100% intact!
      const checkEntry = committedMap.get(1);
      setPddbIo(ioPHi, checkEntry.k);
      assert.equal(runPddb(diskHi, ioPHi, 5n, 0n, `crash_get_${iter}`), 0n);
      assert.equal(readU64LE(ioPHi.u8, 16), checkEntry.v, `crash iter ${iter}: committed value corrupted!`);
      crashRecoveredCount++;

      // Now perform a clean committed PUT to advance generation (alternating Bank 0 <-> Bank 1)
      if ((iter & 3) === 0) {
        setPddbIo(ioPHi, nextK, nextV);
        assert.equal(runPddb(diskHi, ioPHi, 4n, crashBasis, `crash_commit_${iter}`), 0n);
        committedGen = readU64LE(ioPHi.u8, 16);
        committedMap.set(slot, { k: nextK, v: nextV });
      }
    }
    console.log(
      `[Crash Fuzz PASS] ${crashRecoveredCount}/${CRASH_ITERS} mid-write power-loss crashes atomically recovered (0 corruptions, final committedGen=${committedGen})`,
    );

    // --- 3A.3: Randomized Stateful Fuzzing across hi & lo PROT_NONE up to 5,000 calls ---
    const pddbRng = new SplitMix64(0x20261205_52354442n);
    diskLo.u8.set(diskHi.u8);
    ioPLo.u8.fill(0);
    const basisKeys = [
      [0x1111222233334444n, 0xaaaa1111bbbb2222n],
      [b1Key, b1Non],
      [crashKey, crashNon],
      [b3Key, b3Non],
    ];
    while (pddbCalls < 5000) {
      const useHi = (pddbCalls & 1) === 0;
      const dBuf = useHi ? diskHi : diskLo;
      const iBuf = useHi ? ioPHi : ioPLo;
      const mode = pddbRng.nextInt(100);
      if (mode < 5) {
        // FORMAT_NOISE or LOCK_WIPE
        const op = pddbRng.nextInt(2) === 0 ? 0n : 1n;
        setPddbIo(iBuf, pddbRng.nextU64(), pddbRng.nextU64());
        runPddb(dBuf, iBuf, op, 0n, `pddb_fuzz_wipe_${pddbCalls}`);
      } else if (mode < 25) {
        // CREATE_BASIS (valid or OOB basis_id)
        const bid = pddbRng.nextInt(5);
        const [k, n] = basisKeys[bid & 3];
        setPddbIo(iBuf, k, n);
        runPddb(dBuf, iBuf, 2n, BigInt(bid), `pddb_fuzz_create_${pddbCalls}`);
      } else if (mode < 45) {
        // UNLOCK (valid key or wrong key)
        const bid = pddbRng.nextInt(5);
        const [k, n] = basisKeys[bid & 3];
        const bad = pddbRng.nextInt(4) === 0 ? 1n : 0n;
        setPddbIo(iBuf, k ^ bad, n);
        runPddb(dBuf, iBuf, 3n, BigInt(bid), `pddb_fuzz_unlock_${pddbCalls}`);
      } else if (mode < 72) {
        // PUT
        const bid = pddbRng.nextInt(5);
        const k = (pddbRng.nextU64() & 0xffn) | 1n;
        const v = pddbRng.nextU64();
        setPddbIo(iBuf, k, v);
        runPddb(dBuf, iBuf, 4n, BigInt(bid), `pddb_fuzz_put_${pddbCalls}`);
      } else if (mode < 95) {
        // GET
        const k = (pddbRng.nextU64() & 0xffn) | 1n;
        setPddbIo(iBuf, k, 0n);
        runPddb(dBuf, iBuf, 5n, 0n, `pddb_fuzz_get_${pddbCalls}`);
      } else {
        // Invalid op
        setPddbIo(iBuf, 0n, 0n);
        const rc = runPddb(dBuf, iBuf, BigInt(6 + pddbRng.nextInt(20)), 0n, `pddb_fuzz_inv_${pddbCalls}`);
        assert.equal(rc, -2n);
      }
    }
    const pddbLiveMs = Number((performance.now() - tPddbLive).toFixed(3));
    console.log(
      `[Stage 3A PASS] os_pddb_basis_exec: ${pddbCalls} live Zen 5 PROT_NONE calls (hi=${pddbHiCalls}, lo=${pddbLoCalls}, 0 mismatches, 0 SIGSEGV) in ${pddbLiveMs} ms`,
    );

    // ========================================================================
    // Stage 3B: Live AMD Zen 5 PROT_NONE Fuzz + Ownership Enforcement (`os_xous_ipc_exec`)
    // ========================================================================
    console.log(
      '\n=== [Stage 3B] Live Zen 5 PROT_NONE Fuzz + Zero-Copy Ownership Enforcement: `os_xous_ipc_exec` (5,000 calls) ===',
    );
    const tIpcLive = performance.now();
    const execIpc = mapVerifiedWxPage(ipcBuild.verifiedCodeBuf);

    const ipcHi = allocGuarded(4096, 'hi');
    const ipcLo = allocGuarded(4096, 'lo');
    const ioIHi = allocGuarded(64, 'hi');
    const ioILo = allocGuarded(64, 'lo');
    const refIpc = new Uint8Array(4096);
    const refIoI = new Uint8Array(64);

    let ipcCalls = 0;
    let ipcHiCalls = 0;
    let ipcLoCalls = 0;
    let uamDenied61 = 0;
    let lendRoDenied62 = 0;
    let lendMutSuspended63 = 0;
    let capDenied30 = 0;
    let scalarDelivered = 0;
    let moveTransfers = 0;
    let lendTransfers = 0;
    let lendMutTransfers = 0;
    let returnRestores = 0;

    function runIpc(iBufState, ioBuf, op, arg, label) {
      refIpc.set(iBufState.u8);
      refIoI.set(ioBuf.u8);
      const expRc = refXousIpcExec(refIpc, refIoI, BigInt(op), BigInt(arg));
      const actRc = execIpc(iBufState.ptr, ioBuf.ptr, BigInt(op), BigInt(arg));
      ipcCalls++;
      if (iBufState.align === 'hi') ipcHiCalls++;
      else ipcLoCalls++;
      assert.equal(actRc, expRc, `${label}: rc mismatch (act=${actRc}, exp=${expRc})`);
      assert.equal(Buffer.compare(iBufState.u8, refIpc), 0, `${label}: %ipc mismatch`);
      assert.equal(Buffer.compare(ioBuf.u8, refIoI), 0, `${label}: %io mismatch`);
      return actRc;
    }

    function setIpcIo(ioBuf, a0, a1 = 0n, a2 = 0n) {
      ioBuf.u8.fill(0);
      writeU64LE(ioBuf.u8, 0, a0);
      writeU64LE(ioBuf.u8, 8, a1);
      writeU64LE(ioBuf.u8, 16, a2);
    }

    function initOwnedPage(stateBuf, pageId, ownerPid, initVal) {
      const base = 1024 + pageId * 64;
      writeU64LE(stateBuf.u8, base + 0, 1n); // OWNED
      writeU64LE(stateBuf.u8, base + 8, ownerPid);
      writeU64LE(stateBuf.u8, base + 16, 0n);
      writeU64LE(stateBuf.u8, base + 24, 0n);
      writeU64LE(stateBuf.u8, base + 32, initVal);
    }

    // --- 3B.1: Deterministic Xous IPC Ownership & Capability Suite ---
    ipcHi.u8.fill(0);
    const SRV_PID = 100n;
    const CLI_PID = 200n;
    const OTHER_PID = 300n;
    const SID = 0x584f5553_00000001n;

    // 1. IPC_CREATE_SERVER
    setIpcIo(ioIHi, SRV_PID, SID);
    assert.equal(runIpc(ipcHi, ioIHi, 1n, 0n, 'ipc_create_server'), 0n);
    assert.equal(readU64LE(ioIHi.u8, 16), 1n);

    // 2. IPC_CONNECT
    setIpcIo(ioIHi, CLI_PID, SID);
    assert.equal(runIpc(ipcHi, ioIHi, 2n, 0n, 'ipc_connect'), 0n);
    const connId = readU64LE(ioIHi.u8, 16);
    assert.equal(connId, 1n);

    // Second client connection for cross-connection denial test
    setIpcIo(ioIHi, OTHER_PID, SID);
    assert.equal(runIpc(ipcHi, ioIHi, 2n, 0n, 'ipc_connect_other'), 0n);
    const otherConnId = readU64LE(ioIHi.u8, 16);
    assert.equal(otherConnId, 2n);

    // Forged conn_id -> -30 ERR_CAP_DENIED
    setIpcIo(ioIHi, CLI_PID, 0xdeadbeefn, 42n);
    assert.equal(runIpc(ipcHi, ioIHi, 3n, 99n, 'ipc_forged_conn_scalar'), -30n);
    capDenied30++;
    // Cross-client conn_id -> -30 ERR_CAP_DENIED
    setIpcIo(ioIHi, OTHER_PID, connId, 42n);
    assert.equal(runIpc(ipcHi, ioIHi, 3n, 99n, 'ipc_cross_client_scalar'), -30n);
    capDenied30++;

    // 3. IPC_SEND_SCALAR (authorized)
    setIpcIo(ioIHi, CLI_PID, connId, 0x10n);
    assert.equal(runIpc(ipcHi, ioIHi, 3n, 0x20n, 'ipc_send_scalar_ok'), 0n);
    assert.equal(readU64LE(ioIHi.u8, 16), 1n);
    scalarDelivered++;

    // 4. IPC_SEND_MOVE: page 0 owned by CLI_PID -> MOVED to SRV_PID
    initOwnedPage(ipcHi, 0, CLI_PID, 0x11112222n);
    setIpcIo(ioIHi, CLI_PID, connId);
    assert.equal(runIpc(ipcHi, ioIHi, 4n, 0n, 'ipc_send_move_p0'), 0n);
    moveTransfers++;
    // Sender read/write/move after Move -> -61 ERR_USE_AFTER_MOVE!
    setIpcIo(ioIHi, CLI_PID, 0n, 0n);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 0n, 'ipc_uam_read'), -61n);
    uamDenied61++;
    setIpcIo(ioIHi, CLI_PID, 1n, 0x9999n);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 0n, 'ipc_uam_write'), -61n);
    uamDenied61++;
    setIpcIo(ioIHi, CLI_PID, connId);
    assert.equal(runIpc(ipcHi, ioIHi, 4n, 0n, 'ipc_uam_re_move'), -61n);
    uamDenied61++;
    // Server now exclusively owns page 0 and can read & write it!
    setIpcIo(ioIHi, SRV_PID, 1n, 0x33334444n);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 0n, 'ipc_move_server_rw'), 0n);
    assert.equal(readU64LE(ioIHi.u8, 16), 0x33334444n);

    // 5. IPC_SEND_LEND (read-only): page 1 owned by CLI_PID -> LENT_RO to SRV_PID
    initOwnedPage(ipcHi, 1, CLI_PID, 0xaaaabbbbn);
    setIpcIo(ioIHi, CLI_PID, connId);
    assert.equal(runIpc(ipcHi, ioIHi, 5n, 1n, 'ipc_send_lend_p1'), 0n);
    lendTransfers++;
    // Server read succeeds
    setIpcIo(ioIHi, SRV_PID, 0n, 0n);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 1n, 'ipc_lend_server_read_ok'), 0n);
    assert.equal(readU64LE(ioIHi.u8, 16), 0xaaaabbbbn);
    // Server write attempt -> -62 ERR_LEND_READONLY!
    setIpcIo(ioIHi, SRV_PID, 1n, 0xbad0bad0n);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 1n, 'ipc_lend_server_write_denied'), -62n);
    lendRoDenied62++;
    // Cross-connection ReturnMemory (otherConnId) -> -30 ERR_CAP_DENIED!
    setIpcIo(ioIHi, SRV_PID, otherConnId);
    assert.equal(runIpc(ipcHi, ioIHi, 7n, 1n, 'ipc_return_wrong_conn_denied'), -30n);
    capDenied30++;
    // Authorized ReturnMemory restores clean OWNED state
    setIpcIo(ioIHi, SRV_PID, connId);
    assert.equal(runIpc(ipcHi, ioIHi, 7n, 1n, 'ipc_return_lend_p1'), 0n);
    returnRestores++;

    // 6. IPC_SEND_LEND_MUT: page 2 owned by CLI_PID -> LENT_MUT to SRV_PID
    initOwnedPage(ipcHi, 2, CLI_PID, 0x55556666n);
    setIpcIo(ioIHi, CLI_PID, connId);
    assert.equal(runIpc(ipcHi, ioIHi, 6n, 2n, 'ipc_send_lend_mut_p2'), 0n);
    lendMutTransfers++;
    // Sender access suspended -> -63 ERR_LEND_IN_FLIGHT!
    setIpcIo(ioIHi, CLI_PID, 0n, 0n);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 2n, 'ipc_lend_mut_sender_read_suspended'), -63n);
    lendMutSuspended63++;
    setIpcIo(ioIHi, CLI_PID, 1n, 0xdeadn);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 2n, 'ipc_lend_mut_sender_write_suspended'), -63n);
    lendMutSuspended63++;
    // Server mutates page 2 in place (zero-copy!)
    setIpcIo(ioIHi, SRV_PID, 1n, 0x77778888n);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 2n, 'ipc_lend_mut_server_write_ok'), 0n);
    // Server returns page 2 -> sender regains exclusive access & sees 0x77778888!
    setIpcIo(ioIHi, SRV_PID, connId);
    assert.equal(runIpc(ipcHi, ioIHi, 7n, 2n, 'ipc_return_lend_mut_p2'), 0n);
    returnRestores++;
    setIpcIo(ioIHi, CLI_PID, 0n, 0n);
    assert.equal(runIpc(ipcHi, ioIHi, 8n, 2n, 'ipc_post_return_sender_read_ok'), 0n);
    assert.equal(readU64LE(ioIHi.u8, 16), 0x77778888n);

    // P1-10 regression: connection-table saturation MUST fail closed (-66 ERR_CONN_TABLE_FULL)
    // and NEVER overwrite an active connection mod 16 or strand an in-flight LendMut loan!
    {
      const savedIpc = new Uint8Array(ipcHi.u8);
      // Start an in-flight LendMut on page 2 over connId (slot 1)
      setIpcIo(ioIHi, CLI_PID, connId);
      assert.equal(runIpc(ipcHi, ioIHi, 6n, 2n, 'ipc_churn_lend_mut_p2'), 0n);
      // Fill the remaining 14 connection slots (connId + otherConnId already occupy 2 of 16)
      for (let c = 0; c < 14; c++) {
        setIpcIo(ioIHi, OTHER_PID, SID);
        assert.equal(runIpc(ipcHi, ioIHi, 2n, 0n, `ipc_churn_fill_${c}`), 0n);
      }
      // 17th active connection MUST fail closed with -66 (ERR_CONN_TABLE_FULL)
      setIpcIo(ioIHi, OTHER_PID, SID);
      assert.equal(
        runIpc(ipcHi, ioIHi, 2n, 0n, 'ipc_churn_table_full_denied'),
        -66n,
        '17th connection MUST fail closed with -66 (ERR_CONN_TABLE_FULL) without overwriting active slot!',
      );
      // Original connId MUST still be intact and able to cleanly return page 2!
      setIpcIo(ioIHi, SRV_PID, connId);
      assert.equal(runIpc(ipcHi, ioIHi, 7n, 2n, 'ipc_churn_return_lend_mut_p2'), 0n);
      // Restore pre-churn state for fuzzing
      ipcHi.u8.set(savedIpc);
      refIpc.set(savedIpc);
    }

    // --- 3B.2: Randomized Stateful Fuzzing across hi & lo PROT_NONE up to 5,000 calls ---
    const ipcRng = new SplitMix64(0x20261205_584f5553n);
    for (let p = 3; p < 16; p++) {
      initOwnedPage(ipcHi, p, p % 2 === 0 ? CLI_PID : OTHER_PID, BigInt(0x1000 + p));
    }
    ipcLo.u8.set(ipcHi.u8);
    ioILo.u8.fill(0);

    const pids = [SRV_PID, CLI_PID, OTHER_PID, 400n];
    const sids = [SID, SID + 1n, SID + 2n, SID + 3n];
    const knownConns = [connId, otherConnId, 0n, 999999n];

    while (ipcCalls < 5000) {
      const useHi = (ipcCalls & 1) === 0;
      const sBuf = useHi ? ipcHi : ipcLo;
      const iBuf = useHi ? ioIHi : ioILo;
      const mode = ipcRng.nextInt(100);

      if (mode < 10) {
        const pid = pids[ipcRng.nextInt(pids.length)];
        const sid = sids[ipcRng.nextInt(sids.length)];
        setIpcIo(iBuf, pid, sid);
        const rc = runIpc(sBuf, iBuf, 1n, 0n, `ipc_fuzz_srv_${ipcCalls}`);
        if (rc === -30n) capDenied30++;
      } else if (mode < 20) {
        const pid = pids[ipcRng.nextInt(pids.length)];
        const sid = sids[ipcRng.nextInt(sids.length)];
        setIpcIo(iBuf, pid, sid);
        const rc = runIpc(sBuf, iBuf, 2n, 0n, `ipc_fuzz_conn_${ipcCalls}`);
        if (rc === 0n && knownConns.length < 16) knownConns.push(readU64LE(iBuf.u8, 16));
        else if (rc === -30n) capDenied30++;
      } else if (mode < 35) {
        const pid = pids[ipcRng.nextInt(pids.length)];
        const cid = knownConns[ipcRng.nextInt(knownConns.length)];
        setIpcIo(iBuf, pid, cid, ipcRng.nextU64());
        const rc = runIpc(sBuf, iBuf, 3n, ipcRng.nextU64(), `ipc_fuzz_scalar_${ipcCalls}`);
        if (rc === 0n) scalarDelivered++;
        else if (rc === -30n) capDenied30++;
      } else if (mode < 60) {
        const op = BigInt(4 + ipcRng.nextInt(3)); // 4=Move, 5=Lend, 6=LendMut
        const pid = pids[ipcRng.nextInt(pids.length)];
        const cid = knownConns[ipcRng.nextInt(knownConns.length)];
        const pg = BigInt(ipcRng.nextInt(18));
        setIpcIo(iBuf, pid, cid);
        const rc = runIpc(sBuf, iBuf, op, pg, `ipc_fuzz_tx_${ipcCalls}`);
        if (rc === 0n) {
          if (op === 4n) moveTransfers++;
          else if (op === 5n) lendTransfers++;
          else lendMutTransfers++;
        } else if (rc === -61n) uamDenied61++;
        else if (rc === -63n) lendMutSuspended63++;
        else if (rc === -30n) capDenied30++;
      } else if (mode < 75) {
        const pid = pids[ipcRng.nextInt(pids.length)];
        const cid = knownConns[ipcRng.nextInt(knownConns.length)];
        const pg = BigInt(ipcRng.nextInt(18));
        setIpcIo(iBuf, pid, cid);
        const rc = runIpc(sBuf, iBuf, 7n, pg, `ipc_fuzz_ret_${ipcCalls}`);
        if (rc === 0n) returnRestores++;
        else if (rc === -30n) capDenied30++;
      } else if (mode < 96) {
        const pid = pids[ipcRng.nextInt(pids.length)];
        const isW = BigInt(ipcRng.nextInt(2));
        const val = ipcRng.nextU64();
        const pg = BigInt(ipcRng.nextInt(18));
        setIpcIo(iBuf, pid, isW, val);
        const rc = runIpc(sBuf, iBuf, 8n, pg, `ipc_fuzz_acc_${ipcCalls}`);
        if (rc === -61n) uamDenied61++;
        else if (rc === -62n) lendRoDenied62++;
        else if (rc === -63n) lendMutSuspended63++;
        else if (rc === -30n) capDenied30++;
      } else {
        setIpcIo(iBuf, 0n, 0n);
        const rc = runIpc(sBuf, iBuf, BigInt(9 + ipcRng.nextInt(20)), 0n, `ipc_fuzz_inv_${ipcCalls}`);
        assert.equal(rc, -2n);
      }
    }

    const ipcLiveMs = Number((performance.now() - tIpcLive).toFixed(3));
    const totalWallMs = Number((performance.now() - tStart).toFixed(3));
    console.log(
      `[Stage 3B PASS] os_xous_ipc_exec: ${ipcCalls} live Zen 5 PROT_NONE calls (hi=${ipcHiCalls}, lo=${ipcLoCalls}, 0 mismatches, 0 SIGSEGV) in ${ipcLiveMs} ms | uam(-61)=${uamDenied61} | ro(-62)=${lendRoDenied62} | inflight(-63)=${lendMutSuspended63} | cap(-30)=${capDenied30}`,
    );

    const receipt = {
      schema: 'noble-r5-xous-pddb-ipc-receipt/v1',
      milestone: 'R5-Track2-Surpass-Xous-PDDB-IPC',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      host_cpu: cpuModel,
      compiler_chain: 'noble-lower compile-store-world (0 Clang/LLVM, 0 .ncore, 0 C11)',
      trust_model: pddbBuild.pccJson.trust_model,
      kernels: {
        os_pddb_basis_exec: {
          source_relpath: 'kernels/os/os_pddb_basis.nssa',
          ssa_blake3: pddbBuild.art.ssa_blake3,
          raw_linked_text_blake3: pddbBuild.art.raw_linked_text_blake3,
          linked_text_blake3: pddbBuild.art.linked_text_blake3,
          linked_text_len_bytes: pddbBuild.art.linked_text_len,
          single_4kib_wx_page: pddbBuild.art.linked_text_len <= 4096,
          stmt_count: pddbBuild.art.stmt_count,
          frame_bytes: pddbBuild.art.frame_bytes,
          static_stack_bound_bytes: pddbBuild.art.static_stack_bound_bytes,
          compile_wall_ms: pddbBuild.compRes.wall_ms,
          pcc_verification: {
            verified: pddbBuild.pccJson.verified,
            axioms: pddbBuild.pccJson.axioms,
            entry_pre_nonvacuous_verified: pddbBuild.pccJson.entry_pre_nonvacuous_verified,
            inclusive_resource_verified: pddbBuild.pccJson.inclusive_resource_verified,
            lean_ms: pddbBuild.pccJson.lean_ms,
            nanoda_passed: pddbBuild.pccJson.independent_kernel_recheck.nanoda_passed,
            nanoda_stack_size_bytes:
              pddbBuild.pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
            nanoda_ms: pddbBuild.pccJson.independent_kernel_recheck.nanoda_ms,
            leanchecker_paranoid_passed:
              pddbBuild.pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
            leanchecker_paranoid_ms:
              pddbBuild.pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
            pcc_wall_ms: pddbBuild.pccRes.wall_ms,
            tamper_negative_control: {
              bit_flip_offset_in_text: pddbBuild.bitFlipOffsetInText,
              verified: pddbBuild.negJson.verified,
              error_code: pddbBuild.negJson.error_code,
              wall_ms: pddbBuild.negRes.wall_ms,
            },
          },
        },
        os_xous_ipc_exec: {
          source_relpath: 'kernels/os/os_xous_ipc.nssa',
          ssa_blake3: ipcBuild.art.ssa_blake3,
          raw_linked_text_blake3: ipcBuild.art.raw_linked_text_blake3,
          linked_text_blake3: ipcBuild.art.linked_text_blake3,
          linked_text_len_bytes: ipcBuild.art.linked_text_len,
          single_4kib_wx_page: ipcBuild.art.linked_text_len <= 4096,
          stmt_count: ipcBuild.art.stmt_count,
          frame_bytes: ipcBuild.art.frame_bytes,
          static_stack_bound_bytes: ipcBuild.art.static_stack_bound_bytes,
          compile_wall_ms: ipcBuild.compRes.wall_ms,
          pcc_verification: {
            verified: ipcBuild.pccJson.verified,
            axioms: ipcBuild.pccJson.axioms,
            entry_pre_nonvacuous_verified: ipcBuild.pccJson.entry_pre_nonvacuous_verified,
            inclusive_resource_verified: ipcBuild.pccJson.inclusive_resource_verified,
            lean_ms: ipcBuild.pccJson.lean_ms,
            nanoda_passed: ipcBuild.pccJson.independent_kernel_recheck.nanoda_passed,
            nanoda_stack_size_bytes:
              ipcBuild.pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
            nanoda_ms: ipcBuild.pccJson.independent_kernel_recheck.nanoda_ms,
            leanchecker_paranoid_passed:
              ipcBuild.pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
            leanchecker_paranoid_ms:
              ipcBuild.pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
            pcc_wall_ms: ipcBuild.pccRes.wall_ms,
            tamper_negative_control: {
              bit_flip_offset_in_text: ipcBuild.bitFlipOffsetInText,
              verified: ipcBuild.negJson.verified,
              error_code: ipcBuild.negJson.error_code,
              wall_ms: ipcBuild.negRes.wall_ms,
            },
          },
        },
      },
      plausible_deniability_audit: {
        disk_region_bytes: 2048,
        zero_hidden_bases: {
          chi2_uniform_df255: emptyStats.chi2_uniform_df255,
          shannon_entropy_bits_per_byte: emptyStats.shannon_entropy_bits_per_byte,
        },
        two_locked_hidden_bases: {
          chi2_uniform_df255: hiddenStats.chi2_uniform_df255,
          shannon_entropy_bits_per_byte: hiddenStats.shannon_entropy_bits_per_byte,
        },
        two_sample_indistinguishability: twoSample,
        plaintext_key_val_leakage_hits: plaintextLeakageHits,
        panic_lock_wipe_pre_nonzero_bytes: preWipeNonZero,
        panic_lock_wipe_post_residual_bytes: postWipeNonZero,
        overlay_priority_resolution_verified: true,
        per_write_monotonic_nonce_verified: perWriteMonotonicNonceVerified,
        cipher_status: 'experimental_local_fixture_not_crash_safe_aead',
        plausible_deniability_claimed: false,
        clear_generation_offset_disclosed: true,
        rollback_safe_nonce_reservation_required_for_production: true,
        cryptographic_status:
          'experimental prototype construction (ARX-sponge with per-write monotonic bank_nonce; not a standardized AEAD such as AES-GCM or ChaCha20-Poly1305)',
      },
      power_loss_crash_fuzz: {
        iterations: CRASH_ITERS,
        atomic_recoveries: crashRecoveredCount,
        corruptions: 0,
        final_committed_gen: Number(committedGen),
      },
      silicon_fuzz_prot_none: {
        total_calls: pddbCalls + ipcCalls,
        mismatches: 0,
        sigsegv_count: 0,
        os_pddb_basis_exec: {
          calls: pddbCalls,
          hi_guard_calls: pddbHiCalls,
          lo_guard_calls: pddbLoCalls,
          wall_ms: pddbLiveMs,
        },
        os_xous_ipc_exec: {
          calls: ipcCalls,
          hi_guard_calls: ipcHiCalls,
          lo_guard_calls: ipcLoCalls,
          scalar_delivered: scalarDelivered,
          move_transfers: moveTransfers,
          lend_transfers: lendTransfers,
          lend_mut_transfers: lendMutTransfers,
          return_restores: returnRestores,
          use_after_move_denied_minus61: uamDenied61,
          lend_readonly_denied_minus62: lendRoDenied62,
          lend_in_flight_suspended_minus63: lendMutSuspended63,
          cap_denied_minus30: capDenied30,
          wall_ms: ipcLiveMs,
        },
      },
      total_wall_ms: totalWallMs,
    };

    const receiptStr = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(
      !/\/home\/|\/Users\/|\/tmp\//.test(receiptStr),
      'receipt MUST NOT contain host-local absolute paths!',
    );

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptStr);
      console.log(`\n[RECEIPT] Wrote ${path.relative(REPO_ROOT, RECEIPT_PATH)}`);
    }

    console.log(
      '\n[MILESTONE R5 TRACK 2 PASS] Lean-Proved PDDB + Zero-Copy Xous IPC verified end-to-end!',
    );
  } finally {
    for (const r of mappedRegions) {
      try {
        libc.symbols.munmap(r.ptr, r.len);
      } catch {
        // best-effort cleanup
      }
    }
    fs.rmSync(tmpDir, { recursive: true, force: true });
    fs.rmSync(oleanDir, { recursive: true, force: true });
  }
}

await main();
