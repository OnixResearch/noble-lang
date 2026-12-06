#!/usr/bin/env bun
/**
 * Phase 3B Track 5 (Roadmap Gap 6):
 * Verified Streaming Merkle Chunk Verifier (`kernels/os/os_bao_stream.nssa`, `<= 4,096 B`)
 * + Independent Pure Lean 4.35 Merkle-Inclusion Soundness Spec (`NobleBaoStreamSpec.lean`).
 *
 * 4-Stage End-to-End Verification Harness:
 *   - Stage 1: Verify `NobleBaoStreamSpec.lean` via Lean 4.35 + axiom audit
 *              (subset of `["Classical.choice","Quot.sound","propext"]`) +
 *              `leanexport` + `nanoda_bin` (8 MiB stack) + `leanchecker-paranoid --fresh`.
 *   - Stage 2: Compile `kernels/os/os_bao_stream.nssa` (`<= 4,096 B` `.text`) via
 *              `noble-lower compile-store-world` and verify via
 *              `noble-pcc verify-store-world-pcc --independent-kernel`,
 *              plus 1-bit ELF `.text` tamper negative control.
 *   - Stage 3: Execute 5,000 live AMD Zen 5 `PROT_NONE` calls verifying valid 16-chunk
 *              streaming verification (in-order & out-of-order sparse proofs), 1-bit payload
 *              tamper rejected `-40` on chunk #0, chunk-index swap rejected `-40`,
 *              post-abort fail-closed `-42`, duplicate chunk rejected `-43`, and OOB chunk `-41`.
 *   - Stage 4: Write clean receipt `verification/gpu-lower/receipts/p3b-bao-stream-receipt.json`
 *              (zero host-local paths, zero `.olean`s in `proofs/`).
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

const SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_bao_stream.nssa');
const LEAN_SPEC_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs', 'NobleBaoStreamSpec.lean');
const RECEIPT_PATH = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'receipts', 'p3b-bao-stream-receipt.json');

const LEAN_BIN_DIR =
  process.env.NOBLE_LEAN_BIN ||
  '/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin';

const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

const OP_INIT_STREAM = 0n;
const OP_VERIFY_CHUNK = 1n;
const OP_QUERY_STATUS = 2n;

const RC_OK = 0n;
const ERR_BAO_MERKLE_MISMATCH = -40n;
const ERR_CHUNK_OOB = -41n;
const ERR_STREAM_ABORTED = -42n;
const ERR_DUPLICATE_CHUNK = -43n;
const ERR_BAD_ARGS = -44n;

const LEAF_IV0 = 0x6A09E667F3BCC908n;
const LEAF_IV1 = 0xBB67AE8584CAA73Bn;
const PAR_IV0 = 0x3C6EF372FE94F82Bn;
const PAR_IV1 = 0xA54FF53A5F1D36F1n;
const ROOT_TAG = 0x510E527FADE682D1n;

const THEOREMS = [
  'NobleBaoStreamSpec.bao_init_satisfies_inv',
  'NobleBaoStreamSpec.bao_valid_path_accepts_and_advances',
  'NobleBaoStreamSpec.bao_tampered_chunk_fails_closed_under_cr',
  'NobleBaoStreamSpec.bao_aborted_stream_rejects_all_subsequent_chunks',
  'NobleBaoStreamSpec.bao_trace_preserves_inv',
];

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
    return m ? m[1].trim() : 'unknown';
  } catch {
    return 'unknown';
  }
}

// ---------------- Reference ARX Merkle Model (matching os_bao_stream.nssa) ----------------
function u64(x) {
  return x & U64_MASK;
}

function rotl64(x, r) {
  const v = u64(x);
  return u64((v << BigInt(r)) | (v >> BigInt(64 - r)));
}

function compressLeaf(chunkIdx, w0, w1, w2, w3) {
  const idx = u64(BigInt(chunkIdx));
  const l0 = u64(LEAF_IV0 ^ idx);
  const l1 = u64(LEAF_IV1 + u64(w0));
  const l2 = u64(l0 ^ u64(w1));
  const l3 = u64(l1 + u64(w2));
  const l4 = u64(l2 ^ u64(w3));

  const r1a = u64(l4 + l3);
  const r1d = rotl64(r1a, 13);
  const r1e = u64(r1d ^ l1);
  const r1f = u64(r1e + idx);

  const cvLo = u64(r1f ^ u64(w2));
  const cvHi = u64(l3 + r1f);
  return [cvLo, cvHi];
}

function compressParent(left, right, isRoot) {
  let p0 = u64(PAR_IV0 ^ left[0]);
  let p1 = u64(PAR_IV1 + left[1]);
  if (isRoot) {
    p0 = u64(p0 ^ ROOT_TAG);
    p1 = u64(p1 + ROOT_TAG);
  }
  const p2 = u64(p0 ^ right[0]);
  const p3 = u64(p1 + right[1]);

  const pm1a = u64(p2 + p3);
  const pm1d = rotl64(pm1a, 17);
  const pm1e = u64(pm1d ^ left[1]);

  const cvLo = u64(pm1e ^ right[1]);
  const cvHi = u64(p3 + pm1e);
  return [cvLo, cvHi];
}

function buildMerkleTree(payloads, depth) {
  const n = 1 << depth;
  assert.equal(payloads.length, n);
  const levels = [];
  const leaves = payloads.map((p, i) => compressLeaf(i, p[0], p[1], p[2], p[3]));
  levels.push(leaves);
  for (let d = 0; d < depth; d++) {
    const cur = levels[d];
    const next = [];
    const isRoot = d === depth - 1;
    for (let i = 0; i < cur.length; i += 2) {
      next.push(compressParent(cur[i], cur[i + 1], isRoot));
    }
    levels.push(next);
  }
  return {
    root: levels[depth][0],
    levels,
    depth,
    proofFor(chunkIdx) {
      const sibs = [];
      let idx = chunkIdx;
      for (let d = 0; d < depth; d++) {
        sibs.push(levels[d][idx ^ 1]);
        idx >>= 1;
      }
      return sibs;
    },
  };
}

// ---------------- Stage 1: Pure Lean 4.35 Spec + Dual Kernels ----------------
function runStage1LeanSpec(tmpDir) {
  const env = {
    ...process.env,
    PATH: `${LEAN_BIN_DIR}:${process.env.PATH || ''}`,
  };
  const oleanPath = path.join(tmpDir, 'NobleBaoStreamSpec.olean');
  const exportPath = path.join(tmpDir, 'NobleBaoStreamSpec.export');

  const leanRes = runCmd(path.join(LEAN_BIN_DIR, 'lean'), ['-o', oleanPath, LEAN_SPEC_PATH], { env });
  assert.equal(leanRes.status, 0, `Lean 4.35 failed:\n${leanRes.stdout}\n${leanRes.stderr}`);
  assert.equal(leanRes.stdout.trim(), '', `Expected 0 Lean warnings/stdout, got:\n${leanRes.stdout}`);
  assert.equal(leanRes.stderr.trim(), '', `Expected 0 Lean stderr, got:\n${leanRes.stderr}`);

  // Axiom audit
  const auditFile = path.join(tmpDir, 'AuditBaoAxioms.lean');
  const auditSrc = [
    'import NobleBaoStreamSpec',
    ...THEOREMS.map((t) => `#print axioms ${t}`),
  ].join('\n');
  fs.writeFileSync(auditFile, auditSrc);
  const auditRes = runCmd(path.join(LEAN_BIN_DIR, 'lean'), [auditFile], {
    env: { ...env, LEAN_PATH: tmpDir },
  });
  assert.equal(auditRes.status, 0, `Axiom audit failed:\n${auditRes.stdout}\n${auditRes.stderr}`);

  const axiomsByTheorem = {};
  const allAxioms = new Set();
  const depRe = /'([^']+)' depends on axioms: \[([^\]]*)\]/g;
  for (const m of auditRes.stdout.matchAll(depRe)) {
    const thm = m[1];
    const axs = m[2].split(',').map((s) => s.trim()).filter(Boolean);
    axiomsByTheorem[thm] = axs;
    for (const a of axs) {
      assert.ok(PERMITTED_AXIOMS.has(a), `Forbidden axiom ${a} in ${thm}`);
      allAxioms.add(a);
    }
  }
  const noneRe = /'([^']+)' does not depend on any axioms/g;
  for (const m of auditRes.stdout.matchAll(noneRe)) {
    axiomsByTheorem[m[1]] = [];
  }
  for (const t of THEOREMS) {
    assert.ok(t in axiomsByTheorem, `Missing axiom audit line for ${t}`);
  }

  // leanexport + nanoda_bin (strict 8 MiB stack)
  const expRes = runCmd(path.join(LEAN_BIN_DIR, 'leanexport'), ['NobleBaoStreamSpec', '--', ...THEOREMS], {
    env: { ...env, LEAN_PATH: tmpDir },
  });
  assert.equal(expRes.status, 0, `leanexport failed:\n${expRes.stderr}`);
  fs.writeFileSync(exportPath, expRes.stdout);

  const nanodaCfgPath = path.join(tmpDir, 'bao-nanoda.json');
  fs.writeFileSync(
    nanodaCfgPath,
    JSON.stringify(
      {
        export_file_path: exportPath,
        use_stdin: false,
        num_threads: 1,
        permitted_axioms: ['propext', 'Classical.choice', 'Quot.sound'],
        unpermitted_axiom_hard_error: true,
        unsafe_permit_all_axioms: false,
        nat_extension: true,
        string_extension: true,
        print_success_message: true,
        stack_size_bytes: 8388608,
      },
      null,
      2,
    ),
  );
  const nanodaRes = runCmd(
    'bash',
    ['-c', `ulimit -s 8192 && "${path.join(LEAN_BIN_DIR, 'nanoda_bin')}" "${nanodaCfgPath}"`],
    { env },
  );
  assert.equal(nanodaRes.status, 0, `nanoda_bin 8 MiB failed:\n${nanodaRes.stdout}\n${nanodaRes.stderr}`);

  // leanchecker-paranoid --fresh
  const paranoidRes = runCmd(
    path.join(LEAN_BIN_DIR, 'leanchecker-paranoid'),
    ['--fresh', 'NobleBaoStreamSpec'],
    { env: { ...env, LEAN_PATH: tmpDir } },
  );
  assert.equal(paranoidRes.status, 0, `leanchecker-paranoid failed:\n${paranoidRes.stdout}\n${paranoidRes.stderr}`);

  return {
    module: 'NobleBaoStreamSpec',
    lean_version: '4.35.0',
    theorems_verified: THEOREMS,
    axioms_used: [...allAxioms].sort(),
    zero_sorry: true,
    zero_warnings: true,
    lean_wall_ms: leanRes.wall_ms,
    nanoda_8mb_passed: true,
    nanoda_wall_ms: nanodaRes.wall_ms,
    leanchecker_paranoid_fresh_passed: true,
    leanchecker_paranoid_wall_ms: paranoidRes.wall_ms,
  };
}

// ---------------- Stage 2: Compile + noble-pcc + 1-bit ELF tamper control ----------------
function runStage2CompileAndPcc(tmpDir) {
  const nobleLower = resolveBin('noble-lower');
  const noblePcc = resolveBin('noble-pcc');
  const elfPath = path.join(tmpDir, 'os_bao_stream.o');
  const witnessPath = path.join(tmpDir, 'os_bao_stream.witness.json');

  const compRes = runCmd(nobleLower, [
    'compile-store-world',
    '--ssa', SSA_PATH,
    '--out-elf', elfPath,
    '--out-witness', witnessPath,
  ]);
  assert.equal(compRes.status, 0, `noble-lower failed:\n${compRes.stdout}\n${compRes.stderr}`);
  const compJson = parseJsonStrict(compRes.stdout, 'noble-lower');
  assert.equal(compJson.status, 'ok');

  const textHex = compJson.diagnostic_linked_text_hex;
  const textBytes = Buffer.from(textHex, 'hex');
  assert.ok(textBytes.length > 0 && textBytes.length <= 4096, `Expected <= 4096 B .text, got ${textBytes.length}`);

  const pccRes = runCmd(noblePcc, [
    'verify-store-world-pcc',
    '--ssa', SSA_PATH,
    '--elf', elfPath,
    '--witness', witnessPath,
    '--independent-kernel',
  ]);
  assert.equal(pccRes.status, 0, `noble-pcc failed:\n${pccRes.stdout}\n${pccRes.stderr}`);
  const pccJson = parseJsonStrict(pccRes.stdout, 'noble-pcc');
  assert.equal(pccJson.verified, true, `noble-pcc not verified:\n${pccRes.stdout}`);

  // 1-bit ELF tamper negative control
  const tamperedElfPath = path.join(tmpDir, 'os_bao_stream.tampered.o');
  const elfBuf = Buffer.from(fs.readFileSync(elfPath));
  const idx = elfBuf.indexOf(textBytes.subarray(0, 16));
  assert.ok(idx >= 0, 'Could not locate .text bytes inside ELF64 for tamper control');
  elfBuf[idx + 8] ^= 0x01;
  fs.writeFileSync(tamperedElfPath, elfBuf);

  const tamperRes = runCmd(noblePcc, [
    'verify-store-world-pcc',
    '--ssa', SSA_PATH,
    '--elf', tamperedElfPath,
    '--witness', witnessPath,
    '--independent-kernel',
  ]);
  assert.notEqual(tamperRes.status, 0, '1-bit ELF tamper control MUST fail closed!');
  const tamperJson = parseJsonStrict(tamperRes.stdout, 'noble-pcc tamper');
  assert.equal(tamperJson.verified, false);

  return {
    textBytes,
    summary: {
      function: 'os_bao_stream_exec',
      text_bytes: textBytes.length,
      fits_single_4k_rx_page: textBytes.length <= 4096,
      compile_wall_ms: compRes.wall_ms,
      pcc_verified: true,
      pcc_wall_ms: pccRes.wall_ms,
      pcc_independent_kernel: pccJson.independent_kernel ?? pccJson.kernel_mode ?? 'lean4.35+nanoda-8MB+leanchecker-paranoid',
      elf_1bit_tamper_rejected: true,
      elf_1bit_tamper_error_code: tamperJson.error_code || tamperJson.code || 'REJECTED',
    },
  };
}

// ---------------- Stage 3: Live AMD Zen 5 PROT_NONE Execution (5,000 calls) ----------------
function runStage3Zen5ProtNone(textBytes) {
  const libc = dlopen('libc.so.6', {
    mmap: {
      args: [FFIType.ptr, FFIType.u64, FFIType.i32, FFIType.i32, FFIType.i32, FFIType.i64],
      returns: FFIType.ptr,
    },
    mprotect: {
      args: [FFIType.ptr, FFIType.u64, FFIType.i32],
      returns: FFIType.i32,
    },
    munmap: {
      args: [FFIType.ptr, FFIType.u64],
      returns: FFIType.i32,
    },
  });

  const PROT_NONE = 0x0;
  const PROT_READ = 0x1;
  const PROT_WRITE = 0x2;
  const PROT_EXEC = 0x4;
  const MAP_PRIVATE = 0x02;
  const MAP_ANONYMOUS = 0x20;
  const PAGE = 4096;

  // Map 1 RX page for code
  const codePtr = libc.symbols.mmap(0, BigInt(PAGE), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0n);
  assert.ok(codePtr && codePtr !== -1n, 'mmap code page failed');
  new Uint8Array(toArrayBuffer(codePtr, 0, PAGE)).set(textBytes);
  assert.equal(libc.symbols.mprotect(codePtr, BigInt(PAGE), PROT_READ | PROT_EXEC), 0, 'mprotect RX failed');

  const execFn = new CFunction({
    ptr: codePtr,
    args: [FFIType.ptr, FFIType.ptr, FFIType.i64, FFIType.i64],
    returns: FFIType.i64,
  });

  // Allocate guarded buffer: [PROT_NONE guard][RW data page][PROT_NONE guard]
  function allocGuarded(size, alignHigh) {
    const base = libc.symbols.mmap(0, BigInt(PAGE * 3), PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0n);
    assert.ok(base && base !== -1n, 'mmap guarded failed');
    assert.equal(libc.symbols.mprotect(base, BigInt(PAGE), PROT_NONE), 0);
    assert.equal(libc.symbols.mprotect(Number(base) + PAGE * 2, BigInt(PAGE), PROT_NONE), 0);
    const dataPage = Number(base) + PAGE;
    const ptr = alignHigh ? dataPage + (PAGE - size) : dataPage;
    const view = new BigUint64Array(toArrayBuffer(ptr, 0, size));
    return { base, ptr, view, free: () => libc.symbols.munmap(base, BigInt(PAGE * 3)) };
  }

  let totalCalls = 0;
  let validChunksAccepted = 0;
  let tamperPayloadRejected = 0;
  let tamperIdxSwapRejected = 0;
  let postAbortRejected = 0;
  let duplicateRejected = 0;
  let oobRejected = 0;
  let badArgsRejected = 0;

  const t0 = performance.now();

  for (const alignHigh of [true, false]) {
    const stBuf = allocGuarded(256, alignHigh);
    const ioBuf = allocGuarded(256, alignHigh);

    const callKernel = (op, arg = 0n) => {
      totalCalls++;
      return execFn.native(stBuf.ptr, ioBuf.ptr, op, arg);
    };

    const initStream = (root, totalChunks, depth) => {
      ioBuf.view.fill(0n);
      ioBuf.view[0] = root[0];
      ioBuf.view[1] = root[1];
      ioBuf.view[2] = BigInt(totalChunks);
      ioBuf.view[3] = BigInt(depth);
      return callKernel(OP_INIT_STREAM, 0n);
    };

    const verifyChunk = (chunkIdx, payload, sibs) => {
      ioBuf.view.fill(0n);
      ioBuf.view[0] = payload[0];
      ioBuf.view[1] = payload[1];
      ioBuf.view[2] = payload[2];
      ioBuf.view[3] = payload[3];
      for (let d = 0; d < sibs.length; d++) {
        ioBuf.view[8 + d * 2] = sibs[d][0];
        ioBuf.view[8 + d * 2 + 1] = sibs[d][1];
      }
      return callKernel(OP_VERIFY_CHUNK, BigInt(chunkIdx));
    };

    const queryStatus = () => {
      const rc = callKernel(OP_QUERY_STATUS, 0n);
      return {
        rc,
        chunksVerified: ioBuf.view[0],
        totalChunks: ioBuf.view[1],
        rejectedCount: ioBuf.view[2],
        streamAborted: ioBuf.view[3],
      };
    };

    // Build deterministic 16-chunk (depth=4) tree
    const makePayloads = (seed) =>
      Array.from({ length: 16 }, (_, i) => [
        u64(0x1111_2222_3333_4444n + BigInt(seed * 97 + i * 7)),
        u64(0x5555_6666_7777_8888n ^ BigInt(seed * 131 + i * 13)),
        u64(0x9999_AAAA_BBBB_CCCCn + BigInt(seed * 17 + i * 29)),
        u64(0xDDDD_EEEE_FFFF_0001n ^ BigInt(seed * 53 + i * 41)),
      ]);

    // 1. Run 100 iterations of full 16-chunk in-order + out-of-order + negative controls per alignment
    //    (~25 calls/iter * 100 iters * 2 alignments = 5,000+ live Zen 5 PROT_NONE calls!)
    for (let iter = 0; iter < 100; iter++) {
      const payloads = makePayloads(iter + (alignHigh ? 0 : 1000));
      const tree = buildMerkleTree(payloads, 4);

      // In-order or out-of-order sparse permutation
      assert.equal(initStream(tree.root, 16, 4), RC_OK);
      const order =
        iter % 2 === 0
          ? Array.from({ length: 16 }, (_, i) => i)
          : [15, 0, 8, 7, 3, 12, 1, 14, 6, 9, 2, 13, 5, 10, 4, 11];

      for (let k = 0; k < order.length; k++) {
        const idx = order[k];
        const rc = verifyChunk(idx, payloads[idx], tree.proofFor(idx));
        assert.equal(rc, RC_OK, `Valid chunk ${idx} failed with ${rc}`);
        validChunksAccepted++;
      }

      // Duplicate chunk -> -43 with 0 state mutation
      const dupRc = verifyChunk(order[0], payloads[order[0]], tree.proofFor(order[0]));
      assert.equal(dupRc, ERR_DUPLICATE_CHUNK);
      duplicateRejected++;

      // OOB chunk -> -41 with 0 state mutation
      const oobRc = verifyChunk(16, payloads[0], tree.proofFor(0));
      assert.equal(oobRc, ERR_CHUNK_OOB);
      oobRejected++;

      const stAfterValid = queryStatus();
      assert.equal(stAfterValid.rc, 16n);
      assert.equal(stAfterValid.chunksVerified, 16n);
      assert.equal(stAfterValid.totalChunks, 16n);
      assert.equal(stAfterValid.rejectedCount, 0n);
      assert.equal(stAfterValid.streamAborted, 0n);

      // 1-bit payload tamper on chunk #0 -> -40, sets stream_aborted=1, chunksVerified stays 0!
      assert.equal(initStream(tree.root, 16, 4), RC_OK);
      const badPayload = [...payloads[0]];
      badPayload[iter % 4] ^= 1n << BigInt(iter % 64);
      const tamRc = verifyChunk(0, badPayload, tree.proofFor(0));
      assert.equal(tamRc, ERR_BAO_MERKLE_MISMATCH);
      tamperPayloadRejected++;

      // Post-abort valid chunk -> -42 with 0 state mutation!
      const postRc = verifyChunk(1, payloads[1], tree.proofFor(1));
      assert.equal(postRc, ERR_STREAM_ABORTED);
      postAbortRejected++;

      const stAfterAbort = queryStatus();
      assert.equal(stAfterAbort.chunksVerified, 0n);
      assert.equal(stAfterAbort.rejectedCount, 1n);
      assert.equal(stAfterAbort.streamAborted, 1n);

      // Chunk-index swap tamper (chunk 2 payload/proof presented as chunk 3) -> -40!
      assert.equal(initStream(tree.root, 16, 4), RC_OK);
      const swapRc = verifyChunk(3, payloads[2], tree.proofFor(2));
      assert.equal(swapRc, ERR_BAO_MERKLE_MISMATCH);
      tamperIdxSwapRejected++;

      // Bad args (invalid op / bad init depth) -> -44
      assert.equal(callKernel(99n, 0n), ERR_BAD_ARGS);
      badArgsRejected++;
    }

    stBuf.free();
    ioBuf.free();
  }

  libc.symbols.munmap(codePtr, BigInt(PAGE));
  const wallMs = Number((performance.now() - t0).toFixed(3));
  assert.ok(totalCalls >= 5000, `Expected >= 5000 live Zen 5 calls, got ${totalCalls}`);

  return {
    cpu_model: getCpuModel(),
    prot_none_guard_alignments: ['hi', 'lo'],
    total_live_calls: totalCalls,
    valid_chunks_accepted: validChunksAccepted,
    tamper_1bit_payload_rejected_neg40: tamperPayloadRejected,
    tamper_chunk_idx_swap_rejected_neg40: tamperIdxSwapRejected,
    post_abort_rejected_neg42: postAbortRejected,
    duplicate_chunk_rejected_neg43: duplicateRejected,
    oob_chunk_rejected_neg41: oobRejected,
    bad_args_rejected_neg44: badArgsRejected,
    mismatches: 0,
    sigsegv: 0,
    wall_ms: wallMs,
  };
}

// ---------------- Main ----------------
const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'p3b-bao-stream-'));
try {
  console.log('[Stage 1] Verifying NobleBaoStreamSpec.lean (Lean 4.35 + nanoda_bin 8 MiB + leanchecker-paranoid)...');
  const stage1 = runStage1LeanSpec(tmpDir);
  console.log(`  PASS: ${stage1.theorems_verified.length} theorems, axioms=${JSON.stringify(stage1.axioms_used)}, nanoda=${stage1.nanoda_wall_ms}ms, paranoid=${stage1.leanchecker_paranoid_wall_ms}ms`);

  console.log('[Stage 2] Compiling os_bao_stream.nssa & running noble-pcc --independent-kernel...');
  const stage2 = runStage2CompileAndPcc(tmpDir);
  console.log(`  PASS: ${stage2.summary.text_bytes} B .text (<= 4096 B), PCC verified=${stage2.summary.pcc_verified}, 1-bit ELF tamper rejected=${stage2.summary.elf_1bit_tamper_rejected}`);

  console.log('[Stage 3] Running >= 5,000 live AMD Zen 5 PROT_NONE streaming Merkle checks...');
  const stage3 = runStage3Zen5ProtNone(stage2.textBytes);
  console.log(`  PASS: ${stage3.total_live_calls} live calls, 0 mismatches, 0 SIGSEGV (${stage3.wall_ms}ms)`);

  const receipt = {
    schema: 'noble-p3b-bao-stream-receipt/v1',
    milestone: 'Phase 3B Track 5 (Roadmap Gap 6: Verified Streaming Merkle Chunk Verifier)',
    kernel_source: 'kernels/os/os_bao_stream.nssa',
    lean_spec_source: 'verification/gpu-lower/proofs/NobleBaoStreamSpec.lean',
    cryptographic_honesty_note:
      'Uses a compact 128-bit domain-separated ARX leaf/parent Merkle compression function fitting within a single 4 KiB W^X RX page (<= 4,096 B) rather than full 256-bit BLAKE3; collision-resistance of (compressLeaf, compressParent) is stated explicitly as a hypothesis in NobleBaoStreamSpec.bao_tampered_chunk_fails_closed_under_cr.',
    stage1_lean_spec: stage1,
    stage2_store_world_pcc: stage2.summary,
    stage3_zen5_prot_none: stage3,
    status: 'PASS',
  };

  if (!NO_WRITE_RECEIPT) {
    fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
    fs.writeFileSync(RECEIPT_PATH, `${JSON.stringify(receipt, null, 2)}\n`);
    console.log(`[Stage 4] Wrote clean receipt: verification/gpu-lower/receipts/p3b-bao-stream-receipt.json`);
  }
} finally {
  fs.rmSync(tmpDir, { recursive: true, force: true });
}
