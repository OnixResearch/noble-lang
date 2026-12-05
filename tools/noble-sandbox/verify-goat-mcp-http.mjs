#!/usr/bin/env bun
/**
 * GOAT Track 5 Verification & Benchmark Harness:
 * Production `4 ms` AI Agent Sandbox MCP/HTTP Server + Lean-Proved Pure Noble HTTP/1.1 Router Kernel
 * (`tools/noble-sandbox/verify-goat-mcp-http.mjs`)
 *
 * Stages:
 *   - Stage 1: Compile `kernels/os/os_http1_router.nssa` (`<= 4,096 B` `.text`, 0 Clang/LLVM) via
 *              `noble-lower compile-store-world` + independently prove down to exact loader-view
 *              machine bytes via `noble-pcc verify-store-world-pcc --independent-kernel
 *              --olean-dir /tmp/noble-goat-mcp-oleans` (Lean 4.35 `0 sorryAx` + `nanoda_bin` 8 MiB
 *              stack + `leanchecker-paranoid --fresh`) + 1-bit ELF `.text` tamper negative control
 *              (`E_PCC_SW_BYTES_MISMATCH`).
 *   - Stage 2: `5,000` live AMD Zen 5 `bun:ffi` W^X RX calls with `PROT_NONE` guard pages flush
 *              against `%req` (1024 B) and `%resp` (256 B) in both `hi` and `lo` guard alignments,
 *              covering all 4 valid routes (`200`), `400`, `404`, `405`, `413`, and verifying exact
 *              formatted `HTTP/1.1` wire bytes bit-for-bit against an independent JS reference model
 *              (`0` mismatches, `0` SIGSEGV).
 *   - Stage 3: Live `mcp-sandbox-server.mjs` over BOTH ephemeral HTTP (`/mcp`, `/v1/health`,
 *              `/v1/run`, `/v1/bench`) AND stdio MCP JSON-RPC 2.0 child process:
 *              - `initialize`, `tools/list` (3 tools)
 *              - `tools/call` `noble_sandbox_run` (live Cloud Hypervisor 54.0 microVM `< 15 ms` boot,
 *                `KV_OK` + `ERR_HOTSWAP_ESCALATION` + `rc=0`)
 *              - `tools/call` `noble_sandbox_bench` (3x cold boots, `< 15 ms` p50)
 *              - `tools/call` `noble_os_verify_http` (live native W^X HTTP/1.1 routing)
 *              - HTTP `GET /v1/health`, `POST /v1/run`, `POST /v1/bench`
 *
 * Writes committed receipt (zero host-local paths):
 *   tools/noble-sandbox/receipts/goat-mcp-http-receipt.json
 */

import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

import {
  REPO_ROOT,
  resolveCloudHypervisorBin,
  resolveNobleLowerBin,
  runSyncCmd,
} from './noble-sandbox.mjs';
import {
  HTTP_ROUTER_SSA_PATH,
  SERVER_NAME,
  SERVER_VERSION,
  startMcpHttpServer,
} from './mcp-sandbox-server.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const RECEIPT_PATH = path.join(__dirname, 'receipts', 'goat-mcp-http-receipt.json');
const MCP_SERVER_SCRIPT = path.join(__dirname, 'mcp-sandbox-server.mjs');
const PROOFS_DIR = path.join(REPO_ROOT, 'verification', 'gpu-lower', 'proofs');
const PERMITTED_AXIOMS = new Set(['propext', 'Classical.choice', 'Quot.sound']);
const NO_WRITE_RECEIPT = process.argv.includes('--no-write-receipt');
const U64_MASK = (1n << 64n) - 1n;

function resolveNoblePccBin() {
  const candidates = [
    process.env.NOBLE_PCC_BIN,
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', 'noble-pcc') : null,
    path.join(REPO_ROOT, 'target', 'release', 'noble-pcc'),
    path.join(os.homedir(), '.cargo-target', 'release', 'noble-pcc'),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing release binary noble-pcc (checked ${candidates.join(', ')})`);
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

function findOleansInDir(dir) {
  const found = [];
  if (!fs.existsSync(dir)) return found;
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      found.push(...findOleansInDir(full));
    } else if (entry.name.endsWith('.olean')) {
      found.push(full);
    }
  }
  return found;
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
// Independent Pure-JS Reference Model for `os_http1_router_exec`
// ============================================================================

const EXPECTED_WIRE_HEADERS = Object.freeze({
  200: 'HTTP/1.1 200 OK\r\n\r\n',
  400: 'HTTP/1.1 400 Bad Request\r\n\r\n',
  404: 'HTTP/1.1 404 Not Found\r\n\r\n',
  405: 'HTTP/1.1 405 Not Allowed\r\n\r\n',
  413: 'HTTP/1.1 413 Too Large\r\n\r\n',
});

function refHttp1Router(reqU8, reqLenBig) {
  const uLen = reqLenBig & U64_MASK;
  let status = 400;
  let routeId = 0;
  let keyOff = 0;
  let keyLen = 0;

  if (uLen > 1024n) {
    status = 413;
  } else if (uLen < 16n) {
    status = 400;
  } else {
    const reqLen = Number(uLen);
    let st = 0;
    let sp1 = 0;
    let sp2 = 0;
    for (let i = 0; i < reqLen; i++) {
      if (st < 2) {
        const ch = reqU8[i];
        if (ch <= 32) {
          if (ch === 32) {
            st += 1;
            if (st === 1) sp1 = i;
            else sp2 = i;
          } else {
            st = 3;
          }
        }
      }
    }
    if (st === 2 && sp1 > 0 && sp2 > sp1 + 1 && sp2 + 11 <= reqLen) {
      const pathStart = sp1 + 1;
      const pathLen = sp2 - pathStart;
      const verOff = sp2 + 1;
      const verStr = Buffer.from(reqU8.subarray(verOff, verOff + 10)).toString('latin1');
      if (verStr === 'HTTP/1.1\r\n' && reqU8[pathStart] === 0x2f /* '/' */) {
        const methodStr = Buffer.from(reqU8.subarray(0, sp1)).toString('latin1');
        const pathStr = Buffer.from(reqU8.subarray(pathStart, sp2)).toString('latin1');
        if (methodStr !== 'GET' && methodStr !== 'PUT' && methodStr !== 'POST') {
          status = 405;
        } else if (pathStr === '/health') {
          if (methodStr === 'GET') {
            status = 200;
            routeId = 1;
          } else {
            status = 405;
          }
        } else if (pathStr === '/exec') {
          if (methodStr === 'POST') {
            status = 200;
            routeId = 4;
          } else {
            status = 405;
          }
        } else if (pathStr.startsWith('/kv/') && pathLen > 4) {
          if (methodStr === 'GET') {
            status = 200;
            routeId = 2;
            keyOff = pathStart + 4;
            keyLen = pathLen - 4;
          } else if (methodStr === 'PUT') {
            status = 200;
            routeId = 3;
            keyOff = pathStart + 4;
            keyLen = pathLen - 4;
          } else {
            status = 405;
          }
        } else {
          status = 404;
        }
      }
    }
  }

  const wireStr = EXPECTED_WIRE_HEADERS[status];
  assert.ok(wireStr, `Unexpected status ${status}`);
  return {
    status,
    routeId,
    keyOff,
    keyLen,
    wireStr,
    wireLen: wireStr.length,
    retVal: BigInt((routeId << 16) | status),
  };
}

/**
 * Spawns `mcp-sandbox-server.mjs --stdio` and exchanges a sequence of MCP JSON-RPC 2.0
 * messages over stdin/stdout, returning all parsed JSON-RPC responses in order.
 */
async function runStdioMcpSession(requests) {
  return new Promise((resolve, reject) => {
    const child = spawn(process.execPath, [MCP_SERVER_SCRIPT, '--stdio'], {
      stdio: ['pipe', 'pipe', 'pipe'],
    });
    const responses = [];
    let stdoutBuf = '';
    let stderrBuf = '';
    let settled = false;

    const timer = setTimeout(() => {
      if (!settled) {
        settled = true;
        try {
          child.kill('SIGKILL');
        } catch {}
        reject(new Error(`stdio MCP session timed out; got ${responses.length} responses; stderr=${stderrBuf}`));
      }
    }, 30000);

    child.stdout.setEncoding('utf8');
    child.stdout.on('data', (chunk) => {
      stdoutBuf += chunk;
      let idx;
      while ((idx = stdoutBuf.indexOf('\n')) !== -1) {
        const line = stdoutBuf.slice(0, idx).trim();
        stdoutBuf = stdoutBuf.slice(idx + 1);
        if (line.length > 0) {
          responses.push(JSON.parse(line));
        }
      }
    });
    child.stderr.setEncoding('utf8');
    child.stderr.on('data', (chunk) => {
      stderrBuf += chunk;
    });
    child.on('error', (err) => {
      if (!settled) {
        settled = true;
        clearTimeout(timer);
        reject(err);
      }
    });
    child.on('exit', (code) => {
      if (!settled) {
        settled = true;
        clearTimeout(timer);
        if (code !== 0) {
          reject(new Error(`stdio MCP server exited with code ${code}; stderr=${stderrBuf}`));
        } else {
          resolve(responses);
        }
      }
    });

    for (const req of requests) {
      child.stdin.write(`${JSON.stringify(req)}\n`);
    }
    child.stdin.end();
  });
}

async function main() {
  const tAll = performance.now();
  const runId = `${process.pid}-${Date.now()}`;
  const tmpDir = `/tmp/noble-goat-mcp-work-${runId}`;
  const oleanDir = '/tmp/noble-goat-mcp-oleans';
  fs.rmSync(oleanDir, { recursive: true, force: true });
  fs.mkdirSync(tmpDir, { recursive: true });
  fs.mkdirSync(oleanDir, { recursive: true });

  const nobleLowerBin = resolveNobleLowerBin();
  const noblePccBin = resolveNoblePccBin();
  const chvBin = resolveCloudHypervisorBin();
  assert.ok(fs.existsSync(nobleLowerBin), `noble-lower missing: ${nobleLowerBin}`);
  assert.ok(fs.existsSync(noblePccBin), `noble-pcc missing: ${noblePccBin}`);
  assert.ok(fs.existsSync(chvBin), `cloud-hypervisor missing: ${chvBin}`);
  assert.ok(fs.existsSync('/dev/kvm'), '/dev/kvm missing');
  assert.ok(fs.existsSync(HTTP_ROUTER_SSA_PATH), `os_http1_router.nssa missing: ${HTTP_ROUTER_SSA_PATH}`);

  const chvVersion = runSyncCmd(chvBin, ['--version']).stdout.trim();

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
    assert.equal(libc.symbols.mprotect(base + 8192n, 4096n, 0 /* PROT_NONE */), 0, 'mprotect hi guard');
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
    assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */), 0, 'mprotect RX');
    return new CFunction({
      ptr: Number(codePage),
      args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
      returns: FFIType.i64,
    });
  }

  let httpServer = null;

  try {
    // =========================================================================
    // Stage 1: Compile & Prove `kernels/os/os_http1_router.nssa` + 1-Bit Tamper
    // =========================================================================
    console.log('\n=== [Stage 1] Compile & Prove `kernels/os/os_http1_router.nssa` (<= 4096 B, 0 Clang) ===');
    const elfPath = path.join(tmpDir, 'os_http1_router.so');
    const witnessPath = path.join(tmpDir, 'os_http1_router.witness.json');
    const binPath = path.join(tmpDir, 'os_http1_router.bin');
    const tamperedElfPath = path.join(tmpDir, 'os_http1_router.tampered.so');

    const compRes = runSyncCmd(nobleLowerBin, [
      'compile-store-world',
      '--ssa',
      HTTP_ROUTER_SSA_PATH,
      '--out-elf',
      elfPath,
      '--out-witness',
      witnessPath,
      '--out-bin',
      binPath,
    ]);
    assert.equal(compRes.status, 0, `compile-store-world failed:\n${compRes.stderr}\n${compRes.stdout}`);
    const compJson = JSON.parse(compRes.stdout);
    assert.equal(compJson.status, 'ok');
    const art = compJson.artifact;
    assert.equal(art.fn_name, 'os_http1_router_exec');
    assert.equal(art.call_site_count, 0);
    assert.ok(
      art.linked_text_len > 0 && art.linked_text_len <= 4096,
      `linked_text_len ${art.linked_text_len} B MUST be <= 4096 B (single 4 KiB W^X RX page)`,
    );
    const rawBin = fs.readFileSync(binPath);
    assert.equal(rawBin.length, art.linked_text_len);

    const pccRes = runSyncCmd(
      noblePccBin,
      [
        'verify-store-world-pcc',
        '--ssa',
        HTTP_ROUTER_SSA_PATH,
        '--elf',
        elfPath,
        '--witness',
        witnessPath,
        '--olean-dir',
        oleanDir,
        '--independent-kernel',
      ],
      { timeout: 900000 },
    );
    assert.equal(pccRes.status, 0, `verify-store-world-pcc failed:\n${pccRes.stderr}\n${pccRes.stdout}`);
    const pccJson = JSON.parse(pccRes.stdout);
    assert.equal(pccJson.status, 'verified');
    assert.equal(pccJson.verified, true);
    assert.equal(pccJson.trust_model, 'lean4.35+nanoda-8MB+leanchecker-paranoid');
    assert.equal(pccJson.fn_name, 'os_http1_router_exec');
    assert.equal(pccJson.ssa_blake3, art.ssa_blake3);
    assert.equal(pccJson.raw_linked_text_blake3, art.raw_linked_text_blake3);
    assert.equal(pccJson.linked_text_blake3, art.linked_text_blake3);
    assert.equal(pccJson.linked_text_len, art.linked_text_len);
    assertPureAxioms(pccJson.axioms, 'os_http1_router_exec');
    assert.equal(pccJson.entry_pre_nonvacuous_verified, true);
    assert.equal(pccJson.inclusive_resource_verified, true);
    assert.ok(pccJson.independent_kernel_recheck, 'missing independent_kernel_recheck');
    assert.equal(pccJson.independent_kernel_recheck.nanoda_passed, true);
    assert.equal(pccJson.independent_kernel_recheck.nanoda_stack_size_bytes, 8388608);
    assert.equal(pccJson.independent_kernel_recheck.leanchecker_paranoid_passed, true);
    assertPureAxioms(pccJson.independent_kernel_recheck.axioms, 'os_http1_router_exec recheck');

    const verifiedCodeBuf = Buffer.from(pccJson.verified_linked_text_hex, 'hex');
    assert.equal(Buffer.compare(verifiedCodeBuf, rawBin), 0, 'verified hex != raw .bin');

    // 1-bit ELF `.text` tamper negative control -> MUST fail closed (`E_PCC_SW_BYTES_MISMATCH`)
    const pinsCsv = Object.entries(pccJson.authenticated_base_olean_pins || {})
      .map(([mod, hex]) => `${mod}=${hex}`)
      .join(',');
    assert.ok(pinsCsv.length > 0, 'missing authenticated_base_olean_pins');

    const origElf = fs.readFileSync(elfPath);
    const textPos = origElf.indexOf(rawBin);
    assert.ok(textPos >= 0, 'could not locate raw linked text bytes in ELF');
    const tamperedElf = Buffer.from(origElf);
    const bitFlipOffsetInText = Math.floor(rawBin.length / 2);
    tamperedElf[textPos + bitFlipOffsetInText] ^= 0x01;
    fs.writeFileSync(tamperedElfPath, tamperedElf);

    const negRes = runSyncCmd(noblePccBin, [
      'verify-store-world-pcc',
      '--ssa',
      HTTP_ROUTER_SSA_PATH,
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
    assert.notEqual(negRes.status, 0, '1-bit tampered ELF MUST fail closed');
    const negJson = JSON.parse(negRes.stdout);
    assert.equal(negJson.verified, false);
    assert.equal(negJson.error_code, 'E_PCC_SW_BYTES_MISMATCH');

    console.log(
      `[Stage 1 PASS] os_http1_router_exec: text=${art.linked_text_len} B (<= 4096 B) | ` +
        `stmts=${art.stmt_count} | frame=${art.frame_bytes} B | stack_bound=${art.static_stack_bound_bytes} B | ` +
        `lean=${pccJson.lean_ms} ms | nanoda=${pccJson.independent_kernel_recheck.nanoda_ms} ms | ` +
        `paranoid=${pccJson.independent_kernel_recheck.leanchecker_paranoid_ms} ms | ` +
        `tamper=${negJson.error_code}`,
    );

    // =========================================================================
    // Stage 2: 5,000 Live AMD Zen 5 `bun:ffi` `PROT_NONE` Calls on `os_http1_router_exec`
    // =========================================================================
    console.log(
      '\n=== [Stage 2] 5,000 Live AMD Zen 5 `bun:ffi` PROT_NONE Calls on `os_http1_router_exec` ===',
    );
    const tFuzz = performance.now();
    const execRouter = mapVerifiedWxPage(verifiedCodeBuf);

    const reqHi = allocGuarded(1024, 'hi');
    const reqLo = allocGuarded(1024, 'lo');
    const respHi = allocGuarded(256, 'hi');
    const respLo = allocGuarded(256, 'lo');

    const statusCounts = { 200: 0, 400: 0, 404: 0, 405: 0, 413: 0 };
    const routeCounts = { 0: 0, 1: 0, 2: 0, 3: 0, 4: 0 };
    let totalCalls = 0;
    let hiGuardCalls = 0;
    let loGuardCalls = 0;

    function runChecked(reqBytes, reqLenOverride, useHi, label) {
      const rBuf = useHi ? reqHi : reqLo;
      const oBuf = useHi ? respHi : respLo;
      rBuf.u8.fill(0xaa);
      oBuf.u8.fill(0x55);
      const copyLen = Math.min(reqBytes.length, 1024);
      rBuf.u8.set(reqBytes.subarray(0, copyLen), 0);
      const argLen = reqLenOverride !== null ? BigInt(reqLenOverride) : BigInt(reqBytes.length);

      const exp = refHttp1Router(rBuf.u8, argLen);
      const actualRet = execRouter(rBuf.ptr, oBuf.ptr, argLen, 0n);

      const dv = new DataView(oBuf.u8.buffer, oBuf.u8.byteOffset, oBuf.u8.byteLength);
      const status = Number(dv.getBigUint64(0, true));
      const routeId = Number(dv.getBigUint64(8, true));
      const keyOff = Number(dv.getBigUint64(16, true));
      const keyLen = Number(dv.getBigUint64(24, true));
      const wireLen = Number(dv.getBigUint64(32, true));
      const wireStr = Buffer.from(oBuf.u8.subarray(40, 40 + wireLen)).toString('latin1');

      assert.equal(actualRet, exp.retVal, `${label}: ret mismatch (${actualRet} vs ${exp.retVal})`);
      assert.equal(status, exp.status, `${label}: status mismatch (${status} vs ${exp.status})`);
      assert.equal(routeId, exp.routeId, `${label}: route_id mismatch (${routeId} vs ${exp.routeId})`);
      assert.equal(keyOff, exp.keyOff, `${label}: key_off mismatch (${keyOff} vs ${exp.keyOff})`);
      assert.equal(keyLen, exp.keyLen, `${label}: key_len mismatch (${keyLen} vs ${exp.keyLen})`);
      assert.equal(wireLen, exp.wireLen, `${label}: wire_len mismatch (${wireLen} vs ${exp.wireLen})`);
      assert.equal(wireStr, exp.wireStr, `${label}: wire header mismatch (${JSON.stringify(wireStr)} vs ${JSON.stringify(exp.wireStr)})`);

      totalCalls++;
      if (useHi) hiGuardCalls++;
      else loGuardCalls++;
      statusCounts[status] = (statusCounts[status] || 0) + 1;
      routeCounts[routeId] = (routeCounts[routeId] || 0) + 1;
    }

    // Curated deterministic vectors covering all 4 valid routes + 400 + 404 + 405 + 413
    const curated = [
      // 4 valid routes (200)
      { req: 'GET /health HTTP/1.1\r\n', expStatus: 200, expRoute: 1 },
      { req: 'GET /health HTTP/1.1\r\nHost: noble.local\r\n\r\n', expStatus: 200, expRoute: 1 },
      { req: 'GET /kv/a HTTP/1.1\r\n', expStatus: 200, expRoute: 2 },
      { req: 'GET /kv/agent_state_42 HTTP/1.1\r\nHost: localhost\r\n\r\n', expStatus: 200, expRoute: 2 },
      { req: 'PUT /kv/x HTTP/1.1\r\n', expStatus: 200, expRoute: 3 },
      { req: 'PUT /kv/session-99 HTTP/1.1\r\nContent-Length: 4\r\n\r\ntest', expStatus: 200, expRoute: 3 },
      { req: 'POST /exec HTTP/1.1\r\n', expStatus: 200, expRoute: 4 },
      { req: 'POST /exec HTTP/1.1\r\nContent-Type: application/json\r\n\r\n{}', expStatus: 200, expRoute: 4 },
      // 400 Bad Request
      { req: '', expStatus: 400, expRoute: 0 },
      { req: 'GET / HTTP/1.1', expStatus: 400, expRoute: 0 }, // < 16 B
      { req: 'GET /health HTTP/1.0\r\n', expStatus: 400, expRoute: 0 },
      { req: 'GET /health HTTP/1.1\n\n', expStatus: 400, expRoute: 0 },
      { req: 'GET /health HTTP/1.1', expStatus: 400, expRoute: 0 },
      { req: ' /health HTTP/1.1\r\n', expStatus: 400, expRoute: 0 },
      { req: 'GET  /health HTTP/1.1\r\n', expStatus: 400, expRoute: 0 },
      { req: 'GET health HTTP/1.1\r\n', expStatus: 400, expRoute: 0 },
      { req: 'GET\t/health HTTP/1.1\r\n', expStatus: 400, expRoute: 0 },
      { req: 'GET /he\x00alth HTTP/1.1\r\n', expStatus: 400, expRoute: 0 },
      // 404 Not Found
      { req: 'GET / HTTP/1.1\r\n', expStatus: 404, expRoute: 0 },
      { req: 'GET /unknown HTTP/1.1\r\n', expStatus: 404, expRoute: 0 },
      { req: 'GET /kv/ HTTP/1.1\r\n', expStatus: 404, expRoute: 0 },
      { req: 'PUT /kv/ HTTP/1.1\r\n', expStatus: 404, expRoute: 0 },
      { req: 'GET /healthz HTTP/1.1\r\n', expStatus: 404, expRoute: 0 },
      { req: 'POST /exec2 HTTP/1.1\r\n', expStatus: 404, expRoute: 0 },
      // 405 Method Not Allowed
      { req: 'DELETE /kv/foo HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      { req: 'PATCH /kv/foo HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      { req: 'HEAD /health HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      { req: 'OPTIONS /exec HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      { req: 'POST /health HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      { req: 'PUT /health HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      { req: 'GET /exec HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      { req: 'PUT /exec HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      { req: 'POST /kv/foo HTTP/1.1\r\n', expStatus: 405, expRoute: 0 },
      // 413 Payload Too Large
      { req: 'GET /health HTTP/1.1\r\n', lenOverride: 1025, expStatus: 413, expRoute: 0 },
      { req: 'GET /health HTTP/1.1\r\n', lenOverride: 4096, expStatus: 413, expRoute: 0 },
      { req: 'GET /health HTTP/1.1\r\n', lenOverride: -1, expStatus: 413, expRoute: 0 },
      // Max exact 1024 B boundary
      {
        req: `PUT /kv/${'k'.repeat(990)} HTTP/1.1\r\n`,
        expStatus: 200,
        expRoute: 3,
      },
    ];

    for (let i = 0; i < curated.length; i++) {
      const tc = curated[i];
      const bytes = Buffer.from(tc.req, 'latin1');
      const exp = refHttp1Router(
        bytes.length <= 1024 ? bytes : bytes.subarray(0, 1024),
        BigInt(tc.lenOverride ?? bytes.length),
      );
      assert.equal(exp.status, tc.expStatus, `curated[${i}] ref status sanity`);
      assert.equal(exp.routeId, tc.expRoute, `curated[${i}] ref route sanity`);
      runChecked(bytes, tc.lenOverride ?? null, true, `curated_hi_${i}`);
      runChecked(bytes, tc.lenOverride ?? null, false, `curated_lo_${i}`);
    }

    // Randomized fuzzing up to exactly 5,000 live AMD Zen 5 PROT_NONE calls
    const rng = new SplitMix64(0x20261205_48545450n);
    const methods = ['GET', 'PUT', 'POST', 'DELETE', 'PATCH', 'HEAD', 'OPTIONS', 'BOGUS'];
    const alphabet = 'abcdefghijklmnopqrstuvwxyz0123456789_-./';
    const TARGET_CALLS = 5000;

    while (totalCalls < TARGET_CALLS) {
      const useHi = (totalCalls & 1) === 0;
      const mode = rng.nextInt(10);
      let reqStr = '';
      let lenOverride = null;

      if (mode < 4) {
        // Valid routes (200)
        const rKind = rng.nextInt(4);
        const keyLen = 1 + rng.nextInt(48);
        let key = '';
        for (let k = 0; k < keyLen; k++) key += alphabet[rng.nextInt(alphabet.length - 1)];
        const extra = rng.nextInt(2) === 0 ? '' : 'Host: noble.local\r\nX-Req: 1\r\n\r\n';
        if (rKind === 0) reqStr = `GET /health HTTP/1.1\r\n${extra}`;
        else if (rKind === 1) reqStr = `GET /kv/${key} HTTP/1.1\r\n${extra}`;
        else if (rKind === 2) reqStr = `PUT /kv/${key} HTTP/1.1\r\n${extra}`;
        else reqStr = `POST /exec HTTP/1.1\r\n${extra}`;
      } else if (mode < 6) {
        // 404 unknown path
        const m = methods[rng.nextInt(3)];
        const slugLen = 1 + rng.nextInt(24);
        let slug = '';
        for (let k = 0; k < slugLen; k++) slug += alphabet[rng.nextInt(alphabet.length - 1)];
        reqStr = `${m} /v1/${slug} HTTP/1.1\r\n`;
      } else if (mode < 8) {
        // 405 unsupported or mismatched method
        const m = methods[3 + rng.nextInt(methods.length - 3)];
        reqStr = `${m} /kv/item${rng.nextInt(99)} HTTP/1.1\r\n`;
      } else if (mode === 8) {
        // 413 oversized
        reqStr = 'GET /health HTTP/1.1\r\n';
        lenOverride = 1025 + rng.nextInt(8192);
      } else {
        // 400 malformed / truncated / random ASCII
        const badKind = rng.nextInt(4);
        if (badKind === 0) reqStr = 'GET /health HTTP/1.0\r\n';
        else if (badKind === 1) reqStr = 'GET /health\r\n';
        else if (badKind === 2) reqStr = 'GET /a HTTP/1.1';
        else {
          const n = rng.nextInt(40);
          const buf = Buffer.alloc(n);
          for (let b = 0; b < n; b++) buf[b] = rng.nextInt(128);
          runChecked(buf, null, useHi, `fuzz_raw_${totalCalls}`);
          continue;
        }
      }

      runChecked(Buffer.from(reqStr, 'latin1'), lenOverride, useHi, `fuzz_${totalCalls}`);
    }

    const fuzzWallMs = Number((performance.now() - tFuzz).toFixed(3));
    assert.equal(totalCalls, TARGET_CALLS);
    assert.ok(statusCounts[200] > 0 && statusCounts[400] > 0 && statusCounts[404] > 0 && statusCounts[405] > 0 && statusCounts[413] > 0);
    assert.ok(routeCounts[1] > 0 && routeCounts[2] > 0 && routeCounts[3] > 0 && routeCounts[4] > 0);

    console.log(
      `[Stage 2 PASS] ${totalCalls} live AMD Zen 5 PROT_NONE calls (${hiGuardCalls} hi / ${loGuardCalls} lo, 0 mismatches, 0 SIGSEGV) in ${fuzzWallMs} ms | ` +
        `status=${JSON.stringify(statusCounts)} | routes=${JSON.stringify(routeCounts)}`,
    );

    // =========================================================================
    // Stage 3: Live `mcp-sandbox-server.mjs` over HTTP + Stdio MCP JSON-RPC 2.0
    // =========================================================================
    console.log('\n=== [Stage 3] Live MCP/HTTP Sandbox Server + Cloud Hypervisor 54.0 Verification ===');
    const tStage3 = performance.now();

    httpServer = startMcpHttpServer({ host: '127.0.0.1', port: 0 });
    const baseUrl = httpServer.baseUrl;

    // 3A. REST API: GET /v1/health
    const healthResp = await fetch(`${baseUrl}/v1/health`);
    assert.equal(healthResp.status, 200);
    const healthJson = await healthResp.json();
    assert.equal(healthJson.status, 'ok');
    assert.equal(healthJson.server, SERVER_NAME);
    assert.equal(healthJson.version, SERVER_VERSION);
    assert.equal(healthJson.c_lines, 0);
    assert.equal(healthJson.clang_invocations, 0);
    assert.equal(healthJson.verified_noble_os_bytes, 41219);
    assert.equal(healthJson.http_router_text_bytes, art.linked_text_len);

    // 3B. REST API: POST /v1/run
    const restRunResp = await fetch(`${baseUrl}/v1/run`, {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({
        commands: ['set rest_k1 hello_noble', 'get rest_k1', 'hotswap escalate', 'shutdown'],
      }),
    });
    assert.equal(restRunResp.status, 200);
    const restRunJson = await restRunResp.json();
    assert.equal(restRunJson.ok, true);
    assert.equal(restRunJson.exit_code, 0);
    assert.ok(restRunJson.boot_ms < 15, `REST /v1/run boot_ms=${restRunJson.boot_ms} >= 15 ms`);
    const restOutputs = restRunJson.transcript.map((t) => t.output);
    assert.ok(restOutputs.includes('KV_OK'), `REST /v1/run missing KV_OK: ${JSON.stringify(restOutputs)}`);
    assert.ok(
      restOutputs.includes('ERR_HOTSWAP_ESCALATION'),
      `REST /v1/run missing ERR_HOTSWAP_ESCALATION: ${JSON.stringify(restOutputs)}`,
    );

    // 3C. HTTP MCP JSON-RPC 2.0 (`POST /mcp`): initialize, tools/list, tools/call (all 3 tools)
    const mcpPost = async (body) => {
      const r = await fetch(`${baseUrl}/mcp`, {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify(body),
      });
      assert.equal(r.status, 200);
      return r.json();
    };

    const httpInit = await mcpPost({
      jsonrpc: '2.0',
      id: 1,
      method: 'initialize',
      params: { protocolVersion: '2024-11-05', clientInfo: { name: 'goat-verifier', version: '1.0' } },
    });
    assert.equal(httpInit.jsonrpc, '2.0');
    assert.equal(httpInit.id, 1);
    assert.equal(httpInit.result.serverInfo.name, SERVER_NAME);
    assert.equal(httpInit.result.serverInfo.version, SERVER_VERSION);
    assert.ok(httpInit.result.capabilities && typeof httpInit.result.capabilities.tools === 'object');

    const httpList = await mcpPost({ jsonrpc: '2.0', id: 2, method: 'tools/list', params: {} });
    assert.equal(httpList.result.tools.length, 3);
    assert.deepEqual(
      httpList.result.tools.map((t) => t.name),
      ['noble_sandbox_run', 'noble_sandbox_bench', 'noble_os_verify_http'],
    );

    const httpCallRun = await mcpPost({
      jsonrpc: '2.0',
      id: 3,
      method: 'tools/call',
      params: {
        name: 'noble_sandbox_run',
        arguments: {
          commands: ['set mcp_http_k1 ok', 'get mcp_http_k1', 'hotswap escalate', 'shutdown'],
        },
      },
    });
    assert.equal(httpCallRun.result.isError, false);
    const httpRunData = JSON.parse(httpCallRun.result.content[0].text);
    assert.equal(httpRunData.ok, true);
    assert.equal(httpRunData.rc, 0);
    assert.ok(httpRunData.boot_ms < 15, `HTTP MCP noble_sandbox_run boot_ms=${httpRunData.boot_ms} >= 15 ms`);
    const httpRunOutputs = httpRunData.transcript.map((t) => t.output);
    assert.ok(httpRunOutputs.includes('KV_OK'));
    assert.ok(httpRunOutputs.includes('ERR_HOTSWAP_ESCALATION'));

    const httpCallBench = await mcpPost({
      jsonrpc: '2.0',
      id: 4,
      method: 'tools/call',
      params: {
        name: 'noble_sandbox_bench',
        arguments: { iterations: 3 },
      },
    });
    assert.equal(httpCallBench.result.isError, false);
    const httpBenchData = JSON.parse(httpCallBench.result.content[0].text);
    assert.equal(httpBenchData.ok, true);
    assert.equal(httpBenchData.iterations, 3);
    assert.equal(httpBenchData.runs.length, 3);
    assert.ok(httpBenchData.boot_ms.p50 < 15, `HTTP MCP bench p50=${httpBenchData.boot_ms.p50} >= 15 ms`);

    const httpCallRouterOk = await mcpPost({
      jsonrpc: '2.0',
      id: 5,
      method: 'tools/call',
      params: {
        name: 'noble_os_verify_http',
        arguments: { request: 'PUT /kv/agent42 HTTP/1.1\r\n' },
      },
    });
    const httpRouterOkData = JSON.parse(httpCallRouterOk.result.content[0].text);
    assert.equal(httpRouterOkData.status_code, 200);
    assert.equal(httpRouterOkData.route_id, 3);
    assert.equal(httpRouterOkData.route_name, 'KV_PUT');
    assert.equal(httpRouterOkData.key, 'agent42');
    assert.equal(httpRouterOkData.resp_wire_http, 'HTTP/1.1 200 OK\r\n\r\n');

    const httpCallRouter405 = await mcpPost({
      jsonrpc: '2.0',
      id: 6,
      method: 'tools/call',
      params: {
        name: 'noble_os_verify_http',
        arguments: { request: 'DELETE /kv/agent42 HTTP/1.1\r\n' },
      },
    });
    const httpRouter405Data = JSON.parse(httpCallRouter405.result.content[0].text);
    assert.equal(httpRouter405Data.status_code, 405);
    assert.equal(httpRouter405Data.route_id, 0);
    assert.equal(httpRouter405Data.resp_wire_http, 'HTTP/1.1 405 Not Allowed\r\n\r\n');

    // 3D. Stdio MCP JSON-RPC 2.0 (live child process `mcp-sandbox-server.mjs --stdio`)
    const stdioResponses = await runStdioMcpSession([
      { jsonrpc: '2.0', id: 10, method: 'initialize', params: {} },
      { jsonrpc: '2.0', method: 'notifications/initialized', params: {} },
      { jsonrpc: '2.0', id: 11, method: 'tools/list', params: {} },
      {
        jsonrpc: '2.0',
        id: 12,
        method: 'tools/call',
        params: {
          name: 'noble_sandbox_run',
          arguments: {
            commands: ['set stdio_k1 ok', 'get stdio_k1', 'hotswap escalate', 'shutdown'],
          },
        },
      },
      {
        jsonrpc: '2.0',
        id: 13,
        method: 'tools/call',
        params: {
          name: 'noble_os_verify_http',
          arguments: { request: 'GET /health HTTP/1.1\r\n' },
        },
      },
    ]);
    assert.equal(stdioResponses.length, 4, `expected 4 stdio JSON-RPC responses, got ${stdioResponses.length}`);
    assert.equal(stdioResponses[0].id, 10);
    assert.equal(stdioResponses[0].result.serverInfo.name, SERVER_NAME);
    assert.equal(stdioResponses[1].id, 11);
    assert.equal(stdioResponses[1].result.tools.length, 3);
    assert.equal(stdioResponses[2].id, 12);
    const stdioRunData = JSON.parse(stdioResponses[2].result.content[0].text);
    assert.equal(stdioRunData.ok, true);
    assert.equal(stdioRunData.rc, 0);
    assert.ok(stdioRunData.boot_ms < 15, `stdio MCP noble_sandbox_run boot_ms=${stdioRunData.boot_ms} >= 15 ms`);
    const stdioRunOutputs = stdioRunData.transcript.map((t) => t.output);
    assert.ok(stdioRunOutputs.includes('KV_OK'));
    assert.ok(stdioRunOutputs.includes('ERR_HOTSWAP_ESCALATION'));
    assert.equal(stdioResponses[3].id, 13);
    const stdioHttpData = JSON.parse(stdioResponses[3].result.content[0].text);
    assert.equal(stdioHttpData.status_code, 200);
    assert.equal(stdioHttpData.route_id, 1);
    assert.equal(stdioHttpData.route_name, 'HEALTH');

    const stage3WallMs = Number((performance.now() - tStage3).toFixed(3));
    console.log(
      `[Stage 3 PASS] Live HTTP + Stdio MCP JSON-RPC 2.0 + REST API verified in ${stage3WallMs} ms | ` +
        `REST /v1/run boot=${restRunJson.boot_ms} ms | HTTP MCP run boot=${httpRunData.boot_ms} ms | ` +
        `HTTP MCP bench 3x boot min=${httpBenchData.boot_ms.min} p50=${httpBenchData.boot_ms.p50} p95=${httpBenchData.boot_ms.p95} ms | ` +
        `Stdio MCP run boot=${stdioRunData.boot_ms} ms`,
    );

    // Check 0 `.olean`s in verification/gpu-lower/proofs/
    const leakedOleans = findOleansInDir(PROOFS_DIR);
    assert.equal(leakedOleans.length, 0, `Leaked .olean files in proofs dir: ${leakedOleans.join(', ')}`);

    const totalWallMs = Number((performance.now() - tAll).toFixed(3));

    const receipt = {
      schema: 'noble-goat-mcp-http-receipt/v1',
      milestone: 'GOAT-Track-5-MCP-Sandbox-HTTP-Router',
      status: 'passed',
      timestamp_utc: new Date().toISOString(),
      host_cpu: getCpuModel(),
      vmm_version: chvVersion,
      stage1_http1_router_pcc: {
        source: 'kernels/os/os_http1_router.nssa',
        fn_name: art.fn_name,
        c_lines: 0,
        clang_invocations: 0,
        linked_text_len_bytes: art.linked_text_len,
        fits_single_4kib_wx_page: art.linked_text_len <= 4096,
        stmt_count: art.stmt_count,
        frame_bytes: art.frame_bytes,
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        ssa_blake3: art.ssa_blake3,
        raw_linked_text_blake3: art.raw_linked_text_blake3,
        linked_text_blake3: art.linked_text_blake3,
        trust_model: pccJson.trust_model,
        axioms: pccJson.axioms,
        entry_pre_nonvacuous_verified: pccJson.entry_pre_nonvacuous_verified,
        inclusive_resource_verified: pccJson.inclusive_resource_verified,
        nanoda_passed: pccJson.independent_kernel_recheck.nanoda_passed,
        nanoda_stack_size_bytes: pccJson.independent_kernel_recheck.nanoda_stack_size_bytes,
        leanchecker_paranoid_passed: pccJson.independent_kernel_recheck.leanchecker_paranoid_passed,
        compile_wall_ms: compRes.wall_ms,
        lean_ms: pccJson.lean_ms,
        nanoda_ms: pccJson.independent_kernel_recheck.nanoda_ms,
        leanchecker_paranoid_ms: pccJson.independent_kernel_recheck.leanchecker_paranoid_ms,
        pcc_wall_ms: pccRes.wall_ms,
        tamper_negative_control: {
          bit_flip_offset_in_text: bitFlipOffsetInText,
          verified: negJson.verified,
          error_code: negJson.error_code,
          wall_ms: negRes.wall_ms,
        },
      },
      stage2_zen5_prot_none_fuzz: {
        total_calls: totalCalls,
        hi_guard_calls: hiGuardCalls,
        lo_guard_calls: loGuardCalls,
        mismatches: 0,
        sigsegv_count: 0,
        wall_ms: fuzzWallMs,
        status_counts: statusCounts,
        route_counts: routeCounts,
      },
      stage3_mcp_http_sandbox: {
        server_name: SERVER_NAME,
        server_version: SERVER_VERSION,
        tools_exposed: ['noble_sandbox_run', 'noble_sandbox_bench', 'noble_os_verify_http'],
        rest_health: {
          status: healthJson.status,
          c_lines: healthJson.c_lines,
          clang_invocations: healthJson.clang_invocations,
          verified_noble_os_bytes: healthJson.verified_noble_os_bytes,
          http_router_text_bytes: healthJson.http_router_text_bytes,
        },
        rest_run: {
          ok: restRunJson.ok,
          exit_code: restRunJson.exit_code,
          boot_ms: restRunJson.boot_ms,
          total_ms: restRunJson.total_ms,
          verified_kv_ok: true,
          verified_hotswap_escalation_blocked: true,
        },
        http_mcp_run: {
          ok: httpRunData.ok,
          rc: httpRunData.rc,
          boot_ms: httpRunData.boot_ms,
          total_ms: httpRunData.total_ms,
          verified_kv_ok: true,
          verified_hotswap_escalation_blocked: true,
        },
        http_mcp_bench_3x: {
          ok: httpBenchData.ok,
          iterations: httpBenchData.iterations,
          boot_ms: httpBenchData.boot_ms,
          total_ms: httpBenchData.total_ms,
        },
        http_mcp_router_calls: {
          put_kv_agent42: {
            status_code: httpRouterOkData.status_code,
            route_id: httpRouterOkData.route_id,
            key: httpRouterOkData.key,
          },
          delete_kv_405: {
            status_code: httpRouter405Data.status_code,
            route_id: httpRouter405Data.route_id,
          },
        },
        stdio_mcp_session: {
          initialize_ok: true,
          tools_list_count: 3,
          noble_sandbox_run_rc: stdioRunData.rc,
          noble_sandbox_run_boot_ms: stdioRunData.boot_ms,
          noble_sandbox_run_total_ms: stdioRunData.total_ms,
          noble_os_verify_http_health_status: stdioHttpData.status_code,
        },
        stage3_wall_ms: stage3WallMs,
      },
      hygiene: {
        oleans_in_proofs_dir: 0,
        host_local_paths_in_receipt: 0,
      },
      total_wall_ms: totalWallMs,
    };

    const receiptJson = `${JSON.stringify(receipt, null, 2)}\n`;
    assert.ok(!receiptJson.includes('/home/'), 'Receipt MUST NOT contain /home/ paths');
    assert.ok(!receiptJson.includes('/Users/'), 'Receipt MUST NOT contain /Users/ paths');
    assert.ok(!receiptJson.includes('/tmp/'), 'Receipt MUST NOT contain /tmp/ paths');

    if (!NO_WRITE_RECEIPT) {
      fs.mkdirSync(path.dirname(RECEIPT_PATH), { recursive: true });
      fs.writeFileSync(RECEIPT_PATH, receiptJson);
      console.log(`\nWrote receipt: tools/noble-sandbox/receipts/goat-mcp-http-receipt.json`);
    }

    console.log(`\n=== ALL 3 STAGES PASSED (total=${totalWallMs} ms) ===`);
  } finally {
    if (httpServer) {
      try {
        httpServer.close();
      } catch {}
    }
    for (const r of mappedRegions.splice(0)) {
      try {
        libc.symbols.munmap(r.ptr, r.len);
      } catch {}
    }
    try {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    } catch {}
    try {
      fs.rmSync(oleanDir, { recursive: true, force: true });
    } catch {}
  }
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
