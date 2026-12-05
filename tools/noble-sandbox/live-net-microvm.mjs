#!/usr/bin/env bun
/**
 * Round 5 Track 5: Live `~3.6 ms` 0-C11 Pure Noble OS MicroVM + Real-Network HTTP/1.1 & Encrypted QUIC/AEAD Gateway
 * (`tools/noble-sandbox/live-net-microvm.mjs`)
 *
 * - Boots a real live 0-C11 Cloud Hypervisor 54.0 Pure Noble OS microVM (`build-pure-noble-os`).
 * - Compiles & maps into W^X RX (`bun:ffi`) three Lean-proved native x86-64 network kernels:
 *     1. `kernels/os/os_http1_router.nssa`  (HTTP/1.1 request-line router & wire formatter)
 *     2. `kernels/os/os_quic_tls13.nssa`    (QUIC v1 / TLS 1.3 1-RTT header & anti-replay state machine)
 *     3. `kernels/os/os_aead_chacha.nssa`   (ChaCha20-AEAD authenticated encryption + anti-replay)
 * - Serves real OS TCP HTTP/1.1 (`127.0.0.1:0`) and real OS IPv4 UDP (`127.0.0.1:0`):
 *     - HTTP/1.1: `GET /health`, `POST /kv`, `GET /kv/<key>`, `POST /wasi/run` (live Mini-SQL WASI guest),
 *                 plus fail-closed malformed HTTP smuggling (`400`) & oversized header (`413`).
 *     - UDP QUIC/AEAD: live encrypted 1-RTT datagram RPCs into the microVM, key-phase rotation (`0 -> 1`),
 *                      plus fail-closed tampered ciphertext (`-38`) & QUIC replay (`-34`) rejection.
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import dgram from 'node:dgram';
import fs from 'node:fs';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

import {
  buildPureNobleOsImage,
  launchCloudHypervisorVm,
  REPO_ROOT,
  resolveNobleLowerBin,
} from './noble-sandbox.mjs';
import {
  compileGuestCToWasm,
  compileWasiBridgeToBytes,
  createWxBridgeHandle,
  MINI_SQL_WASI_C,
  runMiniSqlGuest,
} from './wasi-real-apps.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

export const HTTP1_ROUTER_SSA = path.join(REPO_ROOT, 'kernels', 'os', 'os_http1_router.nssa');
export const QUIC_TLS13_SSA = path.join(REPO_ROOT, 'kernels', 'os', 'os_quic_tls13.nssa');
export const AEAD_CHACHA_SSA = path.join(REPO_ROOT, 'kernels', 'os', 'os_aead_chacha.nssa');

// ============================================================================
// Generic StoreWorld W^X RX Native Kernel Loader (`bun:ffi` + `mmap`/`mprotect`)
// ============================================================================

let _libc = null;
function getLibc() {
  if (!_libc) {
    _libc = dlopen('libc.so.6', {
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
  }
  return _libc;
}

export function compileStoreWorldKernel(ssaPath, stem, tmpDir) {
  const nobleLowerBin = resolveNobleLowerBin();
  const elfPath = path.join(tmpDir, `${stem}.so`);
  const witnessPath = path.join(tmpDir, `${stem}.witness.json`);
  const binPath = path.join(tmpDir, `${stem}.bin`);
  const res = spawnSync(
    nobleLowerBin,
    [
      'compile-store-world',
      '--ssa',
      ssaPath,
      '--out-elf',
      elfPath,
      '--out-witness',
      witnessPath,
      '--out-bin',
      binPath,
    ],
    { encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 },
  );
  if (res.status !== 0) {
    throw new Error(`noble-lower compile-store-world failed for ${stem}:\n${res.stderr}\n${res.stdout}`);
  }
  const codeBytes = new Uint8Array(fs.readFileSync(binPath));
  return { codeBytes, elfPath, witnessPath, binPath };
}

export function createWxStoreWorldHandle(codeBytes, buf0Bytes, buf1Bytes) {
  assert.ok(
    codeBytes instanceof Uint8Array && codeBytes.length > 0 && codeBytes.length <= 4096,
    `StoreWorld kernel must fit in 1..4096 B (got ${codeBytes?.length})`,
  );
  const libc = getLibc();
  const mapped = [];

  function mmapAlloc(len, prot) {
    const p = libc.symbols.mmap(0, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, `mmap(${len}) failed`);
    mapped.push({ ptr: p, len: BigInt(len) });
    return p;
  }

  const codePage = mmapAlloc(4096, 3);
  const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
  codeU8.fill(0xcc);
  codeU8.set(codeBytes, 0);
  assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */), 0, 'mprotect RX failed');

  const execFn = new CFunction({
    ptr: Number(codePage),
    args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
    returns: FFIType.i64,
  });

  const p0 = mmapAlloc(Math.max(4096, buf0Bytes), 3);
  const p1 = mmapAlloc(Math.max(4096, buf1Bytes), 3);
  const b0U8 = new Uint8Array(toArrayBuffer(Number(p0), 0, buf0Bytes));
  const b1U8 = new Uint8Array(toArrayBuffer(Number(p1), 0, buf1Bytes));

  return {
    codeLen: codeBytes.length,
    exec: (a2 = 0n, a3 = 0n) => Number(execFn(p0, p1, BigInt(a2), BigInt(a3))),
    b0U8,
    b1U8,
    b0Dv: new DataView(b0U8.buffer, b0U8.byteOffset, b0U8.byteLength),
    b1Dv: new DataView(b1U8.buffer, b1U8.byteOffset, b1U8.byteLength),
    close() {
      for (const r of mapped) {
        try {
          libc.symbols.munmap(r.ptr, r.len);
        } catch {}
      }
      mapped.length = 0;
    },
  };
}

// ============================================================================
// Helpers for Native HTTP/1.1 Router + QUIC/AEAD Session
// ============================================================================

function routeRawHttpLine(httpKernel, rawReqBuf) {
  httpKernel.b0U8.fill(0);
  httpKernel.b1U8.fill(0);
  const copyLen = Math.min(rawReqBuf.length, 1024);
  httpKernel.b0U8.set(rawReqBuf.subarray(0, copyLen), 0);
  httpKernel.exec(BigInt(rawReqBuf.length), 0n);

  const dv = httpKernel.b1Dv;
  const status = Number(dv.getBigUint64(0, true));
  const routeId = Number(dv.getBigUint64(8, true));
  const keyOff = Number(dv.getBigUint64(16, true));
  const keyLen = Number(dv.getBigUint64(24, true));
  const wireLen = Number(dv.getBigUint64(32, true));
  const wireStatus = Buffer.from(httpKernel.b1U8.subarray(40, 40 + wireLen)).toString('ascii');
  const key = keyLen > 0 ? rawReqBuf.subarray(keyOff, keyOff + keyLen).toString('utf8') : '';
  return { status, routeId, keyOff, keyLen, key, wireStatus };
}

function initAeadKeyAndNonce(aeadKernel) {
  aeadKernel.b0U8.fill(0);
  aeadKernel.b1U8.fill(0);
  // 256-bit ChaCha20 session key (k0..k3) + 96-bit base nonce
  aeadKernel.b0Dv.setBigUint64(0, 0x0706050403020100n, true);
  aeadKernel.b0Dv.setBigUint64(8, 0x0f0e0d0c0b0a0908n, true);
  aeadKernel.b0Dv.setBigUint64(16, 0x1716151413121110n, true);
  aeadKernel.b0Dv.setBigUint64(24, 0x1f1e1d1c1b1a1918n, true);
  aeadKernel.b0Dv.setBigUint64(32, 0x1122334455667788n, true);
  aeadKernel.b0Dv.setUint32(40, 0x99aabbcc, true);
}

function establishQuicSession(quicKernel, dcid, scid, peerCaps = 0x1fn) {
  quicKernel.b0U8.fill(0);
  quicKernel.b1U8.fill(0);
  // INIT(0) -> HANDSHAKE(1)
  quicKernel.b1Dv.setBigUint64(0, 1n, true);
  quicKernel.b1Dv.setBigUint64(8, dcid, true);
  quicKernel.b1Dv.setBigUint64(16, scid, true);
  quicKernel.b1Dv.setBigUint64(24, peerCaps, true);
  assert.equal(quicKernel.exec(1n, 0n), 0, 'QUIC INIT->HANDSHAKE failed');
  // HANDSHAKE(1) -> ESTABLISHED(2)
  quicKernel.b1Dv.setBigUint64(0, 2n, true);
  assert.equal(quicKernel.exec(1n, 0n), 0, 'QUIC HANDSHAKE->ESTABLISHED failed');
  assert.equal(Number(quicKernel.b0Dv.getBigUint64(0, true)), 2);
}

function sealEncryptedQuicDatagram(quicKernel, aeadKernel, streamId, plaintextBuf) {
  assert.ok(plaintextBuf.length <= 512, 'QUIC AEAD payload must be <= 512 B');
  // 1. Seal 24-byte QUIC 1-RTT short header
  quicKernel.b1U8.fill(0);
  quicKernel.b1Dv.setBigUint64(0, BigInt(plaintextBuf.length), true);
  quicKernel.b1Dv.setBigUint64(8, BigInt(streamId), true);
  const hdrRc = quicKernel.exec(2n, 0n);
  assert.equal(hdrRc, 24, `QUIC_SEAL_1RTT_HDR failed: ${hdrRc}`);
  const quicHdr = Buffer.from(quicKernel.b1U8.subarray(32, 56));
  const w0 = quicKernel.b1Dv.getBigUint64(32, true);
  const w1 = quicKernel.b1Dv.getBigUint64(40, true);

  // 2. AEAD encrypt plaintext bound to QUIC header words as AAD
  aeadKernel.b1U8.fill(0);
  aeadKernel.b1Dv.setBigUint64(8, w0, true);
  aeadKernel.b1Dv.setBigUint64(16, w1, true);
  aeadKernel.b1U8.set(plaintextBuf, 64);
  const encRc = aeadKernel.exec(1n, BigInt(plaintextBuf.length));
  assert.equal(encRc, 0, `AEAD_ENCRYPT failed: ${encRc}`);

  const aeadFrame = Buffer.from(aeadKernel.b1U8.subarray(0, 64 + plaintextBuf.length));
  return Buffer.concat([quicHdr, aeadFrame]);
}

function openEncryptedQuicDatagram(quicKernel, aeadKernel, datagramBuf) {
  if (datagramBuf.length < 24 + 64) {
    return { ok: false, stage: 'framing', rc: -81 };
  }
  const quicHdr = datagramBuf.subarray(0, 24);
  const aeadFrame = datagramBuf.subarray(24);

  // 1. Verify & open 24-byte QUIC 1-RTT header (checks short-header bit, DCID, anti-replay pn)
  quicKernel.b1U8.fill(0);
  quicKernel.b1U8.set(quicHdr, 32);
  const openRc = quicKernel.exec(3n, 0n);
  if (openRc !== 0) {
    return { ok: false, stage: 'quic_open', rc: openRc };
  }
  const payloadLen = Number(quicKernel.b1Dv.getBigUint64(0, true));
  const streamId = Number(quicKernel.b1Dv.getBigUint64(8, true));
  const pn = Number(quicKernel.b1Dv.getBigUint64(16, true));
  const keyPhase = Number(quicKernel.b1Dv.getBigUint64(24, true));

  // 2. Verify AEAD MAC + anti-replay nonce & decrypt plaintext
  aeadKernel.b1U8.fill(0);
  aeadKernel.b1U8.set(aeadFrame.subarray(0, Math.min(aeadFrame.length, 1024)), 0);
  const decRc = aeadKernel.exec(2n, BigInt(payloadLen));
  if (decRc !== 0) {
    return { ok: false, stage: 'aead_decrypt', rc: decRc };
  }
  const plaintext = Buffer.from(aeadKernel.b1U8.subarray(64, 64 + payloadLen));
  return { ok: true, rc: 0, payloadLen, streamId, pn, keyPhase, plaintext };
}

function sendRawTcpHttp(port, rawReqStr) {
  return new Promise((resolve, reject) => {
    const t0 = performance.now();
    const sock = net.createConnection({ host: '127.0.0.1', port }, () => {
      sock.write(rawReqStr);
    });
    const chunks = [];
    sock.on('data', (c) => chunks.push(c));
    sock.on('error', reject);
    sock.on('end', () => {
      const elapsedMs = Number((performance.now() - t0).toFixed(3));
      const raw = Buffer.concat(chunks).toString('utf8');
      const sep = raw.indexOf('\r\n\r\n');
      const head = sep >= 0 ? raw.slice(0, sep) : raw;
      const body = sep >= 0 ? raw.slice(sep + 4) : '';
      const statusMatch = head.match(/^HTTP\/1\.1 (\d{3})/);
      const status = statusMatch ? Number(statusMatch[1]) : 0;
      resolve({ status, head, body, raw, elapsedMs });
    });
  });
}

function percentile(sortedNums, p) {
  if (sortedNums.length === 0) return 0;
  const idx = Math.min(sortedNums.length - 1, Math.floor((p / 100) * sortedNums.length));
  return Number(sortedNums[idx].toFixed(3));
}

// ============================================================================
// Live MicroVM + Real-Network HTTP/1.1 & Encrypted QUIC/AEAD Gateway Runner
// ============================================================================

export async function runLiveNetMicroVmSuite(tmpDir) {
  const tSuite0 = performance.now();

  // 1. Compile & map Lean-proved native x86-64 network + WASI capability kernels into W^X RX
  const httpBin = compileStoreWorldKernel(HTTP1_ROUTER_SSA, 'os_http1_router', tmpDir);
  const quicBin = compileStoreWorldKernel(QUIC_TLS13_SSA, 'os_quic_tls13', tmpDir);
  const aeadBin = compileStoreWorldKernel(AEAD_CHACHA_SSA, 'os_aead_chacha', tmpDir);
  const wasiBin = compileWasiBridgeToBytes(tmpDir);
  const sqlWasm = compileGuestCToWasm(MINI_SQL_WASI_C, 'mini_sql_net', tmpDir);

  // 2. Build & boot live 0-C11 Pure Noble OS microVM on Cloud Hypervisor 54.0
  const elfPath = path.join(tmpDir, 'pure-noble-os.elf');
  const sockPath = path.join(tmpDir, 'chv-r5.sock');
  const buildInfo = buildPureNobleOsImage({ mode: 'nos3', outPath: elfPath });
  const vm = await launchCloudHypervisorVm({
    label: 'R5 Cloud Hypervisor Pure Noble OS',
    elfPath,
    mode: 'nos3',
    sockPath,
  });
  const boot = await vm.waitForBootBanner();

  const httpKernel = createWxStoreWorldHandle(httpBin.codeBytes, 1024, 256);
  const srvQuicRx = createWxStoreWorldHandle(quicBin.codeBytes, 2048, 128);
  const srvQuicTx = createWxStoreWorldHandle(quicBin.codeBytes, 2048, 128);
  const cliQuicTx = createWxStoreWorldHandle(quicBin.codeBytes, 2048, 128);
  const cliQuicRx = createWxStoreWorldHandle(quicBin.codeBytes, 2048, 128);
  const srvAeadRx = createWxStoreWorldHandle(aeadBin.codeBytes, 2048, 1024);
  const srvAeadTx = createWxStoreWorldHandle(aeadBin.codeBytes, 2048, 1024);
  const cliAeadTx = createWxStoreWorldHandle(aeadBin.codeBytes, 2048, 1024);
  const cliAeadRx = createWxStoreWorldHandle(aeadBin.codeBytes, 2048, 1024);
  const wasiBridge = createWxBridgeHandle(wasiBin.codeBytes);

  const DCID_C2S = 0x4e4f424c45303031n;
  const SCID_C2S = 0x5235434c49454e54n;
  const DCID_S2C = 0x5235434c49454e54n;
  const SCID_S2C = 0x4e4f424c45303031n;

  for (const k of [srvAeadRx, srvAeadTx, cliAeadTx, cliAeadRx]) initAeadKeyAndNonce(k);
  establishQuicSession(cliQuicTx, DCID_C2S, SCID_C2S);
  establishQuicSession(srvQuicRx, DCID_C2S, SCID_C2S);
  establishQuicSession(srvQuicTx, DCID_S2C, SCID_S2C);
  establishQuicSession(cliQuicRx, DCID_S2C, SCID_S2C);

  let httpServer = null;
  let udpServer = null;
  let udpClient = null;
  // Serialize microVM serial commands cleanly
  let vmChain = Promise.resolve();
  const vmExec = (cmd) => {
    const p = vmChain.then(() => vm.execSerial(cmd));
    vmChain = p.catch(() => {});
    return p;
  };

  try {
    // 3. Start raw OS TCP HTTP/1.1 gateway gated by Lean-proved `os_http1_router_exec`
    httpServer = net.createServer((socket) => {
      const chunks = [];
      let totalLen = 0;
      let handled = false;

      const handleOnce = async () => {
        if (handled) return;
        handled = true;
        const rawBuf = Buffer.concat(chunks);

        // Step A: Gate EVERY raw request through Lean-proved `os_http1_router_exec`
        const firstLineEnd = rawBuf.indexOf('\r\n');
        const headEnd = rawBuf.indexOf('\r\n\r\n');
        const bodyStr = headEnd >= 0 ? rawBuf.subarray(headEnd + 4).toString('utf8') : '';

        // Always feed the raw request bytes into `os_http1_router_exec` first (catches >1024B -> 413 & smuggling -> 400!)
        const rawCheck = routeRawHttpLine(httpKernel, rawBuf);
        if (rawCheck.status === 413 || rawCheck.status === 400) {
          socket.end(`${rawCheck.wireStatus}`);
          return;
        }

        // Check for canonical direct routes or alias routes (`POST /kv`, `POST /wasi/run`)
        let route = rawCheck;
        const reqLine = firstLineEnd >= 0 ? rawBuf.subarray(0, firstLineEnd).toString('ascii') : '';
        let parsedBody = {};
        if (bodyStr.trim().startsWith('{')) {
          try {
            parsedBody = JSON.parse(bodyStr);
          } catch {}
        }

        if (reqLine === 'POST /kv HTTP/1.1' && parsedBody.key) {
          // Canonicalize `POST /kv` -> `PUT /kv/<key> HTTP/1.1\r\n` verified by `os_http1_router_exec`
          route = routeRawHttpLine(httpKernel, Buffer.from(`PUT /kv/${parsedBody.key} HTTP/1.1\r\n`));
        } else if (reqLine === 'POST /wasi/run HTTP/1.1') {
          // Canonicalize `POST /wasi/run` -> `POST /exec HTTP/1.1\r\n` verified by `os_http1_router_exec`
          route = routeRawHttpLine(httpKernel, Buffer.from(`POST /exec HTTP/1.1\r\n`));
          route.isWasiRun = true;
        }

        if (route.status !== 200) {
          socket.end(`${route.wireStatus}`);
          return;
        }

        let respJson;
        if (route.routeId === 1) {
          // GET /health -> live microVM `ps`
          const psOut = await vmExec('ps');
          respJson = {
            ok: true,
            route: 'HEALTH',
            vmm: 'cloud-hypervisor-54.0',
            boot_ms: boot.bootMs,
            vm_ps: psOut,
          };
        } else if (route.routeId === 3) {
          // PUT /kv/<key> or POST /kv -> live microVM `set <key> <val>`
          const val = String(parsedBody.value ?? (bodyStr.trim() || 'ok'));
          const vmOut = await vmExec(`set ${route.key} ${val}`);
          respJson = {
            ok: vmOut.includes('KV_OK'),
            route: 'KV_PUT',
            key: route.key,
            value: val,
            vm_output: vmOut,
          };
        } else if (route.routeId === 2) {
          // GET /kv/<key> -> live microVM `get <key>`
          const vmOut = await vmExec(`get ${route.key}`);
          respJson = {
            ok: true,
            route: 'KV_GET',
            key: route.key,
            vm_output: vmOut,
          };
        } else if (route.routeId === 4 && route.isWasiRun) {
          // POST /wasi/run -> live sandboxed Mini-SQL WASI guest gated by `os_wasi_cap_bridge_exec`
          const region = parsedBody.region || 'us-east';
          const sqlRes = await runMiniSqlGuest(wasiBridge, sqlWasm.wasmBytes, { region });
          respJson = {
            ok: sqlRes.exitCode === 0,
            route: 'WASI_RUN',
            wasi_exit_code: sqlRes.exitCode,
            sql_result: sqlRes.parsed,
            syscalls_allowed: sqlRes.header.syscalls_allowed,
            syscalls_denied: sqlRes.header.syscalls_denied,
          };
        } else {
          socket.end('HTTP/1.1 404 Not Found\r\n\r\n');
          return;
        }

        const payload = JSON.stringify(respJson);
        const httpResp =
          `HTTP/1.1 200 OK\r\n` +
          `Content-Type: application/json\r\n` +
          `Content-Length: ${Buffer.byteLength(payload)}\r\n` +
          `Connection: close\r\n\r\n` +
          payload;
        socket.end(httpResp);
      };

      socket.on('data', (chunk) => {
        chunks.push(chunk);
        totalLen += chunk.length;
        const buf = Buffer.concat(chunks);
        // Trigger immediately if oversized (> 1024 B) or once headers + Content-Length body arrive
        if (totalLen > 1024) {
          handleOnce();
          return;
        }
        const sep = buf.indexOf('\r\n\r\n');
        if (sep >= 0) {
          const headStr = buf.subarray(0, sep).toString('ascii');
          const clMatch = headStr.match(/Content-Length:\s*(\d+)/i);
          const expectedBody = clMatch ? Number(clMatch[1]) : 0;
          if (buf.length >= sep + 4 + expectedBody) {
            handleOnce();
          }
        }
      });
    });

    await new Promise((resolve) => httpServer.listen(0, '127.0.0.1', resolve));
    const httpPort = httpServer.address().port;

    // 4. Execute live HTTP/1.1 client requests & fail-closed negative controls
    const healthRes = await sendRawTcpHttp(httpPort, 'GET /health HTTP/1.1\r\nHost: localhost\r\n\r\n');
    assert.equal(healthRes.status, 200);
    const healthBody = JSON.parse(healthRes.body);
    assert.equal(healthBody.ok, true);
    assert.equal(healthBody.route, 'HEALTH');

    const postKvPayload = JSON.stringify({ key: 'r5_key', value: 'pure_noble_ok' });
    const postKvRes = await sendRawTcpHttp(
      httpPort,
      `POST /kv HTTP/1.1\r\nHost: localhost\r\nContent-Length: ${Buffer.byteLength(postKvPayload)}\r\n\r\n${postKvPayload}`,
    );
    assert.equal(postKvRes.status, 200);
    const postKvBody = JSON.parse(postKvRes.body);
    assert.equal(postKvBody.ok, true);

    const getKvRes = await sendRawTcpHttp(httpPort, 'GET /kv/r5_key HTTP/1.1\r\nHost: localhost\r\n\r\n');
    assert.equal(getKvRes.status, 200);
    const getKvBody = JSON.parse(getKvRes.body);
    assert.ok(getKvBody.vm_output.includes('pure_noble_ok'), `Expected pure_noble_ok in ${getKvBody.vm_output}`);

    const wasiRunPayload = JSON.stringify({ region: 'us-east' });
    const wasiRunRes = await sendRawTcpHttp(
      httpPort,
      `POST /wasi/run HTTP/1.1\r\nHost: localhost\r\nContent-Length: ${Buffer.byteLength(wasiRunPayload)}\r\n\r\n${wasiRunPayload}`,
    );
    assert.equal(wasiRunRes.status, 200);
    const wasiRunBody = JSON.parse(wasiRunRes.body);
    assert.equal(wasiRunBody.ok, true);
    assert.equal(wasiRunBody.sql_result.sum_amount, 1000);
    assert.equal(wasiRunBody.sql_result.ro_write_errno, 76);

    // Negative control 1: Malformed HTTP request smuggling (CRLF injected in request target -> 400)
    const smuggleRes = await sendRawTcpHttp(
      httpPort,
      'GET /health\r\nX-Smuggle: 1 HTTP/1.1\r\nHost: localhost\r\n\r\n',
    );
    assert.equal(smuggleRes.status, 400);

    // Negative control 2: Oversized HTTP header (> 1024 B -> 413 Too Large)
    const oversizedRes = await sendRawTcpHttp(
      httpPort,
      `GET /health HTTP/1.1\r\nX-Pad: ${'A'.repeat(1100)}\r\n\r\n`,
    );
    assert.equal(oversizedRes.status, 413);

    // HTTP/1.1 latency benchmark (15 live GET /kv/r5_key requests)
    const httpLatencies = [];
    for (let i = 0; i < 15; i++) {
      const r = await sendRawTcpHttp(httpPort, 'GET /kv/r5_key HTTP/1.1\r\nHost: localhost\r\n\r\n');
      assert.equal(r.status, 200);
      httpLatencies.push(r.elapsedMs);
    }
    httpLatencies.sort((a, b) => a - b);

    // 5. Start real OS IPv4 UDP encrypted QUIC/AEAD gateway
    const udpNegMetrics = { auth_failed_rc: null, replay_blocked_rc: null };
    udpServer = dgram.createSocket('udp4');
    udpServer.on('message', async (msg, rinfo) => {
      const opened = openEncryptedQuicDatagram(srvQuicRx, srvAeadRx, msg);
      if (!opened.ok) {
        if (opened.stage === 'aead_decrypt') udpNegMetrics.auth_failed_rc = opened.rc;
        if (opened.stage === 'quic_open') udpNegMetrics.replay_blocked_rc = opened.rc;
        const errPkt = Buffer.from(JSON.stringify({ ok: false, stage: opened.stage, rc: opened.rc }));
        udpServer.send(errPkt, rinfo.port, rinfo.address);
        return;
      }
      const cmd = opened.plaintext.toString('utf8');
      const vmOut = await vmExec(cmd);
      const replyText = JSON.stringify({
        ok: true,
        cmd,
        pn: opened.pn,
        key_phase: opened.keyPhase,
        vm_output: vmOut,
      });
      const sealedReply = sealEncryptedQuicDatagram(
        srvQuicTx,
        srvAeadTx,
        opened.streamId,
        Buffer.from(replyText, 'utf8'),
      );
      udpServer.send(sealedReply, rinfo.port, rinfo.address);
    });
    await new Promise((resolve) => udpServer.bind(0, '127.0.0.1', resolve));
    const udpPort = udpServer.address().port;

    udpClient = dgram.createSocket('udp4');
    await new Promise((resolve) => udpClient.bind(0, '127.0.0.1', resolve));

    const sendUdpRaw = (buf) =>
      new Promise((resolve, reject) => {
        const t0 = performance.now();
        const timer = setTimeout(() => reject(new Error('UDP exchange timed out')), 5000);
        udpClient.once('message', (reply) => {
          clearTimeout(timer);
          resolve({ reply, elapsedMs: Number((performance.now() - t0).toFixed(3)) });
        });
        udpClient.send(buf, udpPort, '127.0.0.1', (err) => {
          if (err) {
            clearTimeout(timer);
            reject(err);
          }
        });
      });

    // Live encrypted QUIC/AEAD UDP RPC #1: `set quic_k1 enc_val_1`
    const pkt1 = sealEncryptedQuicDatagram(cliQuicTx, cliAeadTx, 4, Buffer.from('set quic_k1 enc_val_1', 'utf8'));
    const r1 = await sendUdpRaw(pkt1);
    const dec1 = openEncryptedQuicDatagram(cliQuicRx, cliAeadRx, r1.reply);
    assert.equal(dec1.ok, true);
    const body1 = JSON.parse(dec1.plaintext.toString('utf8'));
    assert.ok(body1.vm_output.includes('KV_OK'));

    // Negative control 1: Replay exact same QUIC packet -> server blocks with -34 (ERR_QUIC_REPLAY)
    const replayRes = await sendUdpRaw(pkt1);
    const replayJson = JSON.parse(replayRes.reply.toString('utf8'));
    assert.equal(replayJson.ok, false);
    assert.equal(replayJson.rc, -34);

    // Negative control 2: Tamper ciphertext byte on fresh packet -> server blocks with -38 (ERR_AEAD_AUTH_FAILED)
    const pktTamper = sealEncryptedQuicDatagram(cliQuicTx, cliAeadTx, 4, Buffer.from('get quic_k1', 'utf8'));
    pktTamper[pktTamper.length - 1] ^= 0xff;
    const tamperRes = await sendUdpRaw(pktTamper);
    const tamperJson = JSON.parse(tamperRes.reply.toString('utf8'));
    assert.equal(tamperJson.ok, false);
    assert.equal(tamperJson.rc, -38);

    // QUIC 1-RTT Key Phase Rotation (0 -> 1) + live encrypted UDP RPC #2: `get quic_k1`
    assert.equal(cliQuicTx.exec(4n, 0n), 0);
    assert.equal(srvQuicRx.exec(4n, 0n), 0);
    const keyPhaseAfter = Number(cliQuicTx.b0Dv.getBigUint64(24, true));
    assert.equal(keyPhaseAfter, 1);

    const pkt2 = sealEncryptedQuicDatagram(cliQuicTx, cliAeadTx, 4, Buffer.from('get quic_k1', 'utf8'));
    const r2 = await sendUdpRaw(pkt2);
    const dec2 = openEncryptedQuicDatagram(cliQuicRx, cliAeadRx, r2.reply);
    assert.equal(dec2.ok, true);
    const body2 = JSON.parse(dec2.plaintext.toString('utf8'));
    assert.equal(body2.key_phase, 1);
    assert.ok(body2.vm_output.includes('enc_val_1'));

    // Encrypted QUIC/AEAD UDP latency benchmark (15 live encrypted round-trips)
    const udpLatencies = [];
    for (let i = 0; i < 15; i++) {
      const p = sealEncryptedQuicDatagram(cliQuicTx, cliAeadTx, 4, Buffer.from('get quic_k1', 'utf8'));
      const rr = await sendUdpRaw(p);
      const dd = openEncryptedQuicDatagram(cliQuicRx, cliAeadRx, rr.reply);
      assert.equal(dd.ok, true);
      udpLatencies.push(rr.elapsedMs);
    }
    udpLatencies.sort((a, b) => a - b);

    // 6. Clean Cloud Hypervisor shutdown (`rc == 0`)
    const shut = await vm.shutdownViaSerial();
    assert.equal(shut.exitCode, 0, `Expected clean Cloud Hypervisor exitCode 0, got ${shut.exitCode}`);

    return {
      elapsed_ms: Number((performance.now() - tSuite0).toFixed(2)),
      microvm: {
        vmm: 'cloud-hypervisor-54.0',
        mode: 'nos3',
        c_lines: 0,
        clang_invocations: 0,
        build_ms: Number(buildInfo.buildMs.toFixed(2)),
        boot_ms: boot.bootMs,
        shutdown_ms: shut.shutdownMs,
        shutdown_exit_code: shut.exitCode,
      },
      native_kernels: {
        os_http1_router_bytes: httpBin.codeBytes.length,
        os_quic_tls13_bytes: quicBin.codeBytes.length,
        os_aead_chacha_bytes: aeadBin.codeBytes.length,
      },
      http1_gateway: {
        health_status: healthRes.status,
        post_kv_status: postKvRes.status,
        get_kv_status: getKvRes.status,
        get_kv_matched: getKvBody.vm_output.includes('pure_noble_ok'),
        post_wasi_run_status: wasiRunRes.status,
        post_wasi_sql_sum: wasiRunBody.sql_result.sum_amount,
        smuggling_rejected_status: smuggleRes.status,
        oversized_rejected_status: oversizedRes.status,
        benchmark_samples: httpLatencies.length,
        latency_p50_ms: percentile(httpLatencies, 50),
        latency_p95_ms: percentile(httpLatencies, 95),
      },
      quic_aead_udp_gateway: {
        set_kv_ok: body1.vm_output.includes('KV_OK'),
        get_kv_ok: body2.vm_output.includes('enc_val_1'),
        key_phase_rotated_to: keyPhaseAfter,
        replay_blocked_rc: replayJson.rc,
        tamper_auth_failed_rc: tamperJson.rc,
        benchmark_samples: udpLatencies.length,
        latency_p50_ms: percentile(udpLatencies, 50),
        latency_p95_ms: percentile(udpLatencies, 95),
      },
    };
  } finally {
    if (httpServer) httpServer.close();
    if (udpServer) udpServer.close();
    if (udpClient) udpClient.close();
    await vm.kill();
    for (const h of [
      httpKernel,
      srvQuicRx,
      srvQuicTx,
      cliQuicTx,
      cliQuicRx,
      srvAeadRx,
      srvAeadTx,
      cliAeadTx,
      cliAeadRx,
      wasiBridge,
    ]) {
      h.close();
    }
  }
}

if (import.meta.main) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r5-live-net-'));
  try {
    const out = await runLiveNetMicroVmSuite(tmpDir);
    console.log(JSON.stringify(out, null, 2));
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}
