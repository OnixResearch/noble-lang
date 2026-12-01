#!/usr/bin/env bun
/**
 * GPU-HW-53B: Live Host E2E TCP RESP2 Conformance Suite, Latency/Throughput Benchmark,
 *             and Idiomatic Native Linux C Reference RESP2 Server (`clang -O3 -march=native`).
 *
 * Zero external dependencies — usable both as an ESM library (imported by `milestone-53`)
 * and as a standalone CLI:
 *   bun verification/gpu-lower/bench-resp-e2e.mjs --host 127.0.0.1 --port 6379 [--expect-noble] [--benchmark-ref]
 *   bun verification/gpu-lower/bench-resp-e2e.mjs --start-ref-server [--host 127.0.0.1] [--port 6380]
 *   bun verification/gpu-lower/bench-resp-e2e.mjs --self-test [--json]
 */

import assert from 'node:assert/strict';
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import net from 'node:net';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);

export const DEFAULT_CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  (fs.existsSync('/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang')
    ? '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang'
    : 'clang');

/* ============================================================================
 * Binary-Safe RESP2 Wire Encoder & Incremental Stream Decoder
 * ============================================================================ */

export function encodeRespCommand(...args) {
  const parts = [Buffer.from(`*${args.length}\r\n`, 'utf8')];
  for (const arg of args) {
    const buf = Buffer.isBuffer(arg)
      ? arg
      : arg instanceof Uint8Array
        ? Buffer.from(arg)
        : Buffer.from(String(arg), 'utf8');
    parts.push(Buffer.from(`$${buf.length}\r\n`, 'utf8'), buf, Buffer.from('\r\n', 'utf8'));
  }
  return Buffer.concat(parts);
}

function findCrlf(buf, offset) {
  for (let i = offset; i + 1 < buf.length; i++) {
    if (buf[i] === 0x0d && buf[i + 1] === 0x0a) {
      return i;
    }
  }
  return -1;
}

/**
 * Decodes one complete RESP2 reply starting at `offset`.
 * Returns `{ value, nextOffset }` or `null` if incomplete.
 * Value shape:
 *   - Simple string `+...`: `{ type: 'simple', value: string }`
 *   - Error `-...`: `{ type: 'error', value: string }`
 *   - Integer `:...`: `{ type: 'integer', value: number }`
 *   - Bulk string `$...`: `{ type: 'bulk', value: Buffer | null }`
 *   - Array `*...`: `{ type: 'array', value: Array<Reply> | null }`
 */
export function decodeRespReply(buf, offset = 0) {
  if (offset >= buf.length) return null;
  const prefix = buf[offset];
  const cr = findCrlf(buf, offset + 1);
  if (cr === -1) return null;

  if (prefix === 0x2b /* '+' */) {
    return {
      value: { type: 'simple', value: buf.subarray(offset + 1, cr).toString('utf8') },
      nextOffset: cr + 2,
    };
  }
  if (prefix === 0x2d /* '-' */) {
    return {
      value: { type: 'error', value: buf.subarray(offset + 1, cr).toString('utf8') },
      nextOffset: cr + 2,
    };
  }
  if (prefix === 0x3a /* ':' */) {
    const num = Number.parseInt(buf.subarray(offset + 1, cr).toString('ascii'), 10);
    return {
      value: { type: 'integer', value: num },
      nextOffset: cr + 2,
    };
  }
  if (prefix === 0x24 /* '$' */) {
    const len = Number.parseInt(buf.subarray(offset + 1, cr).toString('ascii'), 10);
    if (len < 0) {
      return { value: { type: 'bulk', value: null }, nextOffset: cr + 2 };
    }
    const start = cr + 2;
    const end = start + len;
    if (end + 2 > buf.length) return null;
    if (buf[end] !== 0x0d || buf[end + 1] !== 0x0a) {
      throw new Error(`RESP protocol framing error: missing CRLF after $${len} bulk payload`);
    }
    return {
      value: { type: 'bulk', value: Buffer.from(buf.subarray(start, end)) },
      nextOffset: end + 2,
    };
  }
  if (prefix === 0x2a /* '*' */) {
    const count = Number.parseInt(buf.subarray(offset + 1, cr).toString('ascii'), 10);
    if (count < 0) {
      return { value: { type: 'array', value: null }, nextOffset: cr + 2 };
    }
    let pos = cr + 2;
    const items = [];
    for (let i = 0; i < count; i++) {
      const elem = decodeRespReply(buf, pos);
      if (!elem) return null;
      items.push(elem.value);
      pos = elem.nextOffset;
    }
    return { value: { type: 'array', value: items }, nextOffset: pos };
  }
  throw new Error(`Unknown RESP reply prefix byte 0x${prefix.toString(16)} at offset ${offset}`);
}

export class RespClient {
  constructor(socket) {
    this.socket = socket;
    this.rxBuf = Buffer.alloc(0);
    this.rxOffset = 0;
    this.waiters = [];
    this.readyReplies = [];
    this.closed = false;
    this.error = null;
    this.closeWaiters = [];

    socket.setNoDelay(true);
    socket.on('data', (chunk) => this._onData(chunk));
    socket.on('error', (err) => {
      this.error = err;
      this._rejectAll(err);
    });
    socket.on('close', () => {
      this.closed = true;
      const err = this.error || new Error('TCP connection closed before receiving expected RESP reply');
      this._rejectAll(err);
      for (const resolve of this.closeWaiters.splice(0)) resolve();
    });
  }

  static connect(host, port, timeoutMs = 5000) {
    return new Promise((resolve, reject) => {
      const socket = net.createConnection({ host, port });
      const timer = setTimeout(() => {
        socket.destroy();
        reject(new Error(`TCP connect timeout to ${host}:${port} after ${timeoutMs}ms`));
      }, timeoutMs);
      socket.once('connect', () => {
        clearTimeout(timer);
        resolve(new RespClient(socket));
      });
      socket.once('error', (err) => {
        clearTimeout(timer);
        reject(err);
      });
    });
  }

  _rejectAll(err) {
    for (const w of this.waiters.splice(0)) {
      w.reject(err);
    }
  }

  _onData(chunk) {
    if (this.rxOffset === this.rxBuf.length) {
      this.rxBuf = chunk;
      this.rxOffset = 0;
    } else {
      const pending = this.rxOffset > 0 ? this.rxBuf.subarray(this.rxOffset) : this.rxBuf;
      this.rxBuf = Buffer.concat([pending, chunk]);
      this.rxOffset = 0;
    }

    while (this.rxOffset < this.rxBuf.length) {
      let decoded;
      try {
        decoded = decodeRespReply(this.rxBuf, this.rxOffset);
      } catch (err) {
        this.error = err;
        this._rejectAll(err);
        this.socket.destroy();
        return;
      }
      if (!decoded) break;
      this.rxOffset = decoded.nextOffset;
      if (this.waiters.length > 0) {
        const w = this.waiters.shift();
        w.resolve(decoded.value);
      } else {
        this.readyReplies.push(decoded.value);
      }
    }

    if (this.rxOffset === this.rxBuf.length) {
      this.rxBuf = Buffer.alloc(0);
      this.rxOffset = 0;
    } else if (this.rxOffset > 65536) {
      this.rxBuf = Buffer.from(this.rxBuf.subarray(this.rxOffset));
      this.rxOffset = 0;
    }
  }

  nextReply(timeoutMs = 10000) {
    if (this.readyReplies.length > 0) {
      return Promise.resolve(this.readyReplies.shift());
    }
    if (this.closed) {
      return Promise.reject(this.error || new Error('Connection already closed'));
    }
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        const idx = this.waiters.indexOf(entry);
        if (idx >= 0) this.waiters.splice(idx, 1);
        reject(new Error(`Timed out waiting for RESP reply after ${timeoutMs}ms`));
      }, timeoutMs);
      const entry = {
        resolve: (v) => {
          clearTimeout(timer);
          resolve(v);
        },
        reject: (e) => {
          clearTimeout(timer);
          reject(e);
        },
      };
      this.waiters.push(entry);
    });
  }

  async sendRaw(buf, expectReplies = 1, timeoutMs = 10000) {
    const promises = [];
    for (let i = 0; i < expectReplies; i++) {
      promises.push(this.nextReply(timeoutMs));
    }
    this.socket.write(buf);
    if (expectReplies === 1) {
      return await promises[0];
    }
    return await Promise.all(promises);
  }

  async command(...args) {
    return await this.sendRaw(encodeRespCommand(...args), 1);
  }

  async pipeline(cmdList, timeoutMs = 30000) {
    const encoded = Buffer.concat(
      cmdList.map((c) => (Buffer.isBuffer(c) ? c : encodeRespCommand(...c))),
    );
    return await this.sendRaw(encoded, cmdList.length, timeoutMs);
  }

  waitClose(timeoutMs = 3000) {
    if (this.closed) return Promise.resolve();
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error('Timed out waiting for socket close')), timeoutMs);
      this.closeWaiters.push(() => {
        clearTimeout(timer);
        resolve();
      });
    });
  }

  close() {
    if (!this.closed) {
      this.socket.end();
      this.socket.destroy();
    }
  }
}

/* ============================================================================
 * Statistics Helpers
 * ============================================================================ */

function percentile(sorted, p) {
  if (sorted.length === 0) return 0;
  const idx = Math.min(sorted.length - 1, Math.max(0, Math.floor((p / 100) * (sorted.length - 1))));
  return sorted[idx];
}

function summarizeLatenciesUs(samplesUs, totalElapsedSec) {
  const sorted = [...samplesUs].sort((a, b) => a - b);
  const sum = sorted.reduce((acc, v) => acc + v, 0);
  return {
    ops: sorted.length,
    min_us: Number(sorted[0].toFixed(2)),
    p50_us: Number(percentile(sorted, 50).toFixed(2)),
    p95_us: Number(percentile(sorted, 95).toFixed(2)),
    p99_us: Number(percentile(sorted, 99).toFixed(2)),
    max_us: Number(sorted[sorted.length - 1].toFixed(2)),
    mean_us: Number((sum / sorted.length).toFixed(2)),
    ops_per_sec: Number((sorted.length / totalElapsedSec).toFixed(1)),
  };
}

function parseInfoFields(text) {
  const map = {};
  for (const rawLine of text.split(/\r?\n/)) {
    const line = rawLine.trim();
    if (!line || line.startsWith('#')) continue;
    const colon = line.indexOf(':');
    if (colon > 0) {
      map[line.slice(0, colon)] = line.slice(colon + 1);
    }
  }
  return map;
}

/* ============================================================================
 * Full Live TCP RESP2 Conformance Suite
 * ============================================================================ */

export async function runRespConformance({
  host = '127.0.0.1',
  port,
  expectNoble = false,
  skipQuit = false,
} = {}) {
  assert(Number.isInteger(port) && port > 0, 'Valid TCP port is required');
  const checks = [];
  const record = (name, ok, detail = '') => {
    checks.push({ name, ok, detail });
    if (!ok) {
      throw new Error(`Conformance check failed [${name}]: ${detail}`);
    }
  };

  const client = await RespClient.connect(host, port);
  let infoFields = {};

  try {
    // 1. PING
    const rPing = await client.command('PING');
    assert.deepEqual(rPing, { type: 'simple', value: 'PONG' });
    record('ping_basic', true, '+PONG');

    // 2. PING "hello noble"
    const rPingMsg = await client.command('PING', 'hello noble');
    assert.equal(rPingMsg.type, 'bulk');
    assert.equal(rPingMsg.value.toString('utf8'), 'hello noble');
    record('ping_message', true, 'hello noble');

    // 3. ECHO binary with embedded NUL byte
    const binEcho = Buffer.from([0x62, 0x69, 0x6e, 0x61, 0x72, 0x79, 0x00, 0x64, 0x61, 0x74, 0x61]);
    const rEcho = await client.command('ECHO', binEcho);
    assert.equal(rEcho.type, 'bulk');
    assert.equal(Buffer.compare(rEcho.value, binEcho), 0);
    record('echo_binary_nul', true, `${binEcho.length}B exact`);

    // 4. SET / GET small value + overwrite + missing key
    const rSet1 = await client.command('SET', 'hw53:small', 'alpha');
    assert.deepEqual(rSet1, { type: 'simple', value: 'OK' });
    const rGet1 = await client.command('GET', 'hw53:small');
    assert.equal(rGet1.type, 'bulk');
    assert.equal(rGet1.value.toString('utf8'), 'alpha');

    const rSet2 = await client.command('SET', 'hw53:small', 'beta_overwritten_value');
    assert.deepEqual(rSet2, { type: 'simple', value: 'OK' });
    const rGet2 = await client.command('GET', 'hw53:small');
    assert.equal(rGet2.type, 'bulk');
    assert.equal(rGet2.value.toString('utf8'), 'beta_overwritten_value');

    const rMiss = await client.command('GET', 'hw53:does_not_exist');
    assert.deepEqual(rMiss, { type: 'bulk', value: null });
    record('set_get_overwrite_missing', true, 'exact');

    // 5. SET / GET 4 KB binary bulk value (contains 0x00..0xFF, \r\n, $, *)
    const bulk4k = Buffer.alloc(4096);
    for (let i = 0; i < bulk4k.length; i++) {
      bulk4k[i] = i & 0xff;
    }
    const rSet4k = await client.command('SET', 'hw53:bin4k', bulk4k);
    assert.deepEqual(rSet4k, { type: 'simple', value: 'OK' });
    const rGet4k = await client.command('GET', 'hw53:bin4k');
    assert.equal(rGet4k.type, 'bulk');
    assert.equal(Buffer.compare(rGet4k.value, bulk4k), 0);
    record('set_get_4kb_binary', true, '4096B bit-exact');

    // 6. MGET (mixed hits & misses)
    const rMget = await client.command(
      'MGET',
      'hw53:small',
      'hw53:missing_1',
      'hw53:bin4k',
      'hw53:missing_2',
    );
    assert.equal(rMget.type, 'array');
    assert.equal(rMget.value.length, 4);
    assert.equal(rMget.value[0].value.toString('utf8'), 'beta_overwritten_value');
    assert.equal(rMget.value[1].value, null);
    assert.equal(Buffer.compare(rMget.value[2].value, bulk4k), 0);
    assert.equal(rMget.value[3].value, null);
    record('mget_mixed', true, '2 hits + 2 nils');

    // 7. DEL (multi-key including missing + duplicate) + DBSIZE
    const rDbBefore = await client.command('DBSIZE');
    assert.equal(rDbBefore.type, 'integer');
    assert(rDbBefore.value >= 2, `expected DBSIZE >= 2, got ${rDbBefore.value}`);

    const rDel = await client.command('DEL', 'hw53:small', 'hw53:missing_1', 'hw53:small');
    assert.deepEqual(rDel, { type: 'integer', value: 1 });
    const rGetAfterDel = await client.command('GET', 'hw53:small');
    assert.deepEqual(rGetAfterDel, { type: 'bulk', value: null });

    const rDbAfter = await client.command('DBSIZE');
    assert.deepEqual(rDbAfter, { type: 'integer', value: rDbBefore.value - 1 });
    record('del_and_dbsize', true, `DBSIZE ${rDbBefore.value} -> ${rDbAfter.value}`);

    // 8. Unknown command -> -ERR
    const rUnknown = await client.command('NOBLE_UNKNOWN_CMD_XYZ');
    assert.equal(rUnknown.type, 'error');
    assert(rUnknown.value.startsWith('ERR'), `expected -ERR, got -${rUnknown.value}`);
    record('unknown_command_err', true, `-${rUnknown.value}`);

    // 9. Inline PING\r\n
    const rInline = await client.sendRaw(Buffer.from('PING\r\n', 'ascii'), 1);
    assert.deepEqual(rInline, { type: 'simple', value: 'PONG' });
    record('inline_ping', true, '+PONG');

    // 10. Split-packet / 1-byte trickle framing test
    const trickleFrame = Buffer.from('*3\r\n$3\r\nSET\r\n$7\r\ntrickle\r\n$4\r\npass\r\n', 'ascii');
    const trickleReplyPromise = client.nextReply(10000);
    for (let i = 0; i < trickleFrame.length; i++) {
      client.socket.write(trickleFrame.subarray(i, i + 1));
      await new Promise((r) => setTimeout(r, 1));
    }
    const rTrickleSet = await trickleReplyPromise;
    assert.deepEqual(rTrickleSet, { type: 'simple', value: 'OK' });
    const rTrickleGet = await client.command('GET', 'trickle');
    assert.equal(rTrickleGet.type, 'bulk');
    assert.equal(rTrickleGet.value.toString('utf8'), 'pass');
    record('trickle_1byte_framing', true, `${trickleFrame.length} single-byte writes -> pass`);

    // 11. Pipelined batch test: 1,000 SET + 1,000 GET
    const setBatch = [];
    const getBatch = [];
    for (let i = 0; i < 1000; i++) {
      setBatch.push(['SET', `pipe:k:${i}`, `pipe:v:${i}`]);
      getBatch.push(['GET', `pipe:k:${i}`]);
    }
    const setReplies = await client.pipeline(setBatch, 30000);
    assert.equal(setReplies.length, 1000);
    for (let i = 0; i < 1000; i++) {
      assert.equal(setReplies[i].type, 'simple', `SET #${i} type mismatch`);
      assert.equal(setReplies[i].value, 'OK', `SET #${i} value mismatch`);
    }

    const getReplies = await client.pipeline(getBatch, 30000);
    assert.equal(getReplies.length, 1000);
    for (let i = 0; i < 1000; i++) {
      assert.equal(getReplies[i].type, 'bulk', `GET #${i} type mismatch`);
      assert.equal(getReplies[i].value.toString('utf8'), `pipe:v:${i}`, `GET #${i} value mismatch`);
    }
    record('pipeline_1000_set_get', true, '1000 SET + 1000 GET 100% parity');

    // Clean up temporary conformance keys so repeated runs stay compact on static KV stores
    const delBatch = [];
    for (let i = 0; i < 1000; i += 50) {
      const cmd = ['DEL'];
      for (let j = i; j < i + 50; j++) cmd.push(`pipe:k:${j}`);
      delBatch.push(cmd);
    }
    delBatch.push(['DEL', 'hw53:bin4k', 'trickle']);
    const delReplies = await client.pipeline(delBatch, 30000);
    let totalCleaned = 0;
    for (const dr of delReplies) {
      assert.equal(dr.type, 'integer');
      totalCleaned += dr.value;
    }
    assert.equal(totalCleaned, 1002);

    // 12. INFO telemetry verification
    const rInfo = await client.command('INFO');
    assert.equal(rInfo.type, 'bulk');
    const infoText = rInfo.value.toString('utf8');
    infoFields = parseInfoFields(infoText);
    const isNoble = expectNoble || infoFields.noble_unikernel !== undefined;
    if (isNoble) {
      if (infoFields.verified_kernel === 'nanoda_avx512_resp_index_lf') {
        const indexCalls = Number(infoFields.index_calls || 0);
        const indexLf = Number(infoFields.index_lf_found || 0);
        const precondRejects = Number(infoFields.index_precond_rejects || 0);
        assert(indexCalls > 0, `expected index_calls > 0, got ${indexCalls}`);
        assert(indexLf > 0, `expected index_lf_found > 0, got ${indexLf}`);
        assert.equal(precondRejects, 0, `expected index_precond_rejects == 0, got ${precondRejects}`);
        record(
          'info_noble_verified_resp_index',
          true,
          `index_calls=${indexCalls} index_lf_found=${indexLf} transport=${infoFields.transport || 'unknown'}`,
        );
      } else {
        assert.equal(
          infoFields.verified_kernel,
          'nanoda_avx512_k1',
          `expected verified_kernel:nanoda_avx512_k1 or nanoda_avx512_resp_index_lf in INFO:\n${infoText}`,
        );
        const k1Calls = Number(infoFields.k1_calls || infoFields.noble_verified_k1_calls || 0);
        const k1Ctrl = Number(infoFields.k1_ctrl_bytes || infoFields.noble_verified_ctrl_bytes || 0);
        assert(k1Calls > 0, `expected k1_calls > 0, got ${k1Calls}`);
        assert(k1Ctrl > 0, `expected k1_ctrl_bytes > 0, got ${k1Ctrl}`);
        record('info_noble_verified_k1', true, `k1_calls=${k1Calls} k1_ctrl_bytes=${k1Ctrl}`);
      }
    } else {
      assert(Object.keys(infoFields).length > 0, 'INFO returned empty fields');
      record('info_telemetry', true, `server=${infoFields.server || 'generic'}`);
    }
  } finally {
    client.close();
  }

  // 13. QUIT on a fresh connection
  if (!skipQuit) {
    const qClient = await RespClient.connect(host, port);
    try {
      const rQuit = await qClient.command('QUIT');
      assert.deepEqual(rQuit, { type: 'simple', value: 'OK' });
      await qClient.waitClose(3000);
      record('quit_clean_close', true, '+OK & peer closed');
    } finally {
      qClient.close();
    }
  }

  return {
    ok: true,
    passed: checks.length,
    total: checks.length,
    info: infoFields,
    checks,
  };
}

/* ============================================================================
 * Live Single-Op Latency & Pipelined Throughput Benchmark
 * ============================================================================ */

export async function runRespBenchmark({
  host = '127.0.0.1',
  port,
  singleOps = 500,
  pipe16Batches = 320, // 320 * 16 = 5,120 commands
  pipe64Batches = 100, // 100 * 64 = 6,400 commands
} = {}) {
  const client = await RespClient.connect(host, port);
  try {
    // Warmup
    for (let i = 0; i < 32; i++) {
      const r = await client.command('PING');
      assert.equal(r.value, 'PONG');
    }

    // 1. Single-op PING latency
    const pingCmd = encodeRespCommand('PING');
    const pingSamples = [];
    const pingStart = process.hrtime.bigint();
    for (let i = 0; i < singleOps; i++) {
      const t0 = process.hrtime.bigint();
      const r = await client.sendRaw(pingCmd, 1);
      const t1 = process.hrtime.bigint();
      assert.equal(r.value, 'PONG');
      pingSamples.push(Number(t1 - t0) / 1000);
    }
    const pingTotalSec = Number(process.hrtime.bigint() - pingStart) / 1e9;
    const pingSingle = summarizeLatenciesUs(pingSamples, pingTotalSec);

    // 2. Single-op SET latency
    const keySpace = 64;
    const setSamples = [];
    const setStart = process.hrtime.bigint();
    for (let i = 0; i < singleOps; i++) {
      const k = `bench:k:${i % keySpace}`;
      const v = `bench_val_${String(i).padStart(6, '0')}`;
      const t0 = process.hrtime.bigint();
      const r = await client.command('SET', k, v);
      const t1 = process.hrtime.bigint();
      assert.equal(r.value, 'OK');
      setSamples.push(Number(t1 - t0) / 1000);
    }
    const setTotalSec = Number(process.hrtime.bigint() - setStart) / 1e9;
    const setSingle = summarizeLatenciesUs(setSamples, setTotalSec);

    // 3. Single-op GET latency
    const getSamples = [];
    const getStart = process.hrtime.bigint();
    for (let i = 0; i < singleOps; i++) {
      const k = `bench:k:${i % keySpace}`;
      const t0 = process.hrtime.bigint();
      const r = await client.command('GET', k);
      const t1 = process.hrtime.bigint();
      assert.equal(r.type, 'bulk');
      assert(r.value !== null && r.value.length > 0);
      getSamples.push(Number(t1 - t0) / 1000);
    }
    const getTotalSec = Number(process.hrtime.bigint() - getStart) / 1e9;
    const getSingle = summarizeLatenciesUs(getSamples, getTotalSec);

    // Helper for pipelined SET / GET sweeps
    const runPipe = async (kind, depth, batches) => {
      const encodedBatches = [];
      for (let b = 0; b < batches; b++) {
        const cmds = [];
        for (let j = 0; j < depth; j++) {
          const idx = (b * depth + j) % keySpace;
          if (kind === 'SET') {
            cmds.push(encodeRespCommand('SET', `bench:k:${idx}`, `pval_${idx}_b${b % 10}`));
          } else {
            cmds.push(encodeRespCommand('GET', `bench:k:${idx}`));
          }
        }
        encodedBatches.push(Buffer.concat(cmds));
      }

      const batchLatUs = [];
      const tAll0 = process.hrtime.bigint();
      for (let b = 0; b < batches; b++) {
        const t0 = process.hrtime.bigint();
        const replies = await client.sendRaw(encodedBatches[b], depth, 30000);
        const t1 = process.hrtime.bigint();
        assert.equal(replies.length, depth);
        if (kind === 'SET') {
          assert.equal(replies[0].value, 'OK');
          assert.equal(replies[depth - 1].value, 'OK');
        } else {
          assert(replies[0].value !== null);
          assert(replies[depth - 1].value !== null);
        }
        batchLatUs.push(Number(t1 - t0) / 1000);
      }
      const elapsedSec = Number(process.hrtime.bigint() - tAll0) / 1e9;
      const totalCmds = depth * batches;
      const sorted = [...batchLatUs].sort((a, b) => a - b);
      return {
        pipeline: depth,
        batches,
        total_cmds: totalCmds,
        elapsed_ms: Number((elapsedSec * 1000).toFixed(2)),
        ops_per_sec: Number((totalCmds / elapsedSec).toFixed(1)),
        batch_p50_us: Number(percentile(sorted, 50).toFixed(2)),
        batch_p95_us: Number(percentile(sorted, 95).toFixed(2)),
        batch_p99_us: Number(percentile(sorted, 99).toFixed(2)),
      };
    };

    const setPipe16 = await runPipe('SET', 16, pipe16Batches);
    const getPipe16 = await runPipe('GET', 16, pipe16Batches);
    const setPipe64 = await runPipe('SET', 64, pipe64Batches);
    const getPipe64 = await runPipe('GET', 64, pipe64Batches);

    return {
      ok: true,
      ping_single: pingSingle,
      set_single: setSingle,
      get_single: getSingle,
      set_pipe16: setPipe16,
      get_pipe16: getPipe16,
      set_pipe64: setPipe64,
      get_pipe64: getPipe64,
    };
  } finally {
    client.close();
  }
}

/* ============================================================================
 * Idiomatic Native Linux C Reference TCP RESP2 Server (`clang -O3 -march=native`)
 * ============================================================================ */

export const REF_LINUX_RESP_SERVER_C = String.raw`
#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/epoll.h>
#include <sys/socket.h>
#include <unistd.h>

#define MAX_EVENTS      64
#define MAX_CONNS       128
#define MAX_ARGS        128
#define KV_SLOTS        16384u
#define KV_MASK         (KV_SLOTS - 1u)
#define INIT_BUF_CAP    65536u

typedef struct {
    uint64_t hash;
    uint8_t *key;
    size_t   klen;
    uint8_t *val;
    size_t   vlen;
    size_t   vcap;
    uint8_t  state; /* 0=empty, 1=live, 2=tombstone */
} kv_slot_t;

typedef struct {
    int      fd;
    uint8_t *rx;
    size_t   rx_len;
    size_t   rx_cap;
    uint8_t *tx;
    size_t   tx_len;
    size_t   tx_off;
    size_t   tx_cap;
    int      close_after_tx;
} conn_t;

typedef struct {
    const uint8_t *ptr;
    size_t         len;
} arg_t;

static kv_slot_t g_kv[KV_SLOTS];
static uint64_t  g_live_keys = 0;
static uint64_t  g_cmds_served = 0;
static volatile sig_atomic_t g_stop = 0;

static void on_sig(int sig) {
    (void)sig;
    g_stop = 1;
}

static uint64_t fnv1a(const uint8_t *p, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)p[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static int kv_find(const uint8_t *k, size_t kl, uint64_t h, uint32_t *out) {
    uint32_t s = (uint32_t)(h & KV_MASK);
    for (uint32_t p = 0; p < KV_SLOTS; p++) {
        uint32_t i = (s + p) & KV_MASK;
        if (g_kv[i].state == 0) return 0;
        if (g_kv[i].state == 1 && g_kv[i].hash == h && g_kv[i].klen == kl &&
            memcmp(g_kv[i].key, k, kl) == 0) {
            *out = i;
            return 1;
        }
    }
    return 0;
}

static int kv_set(const uint8_t *k, size_t kl, const uint8_t *v, size_t vl) {
    uint64_t h = fnv1a(k, kl);
    uint32_t s = (uint32_t)(h & KV_MASK);
    uint32_t tomb = KV_SLOTS;
    uint32_t dst = KV_SLOTS;
    int found = 0;

    for (uint32_t p = 0; p < KV_SLOTS; p++) {
        uint32_t i = (s + p) & KV_MASK;
        if (g_kv[i].state == 0) {
            dst = (tomb != KV_SLOTS) ? tomb : i;
            break;
        }
        if (g_kv[i].state == 2) {
            if (tomb == KV_SLOTS) tomb = i;
            continue;
        }
        if (g_kv[i].hash == h && g_kv[i].klen == kl && memcmp(g_kv[i].key, k, kl) == 0) {
            dst = i;
            found = 1;
            break;
        }
    }
    if (dst == KV_SLOTS) dst = tomb;
    if (dst == KV_SLOTS) return 0;

    if (found) {
        if (vl > g_kv[dst].vcap) {
            uint8_t *nv = (uint8_t *)realloc(g_kv[dst].val, vl ? vl : 1);
            if (!nv) return 0;
            g_kv[dst].val = nv;
            g_kv[dst].vcap = vl ? vl : 1;
        }
        if (vl) memcpy(g_kv[dst].val, v, vl);
        g_kv[dst].vlen = vl;
        return 1;
    }

    uint8_t *nk = (uint8_t *)malloc(kl ? kl : 1);
    uint8_t *nv = (uint8_t *)malloc(vl ? vl : 1);
    if (!nk || !nv) {
        free(nk);
        free(nv);
        return 0;
    }
    if (kl) memcpy(nk, k, kl);
    if (vl) memcpy(nv, v, vl);
    g_kv[dst].hash = h;
    g_kv[dst].key = nk;
    g_kv[dst].klen = kl;
    g_kv[dst].val = nv;
    g_kv[dst].vlen = vl;
    g_kv[dst].vcap = vl ? vl : 1;
    g_kv[dst].state = 1;
    g_live_keys++;
    return 1;
}

static int kv_del(const uint8_t *k, size_t kl) {
    uint64_t h = fnv1a(k, kl);
    uint32_t idx = 0;
    if (!kv_find(k, kl, h, &idx)) return 0;
    free(g_kv[idx].key);
    free(g_kv[idx].val);
    g_kv[idx].key = NULL;
    g_kv[idx].val = NULL;
    g_kv[idx].klen = 0;
    g_kv[idx].vlen = 0;
    g_kv[idx].vcap = 0;
    g_kv[idx].state = 2;
    g_live_keys--;
    return 1;
}

static int tx_reserve(conn_t *c, size_t add) {
    if (c->tx_len + add <= c->tx_cap) return 1;
    size_t nc = c->tx_cap ? c->tx_cap * 2 : INIT_BUF_CAP;
    while (nc < c->tx_len + add) nc *= 2;
    uint8_t *nb = (uint8_t *)realloc(c->tx, nc);
    if (!nb) return 0;
    c->tx = nb;
    c->tx_cap = nc;
    return 1;
}

static void tx_append(conn_t *c, const void *p, size_t n) {
    if (!n || !tx_reserve(c, n)) return;
    memcpy(c->tx + c->tx_len, p, n);
    c->tx_len += n;
}

static void tx_cstr(conn_t *c, const char *s) {
    tx_append(c, s, strlen(s));
}

static void tx_bulk(conn_t *c, const uint8_t *p, size_t n) {
    char hdr[32];
    int hl = snprintf(hdr, sizeof(hdr), "$%zu\r\n", n);
    tx_append(c, hdr, (size_t)hl);
    tx_append(c, p, n);
    tx_append(c, "\r\n", 2);
}

static void tx_int(conn_t *c, uint64_t v) {
    char buf[32];
    int n = snprintf(buf, sizeof(buf), ":%llu\r\n", (unsigned long long)v);
    tx_append(c, buf, (size_t)n);
}

static int cmd_eq(const arg_t *a, const char *lit) {
    size_t n = strlen(lit);
    if (a->len != n) return 0;
    for (size_t i = 0; i < n; i++) {
        uint8_t ch = a->ptr[i];
        if (ch >= 'a' && ch <= 'z') ch = (uint8_t)(ch - 'a' + 'A');
        if (ch != (uint8_t)lit[i]) return 0;
    }
    return 1;
}

static int parse_u64(const uint8_t *b, size_t s, size_t e, uint64_t *out) {
    if (s >= e) return 0;
    uint64_t v = 0;
    for (size_t i = s; i < e; i++) {
        if (b[i] < '0' || b[i] > '9') return 0;
        v = v * 10ULL + (uint64_t)(b[i] - '0');
    }
    *out = v;
    return 1;
}

static int find_crlf(const uint8_t *b, size_t len, size_t s, size_t *out) {
    for (size_t i = s; i + 1 < len; i++) {
        if (b[i] == '\r' && b[i + 1] == '\n') {
            *out = i;
            return 1;
        }
    }
    return 0;
}

static int parse_frame(const uint8_t *b, size_t len, arg_t *args, uint32_t *out_argc, size_t *out_cons) {
    if (len == 0) return 0;
    if (b[0] == '*') {
        size_t cr = 0;
        if (!find_crlf(b, len, 1, &cr)) return 0;
        uint64_t argc = 0;
        if (!parse_u64(b, 1, cr, &argc) || argc > MAX_ARGS) return -1;
        size_t pos = cr + 2;
        for (uint64_t i = 0; i < argc; i++) {
            if (pos >= len) return 0;
            if (b[pos] != '$') return -1;
            size_t bcr = 0;
            if (!find_crlf(b, len, pos + 1, &bcr)) return 0;
            uint64_t bl = 0;
            if (!parse_u64(b, pos + 1, bcr, &bl)) return -1;
            size_t dstart = bcr + 2;
            if (dstart + bl + 2 > len) return 0;
            if (b[dstart + bl] != '\r' || b[dstart + bl + 1] != '\n') return -1;
            args[i].ptr = b + dstart;
            args[i].len = (size_t)bl;
            pos = dstart + (size_t)bl + 2;
        }
        *out_argc = (uint32_t)argc;
        *out_cons = pos;
        return 1;
    }

    size_t lf = 0;
    int found = 0;
    for (size_t i = 0; i < len; i++) {
        if (b[i] == '\n') { lf = i; found = 1; break; }
    }
    if (!found) return 0;
    size_t end = (lf > 0 && b[lf - 1] == '\r') ? lf - 1 : lf;
    uint32_t argc = 0;
    size_t p = 0;
    while (p < end) {
        while (p < end && (b[p] == ' ' || b[p] == '\t')) p++;
        if (p >= end) break;
        size_t ts = p;
        while (p < end && b[p] != ' ' && b[p] != '\t') p++;
        if (argc >= MAX_ARGS) return -1;
        args[argc].ptr = b + ts;
        args[argc].len = p - ts;
        argc++;
    }
    *out_argc = argc;
    *out_cons = lf + 1;
    return 1;
}

static void dispatch(conn_t *c, const arg_t *args, uint32_t argc) {
    if (argc == 0) return;
    g_cmds_served++;
    if (cmd_eq(&args[0], "PING")) {
        if (argc == 1) tx_cstr(c, "+PONG\r\n");
        else tx_bulk(c, args[1].ptr, args[1].len);
    } else if (cmd_eq(&args[0], "ECHO")) {
        if (argc == 2) tx_bulk(c, args[1].ptr, args[1].len);
        else tx_cstr(c, "-ERR wrong number of arguments\r\n");
    } else if (cmd_eq(&args[0], "SET")) {
        if (argc >= 3 && kv_set(args[1].ptr, args[1].len, args[2].ptr, args[2].len)) {
            tx_cstr(c, "+OK\r\n");
        } else {
            tx_cstr(c, "-ERR set failed\r\n");
        }
    } else if (cmd_eq(&args[0], "GET")) {
        if (argc != 2) {
            tx_cstr(c, "-ERR wrong number of arguments\r\n");
            return;
        }
        uint64_t h = fnv1a(args[1].ptr, args[1].len);
        uint32_t idx = 0;
        if (kv_find(args[1].ptr, args[1].len, h, &idx)) {
            tx_bulk(c, g_kv[idx].val, g_kv[idx].vlen);
        } else {
            tx_cstr(c, "$-1\r\n");
        }
    } else if (cmd_eq(&args[0], "DEL")) {
        uint64_t del = 0;
        for (uint32_t i = 1; i < argc; i++) {
            if (kv_del(args[i].ptr, args[i].len)) del++;
        }
        tx_int(c, del);
    } else if (cmd_eq(&args[0], "MGET")) {
        char hdr[32];
        int hl = snprintf(hdr, sizeof(hdr), "*%u\r\n", argc > 0 ? argc - 1u : 0u);
        tx_append(c, hdr, (size_t)hl);
        for (uint32_t i = 1; i < argc; i++) {
            uint64_t h = fnv1a(args[i].ptr, args[i].len);
            uint32_t idx = 0;
            if (kv_find(args[i].ptr, args[i].len, h, &idx)) {
                tx_bulk(c, g_kv[idx].val, g_kv[idx].vlen);
            } else {
                tx_cstr(c, "$-1\r\n");
            }
        }
    } else if (cmd_eq(&args[0], "DBSIZE")) {
        tx_int(c, g_live_keys);
    } else if (cmd_eq(&args[0], "INFO")) {
        char body[512];
        int n = snprintf(body, sizeof(body),
            "# Reference Native Linux C RESP Server\r\n"
            "server:noble_ref_linux_c\r\n"
            "arch:x86_64_native\r\n"
            "cmds_served:%llu\r\n"
            "live_keys:%llu\r\n",
            (unsigned long long)g_cmds_served,
            (unsigned long long)g_live_keys);
        tx_bulk(c, (const uint8_t *)body, (size_t)n);
    } else if (cmd_eq(&args[0], "QUIT")) {
        tx_cstr(c, "+OK\r\n");
        c->close_after_tx = 1;
    } else if (cmd_eq(&args[0], "SHUTDOWN")) {
        tx_cstr(c, "+OK\r\n");
        c->close_after_tx = 1;
        g_stop = 1;
    } else {
        tx_cstr(c, "-ERR unknown command\r\n");
    }
}

static void set_nonblock(int fd) {
    int flags = fcntl(fd, F_GETFL, 0);
    if (flags >= 0) (void)fcntl(fd, F_SETFL, flags | O_NONBLOCK);
}

static void conn_close(int ep, conn_t *c) {
    (void)epoll_ctl(ep, EPOLL_CTL_DEL, c->fd, NULL);
    close(c->fd);
    free(c->rx);
    free(c->tx);
    free(c);
}

static int flush_tx(conn_t *c) {
    while (c->tx_off < c->tx_len) {
        ssize_t w = send(c->fd, c->tx + c->tx_off, c->tx_len - c->tx_off, MSG_NOSIGNAL);
        if (w > 0) {
            c->tx_off += (size_t)w;
        } else if (w < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) {
            return 0;
        } else {
            return -1;
        }
    }
    c->tx_off = 0;
    c->tx_len = 0;
    return 1;
}

int main(int argc, char **argv) {
    const char *host = "127.0.0.1";
    int port = 6380;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--host") == 0 && i + 1 < argc) host = argv[++i];
        else if (strcmp(argv[i], "--port") == 0 && i + 1 < argc) port = atoi(argv[++i]);
    }

    signal(SIGINT, on_sig);
    signal(SIGTERM, on_sig);
    signal(SIGPIPE, SIG_IGN);

    int lfd = socket(AF_INET, SOCK_STREAM, 0);
    if (lfd < 0) { perror("socket"); return 1; }
    int one = 1;
    setsockopt(lfd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_port = htons((uint16_t)port);
    if (inet_pton(AF_INET, host, &addr.sin_addr) != 1) {
        fprintf(stderr, "invalid host: %s\n", host);
        return 1;
    }
    if (bind(lfd, (struct sockaddr *)&addr, sizeof(addr)) < 0) { perror("bind"); return 1; }
    if (listen(lfd, 128) < 0) { perror("listen"); return 1; }
    set_nonblock(lfd);

    socklen_t alen = sizeof(addr);
    if (getsockname(lfd, (struct sockaddr *)&addr, &alen) == 0) {
        port = ntohs(addr.sin_port);
    }

    int ep = epoll_create1(0);
    if (ep < 0) { perror("epoll_create1"); return 1; }
    struct epoll_event ev;
    ev.events = EPOLLIN;
    ev.data.ptr = NULL;
    epoll_ctl(ep, EPOLL_CTL_ADD, lfd, &ev);

    printf("READY host=%s port=%d\n", host, port);
    fflush(stdout);

    struct epoll_event events[MAX_EVENTS];
    arg_t args[MAX_ARGS];

    while (!g_stop) {
        int nfds = epoll_wait(ep, events, MAX_EVENTS, 100);
        if (nfds < 0) {
            if (errno == EINTR) continue;
            break;
        }
        for (int i = 0; i < nfds; i++) {
            if (events[i].data.ptr == NULL) {
                for (;;) {
                    int cfd = accept(lfd, NULL, NULL);
                    if (cfd < 0) break;
                    set_nonblock(cfd);
                    setsockopt(cfd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof(one));
                    conn_t *c = (conn_t *)calloc(1, sizeof(conn_t));
                    c->fd = cfd;
                    c->rx = (uint8_t *)malloc(INIT_BUF_CAP);
                    c->rx_cap = INIT_BUF_CAP;
                    c->tx = (uint8_t *)malloc(INIT_BUF_CAP);
                    c->tx_cap = INIT_BUF_CAP;
                    struct epoll_event cev;
                    cev.events = EPOLLIN;
                    cev.data.ptr = c;
                    epoll_ctl(ep, EPOLL_CTL_ADD, cfd, &cev);
                }
                continue;
            }

            conn_t *c = (conn_t *)events[i].data.ptr;
            int closed = 0;

            if (events[i].events & (EPOLLERR | EPOLLHUP)) {
                conn_close(ep, c);
                continue;
            }

            if (events[i].events & EPOLLIN) {
                for (;;) {
                    if (c->rx_len + 16384 > c->rx_cap) {
                        size_t nc = c->rx_cap * 2;
                        uint8_t *nb = (uint8_t *)realloc(c->rx, nc);
                        if (!nb) { closed = 1; break; }
                        c->rx = nb;
                        c->rx_cap = nc;
                    }
                    ssize_t r = recv(c->fd, c->rx + c->rx_len, c->rx_cap - c->rx_len, 0);
                    if (r > 0) {
                        c->rx_len += (size_t)r;
                    } else if (r == 0) {
                        closed = 1;
                        break;
                    } else if (errno == EAGAIN || errno == EWOULDBLOCK) {
                        break;
                    } else {
                        closed = 1;
                        break;
                    }
                }

                size_t cur = 0;
                while (cur < c->rx_len) {
                    uint32_t ac = 0;
                    size_t cons = 0;
                    int pr = parse_frame(c->rx + cur, c->rx_len - cur, args, &ac, &cons);
                    if (pr == 0) break;
                    if (pr < 0) {
                        tx_cstr(c, "-ERR protocol error\r\n");
                        c->close_after_tx = 1;
                        cur = c->rx_len;
                        break;
                    }
                    dispatch(c, args, ac);
                    cur += cons;
                    if (c->close_after_tx || g_stop) break;
                }
                if (cur > 0) {
                    size_t rem = c->rx_len - cur;
                    if (rem > 0) memmove(c->rx, c->rx + cur, rem);
                    c->rx_len = rem;
                }
            }

            if (c->tx_len > c->tx_off) {
                int fl = flush_tx(c);
                if (fl < 0) closed = 1;
                else if (fl == 0) {
                    struct epoll_event cev;
                    cev.events = EPOLLIN | EPOLLOUT;
                    cev.data.ptr = c;
                    epoll_ctl(ep, EPOLL_CTL_MOD, c->fd, &cev);
                } else {
                    struct epoll_event cev;
                    cev.events = EPOLLIN;
                    cev.data.ptr = c;
                    epoll_ctl(ep, EPOLL_CTL_MOD, c->fd, &cev);
                }
            }

            if (closed || (c->close_after_tx && c->tx_off == c->tx_len)) {
                conn_close(ep, c);
            }
        }
    }

    close(ep);
    close(lfd);
    return 0;
}
`;

export function buildReferenceRespServer({ workDir, clangBin = DEFAULT_CLANG_BIN } = {}) {
  const dir = workDir || fs.mkdtempSync(path.join(os.tmpdir(), 'noble-ref-resp-'));
  const srcPath = path.join(dir, 'ref_resp_server.c');
  const binPath = path.join(dir, 'ref_resp_server');
  fs.writeFileSync(srcPath, REF_LINUX_RESP_SERVER_C, 'utf8');

  const t0 = process.hrtime.bigint();
  const env = { ...process.env, NIX_ENFORCE_NO_NATIVE: '0' };
  const res = spawnSync(
    clangBin,
    ['-std=c11', '-O3', '-march=native', '-Wall', '-Wextra', '-Werror', srcPath, '-o', binPath],
    { env, encoding: 'utf8' },
  );
  const compileMs = Number(process.hrtime.bigint() - t0) / 1e6;
  if (res.status !== 0) {
    throw new Error(
      `Failed to compile reference C RESP server (${clangBin}):\n${res.stdout}\n${res.stderr}`,
    );
  }
  const st = fs.statSync(binPath);
  return {
    workDir: dir,
    srcPath,
    binPath,
    binaryBytes: st.size,
    compileMs: Number(compileMs.toFixed(2)),
    clangBin,
  };
}

export async function startReferenceRespServer({
  host = '127.0.0.1',
  port = 0,
  binPath,
  clangBin = DEFAULT_CLANG_BIN,
} = {}) {
  let built = null;
  let actualBin = binPath;
  if (!actualBin) {
    built = buildReferenceRespServer({ clangBin });
    actualBin = built.binPath;
  }
  const binaryBytes = fs.statSync(actualBin).size;

  const tSpawn = process.hrtime.bigint();
  const proc = spawn(actualBin, ['--host', host, '--port', String(port)], {
    stdio: ['ignore', 'pipe', 'pipe'],
  });

  let stderrBuf = '';
  proc.stderr.on('data', (d) => {
    stderrBuf += d.toString('utf8');
  });

  const boundPort = await new Promise((resolve, reject) => {
    let stdoutBuf = '';
    const timer = setTimeout(() => {
      proc.kill('SIGKILL');
      reject(new Error(`Timed out waiting for ref server READY line. stderr=${stderrBuf}`));
    }, 5000);

    proc.once('exit', (code, sig) => {
      clearTimeout(timer);
      reject(new Error(`Ref server exited early (code=${code}, sig=${sig}): ${stderrBuf}`));
    });
    proc.stdout.on('data', (d) => {
      stdoutBuf += d.toString('utf8');
      const m = stdoutBuf.match(/READY host=\S+ port=(\d+)/);
      if (m) {
        clearTimeout(timer);
        resolve(Number.parseInt(m[1], 10));
      }
    });
  });

  // Measure cold-start-to-first-PONG over live TCP!
  const probe = await RespClient.connect(host, boundPort, 3000);
  const pong = await probe.command('PING');
  assert.deepEqual(pong, { type: 'simple', value: 'PONG' });
  const coldStartToFirstPongMs = Number(process.hrtime.bigint() - tSpawn) / 1e6;
  probe.close();

  const stop = async () => {
    if (proc.exitCode === null) {
      try {
        const sc = await RespClient.connect(host, boundPort, 1000);
        await sc.command('SHUTDOWN').catch(() => {});
        sc.close();
      } catch {
        // Fallback to SIGTERM below
      }
      await new Promise((resolve) => {
        if (proc.exitCode !== null) return resolve();
        const t = setTimeout(() => {
          proc.kill('SIGKILL');
          resolve();
        }, 1500);
        proc.once('exit', () => {
          clearTimeout(t);
          resolve();
        });
      });
    }
    if (built?.workDir) {
      fs.rmSync(built.workDir, { recursive: true, force: true });
    }
  };

  return {
    proc,
    host,
    port: boundPort,
    binaryBytes,
    compileMs: built ? built.compileMs : 0,
    coldStartToFirstPongMs: Number(coldStartToFirstPongMs.toFixed(3)),
    stop,
  };
}

export async function runSelfTest() {
  const ref = await startReferenceRespServer({ host: '127.0.0.1', port: 0 });
  try {
    const conformance = await runRespConformance({ host: ref.host, port: ref.port });
    const benchmark = await runRespBenchmark({ host: ref.host, port: ref.port });
    return {
      ok: true,
      mode: 'self-test',
      ref_server: {
        host: ref.host,
        port: ref.port,
        binary_bytes: ref.binaryBytes,
        compile_ms: ref.compileMs,
        cold_start_to_first_pong_ms: ref.coldStartToFirstPongMs,
      },
      conformance,
      benchmark,
    };
  } finally {
    await ref.stop();
  }
}

/* ============================================================================
 * CLI Entrypoint
 * ============================================================================ */

function parseArgs(argv) {
  const opts = {
    host: '127.0.0.1',
    port: null,
    expectNoble: false,
    benchmarkRef: false,
    startRefServer: false,
    selfTest: false,
    conformanceOnly: false,
    benchOnly: false,
    json: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--host') opts.host = argv[++i];
    else if (a === '--port') opts.port = Number.parseInt(argv[++i], 10);
    else if (a === '--expect-noble') opts.expectNoble = true;
    else if (a === '--benchmark-ref') opts.benchmarkRef = true;
    else if (a === '--start-ref-server') opts.startRefServer = true;
    else if (a === '--self-test') opts.selfTest = true;
    else if (a === '--conformance-only') opts.conformanceOnly = true;
    else if (a === '--bench-only') opts.benchOnly = true;
    else if (a === '--json') opts.json = true;
    else throw new Error(`Unknown argument: ${a}`);
  }
  return opts;
}

function formatSummary(label, conf, bench, meta = null) {
  const lines = [`=== ${label} ===`];
  if (meta) {
    lines.push(
      `  binary_bytes=${meta.binary_bytes}  cold_start_to_first_pong=${meta.cold_start_to_first_pong_ms} ms`,
    );
  }
  if (conf) {
    lines.push(`  conformance: ${conf.passed}/${conf.total} PASS`);
    if (conf.info?.verified_kernel) {
      lines.push(
        `  noble_k1: kernel=${conf.info.verified_kernel} calls=${conf.info.k1_calls} ctrl_bytes=${conf.info.k1_ctrl_bytes}`,
      );
    }
  }
  if (bench) {
    lines.push(
      `  single PING: p50=${bench.ping_single.p50_us}us p95=${bench.ping_single.p95_us}us p99=${bench.ping_single.p99_us}us (${bench.ping_single.ops_per_sec} ops/s)`,
    );
    lines.push(
      `  single SET : p50=${bench.set_single.p50_us}us p95=${bench.set_single.p95_us}us p99=${bench.set_single.p99_us}us (${bench.set_single.ops_per_sec} ops/s)`,
    );
    lines.push(
      `  single GET : p50=${bench.get_single.p50_us}us p95=${bench.get_single.p95_us}us p99=${bench.get_single.p99_us}us (${bench.get_single.ops_per_sec} ops/s)`,
    );
    lines.push(
      `  pipe P=16  : SET=${bench.set_pipe16.ops_per_sec} req/s | GET=${bench.get_pipe16.ops_per_sec} req/s (${bench.set_pipe16.total_cmds} cmds)`,
    );
    lines.push(
      `  pipe P=64  : SET=${bench.set_pipe64.ops_per_sec} req/s | GET=${bench.get_pipe64.ops_per_sec} req/s (${bench.set_pipe64.total_cmds} cmds)`,
    );
  }
  return lines.join('\n');
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));

  if (opts.startRefServer) {
    const port = opts.port ?? 6380;
    const ref = await startReferenceRespServer({ host: opts.host, port });
    console.log(
      JSON.stringify({
        ok: true,
        event: 'REF_SERVER_READY',
        host: ref.host,
        port: ref.port,
        binary_bytes: ref.binaryBytes,
        compile_ms: ref.compileMs,
        cold_start_to_first_pong_ms: ref.coldStartToFirstPongMs,
      }),
    );
    const cleanup = async () => {
      await ref.stop();
      process.exit(0);
    };
    process.on('SIGINT', cleanup);
    process.on('SIGTERM', cleanup);
    await new Promise((resolve) => ref.proc.once('exit', resolve));
    await ref.stop();
    return;
  }

  if (opts.selfTest) {
    const result = await runSelfTest();
    if (opts.json) {
      console.log(JSON.stringify(result, null, 2));
    } else {
      console.log(
        formatSummary(
          'GPU-HW-53B Self-Test (Native Linux C Reference RESP2 Server)',
          result.conformance,
          result.benchmark,
          result.ref_server,
        ),
      );
      console.log('SELF_TEST: 100% PASS');
    }
    return;
  }

  if (!opts.port) {
    console.error(
      'Usage: bench-resp-e2e.mjs --host 127.0.0.1 --port <P> [--expect-noble] [--benchmark-ref] | --start-ref-server | --self-test',
    );
    process.exit(2);
  }

  const targetResult = { host: opts.host, port: opts.port };
  if (!opts.benchOnly) {
    targetResult.conformance = await runRespConformance({
      host: opts.host,
      port: opts.port,
      expectNoble: opts.expectNoble,
    });
  }
  if (!opts.conformanceOnly) {
    targetResult.benchmark = await runRespBenchmark({
      host: opts.host,
      port: opts.port,
    });
  }

  const report = { ok: true, target: targetResult };
  if (opts.benchmarkRef) {
    const ref = await startReferenceRespServer({ host: '127.0.0.1', port: 0 });
    try {
      const refConf = opts.benchOnly
        ? null
        : await runRespConformance({ host: ref.host, port: ref.port });
      const refBench = opts.conformanceOnly
        ? null
        : await runRespBenchmark({ host: ref.host, port: ref.port });
      report.reference_linux_c = {
        binary_bytes: ref.binaryBytes,
        compile_ms: ref.compileMs,
        cold_start_to_first_pong_ms: ref.coldStartToFirstPongMs,
        conformance: refConf,
        benchmark: refBench,
      };
    } finally {
      await ref.stop();
    }
  }

  if (opts.json) {
    console.log(JSON.stringify(report, null, 2));
  } else {
    console.log(
      formatSummary(
        `Target RESP2 Server (${opts.host}:${opts.port})`,
        targetResult.conformance,
        targetResult.benchmark,
      ),
    );
    if (report.reference_linux_c) {
      console.log(
        formatSummary(
          'Reference Native Linux C RESP2 Server (clang -O3 -march=native)',
          report.reference_linux_c.conformance,
          report.reference_linux_c.benchmark,
          report.reference_linux_c,
        ),
      );
    }
  }
}

if (process.argv[1] && path.resolve(process.argv[1]) === path.resolve(__filename)) {
  main().catch((err) => {
    console.error(err?.stack || String(err));
    process.exit(1);
  });
}
