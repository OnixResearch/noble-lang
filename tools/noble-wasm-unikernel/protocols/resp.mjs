/**
 * Optional RESP2 Protocol Plugin (`protocols/resp.mjs`)
 *
 * Built purely on top of the protocol-agnostic `NobleUnikernel` SDK (`vm.connect(port)`).
 * Zero external or Node-only dependencies — works identically in any browser and in Bun!
 */

import { concatBytes, toBytes } from '../noble-vm.mjs';

const textEncoder = new TextEncoder();
const textDecoder = new TextDecoder();

/* =========================================================================
 * Binary-Safe RESP2 Wire Encoder & Incremental Decoder
 * ========================================================================= */

export function encodeRespCommand(...args) {
  const parts = [textEncoder.encode(`*${args.length}\r\n`)];
  for (const arg of args) {
    const buf = toBytes(arg);
    parts.push(textEncoder.encode(`$${buf.length}\r\n`), buf, textEncoder.encode('\r\n'));
  }
  return concatBytes(parts);
}

function findCrlf(buf, offset) {
  for (let i = offset; i + 1 < buf.length; i++) {
    if (buf[i] === 0x0d && buf[i + 1] === 0x0a) return i;
  }
  return -1;
}

export function decodeRespReply(buf, offset = 0) {
  if (offset >= buf.length) return null;
  const prefix = buf[offset];
  const cr = findCrlf(buf, offset + 1);
  if (cr === -1) return null;

  if (prefix === 0x2b /* '+' */) {
    return {
      value: { type: 'simple', value: textDecoder.decode(buf.subarray(offset + 1, cr)) },
      nextOffset: cr + 2,
    };
  }
  if (prefix === 0x2d /* '-' */) {
    return {
      value: { type: 'error', value: textDecoder.decode(buf.subarray(offset + 1, cr)) },
      nextOffset: cr + 2,
    };
  }
  if (prefix === 0x3a /* ':' */) {
    const num = Number.parseInt(textDecoder.decode(buf.subarray(offset + 1, cr)), 10);
    return {
      value: { type: 'integer', value: num },
      nextOffset: cr + 2,
    };
  }
  if (prefix === 0x24 /* '$' */) {
    const len = Number.parseInt(textDecoder.decode(buf.subarray(offset + 1, cr)), 10);
    if (len < 0) {
      return { value: { type: 'bulk', value: null }, nextOffset: cr + 2 };
    }
    const start = cr + 2;
    const end = start + len;
    if (end + 2 > buf.length) return null;
    if (buf[end] !== 0x0d || buf[end + 1] !== 0x0a) {
      throw new Error(`RESP2 framing error: missing CRLF after $${len} bulk payload`);
    }
    return {
      value: { type: 'bulk', value: buf.slice(start, end) },
      nextOffset: end + 2,
    };
  }
  if (prefix === 0x2a /* '*' */) {
    const count = Number.parseInt(textDecoder.decode(buf.subarray(offset + 1, cr)), 10);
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
  throw new Error(`Unknown RESP2 reply prefix byte 0x${prefix.toString(16)} at offset ${offset}`);
}

export function formatRespReply(reply) {
  if (!reply) return '(nil)';
  if (reply.type === 'simple') return `+${reply.value}`;
  if (reply.type === 'error') return `-${reply.value}`;
  if (reply.type === 'integer') return `(integer) ${reply.value}`;
  if (reply.type === 'bulk') {
    if (reply.value === null) return '(nil)';
    return JSON.stringify(textDecoder.decode(reply.value));
  }
  if (reply.type === 'array') {
    if (reply.value === null) return '(nil array)';
    return reply.value.map((item, i) => `${i + 1}) ${formatRespReply(item)}`).join('\n');
  }
  return String(reply);
}

export function parseRespCliLine(line) {
  const args = [];
  let cur = '';
  let inQuote = null;
  let hasToken = false;
  for (let i = 0; i < line.length; i++) {
    const ch = line[i];
    if (inQuote) {
      if (ch === '\\' && i + 1 < line.length) {
        const nxt = line[++i];
        cur += nxt === 'n' ? '\n' : nxt === 'r' ? '\r' : nxt === 't' ? '\t' : nxt;
      } else if (ch === inQuote) {
        inQuote = null;
      } else {
        cur += ch;
      }
    } else if (ch === '"' || ch === "'") {
      inQuote = ch;
      hasToken = true;
    } else if (ch === ' ' || ch === '\t') {
      if (hasToken) {
        args.push(cur);
        cur = '';
        hasToken = false;
      }
    } else {
      cur += ch;
      hasToken = true;
    }
  }
  if (hasToken) args.push(cur);
  return args;
}

function bytesEqual(a, b) {
  if (!a || !b || a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function parseInfoFields(text) {
  const map = {};
  for (const rawLine of text.split(/\r?\n/)) {
    const line = rawLine.trim();
    if (!line || line.startsWith('#')) continue;
    const colon = line.indexOf(':');
    if (colon > 0) map[line.slice(0, colon)] = line.slice(colon + 1);
  }
  return map;
}

/* =========================================================================
 * RESP2 Client Over Generic `VirtualTcpSocket`
 * ========================================================================= */

export class RespProtocolClient {
  constructor(socket) {
    this.socket = socket;
    this._rxBuf = new Uint8Array(0);
    this._rxOffset = 0;
    this._ready = [];
    this._waiters = [];
    this._lastRawRx = new Uint8Array(0);

    socket.onData((chunk) => this._onChunk(chunk));
    socket.onClose(() => {
      for (const w of this._waiters.splice(0)) {
        w.reject(new Error('Virtual TCP socket closed before RESP2 reply arrived'));
      }
    });
  }

  static async connect(vm, port = 6379) {
    const sock = await vm.connect(port);
    return new RespProtocolClient(sock);
  }

  _onChunk(chunk) {
    this._lastRawRx = chunk;
    if (this._rxOffset === this._rxBuf.length) {
      this._rxBuf = chunk;
      this._rxOffset = 0;
    } else {
      const rem = this._rxOffset > 0 ? this._rxBuf.subarray(this._rxOffset) : this._rxBuf;
      this._rxBuf = concatBytes([rem, chunk]);
      this._rxOffset = 0;
    }

    while (this._rxOffset < this._rxBuf.length) {
      const dec = decodeRespReply(this._rxBuf, this._rxOffset);
      if (!dec) break;
      this._rxOffset = dec.nextOffset;
      if (this._waiters.length > 0) {
        const w = this._waiters.shift();
        w.resolve(dec.value);
      } else {
        this._ready.push(dec.value);
      }
    }

    if (this._rxOffset === this._rxBuf.length) {
      this._rxBuf = new Uint8Array(0);
      this._rxOffset = 0;
    } else if (this._rxOffset > 32768) {
      this._rxBuf = this._rxBuf.slice(this._rxOffset);
      this._rxOffset = 0;
    }
  }

  nextReply(timeoutMs = 5000) {
    if (this._ready.length > 0) {
      return Promise.resolve(this._ready.shift());
    }
    if (this.socket.closed) {
      return Promise.reject(new Error('Virtual TCP socket already closed'));
    }
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => {
        const idx = this._waiters.indexOf(entry);
        if (idx >= 0) this._waiters.splice(idx, 1);
        reject(new Error(`Timed out waiting for RESP2 reply after ${timeoutMs}ms`));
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
      this._waiters.push(entry);
    });
  }

  async sendRaw(wireBytes, expectReplies = 1, timeoutMs = 5000) {
    const bytes = toBytes(wireBytes);
    const promises = [];
    for (let i = 0; i < expectReplies; i++) {
      promises.push(this.nextReply(timeoutMs));
    }
    this.socket.send(bytes);
    return expectReplies === 1 ? await promises[0] : await Promise.all(promises);
  }

  async command(...args) {
    const wire = encodeRespCommand(...args);
    return await this.sendRaw(wire, 1);
  }

  async commandWithMeta(...args) {
    const wire = encodeRespCommand(...args);
    const t0 = performance.now();
    const reply = await this.sendRaw(wire, 1);
    const rttUs = Number(((performance.now() - t0) * 1000).toFixed(2));
    return {
      reply,
      wireTx: wire,
      wireRx: this._lastRawRx,
      rttUs,
    };
  }

  async pipeline(cmdList, timeoutMs = 15000) {
    const encoded = concatBytes(
      cmdList.map((c) => (c instanceof Uint8Array ? c : encodeRespCommand(...c))),
    );
    return await this.sendRaw(encoded, cmdList.length, timeoutMs);
  }

  async waitClose(timeoutMs = 2000) {
    await this.socket.waitClose(timeoutMs);
  }

  async close() {
    await this.socket.close();
  }
}

/* =========================================================================
 * Full 13/13 Live RESP2 Conformance Suite over Real Virtual Ethernet/TCP
 * ========================================================================= */

function check(cond, msg) {
  if (!cond) throw new Error(msg);
}

export async function runRespConformance(vm, { port = 6379 } = {}) {
  const checks = [];
  const record = (name, detail) => checks.push({ name, ok: true, detail });
  const t0 = performance.now();

  const client = await RespProtocolClient.connect(vm, port);
  let infoFields = {};

  try {
    // 1. PING
    const rPing = await client.command('PING');
    check(rPing.type === 'simple' && rPing.value === 'PONG', `Expected +PONG, got ${formatRespReply(rPing)}`);
    record('ping_basic', '+PONG');

    // 2. PING "hello noble"
    const rPingMsg = await client.command('PING', 'hello noble');
    check(
      rPingMsg.type === 'bulk' && textDecoder.decode(rPingMsg.value) === 'hello noble',
      `Expected bulk "hello noble"`,
    );
    record('ping_message', 'hello noble');

    // 3. ECHO binary with embedded NUL byte
    const binEcho = new Uint8Array([0x62, 0x69, 0x6e, 0x61, 0x72, 0x79, 0x00, 0x64, 0x61, 0x74, 0x61]);
    const rEcho = await client.command('ECHO', binEcho);
    check(rEcho.type === 'bulk' && bytesEqual(rEcho.value, binEcho), 'Binary NUL ECHO mismatch');
    record('echo_binary_nul', `${binEcho.length}B exact`);

    // 4. SET / GET / overwrite / missing key
    const rSet1 = await client.command('SET', 'hw55:small', 'alpha');
    check(rSet1.type === 'simple' && rSet1.value === 'OK', 'SET alpha failed');
    const rGet1 = await client.command('GET', 'hw55:small');
    check(rGet1.type === 'bulk' && textDecoder.decode(rGet1.value) === 'alpha', 'GET alpha mismatch');

    const rSet2 = await client.command('SET', 'hw55:small', 'beta_overwritten_value');
    check(rSet2.type === 'simple' && rSet2.value === 'OK', 'SET overwrite failed');
    const rGet2 = await client.command('GET', 'hw55:small');
    check(
      rGet2.type === 'bulk' && textDecoder.decode(rGet2.value) === 'beta_overwritten_value',
      'GET overwritten mismatch',
    );
    const rMiss = await client.command('GET', 'hw55:does_not_exist');
    check(rMiss.type === 'bulk' && rMiss.value === null, 'Missing key should return nil');
    record('set_get_overwrite_missing', 'exact');

    // 5. SET / GET 4 KB binary bulk value (multi-segment Ethernet/TCP, 0x00..0xFF)
    const bulk4k = new Uint8Array(4096);
    for (let i = 0; i < bulk4k.length; i++) bulk4k[i] = i & 0xff;
    const rSet4k = await client.command('SET', 'hw55:bin4k', bulk4k);
    check(rSet4k.type === 'simple' && rSet4k.value === 'OK', 'SET 4KB binary failed');
    const rGet4k = await client.command('GET', 'hw55:bin4k');
    check(rGet4k.type === 'bulk' && bytesEqual(rGet4k.value, bulk4k), 'GET 4KB binary mismatch');
    record('set_get_4kb_binary', '4096B bit-exact');

    // 6. MGET (mixed hits & misses)
    const rMget = await client.command(
      'MGET',
      'hw55:small',
      'hw55:missing_1',
      'hw55:bin4k',
      'hw55:missing_2',
    );
    check(rMget.type === 'array' && rMget.value.length === 4, 'MGET array len mismatch');
    check(textDecoder.decode(rMget.value[0].value) === 'beta_overwritten_value', 'MGET[0] mismatch');
    check(rMget.value[1].value === null, 'MGET[1] should be nil');
    check(bytesEqual(rMget.value[2].value, bulk4k), 'MGET[2] 4KB mismatch');
    check(rMget.value[3].value === null, 'MGET[3] should be nil');
    record('mget_mixed', '2 hits + 2 nils');

    // 7. DEL (multi-key + duplicate + missing) + DBSIZE
    const rDbBefore = await client.command('DBSIZE');
    check(rDbBefore.type === 'integer' && rDbBefore.value >= 2, `DBSIZE >= 2 failed (${rDbBefore.value})`);
    const rDel = await client.command('DEL', 'hw55:small', 'hw55:missing_1', 'hw55:small');
    check(rDel.type === 'integer' && rDel.value === 1, `DEL expected 1, got ${rDel.value}`);
    const rGetDel = await client.command('GET', 'hw55:small');
    check(rGetDel.type === 'bulk' && rGetDel.value === null, 'GET after DEL should be nil');
    const rDbAfter = await client.command('DBSIZE');
    check(
      rDbAfter.type === 'integer' && rDbAfter.value === rDbBefore.value - 1,
      `DBSIZE decrement mismatch`,
    );
    record('del_and_dbsize', `DBSIZE ${rDbBefore.value} -> ${rDbAfter.value}`);

    // 8. Unknown command -> -ERR
    const rUnk = await client.command('NOBLE_UNKNOWN_CMD_XYZ');
    check(rUnk.type === 'error' && rUnk.value.startsWith('ERR'), 'Unknown command must return -ERR');
    record('unknown_command_err', `-${rUnk.value}`);

    // 9. Inline PING\r\n
    const rInline = await client.sendRaw(textEncoder.encode('PING\r\n'), 1);
    check(rInline.type === 'simple' && rInline.value === 'PONG', 'Inline PING failed');
    record('inline_ping', '+PONG');

    // 10. 1-byte trickle framing across 36 individual Ethernet/TCP frames
    const trickleWire = textEncoder.encode('*3\r\n$3\r\nSET\r\n$7\r\ntrickle\r\n$4\r\npass\r\n');
    const tricklePromise = client.nextReply(5000);
    for (let i = 0; i < trickleWire.length; i++) {
      client.socket.send(trickleWire.subarray(i, i + 1));
    }
    const rTrickleSet = await tricklePromise;
    check(rTrickleSet.type === 'simple' && rTrickleSet.value === 'OK', 'Trickle SET failed');
    const rTrickleGet = await client.command('GET', 'trickle');
    check(
      rTrickleGet.type === 'bulk' && textDecoder.decode(rTrickleGet.value) === 'pass',
      'Trickle GET mismatch',
    );
    record('trickle_1byte_framing', `${trickleWire.length} single-byte Ethernet frames -> pass`);

    // 11. Pipelined batch: 1,000 SET + 1,000 GET + cleanup DEL
    const setBatch = [];
    const getBatch = [];
    for (let i = 0; i < 1000; i++) {
      setBatch.push(['SET', `pipe:k:${i}`, `pipe:v:${i}`]);
      getBatch.push(['GET', `pipe:k:${i}`]);
    }
    const setReplies = await client.pipeline(setBatch);
    check(setReplies.length === 1000, 'Expected 1000 SET replies');
    for (let i = 0; i < 1000; i++) {
      check(setReplies[i].type === 'simple' && setReplies[i].value === 'OK', `SET #${i} failed`);
    }
    const getReplies = await client.pipeline(getBatch);
    check(getReplies.length === 1000, 'Expected 1000 GET replies');
    for (let i = 0; i < 1000; i++) {
      check(
        getReplies[i].type === 'bulk' && textDecoder.decode(getReplies[i].value) === `pipe:v:${i}`,
        `GET #${i} mismatch`,
      );
    }
    const delBatch = [];
    for (let i = 0; i < 1000; i += 50) {
      const cmd = ['DEL'];
      for (let j = i; j < i + 50; j++) cmd.push(`pipe:k:${j}`);
      delBatch.push(cmd);
    }
    delBatch.push(['DEL', 'hw55:bin4k', 'trickle']);
    const delReplies = await client.pipeline(delBatch);
    let cleaned = 0;
    for (const r of delReplies) cleaned += r.value;
    check(cleaned === 1002, `Expected 1002 cleaned keys, got ${cleaned}`);
    record('pipeline_1000_set_get', '1000 SET + 1000 GET 100% parity');

    // 12. INFO telemetry verification (K1 SIMD128 live execution + 0 precondition rejects)
    const rInfo = await client.command('INFO');
    check(rInfo.type === 'bulk' && rInfo.value !== null, 'INFO failed');
    infoFields = parseInfoFields(textDecoder.decode(rInfo.value));
    const k1Calls = Number(infoFields.k1_calls || 0);
    const k1Ctrl = Number(infoFields.k1_ctrl_bytes || 0);
    const k1PrecondRejects = Number(infoFields.k1_precond_rejects || 0);
    check(k1Calls > 0, `Expected k1_calls > 0, got ${k1Calls}`);
    check(k1Ctrl > 0, `Expected k1_ctrl_bytes > 0, got ${k1Ctrl}`);
    check(k1PrecondRejects === 0, `Expected k1_precond_rejects == 0, got ${k1PrecondRejects}`);
    record('info_noble_verified_k1', `k1_calls=${k1Calls} k1_ctrl_bytes=${k1Ctrl} rejects=0`);
  } finally {
    await client.close();
  }

  // 13. QUIT on a fresh virtual TCP connection
  const qClient = await RespProtocolClient.connect(vm, port);
  try {
    const rQuit = await qClient.command('QUIT');
    check(rQuit.type === 'simple' && rQuit.value === 'OK', 'QUIT expected +OK');
    await qClient.waitClose(2000);
    record('quit_clean_close', '+OK & guest FIN+ACK closed');
  } finally {
    await qClient.close();
  }

  const elapsedMs = Number((performance.now() - t0).toFixed(2));
  return {
    ok: true,
    passed: checks.length,
    total: checks.length,
    elapsedMs,
    info: infoFields,
    checks,
  };
}

/* =========================================================================
 * Live Single-Op Latency & Pipelined P=64 Throughput Benchmark
 * ========================================================================= */

function percentile(sorted, p) {
  if (sorted.length === 0) return 0;
  const idx = Math.min(sorted.length - 1, Math.max(0, Math.floor((p / 100) * (sorted.length - 1))));
  return sorted[idx];
}

function summarizeUs(samplesUs, elapsedSec) {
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
    ops_per_sec: Number((sorted.length / Math.max(elapsedSec, 1e-9)).toFixed(1)),
  };
}

export async function runRespBenchmark(
  vm,
  { port = 6379, singleOps = 500, pipelineDepth = 64, pipelineBatches = 100 } = {},
) {
  // Pause verbose frame-log inspection during tight microbenchmark so we measure true WASM NIC+TCP+RESP speed
  const prevCapture = vm.opts.captureFrames;
  const prevOnFrame = vm.opts.onFrame;
  vm.opts.captureFrames = false;
  vm.opts.onFrame = null;

  const client = await RespProtocolClient.connect(vm, port);
  try {
    // Warmup
    for (let i = 0; i < 64; i++) {
      const r = await client.command('PING');
      check(r.value === 'PONG', 'Warmup PING failed');
    }

    // 1. Single-op PING round-trip latency over full virtual Ethernet/IPv4/TCP
    const pingWire = encodeRespCommand('PING');
    const pingSamples = [];
    const tPing0 = performance.now();
    for (let i = 0; i < singleOps; i++) {
      const s0 = performance.now();
      const r = await client.sendRaw(pingWire, 1);
      const s1 = performance.now();
      check(r.value === 'PONG', 'Bench PING failed');
      pingSamples.push((s1 - s0) * 1000);
    }
    const pingSec = (performance.now() - tPing0) / 1000;
    const singlePing = summarizeUs(pingSamples, pingSec);

    // 2. Single-op SET/GET round-trip latency
    const setGetSamples = [];
    const tSg0 = performance.now();
    for (let i = 0; i < singleOps; i++) {
      const key = `bench:k:${i & 63}`;
      const val = `val_${i}`;
      const s0 = performance.now();
      const rs = await client.command('SET', key, val);
      const rg = await client.command('GET', key);
      const s1 = performance.now();
      check(rs.value === 'OK' && textDecoder.decode(rg.value) === val, 'Bench SET/GET failed');
      setGetSamples.push(((s1 - s0) * 1000) / 2);
    }
    const sgSec = (performance.now() - tSg0) / 1000;
    const singleSetGet = summarizeUs(setGetSamples, sgSec);
    singleSetGet.ops = singleOps * 2;
    singleSetGet.ops_per_sec = Number(((singleOps * 2) / Math.max(sgSec, 1e-9)).toFixed(1));

    // 3. Pipelined P=64 throughput (mix of SET + GET)
    const pipeCmds = [];
    for (let i = 0; i < pipelineDepth; i++) {
      if ((i & 1) === 0) {
        pipeCmds.push(encodeRespCommand('SET', `p64:k:${i}`, `p64:v:${i}`));
      } else {
        pipeCmds.push(encodeRespCommand('GET', `p64:k:${i - 1}`));
      }
    }
    const pipeWire = concatBytes(pipeCmds);
    const batchLatenciesUs = [];
    const tPipe0 = performance.now();
    for (let b = 0; b < pipelineBatches; b++) {
      const b0 = performance.now();
      const replies = await client.sendRaw(pipeWire, pipelineDepth);
      const b1 = performance.now();
      check(replies.length === pipelineDepth, 'Pipeline reply count mismatch');
      batchLatenciesUs.push((b1 - b0) * 1000);
    }
    const pipeSec = (performance.now() - tPipe0) / 1000;
    const totalCmds = pipelineDepth * pipelineBatches;
    const sortedBatch = [...batchLatenciesUs].sort((a, b) => a - b);

    return {
      single_ping: singlePing,
      single_set_get: singleSetGet,
      pipeline_p64: {
        depth: pipelineDepth,
        batches: pipelineBatches,
        total_cmds: totalCmds,
        elapsed_ms: Number((pipeSec * 1000).toFixed(2)),
        req_per_sec: Number((totalCmds / Math.max(pipeSec, 1e-9)).toFixed(1)),
        batch_p50_us: Number(percentile(sortedBatch, 50).toFixed(2)),
        batch_p95_us: Number(percentile(sortedBatch, 95).toFixed(2)),
        per_cmd_us: Number(((pipeSec * 1e6) / totalCmds).toFixed(2)),
      },
      stats_after: vm.getStats(),
    };
  } finally {
    await client.close();
    vm.opts.captureFrames = prevCapture;
    vm.opts.onFrame = prevOnFrame;
  }
}
