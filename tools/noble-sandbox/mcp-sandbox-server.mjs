#!/usr/bin/env bun
/**
 * GOAT Track 5: Production `4 ms` AI Agent Sandbox MCP/HTTP Server
 * (`tools/noble-sandbox/mcp-sandbox-server.mjs`)
 *
 * Zero external dependencies. Runs natively on Bun 1.3+.
 *
 * Protocols:
 *   - MCP (Model Context Protocol, JSON-RPC 2.0) over BOTH:
 *       1. stdio (`--stdio`) — newline-delimited JSON-RPC 2.0 on stdin/stdout
 *       2. HTTP  (`POST /mcp`) — Streamable HTTP JSON-RPC 2.0 endpoint
 *   - REST API over HTTP (`--http [--host 127.0.0.1] [--port 8092]`):
 *       - `GET  /v1/health` — server & verified microVM readiness
 *       - `POST /v1/run`    — spawn a fresh ~4 ms hardware-W^X 0-C11 Cloud Hypervisor 54.0 microVM
 *       - `POST /v1/bench`  — run N consecutive fresh Cloud Hypervisor cold boots (min/p50/p95/max ms)
 *       - `GET  /v1/bench`  — convenience GET benchmark (`?iterations=3`)
 *       - `POST /mcp`       — MCP JSON-RPC 2.0 endpoint
 *
 * MCP Tools exposed by `tools/list` & executed live by `tools/call`:
 *   1. `noble_sandbox_run`    — boots a fresh ~4 ms 0-C11 Pure Noble microVM in Cloud Hypervisor 54.0
 *   2. `noble_sandbox_bench`  — benchmarks N fresh Cloud Hypervisor 54.0 cold boots (min/p50/p95 ms)
 *   3. `noble_os_verify_http` — routes an HTTP/1.1 request through native W^X compiled `os_http1_router.nssa`
 */

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

import {
  REPO_ROOT,
  buildPureNobleOsImage,
  resolveCloudHypervisorBin,
  resolveNobleLowerBin,
  runSyncCmd,
  spawnSandbox,
} from './noble-sandbox.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

export const SERVER_NAME = 'noble-sandbox-mcp';
export const SERVER_VERSION = '1.0.0';
export const MCP_PROTOCOL_VERSION = '2024-11-05';
export const HTTP_ROUTER_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_http1_router.nssa');

const ROUTE_NAMES = Object.freeze({
  0: 'NONE',
  1: 'HEALTH',
  2: 'KV_GET',
  3: 'KV_PUT',
  4: 'EXEC_POST',
});

export const MCP_TOOLS = Object.freeze([
  {
    name: 'noble_sandbox_run',
    description:
      'Boot a fresh ~4 ms hardware-W^X 0-C11 Pure Noble microVM in Cloud Hypervisor 54.0, execute shell commands, and return transcript, boot_ms, and rc.',
    inputSchema: {
      type: 'object',
      properties: {
        commands: {
          type: 'array',
          items: { type: 'string' },
          description:
            'Commands to run inside the isolated microVM (shutdown is appended automatically if omitted).',
        },
        mode: {
          type: 'string',
          enum: ['nos3', 'nos7'],
          default: 'nos3',
          description: 'Pure Noble OS image mode (nos3 = 8 kernels, nos7 = 13 kernels + SMP).',
        },
        cpus: {
          type: 'integer',
          minimum: 1,
          maximum: 4,
          default: 1,
          description: 'Number of vCPUs for the microVM.',
        },
      },
      additionalProperties: false,
    },
  },
  {
    name: 'noble_sandbox_bench',
    description:
      'Run N consecutive fresh Cloud Hypervisor 54.0 cold boots of the 0-C11 Pure Noble microVM and return min/p50/p95/max ms latency statistics.',
    inputSchema: {
      type: 'object',
      properties: {
        iterations: {
          type: 'integer',
          minimum: 1,
          maximum: 20,
          default: 3,
          description: 'Number of fresh cold-boot microVMs to benchmark.',
        },
        commands: {
          type: 'array',
          items: { type: 'string' },
          description: 'Optional commands to run inside each benchmark microVM.',
        },
      },
      additionalProperties: false,
    },
  },
  {
    name: 'noble_os_verify_http',
    description:
      'Route a raw HTTP/1.1 ASCII request through the Lean-proved, natively compiled x86-64 W^X `os_http1_router.nssa` kernel and return status, route_id, key slice, and formatted HTTP/1.1 wire header.',
    inputSchema: {
      type: 'object',
      required: ['request'],
      properties: {
        request: {
          type: 'string',
          description:
            'Raw HTTP/1.1 request bytes (e.g. "GET /health HTTP/1.1\\r\\n" or "PUT /kv/agent1 HTTP/1.1\\r\\n").',
        },
        req_len_override: {
          type: 'integer',
          description: 'Optional explicit req_len argument (e.g. 1025 to test 413 Payload Too Large).',
        },
      },
      additionalProperties: false,
    },
  },
]);

export function computeLatencyStats(values) {
  if (!Array.isArray(values) || values.length === 0) {
    throw new Error('empty latency sample set');
  }
  const sorted = [...values].sort((a, b) => a - b);
  const n = sorted.length;
  const min = sorted[0];
  const max = sorted[n - 1];
  const p50 =
    n % 2 === 1
      ? sorted[(n - 1) >> 1]
      : Number(((sorted[n / 2 - 1] + sorted[n / 2]) / 2).toFixed(3));
  const p95Idx = Math.min(n - 1, Math.ceil(0.95 * n) - 1);
  const p95 = sorted[p95Idx];
  const mean = Number((sorted.reduce((acc, v) => acc + v, 0) / n).toFixed(3));
  return { min, p50, p95, max, mean };
}

function safeRm(targetPath) {
  if (!targetPath) return;
  try {
    fs.rmSync(targetPath, { recursive: true, force: true });
  } catch {}
}

let cachedLibc = null;
function getLibc() {
  if (!cachedLibc) {
    cachedLibc = dlopen('libc.so.6', {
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
  return cachedLibc;
}

/**
 * Compiles `kernels/os/os_http1_router.nssa` directly to native x86-64 machine code
 * via `noble-lower compile-store-world` and maps it into a single 4 KiB hardware W^X RX page
 * with `PROT_NONE`-guarded input/output buffers.
 */
function loadNativeHttpRouter(tmpRoot) {
  const nobleLower = resolveNobleLowerBin();
  const elfPath = path.join(tmpRoot, 'os_http1_router.so');
  const witnessPath = path.join(tmpRoot, 'os_http1_router.witness.json');
  const binPath = path.join(tmpRoot, 'os_http1_router.bin');

  const comp = runSyncCmd(nobleLower, [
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
  if (comp.status !== 0) {
    throw new Error(`compile-store-world failed (rc=${comp.status}): ${comp.stderr || comp.stdout}`);
  }
  const compJson = JSON.parse(comp.stdout);
  if (compJson.status !== 'ok') {
    throw new Error(`compile-store-world returned status=${compJson.status}`);
  }
  const art = compJson.artifact;
  const codeBytes = fs.readFileSync(binPath);
  if (codeBytes.length === 0 || codeBytes.length > 4096) {
    throw new Error(`os_http1_router code size ${codeBytes.length} exceeds 4096 B single RX page`);
  }

  const libc = getLibc();
  const regions = [];
  const mmapOrThrow = (len, prot) => {
    const p = libc.symbols.mmap(0, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n);
    if (p === 0xffffffffffffffffn) throw new Error(`mmap(${len}) failed`);
    regions.push({ ptr: p, len: BigInt(len) });
    return p;
  };
  const allocGuarded = (byteLen) => {
    const base = mmapOrThrow(3 * 4096, 3 /* PROT_READ|PROT_WRITE */);
    if (libc.symbols.mprotect(base, 4096n, 0) !== 0) throw new Error('mprotect lo guard failed');
    if (libc.symbols.mprotect(base + 8192n, 4096n, 0) !== 0) throw new Error('mprotect hi guard failed');
    const ptr = base + 4096n + BigInt(4096 - byteLen);
    const u8 = new Uint8Array(toArrayBuffer(Number(ptr), 0, byteLen));
    return { ptr, u8 };
  };

  const codePage = mmapOrThrow(4096, 3 /* PROT_READ|PROT_WRITE */);
  const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
  codeU8.fill(0xcc);
  codeU8.set(codeBytes, 0);
  if (libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */) !== 0) {
    throw new Error('mprotect RX failed');
  }

  const fn = new CFunction({
    ptr: Number(codePage),
    args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
    returns: FFIType.i64,
  });
  const reqBuf = allocGuarded(1024);
  const respBuf = allocGuarded(256);

  return {
    artifact: art,
    execute(requestStr, reqLenOverride = null) {
      const reqBytes = Buffer.from(String(requestStr ?? ''), 'utf8');
      reqBuf.u8.fill(0);
      respBuf.u8.fill(0);
      const copyLen = Math.min(reqBytes.length, 1024);
      reqBuf.u8.set(reqBytes.subarray(0, copyLen), 0);
      const argLen =
        reqLenOverride !== null && reqLenOverride !== undefined
          ? BigInt(reqLenOverride)
          : BigInt(reqBytes.length);

      const t0 = performance.now();
      const rawReturn = fn(reqBuf.ptr, respBuf.ptr, argLen, 0n);
      const execUs = Number(((performance.now() - t0) * 1000).toFixed(2));

      const dv = new DataView(respBuf.u8.buffer, respBuf.u8.byteOffset, respBuf.u8.byteLength);
      const statusCode = Number(dv.getBigUint64(0, true));
      const routeId = Number(dv.getBigUint64(8, true));
      const keyOff = Number(dv.getBigUint64(16, true));
      const keyLen = Number(dv.getBigUint64(24, true));
      const respWireLen = Number(dv.getBigUint64(32, true));
      const respWireHttp = Buffer.from(respBuf.u8.subarray(40, 40 + Math.min(respWireLen, 160))).toString('utf8');
      const key =
        keyLen > 0 && keyOff + keyLen <= copyLen
          ? Buffer.from(reqBuf.u8.subarray(keyOff, keyOff + keyLen)).toString('utf8')
          : '';

      return {
        status_code: statusCode,
        route_id: routeId,
        route_name: ROUTE_NAMES[routeId] || 'NONE',
        key_off: keyOff,
        key_len: keyLen,
        key,
        resp_wire_len: respWireLen,
        resp_wire_http: respWireHttp,
        raw_return: Number(rawReturn),
        exec_us: execUs,
        linked_text_len: art.linked_text_len,
        ssa_blake3: art.ssa_blake3,
        raw_linked_text_blake3: art.raw_linked_text_blake3,
      };
    },
    close() {
      for (const r of regions.splice(0)) {
        try {
          libc.symbols.munmap(r.ptr, r.len);
        } catch {}
      }
    },
  };
}

/**
 * Creates a reusable runtime holding cached Pure Noble OS ELF images and the native
 * W^X `os_http1_router_exec` kernel, plus full MCP JSON-RPC 2.0 dispatch.
 */
export function createMcpSandboxRuntime(opts = {}) {
  const runTag = `${process.pid}-${Date.now()}-${Math.random().toString(16).slice(2, 8)}`;
  const tmpRoot = opts.tmpRoot || `/tmp/noble-goat-mcp-srv-${runTag}`;
  fs.mkdirSync(tmpRoot, { recursive: true });

  const elfCache = new Map();
  let routerHandle = null;
  let closed = false;

  function ensureOsImage(mode = 'nos3') {
    const normalized = mode === 'nos7' ? 'nos7' : 'nos3';
    if (elfCache.has(normalized)) return elfCache.get(normalized);
    const outPath = path.join(tmpRoot, `pure-noble-os-${normalized}.elf`);
    const built = buildPureNobleOsImage({ mode: normalized, outPath });
    const entry = { elfPath: outPath, receipt: built.receipt };
    elfCache.set(normalized, entry);
    return entry;
  }

  function ensureHttpRouter() {
    if (!routerHandle) {
      routerHandle = loadNativeHttpRouter(tmpRoot);
    }
    return routerHandle;
  }

  function normalizeCommands(commands) {
    const list =
      Array.isArray(commands) && commands.length > 0
        ? commands.map((c) => String(c))
        : ['set mcp_k1 ok', 'get mcp_k1', 'spawn', 'step', 'hotswap', 'hotswap escalate', 'shutdown'];
    if (list[list.length - 1].trim() !== 'shutdown') {
      list.push('shutdown');
    }
    return list;
  }

  async function runSandboxTool(args = {}) {
    const mode = args.mode === 'nos7' ? 'nos7' : 'nos3';
    const cpus = Number.isInteger(args.cpus) ? Math.min(4, Math.max(1, args.cpus)) : 1;
    const cmds = normalizeCommands(args.commands);
    const img = ensureOsImage(mode);
    const res = await spawnSandbox({
      vmm: 'cloud-hypervisor',
      mode,
      cpus,
      elfPath: img.elfPath,
      commands: cmds,
      label: `mcp-chv-${mode}`,
    });
    return {
      ok: res.ok,
      vmm: 'cloud-hypervisor',
      mode,
      cpus,
      exit_code: res.exit_code,
      rc: res.exit_code,
      boot_ms: res.boot_ms,
      exec_ms: res.exec_ms,
      shutdown_ms: res.shutdown_ms,
      total_ms: res.total_ms,
      boot_rx_ok: res.boot_rx_ok,
      verified_noble_os_bytes: img.receipt.verified_noble_os_bytes,
      c_lines: img.receipt.c_lines,
      clang_invocations: img.receipt.clang_invocations,
      transcript: res.transcript,
      shutdown_banner: res.shutdown_banner,
    };
  }

  async function benchSandboxTool(args = {}) {
    const iterations = Math.min(20, Math.max(1, Number(args.iterations ?? 3) || 3));
    const cmds = normalizeCommands(
      args.commands || ['set bench_k1 ok', 'get bench_k1', 'hotswap escalate', 'shutdown'],
    );
    const img = ensureOsImage('nos3');
    const runs = [];
    for (let i = 0; i < iterations; i++) {
      const res = await spawnSandbox({
        vmm: 'cloud-hypervisor',
        mode: 'nos3',
        cpus: 1,
        elfPath: img.elfPath,
        commands: cmds,
        label: `mcp-bench-${i + 1}`,
      });
      runs.push({
        run: i + 1,
        ok: res.ok,
        exit_code: res.exit_code,
        boot_ms: res.boot_ms,
        exec_ms: res.exec_ms,
        shutdown_ms: res.shutdown_ms,
        total_ms: res.total_ms,
      });
    }
    return {
      ok: runs.every((r) => r.ok && r.exit_code === 0),
      vmm: 'cloud-hypervisor',
      mode: 'nos3',
      iterations,
      boot_ms: computeLatencyStats(runs.map((r) => r.boot_ms)),
      total_ms: computeLatencyStats(runs.map((r) => r.total_ms)),
      runs,
    };
  }

  function verifyHttpTool(args = {}) {
    if (typeof args.request !== 'string') {
      throw new Error('noble_os_verify_http requires string argument `request`');
    }
    const router = ensureHttpRouter();
    return router.execute(args.request, args.req_len_override ?? null);
  }

  function getHealth() {
    const img = ensureOsImage('nos3');
    const router = ensureHttpRouter();
    return {
      status: 'ok',
      server: SERVER_NAME,
      version: SERVER_VERSION,
      protocol: MCP_PROTOCOL_VERSION,
      vmm: 'cloud-hypervisor',
      vmm_bin_present: fs.existsSync(resolveCloudHypervisorBin()),
      kvm_present: fs.existsSync('/dev/kvm'),
      kernel_mode: 'nos3',
      c_lines: img.receipt.c_lines,
      clang_invocations: img.receipt.clang_invocations,
      verified_noble_os_bytes: img.receipt.verified_noble_os_bytes,
      http_router_text_bytes: router.artifact.linked_text_len,
      http_router_ssa_blake3: router.artifact.ssa_blake3,
      tools: MCP_TOOLS.map((t) => t.name),
    };
  }

  async function handleJsonRpcMessage(msg) {
    if (!msg || typeof msg !== 'object' || msg.jsonrpc !== '2.0' || typeof msg.method !== 'string') {
      return {
        jsonrpc: '2.0',
        id: msg && 'id' in msg ? msg.id : null,
        error: { code: -32600, message: 'Invalid Request' },
      };
    }

    const hasId = Object.prototype.hasOwnProperty.call(msg, 'id') && msg.id !== undefined;
    const id = hasId ? msg.id : null;
    const method = msg.method;
    const params = msg.params && typeof msg.params === 'object' ? msg.params : {};

    // Notifications (no id) require no response
    if (method === 'notifications/initialized' || method === 'notifications/cancelled') {
      return null;
    }

    try {
      if (method === 'initialize') {
        return {
          jsonrpc: '2.0',
          id,
          result: {
            protocolVersion: MCP_PROTOCOL_VERSION,
            name: SERVER_NAME,
            version: SERVER_VERSION,
            serverInfo: {
              name: SERVER_NAME,
              version: SERVER_VERSION,
            },
            capabilities: {
              tools: {},
            },
          },
        };
      }

      if (method === 'ping') {
        return { jsonrpc: '2.0', id, result: {} };
      }

      if (method === 'tools/list') {
        return {
          jsonrpc: '2.0',
          id,
          result: {
            tools: MCP_TOOLS,
          },
        };
      }

      if (method === 'tools/call') {
        const toolName = params.name;
        const toolArgs = params.arguments && typeof params.arguments === 'object' ? params.arguments : {};
        let payload;
        if (toolName === 'noble_sandbox_run') {
          payload = await runSandboxTool(toolArgs);
        } else if (toolName === 'noble_sandbox_bench') {
          payload = await benchSandboxTool(toolArgs);
        } else if (toolName === 'noble_os_verify_http') {
          payload = verifyHttpTool(toolArgs);
        } else {
          return {
            jsonrpc: '2.0',
            id,
            error: { code: -32602, message: `Unknown tool: ${String(toolName)}` },
          };
        }

        return {
          jsonrpc: '2.0',
          id,
          result: {
            content: [
              {
                type: 'text',
                text: JSON.stringify(payload),
              },
            ],
            structuredContent: payload,
            isError: false,
          },
        };
      }

      return {
        jsonrpc: '2.0',
        id,
        error: { code: -32601, message: `Method not found: ${method}` },
      };
    } catch (err) {
      return {
        jsonrpc: '2.0',
        id,
        error: {
          code: -32000,
          message: err instanceof Error ? err.message : String(err),
        },
      };
    }
  }

  function close() {
    if (closed) return;
    closed = true;
    if (routerHandle) {
      routerHandle.close();
      routerHandle = null;
    }
    elfCache.clear();
    safeRm(tmpRoot);
  }

  return {
    tmpRoot,
    ensureOsImage,
    ensureHttpRouter,
    runSandboxTool,
    benchSandboxTool,
    verifyHttpTool,
    getHealth,
    handleJsonRpcMessage,
    close,
  };
}

/**
 * Starts the HTTP MCP + REST API server (`/mcp`, `/v1/health`, `/v1/run`, `/v1/bench`).
 */
export function startMcpHttpServer({ runtime, host = '127.0.0.1', port = 0 } = {}) {
  const ownsRuntime = !runtime;
  const rt = runtime || createMcpSandboxRuntime();
  // Warm up cached Pure Noble OS image & native HTTP router up front
  rt.ensureOsImage('nos3');
  rt.ensureHttpRouter();

  const jsonResponse = (body, status = 200) =>
    new Response(JSON.stringify(body), {
      status,
      headers: {
        'content-type': 'application/json; charset=utf-8',
        'x-noble-server': `${SERVER_NAME}/${SERVER_VERSION}`,
      },
    });

  const server = Bun.serve({
    hostname: host,
    port,
    async fetch(req) {
      const url = new URL(req.url);
      const pathname = url.pathname;
      const method = req.method.toUpperCase();

      try {
        if (method === 'GET' && pathname === '/v1/health') {
          return jsonResponse(rt.getHealth(), 200);
        }

        if (method === 'POST' && pathname === '/v1/run') {
          let body = {};
          const text = await req.text();
          if (text.trim().length > 0) {
            body = JSON.parse(text);
          }
          const result = await rt.runSandboxTool(body);
          return jsonResponse(result, result.ok ? 200 : 500);
        }

        if ((method === 'POST' || method === 'GET') && pathname === '/v1/bench') {
          let body = {};
          if (method === 'POST') {
            const text = await req.text();
            if (text.trim().length > 0) body = JSON.parse(text);
          } else {
            const iter = url.searchParams.get('iterations');
            if (iter) body.iterations = Number(iter);
          }
          const result = await rt.benchSandboxTool(body);
          return jsonResponse(result, result.ok ? 200 : 500);
        }

        if (method === 'POST' && pathname === '/mcp') {
          let payload;
          try {
            payload = await req.json();
          } catch {
            return jsonResponse(
              { jsonrpc: '2.0', id: null, error: { code: -32700, message: 'Parse error' } },
              400,
            );
          }

          if (Array.isArray(payload)) {
            const responses = [];
            for (const item of payload) {
              const resp = await rt.handleJsonRpcMessage(item);
              if (resp !== null) responses.push(resp);
            }
            if (responses.length === 0) return new Response(null, { status: 202 });
            return jsonResponse(responses, 200);
          }

          const resp = await rt.handleJsonRpcMessage(payload);
          if (resp === null) return new Response(null, { status: 202 });
          return jsonResponse(resp, 200);
        }

        return jsonResponse({ error: 'Not Found', path: pathname }, 404);
      } catch (err) {
        return jsonResponse(
          { error: err instanceof Error ? err.message : String(err) },
          500,
        );
      }
    },
  });

  const actualPort = server.port;
  const baseUrl = `http://${host}:${actualPort}`;

  return {
    server,
    host,
    port: actualPort,
    baseUrl,
    runtime: rt,
    close() {
      try {
        server.stop(true);
      } catch {}
      if (ownsRuntime) {
        rt.close();
      }
    },
  };
}

/**
 * Runs MCP JSON-RPC 2.0 over stdin/stdout (newline-delimited JSON-RPC 2.0).
 */
export async function runMcpStdioLoop(runtime) {
  const ownsRuntime = !runtime;
  const rt = runtime || createMcpSandboxRuntime();
  let buffer = '';

  const processLine = async (line) => {
    const trimmed = line.trim();
    if (!trimmed) return;
    let parsed;
    try {
      parsed = JSON.parse(trimmed);
    } catch {
      process.stdout.write(
        `${JSON.stringify({ jsonrpc: '2.0', id: null, error: { code: -32700, message: 'Parse error' } })}\n`,
      );
      return;
    }
    const resp = await rt.handleJsonRpcMessage(parsed);
    if (resp !== null) {
      process.stdout.write(`${JSON.stringify(resp)}\n`);
    }
  };

  try {
    for await (const chunk of process.stdin) {
      buffer += typeof chunk === 'string' ? chunk : Buffer.from(chunk).toString('utf8');
      let nlIdx;
      while ((nlIdx = buffer.indexOf('\n')) !== -1) {
        const line = buffer.slice(0, nlIdx);
        buffer = buffer.slice(nlIdx + 1);
        await processLine(line);
      }
    }
    if (buffer.trim().length > 0) {
      await processLine(buffer);
    }
  } finally {
    if (ownsRuntime) {
      rt.close();
    }
  }
}

function parseCliArgs(argv) {
  const opts = {
    stdio: false,
    http: false,
    host: '127.0.0.1',
    port: 8092,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--stdio') opts.stdio = true;
    else if (a === '--http') opts.http = true;
    else if (a === '--host' && argv[i + 1]) opts.host = argv[++i];
    else if (a === '--port' && argv[i + 1]) opts.port = Number(argv[++i]);
  }
  if (!opts.stdio && !opts.http) {
    opts.http = true;
  }
  return opts;
}

if (import.meta.main) {
  const opts = parseCliArgs(process.argv.slice(2));
  const rt = createMcpSandboxRuntime();
  let httpSrv = null;

  const cleanup = () => {
    if (httpSrv) {
      try {
        httpSrv.close();
      } catch {}
      httpSrv = null;
    }
    rt.close();
  };
  process.on('SIGINT', () => {
    cleanup();
    process.exit(0);
  });
  process.on('SIGTERM', () => {
    cleanup();
    process.exit(0);
  });
  process.on('exit', cleanup);

  if (opts.http) {
    httpSrv = startMcpHttpServer({ runtime: rt, host: opts.host, port: opts.port });
    process.stderr.write(
      `[${SERVER_NAME}] HTTP MCP/REST listening on ${httpSrv.baseUrl} (endpoints: POST /mcp, GET /v1/health, POST /v1/run, POST /v1/bench)\n`,
    );
  }
  if (opts.stdio) {
    await runMcpStdioLoop(rt);
    cleanup();
  }
}
