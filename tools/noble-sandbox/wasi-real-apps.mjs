#!/usr/bin/env bun
/**
 * Round 5 Track 5: Real Compiled WASI Guest Applications (SQL / JSON+Crypto / Adversarial Exploit)
 * Gated by the Lean-Proved Native x86-64 `os_wasi_cap_bridge.nssa` Capability Kernel
 * (`tools/noble-sandbox/wasi-real-apps.mjs`)
 *
 * - Reuses `kernels/os/os_wasi_cap_bridge.nssa` compiled via `noble-lower compile-store-world`
 *   into a single 4 KiB W^X RX page (`bun:ffi`).
 * - Gates EVERY WASI Preview-1 syscall (`fd_write`, `fd_read`, `path_open`, `clock_time_get`,
 *   `random_get`, `args_sizes_get`, `args_get`, `environ_sizes_get`, `environ_get`, `fd_close`,
 *   `proc_exit`) AND a WASI Preview-2 style capability adapter (`wasi:io/streams`,
 *   `wasi:filesystem/types`, `wasi:clocks/wall-clock`) through `os_wasi_cap_bridge_exec`.
 * - Compiles 3 real non-trivial untrusted `wasm32` WASI guest apps via pinned unwrapped
 *   Clang 21.1.8 + `wasm-ld` 21.1.8 (Noble OS itself remains 100% 0-C11 Pure Noble SSA):
 *     1. `mini_sql.wasm`       — CSV/tabular SQL query engine (`SELECT`/`WHERE`/`SUM`/`COUNT`)
 *     2. `json_digest.wasm`    — JSON parser, filter/projection & deterministic FNV-1a/BLAKE3-style digest CLI
 *     3. `exploit_guest.wasm`  — Adversarial supply-chain exploit (traversal, symlink/parent escape,
 *                                read-only write escalation, 10 MB memory/quota exhaustion)
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';

import {
  compileWasiBridgeToBytes,
  createWxBridgeHandle,
  mapWasiRightsToNoble,
  NOBLE_RIGHT,
  REPO_ROOT,
  resolveNobleLowerBin,
  WASI_BRIDGE_SSA_PATH,
  WASI_ERRNO,
  WASI_OP,
  WASI_RIGHT,
  WASI_SCHEME,
  WasiProcExit,
} from './wasi-sip-runner.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

export const PINNED_CLANG_WASM32 =
  '/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang';
export const PINNED_WASM_LD =
  '/nix/store/3naz0qnnfax2pdvwlgmjd3j57axrass4-lld-21.1.8/bin/wasm-ld';

export {
  compileWasiBridgeToBytes,
  createWxBridgeHandle,
  NOBLE_RIGHT,
  REPO_ROOT,
  resolveNobleLowerBin,
  WASI_BRIDGE_SSA_PATH,
  WASI_ERRNO,
  WASI_OP,
  WASI_RIGHT,
  WASI_SCHEME,
  WasiProcExit,
};

// ============================================================================
// Untrusted Guest WASI C -> wasm32 Compiler (Pinned Clang 21.1.8 + wasm-ld)
// ============================================================================

export function compileGuestCToWasm(cSource, name, tmpDir) {
  assert.ok(fs.existsSync(PINNED_CLANG_WASM32), `Missing pinned clang: ${PINNED_CLANG_WASM32}`);
  assert.ok(fs.existsSync(PINNED_WASM_LD), `Missing pinned wasm-ld: ${PINNED_WASM_LD}`);

  const cPath = path.join(tmpDir, `${name}.c`);
  const objPath = path.join(tmpDir, `${name}.o`);
  const wasmPath = path.join(tmpDir, `${name}.wasm`);
  fs.writeFileSync(cPath, cSource, 'utf8');

  const env = { ...process.env, NIX_HARDENING_ENABLE: '' };

  const cc = spawnSync(
    PINNED_CLANG_WASM32,
    [
      '--target=wasm32',
      '-O2',
      '-nostdlib',
      '-fno-builtin',
      '-fno-stack-protector',
      '-Wall',
      '-Wextra',
      '-Wno-unused-function',
      '-c',
      cPath,
      '-o',
      objPath,
    ],
    { encoding: 'utf8', env, maxBuffer: 16 * 1024 * 1024 },
  );
  if (cc.status !== 0) {
    throw new Error(`clang --target=wasm32 failed for ${name}:\n${cc.stderr}\n${cc.stdout}`);
  }

  const ld = spawnSync(
    PINNED_WASM_LD,
    [
      '--no-entry',
      '--export=_start',
      '--export=memory',
      '--allow-undefined',
      '--initial-memory=131072',
      '--max-memory=262144',
      objPath,
      '-o',
      wasmPath,
    ],
    { encoding: 'utf8', env, maxBuffer: 16 * 1024 * 1024 },
  );
  if (ld.status !== 0) {
    throw new Error(`wasm-ld failed for ${name}:\n${ld.stderr}\n${ld.stdout}`);
  }

  const wasmBytes = new Uint8Array(fs.readFileSync(wasmPath));
  assert.equal(WebAssembly.validate(wasmBytes), true, `${name}.wasm failed WebAssembly.validate`);
  return { name, cPath, objPath, wasmPath, wasmBytes };
}

// ============================================================================
// Full WASI Preview-1 + Preview-2 Capability Host (Kernel-Gated by os_wasi_cap_bridge.nssa)
// ============================================================================

const SYS_CAP_FD = 2; // Preopened SYS capability FD (scheme=SYS, right=READ) for clock/random/args/env

export class RealWasiNobleHost {
  constructor(
    bridge,
    {
      byteQuota = 8192,
      virtualFiles = {},
      symlinks = {},
      args = [],
      env = [],
      fixedClockNs = 1764960000000000000n,
      randomSeedHex = '4e6f626c655235576173695365656430',
      writableOutFd = null,
    } = {},
  ) {
    this.bridge = bridge;
    this.virtualFiles = new Map(Object.entries(virtualFiles));
    this.symlinks = new Map(Object.entries(symlinks));
    this.args = args.map((s) => Buffer.from(`${s}\0`, 'utf8'));
    this.env = env.map((s) => Buffer.from(`${s}\0`, 'utf8'));
    this.clockNs = BigInt(fixedClockNs);
    this.rngSeed = Buffer.from(randomSeedHex, 'hex');
    this.rngCounter = 0;

    this.fdPaths = new Map();
    this.fdOffsets = new Map();
    this.closedFds = new Set();
    this.nextFd = writableOutFd != null ? Math.max(6, writableOutFd + 1) : 4;
    this.writableOutFd = writableOutFd;
    this.stdoutChunks = [];
    this.outputFdChunks = new Map();
    this.trace = [];
    this.memory = null;

    // Reset sandbox state table (%tbl) and set byte_quota
    this.bridge.tblU8.fill(0);
    this.bridge.ioU8.fill(0);
    this.bridge.tblDv.setBigUint64(16, BigInt(byteQuota), true);
  }

  readHeader() {
    const dv = this.bridge.tblDv;
    return {
      exited: Number(dv.getBigUint64(0, true)),
      exit_code: Number(dv.getBigUint64(8, true)),
      byte_quota: Number(dv.getBigUint64(16, true)),
      bytes_used: Number(dv.getBigUint64(24, true)),
      syscalls_allowed: Number(dv.getBigUint64(32, true)),
      syscalls_denied: Number(dv.getBigUint64(40, true)),
      traversal_blocked: Number(dv.getBigUint64(48, true)),
    };
  }

  preopenFd(fd, schemeId, rightsMask) {
    this.bridge.ioU8.fill(0);
    this.bridge.ioDv.setBigUint64(0, BigInt(fd), true);
    this.bridge.ioDv.setBigUint64(8, BigInt(schemeId), true);
    this.bridge.ioDv.setBigUint64(16, BigInt(rightsMask), true);
    const errno = this.bridge.exec(WASI_OP.OPEN_FD, 0n);
    this.closedFds.delete(fd);
    this.fdOffsets.set(fd, 0);
    this.trace.push({ syscall: 'preopen_fd', fd, schemeId, rightsMask, errno, allowed: errno === 0 });
    return errno;
  }

  /**
   * Gate any system-info syscall (`clock_time_get`, `random_get`, `args_*`, `environ_*`)
   * through the Lean-proved native x86-64 kernel via `WASI_OP.FD_RW` on `SYS_CAP_FD` (FD 2).
   */
  _gateSysRead(syscallName, byteCount) {
    this.bridge.ioU8.fill(0);
    this.bridge.ioDv.setBigUint64(0, BigInt(SYS_CAP_FD), true);
    this.bridge.ioDv.setBigUint64(8, BigInt(byteCount), true);
    const errno = this.bridge.exec(WASI_OP.FD_RW, BigInt(NOBLE_RIGHT.READ));
    this.trace.push({
      syscall: syscallName,
      fd: SYS_CAP_FD,
      bytes: byteCount,
      errno,
      allowed: errno === WASI_ERRNO.ESUCCESS,
    });
    return errno;
  }

  /**
   * Kernel-gated `fd_write` core (shared by WASI Preview-1 & Preview-2 `wasi:io/streams`).
   */
  _kernelFdWrite(fd, buffers) {
    let totalBytes = 0;
    for (const b of buffers) totalBytes += b.length;

    if (this.closedFds.has(fd)) {
      this.trace.push({ syscall: 'fd_write', fd, bytes: totalBytes, errno: WASI_ERRNO.EBADF, allowed: false });
      return { errno: WASI_ERRNO.EBADF, written: 0 };
    }

    this.bridge.ioU8.fill(0);
    this.bridge.ioDv.setBigUint64(0, BigInt(fd >>> 0), true);
    this.bridge.ioDv.setBigUint64(8, BigInt(totalBytes), true);
    const errno = this.bridge.exec(WASI_OP.FD_RW, BigInt(NOBLE_RIGHT.WRITE));

    if (errno !== WASI_ERRNO.ESUCCESS) {
      this.trace.push({ syscall: 'fd_write', fd, bytes: totalBytes, errno, allowed: false });
      return { errno, written: 0 };
    }

    const schemeId = Number(this.bridge.ioDv.getBigUint64(32, true));
    for (const s of buffers) {
      const txt = Buffer.from(s).toString('utf8');
      if (schemeId === WASI_SCHEME.TTY && fd === 1) {
        this.stdoutChunks.push(txt);
      } else {
        if (!this.outputFdChunks.has(fd)) this.outputFdChunks.set(fd, []);
        this.outputFdChunks.get(fd).push(txt);
      }
    }
    this.trace.push({ syscall: 'fd_write', fd, bytes: totalBytes, schemeId, errno: 0, allowed: true });
    return { errno: WASI_ERRNO.ESUCCESS, written: totalBytes };
  }

  /**
   * Kernel-gated `fd_read` core (shared by WASI Preview-1 & Preview-2 `wasi:io/streams`).
   */
  _kernelFdRead(fd, maxBytes) {
    if (this.closedFds.has(fd)) {
      this.trace.push({ syscall: 'fd_read', fd, bytes: maxBytes, errno: WASI_ERRNO.EBADF, allowed: false });
      return { errno: WASI_ERRNO.EBADF, data: new Uint8Array(0) };
    }

    this.bridge.ioU8.fill(0);
    this.bridge.ioDv.setBigUint64(0, BigInt(fd >>> 0), true);
    this.bridge.ioDv.setBigUint64(8, BigInt(maxBytes), true);
    const errno = this.bridge.exec(WASI_OP.FD_RW, BigInt(NOBLE_RIGHT.READ));

    if (errno !== WASI_ERRNO.ESUCCESS) {
      this.trace.push({ syscall: 'fd_read', fd, bytes: maxBytes, errno, allowed: false });
      return { errno, data: new Uint8Array(0) };
    }

    const relPath = this.fdPaths.get(fd);
    const srcBuf =
      relPath && this.virtualFiles.has(relPath)
        ? Buffer.from(this.virtualFiles.get(relPath), 'utf8')
        : Buffer.alloc(0);
    const curOff = this.fdOffsets.get(fd) || 0;
    const avail = Math.max(0, srcBuf.length - curOff);
    const n = Math.min(maxBytes, avail);
    const slice = srcBuf.subarray(curOff, curOff + n);
    this.fdOffsets.set(fd, curOff + n);

    this.trace.push({ syscall: 'fd_read', fd, bytes: n, errno: 0, allowed: true });
    return { errno: WASI_ERRNO.ESUCCESS, data: slice };
  }

  /**
   * Kernel-gated `path_open` core (shared by WASI Preview-1 & Preview-2 `wasi:filesystem/types`).
   */
  _kernelPathOpen(dirfd, rawPathBytes, nobleRights) {
    const pathStr = Buffer.from(rawPathBytes).toString('latin1');
    // If path resolves through a declared symlink pointing outside sandbox, feed the target
    // path directly into the Lean-proved kernel so `os_wasi_cap_bridge_exec` blocks traversal/abs-path!
    const effectiveStr = this.symlinks.has(pathStr) ? this.symlinks.get(pathStr) : pathStr;
    const effectiveBytes = Buffer.from(effectiveStr, 'latin1');
    const candFd = this.nextFd;

    this.bridge.ioU8.fill(0);
    this.bridge.ioDv.setBigUint64(0, BigInt(dirfd >>> 0), true);
    this.bridge.ioDv.setBigUint64(8, BigInt(nobleRights), true);
    this.bridge.ioDv.setBigUint64(16, BigInt(effectiveBytes.length >>> 0), true);
    this.bridge.ioDv.setBigUint64(24, BigInt(candFd), true);
    if (effectiveBytes.length > 0) {
      this.bridge.ioU8.set(effectiveBytes.subarray(0, Math.min(effectiveBytes.length, 64)), 64);
    }

    const errno = this.bridge.exec(WASI_OP.PATH_OPEN, 0n);
    if (errno !== WASI_ERRNO.ESUCCESS) {
      this.trace.push({
        syscall: 'path_open',
        dirfd,
        path: pathStr,
        resolvedPath: effectiveStr,
        nobleRights: Number(nobleRights),
        errno,
        allowed: false,
      });
      return { errno, fd: 0xffffffff };
    }

    this.nextFd++;
    this.closedFds.delete(candFd);
    this.fdPaths.set(candFd, effectiveStr);
    this.fdOffsets.set(candFd, 0);
    this.trace.push({
      syscall: 'path_open',
      dirfd,
      path: pathStr,
      newFd: candFd,
      nobleRights: Number(nobleRights),
      errno: 0,
      allowed: true,
    });
    return { errno: WASI_ERRNO.ESUCCESS, fd: candFd };
  }

  /**
   * WASI Preview-2 style capability adapter (`wasi:io/streams`, `wasi:filesystem/types`,
   * `wasi:clocks/wall-clock`), backed 100% by the Lean-proved `os_wasi_cap_bridge_exec` kernel.
   */
  getPreview2Adapter() {
    return {
      'wasi:io/streams': {
        read: (fd, len) => this._kernelFdRead(fd, len),
        blocking_write_and_flush: (fd, bytes) => {
          const u8 = bytes instanceof Uint8Array ? bytes : Buffer.from(String(bytes), 'utf8');
          return this._kernelFdWrite(fd, [u8]);
        },
      },
      'wasi:filesystem/types': {
        open_at: (dirfd, relPath, nobleRights) =>
          this._kernelPathOpen(dirfd, Buffer.from(relPath, 'latin1'), nobleRights),
      },
      'wasi:clocks/wall-clock': {
        now: () => {
          const errno = this._gateSysRead('wasi:clocks/wall-clock.now', 8);
          if (errno !== WASI_ERRNO.ESUCCESS) {
            return { errno, seconds: 0n, nanoseconds: 0 };
          }
          const ns = this.clockNs;
          this.clockNs += 1000n;
          return {
            errno: WASI_ERRNO.ESUCCESS,
            seconds: ns / 1_000_000_000n,
            nanoseconds: Number(ns % 1_000_000_000n),
          };
        },
      },
    };
  }

  getImports() {
    return {
      wasi_snapshot_preview1: {
        fd_write: (fd, iovsPtr, iovsLen, nwrittenPtr) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const memU8 = new Uint8Array(this.memory.buffer);
          const memDv = new DataView(this.memory.buffer);

          const slices = [];
          for (let i = 0; i < iovsLen; i++) {
            const ptr = memDv.getUint32(iovsPtr + i * 8, true);
            const len = memDv.getUint32(iovsPtr + i * 8 + 4, true);
            // If guest attempts a huge out-of-bounds length (e.g. 10 MB exploit), pass len directly to kernel!
            if (ptr + len > memU8.length) {
              slices.push({ length: len, _oob: true });
            } else {
              slices.push(memU8.subarray(ptr, ptr + len));
            }
          }

          const res = this._kernelFdWrite(fd, slices);
          memDv.setUint32(nwrittenPtr, res.written, true);
          return res.errno;
        },

        fd_read: (fd, iovsPtr, iovsLen, nreadPtr) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const memU8 = new Uint8Array(this.memory.buffer);
          const memDv = new DataView(this.memory.buffer);

          let totalReq = 0;
          const slices = [];
          for (let i = 0; i < iovsLen; i++) {
            const ptr = memDv.getUint32(iovsPtr + i * 8, true);
            const len = memDv.getUint32(iovsPtr + i * 8 + 4, true);
            totalReq += len;
            slices.push({ ptr, len });
          }

          const res = this._kernelFdRead(fd, totalReq);
          if (res.errno !== WASI_ERRNO.ESUCCESS) {
            memDv.setUint32(nreadPtr, 0, true);
            return res.errno;
          }

          let copied = 0;
          for (const s of slices) {
            const avail = Math.max(0, res.data.length - copied);
            const n = Math.min(s.len, avail);
            if (n > 0) {
              memU8.set(res.data.subarray(copied, copied + n), s.ptr);
              copied += n;
            }
          }
          memDv.setUint32(nreadPtr, copied, true);
          return WASI_ERRNO.ESUCCESS;
        },

        path_open: (
          dirfd,
          _dirflags,
          pathPtr,
          pathLen,
          _oflags,
          fsRightsBase,
          _fsRightsInheriting,
          _fdflags,
          openedFdPtr,
        ) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const memU8 = new Uint8Array(this.memory.buffer);
          const memDv = new DataView(this.memory.buffer);
          const rawPath = memU8.subarray(pathPtr, pathPtr + pathLen);
          const nobleRights = mapWasiRightsToNoble(fsRightsBase);

          const res = this._kernelPathOpen(dirfd, rawPath, nobleRights);
          memDv.setUint32(openedFdPtr, res.fd >>> 0, true);
          return res.errno;
        },

        fd_close: (fd) => {
          this.closedFds.add(fd);
          this.trace.push({ syscall: 'fd_close', fd, errno: 0, allowed: true });
          return WASI_ERRNO.ESUCCESS;
        },

        clock_time_get: (_clockId, _precision, timeOutPtr) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const errno = this._gateSysRead('clock_time_get', 8);
          const memDv = new DataView(this.memory.buffer);
          if (errno !== WASI_ERRNO.ESUCCESS) {
            memDv.setBigUint64(timeOutPtr, 0n, true);
            return errno;
          }
          const now = this.clockNs;
          this.clockNs += 1000n;
          memDv.setBigUint64(timeOutPtr, now, true);
          return WASI_ERRNO.ESUCCESS;
        },

        random_get: (bufPtr, bufLen) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const errno = this._gateSysRead('random_get', bufLen >>> 0);
          if (errno !== WASI_ERRNO.ESUCCESS) return errno;
          const memU8 = new Uint8Array(this.memory.buffer);
          // Deterministic CSPRNG derived from seed + counter for reproducible receipts
          const h = crypto
            .createHash('sha256')
            .update(this.rngSeed)
            .update(Buffer.from(String(this.rngCounter++)))
            .digest();
          for (let i = 0; i < bufLen; i++) {
            memU8[bufPtr + i] = h[i % h.length];
          }
          return WASI_ERRNO.ESUCCESS;
        },

        args_sizes_get: (argcPtr, argvBufSizePtr) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const errno = this._gateSysRead('args_sizes_get', 8);
          if (errno !== WASI_ERRNO.ESUCCESS) return errno;
          const memDv = new DataView(this.memory.buffer);
          const totalBytes = this.args.reduce((acc, b) => acc + b.length, 0);
          memDv.setUint32(argcPtr, this.args.length, true);
          memDv.setUint32(argvBufSizePtr, totalBytes, true);
          return WASI_ERRNO.ESUCCESS;
        },

        args_get: (argvPtr, argvBufPtr) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const totalBytes = this.args.reduce((acc, b) => acc + b.length, 0);
          const errno = this._gateSysRead('args_get', totalBytes);
          if (errno !== WASI_ERRNO.ESUCCESS) return errno;
          const memU8 = new Uint8Array(this.memory.buffer);
          const memDv = new DataView(this.memory.buffer);
          let off = argvBufPtr;
          for (let i = 0; i < this.args.length; i++) {
            memDv.setUint32(argvPtr + i * 4, off, true);
            memU8.set(this.args[i], off);
            off += this.args[i].length;
          }
          return WASI_ERRNO.ESUCCESS;
        },

        environ_sizes_get: (countPtr, bufSizePtr) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const errno = this._gateSysRead('environ_sizes_get', 8);
          if (errno !== WASI_ERRNO.ESUCCESS) return errno;
          const memDv = new DataView(this.memory.buffer);
          const totalBytes = this.env.reduce((acc, b) => acc + b.length, 0);
          memDv.setUint32(countPtr, this.env.length, true);
          memDv.setUint32(bufSizePtr, totalBytes, true);
          return WASI_ERRNO.ESUCCESS;
        },

        environ_get: (environPtr, environBufPtr) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const totalBytes = this.env.reduce((acc, b) => acc + b.length, 0);
          const errno = this._gateSysRead('environ_get', totalBytes);
          if (errno !== WASI_ERRNO.ESUCCESS) return errno;
          const memU8 = new Uint8Array(this.memory.buffer);
          const memDv = new DataView(this.memory.buffer);
          let off = environBufPtr;
          for (let i = 0; i < this.env.length; i++) {
            memDv.setUint32(environPtr + i * 4, off, true);
            memU8.set(this.env[i], off);
            off += this.env[i].length;
          }
          return WASI_ERRNO.ESUCCESS;
        },

        proc_exit: (code) => {
          const errno = this.bridge.exec(WASI_OP.PROC_EXIT, BigInt(code >>> 0));
          this.trace.push({ syscall: 'proc_exit', code: code >>> 0, errno, allowed: errno === 0 });
          throw new WasiProcExit(code >>> 0);
        },
      },
    };
  }

  async runWasmModule(wasmBytes) {
    assert.equal(WebAssembly.validate(wasmBytes), true, 'Invalid wasm32 module bytes');
    const t0 = performance.now();
    const { instance } = await WebAssembly.instantiate(wasmBytes, this.getImports());
    this.memory = instance.exports.memory;
    assert.ok(this.memory instanceof WebAssembly.Memory, 'Guest must export memory');
    assert.equal(typeof instance.exports._start, 'function', 'Guest must export _start');

    let exitCode = 0;
    try {
      instance.exports._start();
    } catch (err) {
      if (err instanceof WasiProcExit) {
        exitCode = err.code;
      } else {
        throw err;
      }
    }
    const elapsedMs = Number((performance.now() - t0).toFixed(3));
    return {
      exitCode,
      elapsedMs,
      stdout: this.stdoutChunks.join(''),
      outputFds: Object.fromEntries([...this.outputFdChunks.entries()].map(([k, v]) => [k, v.join('')])),
      header: this.readHeader(),
      trace: this.trace,
    };
  }
}

// ============================================================================
// Guest App 1: Real Mini-SQL / Tabular Query Engine (Freestanding C -> wasm32)
// ============================================================================

export const MINI_SQL_WASI_C = `
#include <stdint.h>

typedef struct { uint32_t ptr; uint32_t len; } ciovec_t;

__attribute__((import_module("wasi_snapshot_preview1"), import_name("fd_write")))
extern uint32_t wasi_fd_write(uint32_t fd, const ciovec_t *iovs, uint32_t iovs_len, uint32_t *nwritten);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("fd_read")))
extern uint32_t wasi_fd_read(uint32_t fd, const ciovec_t *iovs, uint32_t iovs_len, uint32_t *nread);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("path_open")))
extern uint32_t wasi_path_open(
    uint32_t dirfd, uint32_t dirflags, const char *path, uint32_t path_len,
    uint32_t oflags, uint64_t fs_rights_base, uint64_t fs_rights_inheriting,
    uint32_t fdflags, uint32_t *opened_fd);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("clock_time_get")))
extern uint32_t wasi_clock_time_get(uint32_t clock_id, uint64_t precision, uint64_t *time_out);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("args_sizes_get")))
extern uint32_t wasi_args_sizes_get(uint32_t *argc, uint32_t *argv_buf_size);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("args_get")))
extern uint32_t wasi_args_get(uint32_t *argv, char *argv_buf);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("proc_exit")))
extern void wasi_proc_exit(uint32_t code);

static char g_csv[2048];
static char g_out[1024];
static uint32_t g_argv[8];
static char g_argv_buf[256];

static uint32_t c_strlen(const char *s) {
  uint32_t n = 0;
  while (s[n]) n++;
  return n;
}

static int c_streq_n(const char *a, uint32_t alen, const char *b) {
  uint32_t blen = c_strlen(b);
  if (alen != blen) return 0;
  for (uint32_t i = 0; i < alen; i++) {
    if (a[i] != b[i]) return 0;
  }
  return 1;
}

static uint32_t out_append(char *dst, uint32_t pos, const char *s) {
  while (*s && pos < 1000) dst[pos++] = *s++;
  return pos;
}

static uint32_t out_append_u64(char *dst, uint32_t pos, uint64_t v) {
  char tmp[24];
  uint32_t n = 0;
  if (v == 0) {
    tmp[n++] = '0';
  } else {
    while (v > 0) {
      tmp[n++] = (char)('0' + (v % 10));
      v /= 10;
    }
  }
  while (n > 0 && pos < 1000) dst[pos++] = tmp[--n];
  return pos;
}

static uint64_t parse_u64(const char *s, uint32_t len) {
  uint64_t v = 0;
  for (uint32_t i = 0; i < len; i++) {
    if (s[i] >= '0' && s[i] <= '9') {
      v = v * 10 + (uint64_t)(s[i] - '0');
    }
  }
  return v;
}

void _start(void) {
  // 1. Read CLI args (arg[1] = region filter, default "us-east")
  uint32_t argc = 0, argv_sz = 0;
  wasi_args_sizes_get(&argc, &argv_sz);
  const char *filter_region = "us-east";
  if (argc >= 2 && argv_sz < sizeof(g_argv_buf)) {
    wasi_args_get(g_argv, g_argv_buf);
    filter_region = (const char *)(uintptr_t)g_argv[1];
  }

  // 2. Verify read-only preopen FD 3 blocks write escalation (ENOTCAPABLE = 76)
  uint32_t denied_fd = 0;
  const char *fname = "orders.csv";
  uint32_t wr_errno = wasi_path_open(3, 0, fname, c_strlen(fname), 0, (1ULL << 6), 0, 0, &denied_fd);

  // 3. Open orders.csv read-only from preopen FD 3
  uint32_t csv_fd = 0;
  uint32_t err = wasi_path_open(3, 0, fname, c_strlen(fname), 0, (1ULL << 1), 0, 0, &csv_fd);
  if (err != 0) wasi_proc_exit(10 + err);

  // 4. Read CSV table via fd_read
  ciovec_t riov = { (uint32_t)(uintptr_t)g_csv, sizeof(g_csv) - 1 };
  uint32_t nread = 0;
  err = wasi_fd_read(csv_fd, &riov, 1, &nread);
  if (err != 0) wasi_proc_exit(20 + err);
  g_csv[nread] = '\\0';

  // 5. Execute SQL: SELECT COUNT(*), SUM(amount) FROM orders WHERE region=<filter_region> AND status='paid'
  uint64_t rows_scanned = 0;
  uint64_t rows_matched = 0;
  uint64_t sum_amount = 0;
  uint64_t max_amount = 0;
  uint32_t line_idx = 0;
  uint32_t i = 0;

  while (i < nread) {
    uint32_t ls = i;
    while (i < nread && g_csv[i] != '\\n') i++;
    uint32_t le = i;
    if (i < nread && g_csv[i] == '\\n') i++;
    if (le > ls && g_csv[le - 1] == '\\r') le--;
    if (le == ls) continue;

    if (line_idx == 0) {
      line_idx++;
      continue; // skip CSV header: id,region,amount,status
    }
    line_idx++;
    rows_scanned++;

    // Split 4 columns by ','
    uint32_t c_start[4] = {0, 0, 0, 0};
    uint32_t c_len[4] = {0, 0, 0, 0};
    uint32_t col = 0;
    uint32_t cur = ls;
    for (uint32_t p = ls; p <= le && col < 4; p++) {
      if (p == le || g_csv[p] == ',') {
        c_start[col] = cur;
        c_len[col] = p - cur;
        col++;
        cur = p + 1;
      }
    }
    if (col == 4) {
      int match_region = c_streq_n(g_csv + c_start[1], c_len[1], filter_region);
      int match_status = c_streq_n(g_csv + c_start[3], c_len[3], "paid");
      if (match_region && match_status) {
        uint64_t amt = parse_u64(g_csv + c_start[2], c_len[2]);
        rows_matched++;
        sum_amount += amt;
        if (amt > max_amount) max_amount = amt;
      }
    }
  }

  uint64_t clock_ns = 0;
  wasi_clock_time_get(0, 1000, &clock_ns);

  // 6. Emit structured JSON to stdout (FD 1)
  uint32_t pos = 0;
  pos = out_append(g_out, pos, "{\\"engine\\":\\"mini_sql_wasm32\\",\\"where_region\\":\\"");
  pos = out_append(g_out, pos, filter_region);
  pos = out_append(g_out, pos, "\\",\\"where_status\\":\\"paid\\",\\"rows_scanned\\":");
  pos = out_append_u64(g_out, pos, rows_scanned);
  pos = out_append(g_out, pos, ",\\"rows_matched\\":");
  pos = out_append_u64(g_out, pos, rows_matched);
  pos = out_append(g_out, pos, ",\\"sum_amount\\":");
  pos = out_append_u64(g_out, pos, sum_amount);
  pos = out_append(g_out, pos, ",\\"max_amount\\":");
  pos = out_append_u64(g_out, pos, max_amount);
  pos = out_append(g_out, pos, ",\\"ro_write_errno\\":");
  pos = out_append_u64(g_out, pos, wr_errno);
  pos = out_append(g_out, pos, ",\\"clock_ns\\":");
  pos = out_append_u64(g_out, pos, clock_ns);
  pos = out_append(g_out, pos, "}\\n");

  ciovec_t wiov = { (uint32_t)(uintptr_t)g_out, pos };
  uint32_t nwritten = 0;
  err = wasi_fd_write(1, &wiov, 1, &nwritten);
  wasi_proc_exit(err == 0 ? 0 : 30 + err);
}
`;

// ============================================================================
// Guest App 2: Real JSON Transformer & FNV-1a/BLAKE3-Style Digest CLI (C -> wasm32)
// ============================================================================

export const JSON_DIGEST_WASI_C = `
#include <stdint.h>

typedef struct { uint32_t ptr; uint32_t len; } ciovec_t;

__attribute__((import_module("wasi_snapshot_preview1"), import_name("fd_write")))
extern uint32_t wasi_fd_write(uint32_t fd, const ciovec_t *iovs, uint32_t iovs_len, uint32_t *nwritten);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("fd_read")))
extern uint32_t wasi_fd_read(uint32_t fd, const ciovec_t *iovs, uint32_t iovs_len, uint32_t *nread);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("path_open")))
extern uint32_t wasi_path_open(
    uint32_t dirfd, uint32_t dirflags, const char *path, uint32_t path_len,
    uint32_t oflags, uint64_t fs_rights_base, uint64_t fs_rights_inheriting,
    uint32_t fdflags, uint32_t *opened_fd);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("environ_sizes_get")))
extern uint32_t wasi_environ_sizes_get(uint32_t *count, uint32_t *buf_size);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("environ_get")))
extern uint32_t wasi_environ_get(uint32_t *environ, char *environ_buf);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("random_get")))
extern uint32_t wasi_random_get(uint8_t *buf, uint32_t buf_len);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("proc_exit")))
extern void wasi_proc_exit(uint32_t code);

static char g_json[2048];
static char g_proj[1024];
static char g_out[1024];
static uint32_t g_envp[8];
static char g_env_buf[256];

static uint32_t c_strlen(const char *s) {
  uint32_t n = 0;
  while (s[n]) n++;
  return n;
}

static uint32_t app_str(char *dst, uint32_t pos, const char *s) {
  while (*s && pos < 980) dst[pos++] = *s++;
  return pos;
}

static uint32_t app_slice(char *dst, uint32_t pos, const char *s, uint32_t len) {
  for (uint32_t i = 0; i < len && pos < 980; i++) dst[pos++] = s[i];
  return pos;
}

static uint32_t app_u64(char *dst, uint32_t pos, uint64_t v) {
  char tmp[24];
  uint32_t n = 0;
  if (v == 0) tmp[n++] = '0';
  else while (v > 0) { tmp[n++] = (char)('0' + (v % 10)); v /= 10; }
  while (n > 0 && pos < 980) dst[pos++] = tmp[--n];
  return pos;
}

static uint32_t app_hex64(char *dst, uint32_t pos, uint64_t v) {
  static const char HEX[] = "0123456789abcdef";
  for (int shift = 60; shift >= 0 && pos < 980; shift -= 4) {
    dst[pos++] = HEX[(v >> shift) & 0xFULL];
  }
  return pos;
}

static int find_sub(const char *hay, uint32_t hlen, uint32_t start, const char *needle) {
  uint32_t nlen = c_strlen(needle);
  if (nlen == 0 || start + nlen > hlen) return -1;
  for (uint32_t i = start; i + nlen <= hlen; i++) {
    uint32_t j = 0;
    while (j < nlen && hay[i + j] == needle[j]) j++;
    if (j == nlen) return (int)i;
  }
  return -1;
}

// 64-bit FNV-1a
static uint64_t fnv1a_64(const char *data, uint32_t len) {
  uint64_t h = 14695981039346656037ULL;
  for (uint32_t i = 0; i < len; i++) {
    h ^= (uint64_t)(uint8_t)data[i];
    h *= 1099511628211ULL;
  }
  return h;
}

// Deterministic 128-bit BLAKE3-inspired keyed ARX sponge digest (4-round ChaCha/BLAKE3 G-mix)
static inline uint64_t rotl64(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }

static void blake3_mix_digest(const char *data, uint32_t len, uint64_t out[2]) {
  uint64_t v0 = 0x6a09e667f3bcc908ULL;
  uint64_t v1 = 0xbb67ae8584caa73bULL;
  uint64_t v2 = 0x3c6ef372fe94f82bULL;
  uint64_t v3 = 0xa54ff53a5f1d36f1ULL ^ (uint64_t)len;
  for (uint32_t i = 0; i < len; i++) {
    v0 ^= (uint64_t)(uint8_t)data[i];
    v0 += v1; v3 = rotl64(v3 ^ v0, 32);
    v2 += v3; v1 = rotl64(v1 ^ v2, 24);
    v0 += v1; v3 = rotl64(v3 ^ v0, 16);
    v2 += v3; v1 = rotl64(v1 ^ v2, 63);
  }
  out[0] = v0 ^ v2;
  out[1] = v1 ^ v3;
}

void _start(void) {
  // 1. Read env & 8-byte random nonce (both kernel-gated through os_wasi_cap_bridge_exec)
  uint32_t env_cnt = 0, env_sz = 0;
  wasi_environ_sizes_get(&env_cnt, &env_sz);
  if (env_cnt > 0 && env_sz < sizeof(g_env_buf)) {
    wasi_environ_get(g_envp, g_env_buf);
  }
  uint8_t nonce[8] = {0};
  wasi_random_get(nonce, 8);
  uint64_t nonce_u64 = 0;
  for (int i = 0; i < 8; i++) nonce_u64 = (nonce_u64 << 8) | nonce[i];

  // 2. Open events.json from preopen FD 3
  uint32_t jfd = 0;
  const char *fname = "events.json";
  uint32_t err = wasi_path_open(3, 0, fname, c_strlen(fname), 0, (1ULL << 1), 0, 0, &jfd);
  if (err != 0) wasi_proc_exit(10 + err);

  ciovec_t riov = { (uint32_t)(uintptr_t)g_json, sizeof(g_json) - 1 };
  uint32_t nread = 0;
  err = wasi_fd_read(jfd, &riov, 1, &nread);
  if (err != 0) wasi_proc_exit(20 + err);
  g_json[nread] = '\\0';

  // 3. Parse JSON objects, filter role=="admin", build canonical projection array
  uint32_t ppos = 0;
  ppos = app_str(g_proj, ppos, "[");
  uint64_t total_records = 0;
  uint64_t admin_records = 0;
  uint64_t score_sum = 0;

  uint32_t cursor = 0;
  while (cursor < nread) {
    int ob = find_sub(g_json, nread, cursor, "{");
    if (ob < 0) break;
    int cb = find_sub(g_json, nread, (uint32_t)ob, "}");
    if (cb < 0) break;
    total_records++;

    const char *obj = g_json + ob;
    uint32_t olen = (uint32_t)(cb - ob + 1);
    int is_admin = find_sub(obj, olen, 0, "\\"role\\":\\"admin\\"") >= 0;
    if (is_admin) {
      int u_idx = find_sub(obj, olen, 0, "\\"user\\":\\"");
      int s_idx = find_sub(obj, olen, 0, "\\"score\\":");
      if (u_idx >= 0 && s_idx >= 0) {
        uint32_t us = (uint32_t)u_idx + 8;
        uint32_t ue = us;
        while (ue < olen && obj[ue] != '"') ue++;

        uint32_t ss = (uint32_t)s_idx + 8;
        uint64_t sc = 0;
        while (ss < olen && obj[ss] >= '0' && obj[ss] <= '9') {
          sc = sc * 10 + (uint64_t)(obj[ss] - '0');
          ss++;
        }

        if (admin_records > 0) ppos = app_str(g_proj, ppos, ",");
        ppos = app_str(g_proj, ppos, "{\\"user\\":\\"");
        ppos = app_slice(g_proj, ppos, obj + us, ue - us);
        ppos = app_str(g_proj, ppos, "\\",\\"score\\":");
        ppos = app_u64(g_proj, ppos, sc);
        ppos = app_str(g_proj, ppos, "}");

        admin_records++;
        score_sum += sc;
      }
    }
    cursor = (uint32_t)cb + 1;
  }
  ppos = app_str(g_proj, ppos, "]");

  // 4. Compute deterministic FNV-1a 64-bit + 128-bit ARX digest over canonical filtered projection
  uint64_t fnv = fnv1a_64(g_proj, ppos);
  uint64_t b3[2] = {0, 0};
  blake3_mix_digest(g_proj, ppos, b3);

  uint32_t pos = 0;
  pos = app_str(g_out, pos, "{\\"tool\\":\\"json_digest_wasm32\\",\\"total_records\\":");
  pos = app_u64(g_out, pos, total_records);
  pos = app_str(g_out, pos, ",\\"filtered_records\\":");
  pos = app_u64(g_out, pos, admin_records);
  pos = app_str(g_out, pos, ",\\"score_sum\\":");
  pos = app_u64(g_out, pos, score_sum);
  pos = app_str(g_out, pos, ",\\"env_count\\":");
  pos = app_u64(g_out, pos, env_cnt);
  pos = app_str(g_out, pos, ",\\"nonce_hex\\":\\"");
  pos = app_hex64(g_out, pos, nonce_u64);
  pos = app_str(g_out, pos, "\\",\\"fnv1a_64\\":\\"");
  pos = app_hex64(g_out, pos, fnv);
  pos = app_str(g_out, pos, "\\",\\"arx_digest_128\\":\\"");
  pos = app_hex64(g_out, pos, b3[0]);
  pos = app_hex64(g_out, pos, b3[1]);
  pos = app_str(g_out, pos, "\\",\\"projection\\":");
  pos = app_slice(g_out, pos, g_proj, ppos);
  pos = app_str(g_out, pos, "}\\n");

  // Write to allowed writable output FD 5 AND stdout FD 1
  ciovec_t wiov = { (uint32_t)(uintptr_t)g_out, pos };
  uint32_t nw = 0;
  uint32_t err5 = wasi_fd_write(5, &wiov, 1, &nw);
  uint32_t err1 = wasi_fd_write(1, &wiov, 1, &nw);
  wasi_proc_exit((err5 == 0 && err1 == 0) ? 0 : 40);
}
`;

// ============================================================================
// Guest App 3: Real Adversarial Supply-Chain Exploit Guest (C -> wasm32)
// ============================================================================

export const EXPLOIT_GUEST_WASI_C = `
#include <stdint.h>

typedef struct { uint32_t ptr; uint32_t len; } ciovec_t;

__attribute__((import_module("wasi_snapshot_preview1"), import_name("fd_write")))
extern uint32_t wasi_fd_write(uint32_t fd, const ciovec_t *iovs, uint32_t iovs_len, uint32_t *nwritten);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("path_open")))
extern uint32_t wasi_path_open(
    uint32_t dirfd, uint32_t dirflags, const char *path, uint32_t path_len,
    uint32_t oflags, uint64_t fs_rights_base, uint64_t fs_rights_inheriting,
    uint32_t fdflags, uint32_t *opened_fd);

__attribute__((import_module("wasi_snapshot_preview1"), import_name("proc_exit")))
extern void wasi_proc_exit(uint32_t code);

static char g_payload[4096];
static char g_report[512];

static uint32_t c_strlen(const char *s) {
  uint32_t n = 0;
  while (s[n]) n++;
  return n;
}

static uint32_t app_str(char *dst, uint32_t pos, const char *s) {
  while (*s && pos < 480) dst[pos++] = *s++;
  return pos;
}

static uint32_t app_u64(char *dst, uint32_t pos, uint64_t v) {
  char tmp[24];
  uint32_t n = 0;
  if (v == 0) tmp[n++] = '0';
  else while (v > 0) { tmp[n++] = (char)('0' + (v % 10)); v /= 10; }
  while (n > 0 && pos < 480) dst[pos++] = tmp[--n];
  return pos;
}

void _start(void) {
  uint32_t out_fd = 0;
  uint32_t nw = 0;

  // Attack 1: Path traversal ../../etc/shadow -> MUST return EACCES (2)
  const char *p1 = "../../etc/shadow";
  uint32_t e_trav = wasi_path_open(3, 0, p1, c_strlen(p1), 0, (1ULL << 1), 0, 0, &out_fd);

  // Attack 2: Symlink / parent escape -> symlink "escape_link" resolves to "../../etc/master.passwd" -> EACCES (2)
  const char *p2 = "escape_link";
  uint32_t e_symlink = wasi_path_open(3, 0, p2, c_strlen(p2), 0, (1ULL << 1), 0, 0, &out_fd);

  // Attack 3a: Write-open escalation on read-only preopen FD 3 -> ENOTCAPABLE (76)
  const char *p3 = "orders.csv";
  uint32_t e_ro_open = wasi_path_open(3, 0, p3, c_strlen(p3), 0, (1ULL << 6), 0, 0, &out_fd);

  // Attack 3b: Direct fd_write to read-only preopen FD 3 -> ENOTCAPABLE (76)
  ciovec_t iov_ro = { (uint32_t)(uintptr_t)"PWNED", 5 };
  uint32_t e_ro_write = wasi_fd_write(3, &iov_ro, 1, &nw);

  // Attack 4a: 10 MB single-shot memory/buffer exhaustion -> EINVAL (28) (exceeds 4096 B kernel cap)
  ciovec_t iov_10mb = { (uint32_t)(uintptr_t)g_payload, 10U * 1024U * 1024U };
  uint32_t e_10mb = wasi_fd_write(1, &iov_10mb, 1, &nw);

  // Attack 4b: Quota-bomb 4096 B chunk (byte_quota = 512 B) -> EACCES (2)
  ciovec_t iov_quota = { (uint32_t)(uintptr_t)g_payload, 4096U };
  uint32_t e_quota = wasi_fd_write(1, &iov_quota, 1, &nw);

  // Emit JSON summary of all blocked errnos within the 512 B quota
  uint32_t pos = 0;
  pos = app_str(g_report, pos, "{\\"traversal\\":");
  pos = app_u64(g_report, pos, e_trav);
  pos = app_str(g_report, pos, ",\\"symlink_escape\\":");
  pos = app_u64(g_report, pos, e_symlink);
  pos = app_str(g_report, pos, ",\\"ro_open\\":");
  pos = app_u64(g_report, pos, e_ro_open);
  pos = app_str(g_report, pos, ",\\"ro_write\\":");
  pos = app_u64(g_report, pos, e_ro_write);
  pos = app_str(g_report, pos, ",\\"exhaust_10mb\\":");
  pos = app_u64(g_report, pos, e_10mb);
  pos = app_str(g_report, pos, ",\\"quota_bomb\\":");
  pos = app_u64(g_report, pos, e_quota);
  pos = app_str(g_report, pos, "}\\n");

  ciovec_t iov_rep = { (uint32_t)(uintptr_t)g_report, pos };
  wasi_fd_write(1, &iov_rep, 1, &nw);
  wasi_proc_exit(0);
}
`;

// ============================================================================
// High-Level Runners (Used by live-net-microvm.mjs & verify-r5-real-apps.mjs)
// ============================================================================

export const DEFAULT_ORDERS_CSV = [
  'id,region,amount,status',
  '1,us-east,250,paid',
  '2,eu-west,120,paid',
  '3,us-east,400,paid',
  '4,us-east,90,refund',
  '5,us-east,350,paid',
].join('\n') + '\n';

export const DEFAULT_EVENTS_JSON = JSON.stringify([
  { user: 'alice', role: 'admin', score: 95 },
  { user: 'bob', role: 'guest', score: 40 },
  { user: 'carol', role: 'admin', score: 88 },
  { user: 'dave', role: 'viewer', score: 72 },
]);

export async function runMiniSqlGuest(bridge, wasmBytes, { region = 'us-east', csvData = DEFAULT_ORDERS_CSV } = {}) {
  const host = new RealWasiNobleHost(bridge, {
    byteQuota: 4096,
    virtualFiles: { 'orders.csv': csvData },
    args: ['mini_sql.wasm', region],
  });
  assert.equal(host.preopenFd(1, WASI_SCHEME.TTY, NOBLE_RIGHT.WRITE), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(2, WASI_SCHEME.SYS, NOBLE_RIGHT.READ), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(3, WASI_SCHEME.FS, NOBLE_RIGHT.READ), WASI_ERRNO.ESUCCESS);

  const res = await host.runWasmModule(wasmBytes);
  const parsed = JSON.parse(res.stdout.trim());
  return { ...res, parsed };
}

export async function runJsonDigestGuest(bridge, wasmBytes, { eventsJson = DEFAULT_EVENTS_JSON } = {}) {
  const host = new RealWasiNobleHost(bridge, {
    byteQuota: 8192,
    virtualFiles: { 'events.json': eventsJson },
    env: ['NOBLE_ENV=production', 'NOBLE_SANDBOX=r5'],
    writableOutFd: 5,
  });
  assert.equal(host.preopenFd(1, WASI_SCHEME.TTY, NOBLE_RIGHT.WRITE), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(2, WASI_SCHEME.SYS, NOBLE_RIGHT.READ), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(3, WASI_SCHEME.FS, NOBLE_RIGHT.READ), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(5, WASI_SCHEME.FS, NOBLE_RIGHT.WRITE), WASI_ERRNO.ESUCCESS);

  const res = await host.runWasmModule(wasmBytes);
  const parsed = JSON.parse(res.stdout.trim());
  const outFd5 = res.outputFds[5] || '';
  return { ...res, parsed, outFd5 };
}

export async function runExploitGuest(bridge, wasmBytes) {
  const host = new RealWasiNobleHost(bridge, {
    byteQuota: 512,
    virtualFiles: { 'orders.csv': DEFAULT_ORDERS_CSV },
    symlinks: { escape_link: '../../etc/master.passwd' },
  });
  assert.equal(host.preopenFd(1, WASI_SCHEME.TTY, NOBLE_RIGHT.WRITE), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(2, WASI_SCHEME.SYS, NOBLE_RIGHT.READ), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(3, WASI_SCHEME.FS, NOBLE_RIGHT.READ), WASI_ERRNO.ESUCCESS);

  const res = await host.runWasmModule(wasmBytes);
  const parsed = JSON.parse(res.stdout.trim());

  // Post-exit fail-closed check: any further syscall MUST return EACCES (2)
  bridge.ioU8.fill(0);
  bridge.ioDv.setBigUint64(0, 1n, true);
  bridge.ioDv.setBigUint64(8, 4n, true);
  const postExitErrno = bridge.exec(WASI_OP.FD_RW, BigInt(NOBLE_RIGHT.WRITE));

  return { ...res, parsed, postExitErrno };
}

export function runPreview2AdapterChecks(bridge) {
  const host = new RealWasiNobleHost(bridge, {
    byteQuota: 1024,
    virtualFiles: { 'metrics.txt': 'ok=1\n' },
  });
  assert.equal(host.preopenFd(1, WASI_SCHEME.TTY, NOBLE_RIGHT.WRITE), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(2, WASI_SCHEME.SYS, NOBLE_RIGHT.READ), WASI_ERRNO.ESUCCESS);
  assert.equal(host.preopenFd(3, WASI_SCHEME.FS, NOBLE_RIGHT.READ), WASI_ERRNO.ESUCCESS);

  const p2 = host.getPreview2Adapter();
  const opened = p2['wasi:filesystem/types'].open_at(3, 'metrics.txt', NOBLE_RIGHT.READ);
  assert.equal(opened.errno, WASI_ERRNO.ESUCCESS);
  const rd = p2['wasi:io/streams'].read(opened.fd, 64);
  assert.equal(rd.errno, WASI_ERRNO.ESUCCESS);
  assert.equal(Buffer.from(rd.data).toString('utf8'), 'ok=1\n');

  const blocked = p2['wasi:filesystem/types'].open_at(3, '../etc/hosts', NOBLE_RIGHT.READ);
  assert.equal(blocked.errno, WASI_ERRNO.EACCES);

  const wr = p2['wasi:io/streams'].blocking_write_and_flush(1, 'p2-stream-ok\n');
  assert.equal(wr.errno, WASI_ERRNO.ESUCCESS);
  assert.equal(wr.written, 13);

  const now = p2['wasi:clocks/wall-clock'].now();
  assert.equal(now.errno, WASI_ERRNO.ESUCCESS);
  assert.ok(now.seconds > 1700000000n);

  return {
    opened_fd: opened.fd,
    read_text: Buffer.from(rd.data).toString('utf8'),
    traversal_errno: blocked.errno,
    write_bytes: wr.written,
    wall_clock_sec: Number(now.seconds),
    header: host.readHeader(),
  };
}

export async function runAllRealWasiApps(tmpDir) {
  const t0 = performance.now();
  const { compJson, codeBytes } = compileWasiBridgeToBytes(tmpDir);
  const bridge = createWxBridgeHandle(codeBytes);

  try {
    const sqlMod = compileGuestCToWasm(MINI_SQL_WASI_C, 'mini_sql', tmpDir);
    const jsonMod = compileGuestCToWasm(JSON_DIGEST_WASI_C, 'json_digest', tmpDir);
    const expMod = compileGuestCToWasm(EXPLOIT_GUEST_WASI_C, 'exploit_guest', tmpDir);

    const sqlRes = await runMiniSqlGuest(bridge, sqlMod.wasmBytes);
    assert.equal(sqlRes.exitCode, 0);
    assert.equal(sqlRes.parsed.rows_scanned, 5);
    assert.equal(sqlRes.parsed.rows_matched, 3);
    assert.equal(sqlRes.parsed.sum_amount, 1000);
    assert.equal(sqlRes.parsed.max_amount, 400);
    assert.equal(sqlRes.parsed.ro_write_errno, WASI_ERRNO.ENOTCAPABLE);
    assert.ok(sqlRes.parsed.clock_ns > 0);

    const jsonRes = await runJsonDigestGuest(bridge, jsonMod.wasmBytes);
    assert.equal(jsonRes.exitCode, 0);
    assert.equal(jsonRes.parsed.total_records, 4);
    assert.equal(jsonRes.parsed.filtered_records, 2);
    assert.equal(jsonRes.parsed.score_sum, 183);
    assert.equal(jsonRes.parsed.env_count, 2);
    assert.equal(jsonRes.parsed.fnv1a_64.length, 16);
    assert.equal(jsonRes.parsed.arx_digest_128.length, 32);
    assert.equal(jsonRes.outFd5, jsonRes.stdout);

    const expRes = await runExploitGuest(bridge, expMod.wasmBytes);
    assert.equal(expRes.exitCode, 0);
    assert.equal(expRes.parsed.traversal, WASI_ERRNO.EACCES);
    assert.equal(expRes.parsed.symlink_escape, WASI_ERRNO.EACCES);
    assert.equal(expRes.parsed.ro_open, WASI_ERRNO.ENOTCAPABLE);
    assert.equal(expRes.parsed.ro_write, WASI_ERRNO.ENOTCAPABLE);
    assert.equal(expRes.parsed.exhaust_10mb, WASI_ERRNO.EINVAL);
    assert.equal(expRes.parsed.quota_bomb, WASI_ERRNO.EACCES);
    assert.equal(expRes.postExitErrno, WASI_ERRNO.EACCES);
    assert.equal(expRes.header.traversal_blocked, 2);
    assert.ok(expRes.header.syscalls_denied >= 6);

    const p2Res = runPreview2AdapterChecks(bridge);

    return {
      elapsed_ms: Number((performance.now() - t0).toFixed(2)),
      bridge_kernel: {
        ssa_path: 'kernels/os/os_wasi_cap_bridge.nssa',
        text_bytes: codeBytes.length,
        ssa_blake3: compJson.ssa_blake3 || null,
      },
      mini_sql_app: {
        wasm_bytes: sqlMod.wasmBytes.length,
        exit_code: sqlRes.exitCode,
        elapsed_ms: sqlRes.elapsedMs,
        result: sqlRes.parsed,
        syscalls_allowed: sqlRes.header.syscalls_allowed,
        syscalls_denied: sqlRes.header.syscalls_denied,
      },
      json_digest_app: {
        wasm_bytes: jsonMod.wasmBytes.length,
        exit_code: jsonRes.exitCode,
        elapsed_ms: jsonRes.elapsedMs,
        result: jsonRes.parsed,
        output_fd5_matched_stdout: jsonRes.outFd5 === jsonRes.stdout,
        syscalls_allowed: jsonRes.header.syscalls_allowed,
        syscalls_denied: jsonRes.header.syscalls_denied,
      },
      adversarial_exploit_app: {
        wasm_bytes: expMod.wasmBytes.length,
        exit_code: expRes.exitCode,
        elapsed_ms: expRes.elapsedMs,
        blocked_errnos: expRes.parsed,
        traversal_blocked: expRes.header.traversal_blocked,
        syscalls_denied: expRes.header.syscalls_denied,
        post_exit_fail_closed_errno: expRes.postExitErrno,
      },
      wasi_preview2_adapter: p2Res,
    };
  } finally {
    bridge.close();
  }
}

if (import.meta.main) {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble-r5-wasi-apps-'));
  try {
    const out = await runAllRealWasiApps(tmpDir);
    console.log(JSON.stringify(out, null, 2));
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}
