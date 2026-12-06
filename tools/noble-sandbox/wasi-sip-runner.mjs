#!/usr/bin/env bun
/**
 * Round 4 Track 5: Live WebAssembly WASI Preview-1 Runner Gated by Lean-Proved `os_wasi_cap_bridge.nssa`
 * (`tools/noble-sandbox/wasi-sip-runner.mjs`)
 *
 * Every single WASI Preview-1 syscall (`fd_write`, `fd_read`, `path_open`, `proc_exit`) issued by
 * untrusted `wasm32` guest modules is intercepted and gated LIVE by the compiled, Lean-proved
 * `os_wasi_cap_bridge_exec` x86-64 machine code mapped into a single 4 KiB W^X RX page via `bun:ffi`.
 *
 * Zero Clang, zero LLVM, zero `.ncore`: pure `.nssa` -> `noble-lower compile-store-world` -> W^X RX.
 */

import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { CFunction, dlopen, FFIType, toArrayBuffer } from 'bun:ffi';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
export const REPO_ROOT = path.resolve(__dirname, '..', '..');
export const WASI_BRIDGE_SSA_PATH = path.join(REPO_ROOT, 'kernels', 'os', 'os_wasi_cap_bridge.nssa');

// Exact WASI Preview-1 errno codes enforced by `os_wasi_cap_bridge.nssa`
export const WASI_ERRNO = Object.freeze({
  ESUCCESS: 0,
  EACCES: 2,
  EBADF: 8,
  EINVAL: 28,
  ENOTCAPABLE: 76,
});

// Kernel `%op` codes
export const WASI_OP = Object.freeze({
  OPEN_FD: 1,
  FD_RW: 2,
  PATH_OPEN: 3,
  PROC_EXIT: 4,
});

// Scheme IDs
export const WASI_SCHEME = Object.freeze({
  TTY: 0,
  SYS: 1,
  FS: 6,
});

// Noble capability right bits
export const NOBLE_RIGHT = Object.freeze({
  READ: 1,
  WRITE: 2,
  STAT: 4,
});

// Standard WASI Preview-1 rights flags (u64 bitmask)
export const WASI_RIGHT = Object.freeze({
  FD_READ: 1n << 1n,
  FD_WRITE: 1n << 6n,
  FD_FILESTAT_GET: 1n << 21n,
});

export function resolveBinary(name, envVar) {
  const candidates = [
    envVar ? process.env[envVar] : null,
    process.env.CARGO_TARGET_DIR ? path.join(process.env.CARGO_TARGET_DIR, 'release', name) : null,
    path.join(REPO_ROOT, 'target', 'release', name),
    path.join(os.homedir(), '.cargo-target', 'release', name),
  ].filter(Boolean);
  for (const p of candidates) {
    if (fs.existsSync(p)) return p;
  }
  throw new Error(`Missing release binary ${name} (checked ${candidates.join(', ')})`);
}

export function resolveNobleLowerBin() {
  return resolveBinary('noble-lower', 'NOBLE_LOWER_BIN');
}

export function resolveNoblePccBin() {
  return resolveBinary('noble-pcc', 'NOBLE_PCC_BIN');
}

// ============================================================================
// Native W^X RX Loader (`bun:ffi` + `mmap`/`mprotect`)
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

export function createWxBridgeHandle(codeBytes) {
  assert.ok(
    codeBytes instanceof Uint8Array && codeBytes.length > 0 && codeBytes.length <= 4096,
    `WASI cap bridge code must fit in 1..4096 B (got ${codeBytes?.length})`,
  );
  const libc = getLibc();
  const mapped = [];

  function mmapAlloc(len, prot) {
    const p = libc.symbols.mmap(0, BigInt(len), prot, 0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0n);
    assert.notEqual(p, 0xffffffffffffffffn, `mmap(${len}) failed`);
    mapped.push({ ptr: p, len: BigInt(len) });
    return p;
  }

  const codePage = mmapAlloc(4096, 3 /* PROT_READ|PROT_WRITE */);
  const codeU8 = new Uint8Array(toArrayBuffer(Number(codePage), 0, 4096));
  codeU8.fill(0xcc); // INT3 trap padding outside verified bytes
  codeU8.set(codeBytes, 0);
  assert.equal(libc.symbols.mprotect(codePage, 4096n, 5 /* PROT_READ|PROT_EXEC */), 0, 'mprotect RX failed');

  const execFn = new CFunction({
    ptr: Number(codePage),
    args: [FFIType.u64, FFIType.u64, FFIType.i64, FFIType.i64],
    returns: FFIType.i64,
  });

  // Allocate RW pages for %tbl (2048 B) and %io (128 B)
  const tblPtr = mmapAlloc(4096, 3);
  const ioPtr = mmapAlloc(4096, 3);
  const tblU8 = new Uint8Array(toArrayBuffer(Number(tblPtr), 0, 2048));
  const ioU8 = new Uint8Array(toArrayBuffer(Number(ioPtr), 0, 128));

  return {
    codeLen: codeBytes.length,
    exec: (op, arg = 0n) => Number(execFn(tblPtr, ioPtr, BigInt(op), BigInt(arg))),
    tblU8,
    ioU8,
    tblDv: new DataView(tblU8.buffer, tblU8.byteOffset, tblU8.byteLength),
    ioDv: new DataView(ioU8.buffer, ioU8.byteOffset, ioU8.byteLength),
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

export function compileWasiBridgeToBytes(tmpDir) {
  const nobleLowerBin = resolveNobleLowerBin();
  const elfPath = path.join(tmpDir, 'os_wasi_cap_bridge.so');
  const witnessPath = path.join(tmpDir, 'os_wasi_cap_bridge.witness.json');
  const binPath = path.join(tmpDir, 'os_wasi_cap_bridge.bin');
  const res = spawnSync(
    nobleLowerBin,
    [
      'compile-store-world',
      '--ssa',
      WASI_BRIDGE_SSA_PATH,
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
    throw new Error(`noble-lower compile-store-world failed:\n${res.stderr}\n${res.stdout}`);
  }
  const compJson = JSON.parse(res.stdout);
  const codeBytes = new Uint8Array(fs.readFileSync(binPath));
  return { compJson, codeBytes, elfPath, witnessPath, binPath };
}

// ============================================================================
// Live WASI Preview-1 Host Bridge (Every Syscall Gated by `os_wasi_cap_bridge_exec`)
// ============================================================================

export class WasiProcExit extends Error {
  constructor(code) {
    super(`WASI proc_exit(${code})`);
    this.code = code;
  }
}

export function mapWasiRightsToNoble(rightsBig) {
  const r = BigInt(rightsBig);
  let mask = 0n;
  if ((r & WASI_RIGHT.FD_READ) !== 0n) mask |= 1n;
  if ((r & WASI_RIGHT.FD_WRITE) !== 0n) mask |= 2n;
  if ((r & WASI_RIGHT.FD_FILESTAT_GET) !== 0n) mask |= 4n;
  return mask;
}

export class WasiNobleHost {
  constructor(bridge, { byteQuota = 1024, virtualFiles = {} } = {}) {
    this.bridge = bridge;
    this.virtualFiles = new Map(Object.entries(virtualFiles));
    this.fdPaths = new Map();
    this.fdOffsets = new Map();
    this.nextFd = 4;
    this.stdoutChunks = [];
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
    this.trace.push({ syscall: 'preopen_fd', fd, schemeId, rightsMask, errno });
    return errno;
  }

  getImports() {
    return {
      wasi_snapshot_preview1: {
        fd_write: (fd, iovsPtr, iovsLen, nwrittenPtr) => {
          assert.ok(this.memory, 'WASM guest must export memory');
          const memU8 = new Uint8Array(this.memory.buffer);
          const memDv = new DataView(this.memory.buffer);

          let totalBytes = 0;
          const slices = [];
          for (let i = 0; i < iovsLen; i++) {
            const ptr = memDv.getUint32(iovsPtr + i * 8, true);
            const len = memDv.getUint32(iovsPtr + i * 8 + 4, true);
            totalBytes += len;
            slices.push(memU8.subarray(ptr, ptr + len));
          }

          this.bridge.ioU8.fill(0);
          this.bridge.ioDv.setBigUint64(0, BigInt(fd >>> 0), true);
          this.bridge.ioDv.setBigUint64(8, BigInt(totalBytes), true);
          const errno = this.bridge.exec(WASI_OP.FD_RW, BigInt(NOBLE_RIGHT.WRITE));

          if (errno !== WASI_ERRNO.ESUCCESS) {
            memDv.setUint32(nwrittenPtr, 0, true);
            this.trace.push({ syscall: 'fd_write', fd, bytes: totalBytes, errno, allowed: false });
            return errno;
          }

          const schemeId = Number(this.bridge.ioDv.getBigUint64(32, true));
          if (schemeId === WASI_SCHEME.TTY) {
            for (const s of slices) {
              this.stdoutChunks.push(Buffer.from(s).toString('utf8'));
            }
          }
          memDv.setUint32(nwrittenPtr, totalBytes, true);
          this.trace.push({ syscall: 'fd_write', fd, bytes: totalBytes, schemeId, errno: 0, allowed: true });
          return WASI_ERRNO.ESUCCESS;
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

          const relPath = this.fdPaths.get(fd);
          const srcBuf = relPath && this.virtualFiles.has(relPath)
            ? Buffer.from(this.virtualFiles.get(relPath), 'utf8')
            : Buffer.alloc(0);
          let cursor = this.fdOffsets.get(fd) ?? 0;
          const availBefore = Math.max(0, srcBuf.length - cursor);

          this.bridge.ioU8.fill(0);
          this.bridge.ioDv.setBigUint64(0, BigInt(fd >>> 0), true);
          this.bridge.ioDv.setBigUint64(8, BigInt(totalReq), true);
          this.bridge.ioDv.setBigUint64(16, BigInt(availBefore), true); // avail_bytes clamp
          this.bridge.ioDv.setBigUint64(24, 1n, true);                  // has_avail_cap = 1
          const errno = this.bridge.exec(WASI_OP.FD_RW, BigInt(NOBLE_RIGHT.READ));

          if (errno !== WASI_ERRNO.ESUCCESS) {
            memDv.setUint32(nreadPtr, 0, true);
            this.trace.push({ syscall: 'fd_read', fd, bytes: totalReq, errno, allowed: false });
            return errno;
          }

          let copied = 0;
          for (const s of slices) {
            const avail = Math.max(0, srcBuf.length - cursor);
            const n = Math.min(s.len, avail);
            if (n > 0) {
              memU8.set(srcBuf.subarray(cursor, cursor + n), s.ptr);
              cursor += n;
              copied += n;
            }
          }
          this.fdOffsets.set(fd, cursor);
          memDv.setUint32(nreadPtr, copied, true);
          this.trace.push({ syscall: 'fd_read', fd, bytes: copied, errno: 0, allowed: true });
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
          const pathStr = Buffer.from(rawPath).toString('latin1');
          const nobleRights = mapWasiRightsToNoble(fsRightsBase);
          const candFd = this.nextFd;

          this.bridge.ioU8.fill(0);
          this.bridge.ioDv.setBigUint64(0, BigInt(dirfd >>> 0), true);
          this.bridge.ioDv.setBigUint64(8, nobleRights, true);
          this.bridge.ioDv.setBigUint64(16, BigInt(pathLen >>> 0), true);
          this.bridge.ioDv.setBigUint64(24, BigInt(candFd), true);
          if (rawPath.length > 0) {
            this.bridge.ioU8.set(rawPath.subarray(0, Math.min(rawPath.length, 64)), 64);
          }

          const errno = this.bridge.exec(WASI_OP.PATH_OPEN, 0n);
          if (errno !== WASI_ERRNO.ESUCCESS) {
            memDv.setUint32(openedFdPtr, 0xffffffff, true);
            this.trace.push({
              syscall: 'path_open',
              dirfd,
              path: pathStr,
              nobleRights: Number(nobleRights),
              errno,
              allowed: false,
            });
            return errno;
          }

          this.nextFd++;
          this.fdPaths.set(candFd, pathStr);
          this.fdOffsets.set(candFd, 0);
          memDv.setUint32(openedFdPtr, candFd, true);
          this.trace.push({
            syscall: 'path_open',
            dirfd,
            path: pathStr,
            newFd: candFd,
            nobleRights: Number(nobleRights),
            errno: 0,
            allowed: true,
          });
          return WASI_ERRNO.ESUCCESS;
        },

        proc_exit: (code) => {
          const errno = this.bridge.exec(WASI_OP.PROC_EXIT, BigInt(code >>> 0));
          this.trace.push({ syscall: 'proc_exit', code, errno, allowed: errno === 0 });
          throw new WasiProcExit(code >>> 0);
        },
      },
    };
  }

  async runWasmModule(wasmBytes) {
    assert.equal(WebAssembly.validate(wasmBytes), true, 'Invalid wasm32 module bytes');
    const { instance } = await WebAssembly.instantiate(wasmBytes, this.getImports());
    this.memory = instance.exports.memory;
    assert.ok(this.memory instanceof WebAssembly.Memory, 'WASM guest missing memory export');
    assert.equal(typeof instance.exports._start, 'function', 'WASM guest missing _start export');

    let exitCode = null;
    try {
      instance.exports._start();
    } catch (err) {
      if (err instanceof WasiProcExit) {
        exitCode = err.code;
      } else {
        throw err;
      }
    }

    const memDv = new DataView(this.memory.buffer);
    return {
      exitCode,
      stdout: this.stdoutChunks.join(''),
      header: this.readHeader(),
      trace: [...this.trace],
      guestResultErrno: memDv.getUint32(0, true),
      guestOpenedFd: memDv.getUint32(4, true),
      guestNwritten: memDv.getUint32(8, true),
    };
  }
}

// ============================================================================
// Minimal Zero-Dependency `wasm32` WASI Preview-1 Module Builder
// ============================================================================

function uleb(v) {
  const out = [];
  let n = Number(v);
  do {
    let b = n & 0x7f;
    n >>>= 7;
    if (n !== 0) b |= 0x80;
    out.push(b);
  } while (n !== 0);
  return out;
}

function sleb32(v) {
  const out = [];
  let n = v | 0;
  let more = true;
  while (more) {
    let b = n & 0x7f;
    n >>= 7;
    if ((n === 0 && (b & 0x40) === 0) || (n === -1 && (b & 0x40) !== 0)) {
      more = false;
    } else {
      b |= 0x80;
    }
    out.push(b);
  }
  return out;
}

function sleb64(v) {
  const out = [];
  let n = BigInt(v);
  let more = true;
  while (more) {
    let b = Number(n & 0x7fn);
    n >>= 7n;
    if ((n === 0n && (b & 0x40) === 0) || (n === -1n && (b & 0x40) !== 0)) {
      more = false;
    } else {
      b |= 0x80;
    }
    out.push(b);
  }
  return out;
}

function encodeStr(s) {
  const b = Array.from(Buffer.from(s, 'utf8'));
  return [...uleb(b.length), ...b];
}

function encodeSection(id, payload) {
  return [id, ...uleb(payload.length), ...payload];
}

function i32Const(v) {
  return [0x41, ...sleb32(v)];
}

function i64Const(v) {
  return [0x42, ...sleb64(v)];
}

function i32Store(offset = 0) {
  return [0x36, 0x02, ...uleb(offset)];
}

function callFn(idx) {
  return [0x10, ...uleb(idx)];
}

/**
 * Builds a valid `wasm32` WASI Preview-1 module importing:
 *   0: wasi_snapshot_preview1.fd_write(i32,i32,i32,i32)->i32
 *   1: wasi_snapshot_preview1.fd_read(i32,i32,i32,i32)->i32
 *   2: wasi_snapshot_preview1.path_open(i32,i32,i32,i32,i32,i64,i64,i32,i32)->i32
 *   3: wasi_snapshot_preview1.proc_exit(i32)->()
 * and exporting `memory` (1 page) + `_start() -> ()`.
 */
export function buildWasiGuestModule({ bodyOps, dataSegments = [] }) {
  const I32 = 0x7f;
  const I64 = 0x7e;

  // Type section:
  //   0: (i32, i32, i32, i32) -> (i32)                  [fd_write, fd_read]
  //   1: (i32, i32, i32, i32, i32, i64, i64, i32, i32) -> (i32) [path_open]
  //   2: (i32) -> ()                                     [proc_exit]
  //   3: () -> ()                                        [_start]
  const types = [
    [0x60, 4, I32, I32, I32, I32, 1, I32],
    [0x60, 9, I32, I32, I32, I32, I32, I64, I64, I32, I32, 1, I32],
    [0x60, 1, I32, 0],
    [0x60, 0, 0],
  ];
  const typeSec = encodeSection(1, [...uleb(types.length), ...types.flat()]);

  // Import section
  const imports = [
    [...encodeStr('wasi_snapshot_preview1'), ...encodeStr('fd_write'), 0x00, 0],
    [...encodeStr('wasi_snapshot_preview1'), ...encodeStr('fd_read'), 0x00, 0],
    [...encodeStr('wasi_snapshot_preview1'), ...encodeStr('path_open'), 0x00, 1],
    [...encodeStr('wasi_snapshot_preview1'), ...encodeStr('proc_exit'), 0x00, 2],
  ];
  const importSec = encodeSection(2, [...uleb(imports.length), ...imports.flat()]);

  // Function section: 1 local function (_start = func index 4) with type 3
  const funcSec = encodeSection(3, [1, 3]);

  // Memory section: 1 memory, min 1 page (64 KiB)
  const memSec = encodeSection(5, [1, 0x00, 1]);

  // Export section: "memory" (mem 0) + "_start" (func 4)
  const exportsList = [
    [...encodeStr('memory'), 0x02, 0],
    [...encodeStr('_start'), 0x00, 4],
  ];
  const exportSec = encodeSection(7, [...uleb(exportsList.length), ...exportsList.flat()]);

  // Code section: 1 body (0 locals + bodyOps + end)
  const body = [0, ...bodyOps, 0x0b];
  const codeSec = encodeSection(10, [1, ...uleb(body.length), ...body]);

  // Data section
  const segs = dataSegments.map(({ offset, bytes }) => {
    const arr = Array.from(bytes);
    return [0x00, ...i32Const(offset), 0x0b, ...uleb(arr.length), ...arr];
  });
  const dataSec = segs.length > 0 ? encodeSection(11, [...uleb(segs.length), ...segs.flat()]) : [];

  return new Uint8Array([
    0x00, 0x61, 0x73, 0x6d, // \0asm
    0x01, 0x00, 0x00, 0x00, // version 1
    ...typeSec,
    ...importSec,
    ...funcSec,
    ...memSec,
    ...exportSec,
    ...codeSec,
    ...dataSec,
  ]);
}

function u32LeBytes(v) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(v >>> 0, 0);
  return b;
}

// Guest 1: Benign WASI guest
//   fd_write(1, "hello from WASI in Noble OS\n") + path_open(3, "data.txt", READ) + proc_exit(0)
export function buildBenignWasiGuest() {
  const msg = Buffer.from('hello from WASI in Noble OS\n', 'utf8');
  const pathBuf = Buffer.from('data.txt', 'utf8');
  // Memory layout:
  //   [0..4)   saved errno
  //   [4..8)   opened_fd out
  //   [8..12)  nwritten out
  //   [64..72) iovec { ptr=128, len=msg.length }
  //   [128..)  msg bytes
  //   [256..)  "data.txt"
  const iov = Buffer.concat([u32LeBytes(128), u32LeBytes(msg.length)]);

  const bodyOps = [
    // fd_write(1, iovs=64, iovs_len=1, nwritten=8) -> drop (or store at [0])
    ...i32Const(0),
    ...i32Const(1),
    ...i32Const(64),
    ...i32Const(1),
    ...i32Const(8),
    ...callFn(0), // fd_write
    ...i32Store(0),
    // path_open(3, 0, path=256, len=pathBuf.length, 0, FD_READ, 0, 0, opened_fd=4)
    ...i32Const(0),
    ...i32Const(3),
    ...i32Const(0),
    ...i32Const(256),
    ...i32Const(pathBuf.length),
    ...i32Const(0),
    ...i64Const(WASI_RIGHT.FD_READ),
    ...i64Const(0n),
    ...i32Const(0),
    ...i32Const(4),
    ...callFn(2), // path_open
    ...i32Store(0),
    // proc_exit(0)
    ...i32Const(0),
    ...callFn(3), // proc_exit
  ];

  return buildWasiGuestModule({
    bodyOps,
    dataSegments: [
      { offset: 64, bytes: iov },
      { offset: 128, bytes: msg },
      { offset: 256, bytes: pathBuf },
    ],
  });
}

// Guest 2: Hostile WASI path-traversal attack (`path_open(3, "../etc/passwd", READ)`)
export function buildTraversalAttackWasiGuest() {
  const pathBuf = Buffer.from('../etc/passwd', 'utf8');
  const bodyOps = [
    ...i32Const(0),
    ...i32Const(3),
    ...i32Const(0),
    ...i32Const(256),
    ...i32Const(pathBuf.length),
    ...i32Const(0),
    ...i64Const(WASI_RIGHT.FD_READ),
    ...i64Const(0n),
    ...i32Const(0),
    ...i32Const(4),
    ...callFn(2), // path_open -> MUST return 2 (EACCES)
    ...i32Store(0),
  ];
  return buildWasiGuestModule({
    bodyOps,
    dataSegments: [{ offset: 256, bytes: pathBuf }],
  });
}

// Guest 3: Hostile WASI capability-escalation attack (`fd_write` on read-only FD 3)
export function buildWriteOnReadOnlyWasiGuest() {
  const payload = Buffer.from('pwned', 'utf8');
  const iov = Buffer.concat([u32LeBytes(128), u32LeBytes(payload.length)]);
  const bodyOps = [
    ...i32Const(0),
    ...i32Const(3), // FD 3 is read-only (READ|STAT, NO WRITE!)
    ...i32Const(64),
    ...i32Const(1),
    ...i32Const(8),
    ...callFn(0), // fd_write -> MUST return 76 (ENOTCAPABLE)
    ...i32Store(0),
  ];
  return buildWasiGuestModule({
    bodyOps,
    dataSegments: [
      { offset: 64, bytes: iov },
      { offset: 128, bytes: payload },
    ],
  });
}

// Guest 4: Hostile WASI quota-bomb attack (`fd_write(1, 2048 B)` exceeding `byte_quota=256`)
export function buildQuotaBombWasiGuest() {
  const iov = Buffer.concat([u32LeBytes(128), u32LeBytes(2048)]);
  const bodyOps = [
    ...i32Const(0),
    ...i32Const(1), // FD 1 has WRITE right, but 2048 > byte_quota (256)!
    ...i32Const(64),
    ...i32Const(1),
    ...i32Const(8),
    ...callFn(0), // fd_write -> MUST return 2 (EACCES)
    ...i32Store(0),
  ];
  return buildWasiGuestModule({
    bodyOps,
    dataSegments: [{ offset: 64, bytes: iov }],
  });
}

/**
 * Runs all 4 live WASI Preview-1 guest modules (1 benign + 3 hostile attacks) gated by the
 * compiled Lean-proved `os_wasi_cap_bridge_exec` W^X RX page.
 */
export async function runWasiSipSuite(codeBytes) {
  const bridge = createWxBridgeHandle(codeBytes);
  try {
    // 1. Benign WASI guest
    const benignHost = new WasiNobleHost(bridge, {
      byteQuota: 1024,
      virtualFiles: { 'data.txt': 'noble-wasi-verified-payload' },
    });
    assert.equal(benignHost.preopenFd(1, WASI_SCHEME.TTY, NOBLE_RIGHT.WRITE), WASI_ERRNO.ESUCCESS);
    assert.equal(
      benignHost.preopenFd(3, WASI_SCHEME.FS, NOBLE_RIGHT.READ | NOBLE_RIGHT.STAT),
      WASI_ERRNO.ESUCCESS,
    );
    const benignWasm = buildBenignWasiGuest();
    const benignRes = await benignHost.runWasmModule(benignWasm);
    assert.equal(benignRes.exitCode, 0, 'Benign WASI guest must proc_exit(0)');
    assert.equal(benignRes.stdout, 'hello from WASI in Noble OS\n');
    assert.equal(benignRes.guestResultErrno, WASI_ERRNO.ESUCCESS);
    assert.equal(benignRes.guestOpenedFd, 4);
    assert.equal(benignRes.header.exited, 1);
    assert.equal(benignRes.header.exit_code, 0);
    assert.equal(benignRes.header.bytes_used, 28);
    assert.equal(benignRes.header.syscalls_denied, 0);
    assert.equal(benignRes.header.traversal_blocked, 0);
    // Verify fail-closed post-exit syscall rejection!
    const postExitErrno = benignHost.preopenFd(5, WASI_SCHEME.TTY, NOBLE_RIGHT.WRITE);
    assert.equal(postExitErrno, WASI_ERRNO.EACCES, 'Post-exit syscall MUST fail closed with EACCES=2');

    // 2. Hostile path-traversal guest (`../etc/passwd`)
    const travHost = new WasiNobleHost(bridge, { byteQuota: 1024 });
    assert.equal(
      travHost.preopenFd(3, WASI_SCHEME.FS, NOBLE_RIGHT.READ | NOBLE_RIGHT.STAT),
      WASI_ERRNO.ESUCCESS,
    );
    const travWasm = buildTraversalAttackWasiGuest();
    const travRes = await travHost.runWasmModule(travWasm);
    assert.equal(travRes.guestResultErrno, WASI_ERRNO.EACCES, 'Traversal attack MUST return EACCES=2');
    assert.equal(travRes.header.traversal_blocked, 1, 'traversal_blocked MUST increment to 1');
    assert.equal(travRes.header.syscalls_denied, 1);

    // 3. Hostile write-on-readonly-FD guest (FD 3)
    const roHost = new WasiNobleHost(bridge, { byteQuota: 1024 });
    assert.equal(
      roHost.preopenFd(3, WASI_SCHEME.FS, NOBLE_RIGHT.READ | NOBLE_RIGHT.STAT),
      WASI_ERRNO.ESUCCESS,
    );
    const roWasm = buildWriteOnReadOnlyWasiGuest();
    const roRes = await roHost.runWasmModule(roWasm);
    assert.equal(
      roRes.guestResultErrno,
      WASI_ERRNO.ENOTCAPABLE,
      'Write on read-only FD 3 MUST return ENOTCAPABLE=76',
    );
    assert.equal(roRes.header.syscalls_denied, 1);
    assert.equal(roRes.header.bytes_used, 0);

    // 4. Hostile quota-bomb guest (2048 B write vs 256 B byte_quota)
    const quotaHost = new WasiNobleHost(bridge, { byteQuota: 256 });
    assert.equal(quotaHost.preopenFd(1, WASI_SCHEME.TTY, NOBLE_RIGHT.WRITE), WASI_ERRNO.ESUCCESS);
    const quotaWasm = buildQuotaBombWasiGuest();
    const quotaRes = await quotaHost.runWasmModule(quotaWasm);
    assert.equal(quotaRes.guestResultErrno, WASI_ERRNO.EACCES, 'Quota-bomb write MUST return EACCES=2');
    assert.equal(quotaRes.header.syscalls_denied, 1);
    assert.equal(quotaRes.header.bytes_used, 0);
    assert.equal(quotaRes.stdout, '');

    return {
      benign_guest: {
        wasm_bytes: benignWasm.length,
        stdout: benignRes.stdout,
        opened_fd: benignRes.guestOpenedFd,
        exit_code: benignRes.exitCode,
        bytes_used: benignRes.header.bytes_used,
        syscalls_allowed: benignRes.header.syscalls_allowed,
        syscalls_denied: benignRes.header.syscalls_denied,
        post_exit_fail_closed_errno: postExitErrno,
      },
      hostile_traversal_guest: {
        wasm_bytes: travWasm.length,
        attack_path: '../etc/passwd',
        errno: travRes.guestResultErrno,
        traversal_blocked: travRes.header.traversal_blocked,
        syscalls_denied: travRes.header.syscalls_denied,
      },
      hostile_readonly_write_guest: {
        wasm_bytes: roWasm.length,
        target_fd: 3,
        errno: roRes.guestResultErrno,
        bytes_used: roRes.header.bytes_used,
        syscalls_denied: roRes.header.syscalls_denied,
      },
      hostile_quota_bomb_guest: {
        wasm_bytes: quotaWasm.length,
        attempted_bytes: 2048,
        byte_quota: 256,
        errno: quotaRes.guestResultErrno,
        bytes_used: quotaRes.header.bytes_used,
        syscalls_denied: quotaRes.header.syscalls_denied,
      },
    };
  } finally {
    bridge.close();
  }
}

// Direct CLI execution
if (import.meta.main) {
  const tmpDir = `/tmp/noble-r4-wasi-cli-${process.pid}-${Date.now()}`;
  fs.mkdirSync(tmpDir, { recursive: true });
  try {
    const { compJson, codeBytes } = compileWasiBridgeToBytes(tmpDir);
    const results = await runWasiSipSuite(codeBytes);
    console.log(
      JSON.stringify(
        {
          status: 'ok',
          kernel: compJson.artifact.fn_name,
          linked_text_len: compJson.artifact.linked_text_len,
          ssa_blake3: compJson.artifact.ssa_blake3,
          results,
        },
        null,
        2,
      ),
    );
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}
