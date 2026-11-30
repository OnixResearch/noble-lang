#!/usr/bin/env bun
/**
 * GPU-HW-35: Byte-Level `.nssa` (`u8` Slices + Tagged `enum`/`match`) & Self-Hosting Step 1
 *
 * Verifies:
 *  1. Module 1 — RESP/HTTP-Style Byte Wire Lexer (`wire_lexer.nssa`):
 *     - Uses `buf.u8 %input`, `slice.view.u8`, `slice.load.u8`, `slice.len.u8`,
 *       `enum WireTok { Bulk(i64), Simple(i64), Integer(i64), Err(i64) }`, exhaustive `match`,
 *       `struct LexStats { bulk: i64, simple: i64, ints: i64, errs: i64 }`, and helper calls
 *       (`classify_wire_byte`, `mix_byte`).
 *     - Classifies and checksums 1,048,576 bytes (1 MB) of real Redis RESP protocol messages
 *       (`$`, `+`, `:`, `-` lines separated by `\r\n`, properly handling bulk-string payload lines).
 *     - Verifies `zero_alloca_verified === true`, `affine_cert.proven_disjoint_buffers === true`,
 *       `llvm_audit.passed === true`.
 *     - Alive2 v21.0: Proves `raw.ll` -> `o3.ll` refinement `SOUND` on the `enum`-returning
 *       classifier helper `classify_wire_byte` (and `mix_byte`).
 *     - Head-to-head 1 MB benchmark vs equivalent Clang 21 `-O3 -march=native` C and
 *       Rust 1.96 `-O -C target-cpu=native` Rust with bit-exact identical token counts & checksum!
 *  2. Module 2 — Verified Fixed-Pool Slab Arena Allocator (`slab_arena.nssa`):
 *     - Uses linear `buf %slots`, `slice.view`, `slice.load`, `slice.store`, `struct SlabHdr`,
 *       and `enum AllocRes { Ok(i64), Full(i64) }` to run deterministic bounded
 *       allocate / free / coalesce cycles.
 *     - Proves `zero_alloca_verified === true`, Alive2 `SOUND` on `slab_check_alloc_tag`,
 *       zero-OOB via guard sentinels around buffers, and bit-exact parity against both C and
 *       independent JS BigInt references!
 *  3. Negative Controls:
 *     - Non-exhaustive `match` (`E_ENUM_NON_EXHAUSTIVE`) refused
 *     - Unknown variant in `enum.new` and `match` (`E_ENUM_UNKNOWN_VARIANT`) refused
 *     - Overlapping `buf.u8` linear buffer call (`E_AFFINE_ALIAS_VIOLATION`) refused
 *     - OOB `slice.load.u8` / `slice.store.u8` safety + unsigned zero-extension (0..255) verified
 *       live with guard sentinels untouched and zero crash/UB!
 */

import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const TARGET_DIR =
  process.env.CARGO_TARGET_DIR || '/home/brittonr/.cargo-target-hw35';
const LOWER_BIN = `${TARGET_DIR}/release/noble-gpu-lower`;

const LLVM21_BIN =
  process.env.NOBLE_LLVM21_BIN_DIR ||
  '/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin';
const CLANG_BIN =
  process.env.NOBLE_CLANG_BIN ||
  '/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang';
const RUSTC_BIN =
  process.env.NOBLE_RUSTC_BIN ||
  '/nix/store/1yvh3d6y3fj3xk2dgwczrp1dj5svd92c-rust-default-1.96.0-nightly-2026-03-21/bin/rustc';
const ALIVE2_BIN =
  process.env.NOBLE_ALIVE2_BIN ||
  '/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv';

const ONE_MB = 1_048_576;
const MASK64 = (1n << 64n) - 1n;
const FNV_PRIME = 1099511628211n;
const FNV_INIT = 1469598103934665603n;

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERTION FAILED: ${msg}`);
}

function runCmd(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    encoding: opts.encoding ?? 'utf8',
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  return {
    status: res.status ?? -1,
    stdout: res.stdout || '',
    stderr: res.stderr || '',
    signal: res.signal || null,
    error: res.error,
  };
}

function toI64(v) {
  const u = v & MASK64;
  return u >= 1n << 63n ? u - (1n << 64n) : u;
}

// ---------------------------------------------------------------------------
// Module 1: 1 MB Redis RESP Wire Protocol Stream + Independent JS Reference
// ---------------------------------------------------------------------------

function generateResp1MB() {
  const templates = [
    '$12\r\nhello_noble!\r\n',
    '+OK\r\n',
    ':42\r\n',
    '-ERR unknown command\r\n',
    '$16\r\nstream_wire_data\r\n',
    '+PONG\r\n',
    ':1048576\r\n',
    '-ERR syntax_error\r\n',
    '$8\r\nzero_all\r\n',
    '+QUEUED\r\n',
    ':9999991\r\n',
    '$20\r\nverified_u8_slicing!\r\n',
  ];
  const out = Buffer.alloc(ONE_MB);
  let pos = 0;
  let idx = 0;
  while (pos < ONE_MB) {
    const msg = templates[idx % templates.length];
    idx += 1;
    const rem = ONE_MB - pos;
    if (msg.length <= rem) {
      out.write(msg, pos, 'ascii');
      pos += msg.length;
    } else if (rem >= 3) {
      // Fill remaining bytes with a valid Simple string `+<pads>\r\n`
      out[pos] = 43; // '+'
      for (let k = 1; k < rem - 2; k++) out[pos + k] = 88; // 'X'
      out[pos + rem - 2] = 13; // '\r'
      out[pos + rem - 1] = 10; // '\n'
      pos = ONE_MB;
    } else if (rem === 2) {
      out[pos] = 13;
      out[pos + 1] = 10;
      pos = ONE_MB;
    } else {
      out[pos] = 43;
      pos = ONE_MB;
    }
  }
  return out;
}

function refLexRespWire(buf) {
  let bulk = 0n;
  let simple = 0n;
  let ints = 0n;
  let errs = 0n;
  let h = FNV_INIT;
  let atStart = 1;
  let prevCr = 0;
  let inBulkBody = 0;

  for (let i = 0; i < buf.length; i++) {
    const b = BigInt(buf[i]);
    let h1 = toI64((h ^ b) * FNV_PRIME);
    const isCr = buf[i] === 13 ? 1 : 0;
    const isLf = buf[i] === 10 ? 1 : 0;
    const nextAtStart = prevCr & isLf;

    if (atStart) {
      if (inBulkBody) {
        inBulkBody = 0;
        h = h1;
      } else if (buf[i] === 36) {
        bulk += 1n;
        inBulkBody = 1;
        h = toI64(h1 ^ b);
      } else if (buf[i] === 43) {
        simple += 1n;
        inBulkBody = 0;
        h = toI64(h1 + b);
      } else if (buf[i] === 58) {
        ints += 1n;
        inBulkBody = 0;
        h = toI64(h1 ^ b);
      } else {
        errs += 1n;
        inBulkBody = 0;
        h = toI64(h1 - b);
      }
    } else {
      h = h1;
    }
    atStart = nextAtStart;
    prevCr = isCr;
  }

  return { bulk, simple, ints, errs, checksum: h };
}

const WIRE_LEXER_NSSA = `// GPU-HW-35 Module 1: Self-hosted RESP/HTTP Byte Wire Lexer in .nssa
enum WireTok {
  Bulk(i64),
  Simple(i64),
  Integer(i64),
  Err(i64),
}

struct LexStats {
  bulk: i64,
  simple: i64,
  ints: i64,
  errs: i64,
}

struct LexState {
  stats: LexStats,
  checksum: i64,
  at_start: i64,
  prev_cr: i64,
  in_bulk_body: i64,
}

fn classify_wire_byte(%b: i64) -> WireTok {
  %is_bulk = i64.eq %b, 36
  %t0 = if %is_bulk {
    %v = enum.new WireTok::Bulk(%b)
    yield %v
  } else {
    %is_simple = i64.eq %b, 43
    %t1 = if %is_simple {
      %v = enum.new WireTok::Simple(%b)
      yield %v
    } else {
      %is_int = i64.eq %b, 58
      %t2 = if %is_int {
        %v = enum.new WireTok::Integer(%b)
        yield %v
      } else {
        %v = enum.new WireTok::Err(%b)
        yield %v
      }
      yield %t2
    }
    yield %t1
  }
  ret %t0
}

fn mix_byte(%h: i64, %b: i64) -> i64 {
  %x = i64.xor %h, %b
  %m = i64.mul %x, 1099511628211
  ret %m
}

fn lex_resp_wire(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %in_s = slice.view.u8 %input, 0, %n
  %out_s = slice.view %out_stats, 0, 4
  %len = slice.len.u8 %in_s
  %s0 = struct.new LexStats { bulk: 0, simple: 0, ints: 0, errs: 0 }
  %st0 = struct.new LexState {
    stats: %s0,
    checksum: 1469598103934665603,
    at_start: 1,
    prev_cr: 0,
    in_bulk_body: 0,
  }
  %final = iterate %len (%i, %st = %st0) {
    %b = slice.load.u8 %in_s, %i
    %cur_stats = struct.get %st, stats
    %cur_h = struct.get %st, checksum
    %at_start = struct.get %st, at_start
    %prev_cr = struct.get %st, prev_cr
    %in_bulk = struct.get %st, in_bulk_body

    %h1 = call mix_byte(%cur_h, %b)
    %is_cr = i64.eq %b, 13
    %is_lf = i64.eq %b, 10
    %next_at_start = i64.and %prev_cr, %is_lf

    %next_st = if %at_start {
      %res_st = if %in_bulk {
        %ns = struct.new LexState {
          stats: %cur_stats,
          checksum: %h1,
          at_start: %next_at_start,
          prev_cr: %is_cr,
          in_bulk_body: 0,
        }
        yield %ns
      } else {
        %tok = call classify_wire_byte(%b)
        %bulk = struct.get %cur_stats, bulk
        %simple = struct.get %cur_stats, simple
        %ints = struct.get %cur_stats, ints
        %errs = struct.get %cur_stats, errs
        %ms = match %tok {
          WireTok::Bulk(%v) => {
            %nb = i64.add %bulk, 1
            %h2 = i64.xor %h1, %v
            %s_new = struct.new LexStats { bulk: %nb, simple: %simple, ints: %ints, errs: %errs }
            %st_new = struct.new LexState {
              stats: %s_new,
              checksum: %h2,
              at_start: %next_at_start,
              prev_cr: %is_cr,
              in_bulk_body: 1,
            }
            yield %st_new
          }
          WireTok::Simple(%v) => {
            %np = i64.add %simple, 1
            %h2 = i64.add %h1, %v
            %s_new = struct.new LexStats { bulk: %bulk, simple: %np, ints: %ints, errs: %errs }
            %st_new = struct.new LexState {
              stats: %s_new,
              checksum: %h2,
              at_start: %next_at_start,
              prev_cr: %is_cr,
              in_bulk_body: 0,
            }
            yield %st_new
          }
          WireTok::Integer(%v) => {
            %ni = i64.add %ints, 1
            %h2 = i64.xor %h1, %v
            %s_new = struct.new LexStats { bulk: %bulk, simple: %simple, ints: %ni, errs: %errs }
            %st_new = struct.new LexState {
              stats: %s_new,
              checksum: %h2,
              at_start: %next_at_start,
              prev_cr: %is_cr,
              in_bulk_body: 0,
            }
            yield %st_new
          }
          WireTok::Err(%v) => {
            %ne = i64.add %errs, 1
            %h2 = i64.sub %h1, %v
            %s_new = struct.new LexStats { bulk: %bulk, simple: %simple, ints: %ints, errs: %ne }
            %st_new = struct.new LexState {
              stats: %s_new,
              checksum: %h2,
              at_start: %next_at_start,
              prev_cr: %is_cr,
              in_bulk_body: 0,
            }
            yield %st_new
          }
        }
        yield %ms
      }
      yield %res_st
    } else {
      %ns = struct.new LexState {
        stats: %cur_stats,
        checksum: %h1,
        at_start: %next_at_start,
        prev_cr: %is_cr,
        in_bulk_body: %in_bulk,
      }
      yield %ns
    }
    yield %next_st
  }

  %fstats = struct.get %final, stats
  %fb = struct.get %fstats, bulk
  %fs = struct.get %fstats, simple
  %fi = struct.get %fstats, ints
  %fe = struct.get %fstats, errs
  %fsum = struct.get %final, checksum

  slice.store %out_s, 0, %fb
  slice.store %out_s, 1, %fs
  slice.store %out_s, 2, %fi
  slice.store %out_s, 3, %fe
  ret %fsum
}
`;

// ---------------------------------------------------------------------------
// Module 2: Verified Fixed-Pool Slab Arena Allocator + JS Reference
// ---------------------------------------------------------------------------

const SLAB_ARENA_NSSA = `// GPU-HW-35 Module 2: Verified Fixed-Pool Slab Arena Allocator in .nssa
enum AllocRes {
  Ok(i64),
  Full(i64),
}

struct SlabHdr {
  cap: i64,
  used: i64,
  alloc_count: i64,
  free_count: i64,
  coalesce_count: i64,
  checksum: i64,
}

fn slab_check_alloc_tag(%idx: i64, %cap: i64) -> AllocRes {
  %ge0 = i64.ge %idx, 0
  %ltc = i64.lt %idx, %cap
  %ok = i64.and %ge0, %ltc
  %res = if %ok {
    %v = enum.new AllocRes::Ok(%idx)
    yield %v
  } else {
    %v = enum.new AllocRes::Full(%cap)
    yield %v
  }
  ret %res
}

fn slab_alloc_slot(buf %slots, %cap: i64, %tag: i64) -> AllocRes {
  %s = slice.view %slots, 0, %cap
  %found = iterate %cap (%i, %acc = -1) {
    %unfound = i64.lt %acc, 0
    %next = if %unfound {
      %v = slice.load %s, %i
      %is_free = i64.eq %v, 0
      %pick = if %is_free {
        yield %i
      } else {
        yield -1
      }
      yield %pick
    } else {
      yield %acc
    }
    yield %next
  }
  %res = call slab_check_alloc_tag(%found, %cap)
  %out = match %res {
    AllocRes::Ok(%slot_idx) => {
      slice.store %s, %slot_idx, %tag
      %okv = enum.new AllocRes::Ok(%slot_idx)
      yield %okv
    }
    AllocRes::Full(%c) => {
      %fv = enum.new AllocRes::Full(%c)
      yield %fv
    }
  }
  ret %out
}

fn slab_free_slot(buf %slots, %cap: i64, %idx: i64) -> i64 {
  %s = slice.view %slots, 0, %cap
  %v = slice.load %s, %idx
  %live = i64.ne %v, 0
  %freed = if %live {
    slice.store %s, %idx, 0
    yield 1
  } else {
    yield 0
  }
  ret %freed
}

fn slab_coalesce(buf %slots, %cap: i64) -> i64 {
  %s = slice.view %slots, 0, %cap
  %new_used = iterate %cap (%i, %wp = 0) {
    %v = slice.load %s, %i
    %live = i64.ne %v, 0
    %wp_next = if %live {
      %need_move = i64.ne %wp, %i
      %m = if %need_move {
        slice.store %s, %wp, %v
        slice.store %s, %i, 0
        yield 1
      } else {
        yield 0
      }
      %np = i64.add %wp, 1
      %keep = i64.xor %m, %m
      %np2 = i64.add %np, %keep
      yield %np2
    } else {
      yield %wp
    }
    yield %wp_next
  }
  ret %new_used
}

fn slab_run_cycles(buf %slots, buf %out_summary, %cap: i64, %cycles: i64) -> i64 {
  %s = slice.view %slots, 0, %cap
  %out_s = slice.view %out_summary, 0, 5
  iterate %cap (%z) {
    slice.store %s, %z, 0
  }
  %mask = i64.sub %cap, 1
  %hdr0 = struct.new SlabHdr {
    cap: %cap,
    used: 0,
    alloc_count: 0,
    free_count: 0,
    coalesce_count: 0,
    checksum: 1469598103934665603,
  }
  %final_hdr = iterate %cycles (%c, %hdr = %hdr0) {
    %used = struct.get %hdr, used
    %ac = struct.get %hdr, alloc_count
    %fc = struct.get %hdr, free_count
    %cc = struct.get %hdr, coalesce_count
    %chk = struct.get %hdr, checksum

    %mod4 = i64.and %c, 3
    %do_free = i64.eq %mod4, 2
    %hdr_step = if %do_free {
      %raw_idx = i64.mul %c, 13
      %raw_idx2 = i64.add %raw_idx, 7
      %fidx = i64.and %raw_idx2, %mask
      %did = call slab_free_slot(%slots, %cap, %fidx)
      %u_new = i64.sub %used, %did
      %fc_new = i64.add %fc, %did
      %x1 = i64.xor %chk, %fidx
      %x2 = i64.add %x1, %did
      %chk_new = i64.mul %x2, 1099511628211
      %nh = struct.new SlabHdr {
        cap: %cap,
        used: %u_new,
        alloc_count: %ac,
        free_count: %fc_new,
        coalesce_count: %cc,
        checksum: %chk_new,
      }
      yield %nh
    } else {
      %tag = i64.add %c, 100
      %ares = call slab_alloc_slot(%slots, %cap, %tag)
      %nh = match %ares {
        AllocRes::Ok(%slot_idx) => {
          %u_new = i64.add %used, 1
          %ac_new = i64.add %ac, 1
          %x1 = i64.xor %chk, %slot_idx
          %x2 = i64.xor %x1, %tag
          %chk_new = i64.mul %x2, 1099511628211
          %h1 = struct.new SlabHdr {
            cap: %cap,
            used: %u_new,
            alloc_count: %ac_new,
            free_count: %fc,
            coalesce_count: %cc,
            checksum: %chk_new,
          }
          yield %h1
        }
        AllocRes::Full(%c_full) => {
          // Slab full: reclaim every even-indexed slot, then coalesce free tail!
          %half = i64.shr %cap, 1
          %reclaimed = iterate %half (%k, %facc = 0) {
            %eidx = i64.shl %k, 1
            %d = call slab_free_slot(%slots, %cap, %eidx)
            %facc2 = i64.add %facc, %d
            yield %facc2
          }
          %u_after = call slab_coalesce(%slots, %cap)
          %fc_new = i64.add %fc, %reclaimed
          %cc_new = i64.add %cc, 1
          %x1 = i64.xor %chk, %c_full
          %x2 = i64.xor %x1, %u_after
          %chk_new = i64.mul %x2, 1099511628211
          %h1 = struct.new SlabHdr {
            cap: %cap,
            used: %u_after,
            alloc_count: %ac,
            free_count: %fc_new,
            coalesce_count: %cc_new,
            checksum: %chk_new,
          }
          yield %h1
        }
      }
      yield %nh
    }

    // Also run a periodic mid-cycle coalesce every 32 cycles
    %mod32 = i64.and %c, 31
    %do_coal = i64.eq %mod32, 31
    %hdr_next = if %do_coal {
      %u_c = call slab_coalesce(%slots, %cap)
      %ac_s = struct.get %hdr_step, alloc_count
      %fc_s = struct.get %hdr_step, free_count
      %cc_s = struct.get %hdr_step, coalesce_count
      %chk_s = struct.get %hdr_step, checksum
      %cc_n = i64.add %cc_s, 1
      %x1 = i64.xor %chk_s, %u_c
      %chk_n = i64.mul %x1, 1099511628211
      %h2 = struct.new SlabHdr {
        cap: %cap,
        used: %u_c,
        alloc_count: %ac_s,
        free_count: %fc_s,
        coalesce_count: %cc_n,
        checksum: %chk_n,
      }
      yield %h2
    } else {
      yield %hdr_step
    }
    yield %hdr_next
  }

  %f_used = struct.get %final_hdr, used
  %f_ac = struct.get %final_hdr, alloc_count
  %f_fc = struct.get %final_hdr, free_count
  %f_cc = struct.get %final_hdr, coalesce_count
  %f_chk0 = struct.get %final_hdr, checksum

  // Fold final live slot contents into checksum via bounds-checked slice.load
  %f_chk = iterate %cap (%i, %hacc = %f_chk0) {
    %sv = slice.load %s, %i
    %x = i64.xor %hacc, %sv
    %m = i64.mul %x, 1099511628211
    yield %m
  }

  slice.store %out_s, 0, %f_used
  slice.store %out_s, 1, %f_ac
  slice.store %out_s, 2, %f_fc
  slice.store %out_s, 3, %f_cc
  slice.store %out_s, 4, %f_chk
  ret %f_chk
}
`;

function refSlabRunCycles(cap, cycles) {
  const slots = new Array(cap).fill(0n);
  const mask = cap - 1;
  let used = 0n;
  let allocCount = 0n;
  let freeCount = 0n;
  let coalesceCount = 0n;
  let chk = FNV_INIT;

  function coalesce() {
    let wp = 0;
    for (let i = 0; i < cap; i++) {
      const v = slots[i];
      if (v !== 0n) {
        if (wp !== i) {
          slots[wp] = v;
          slots[i] = 0n;
        }
        wp += 1;
      }
    }
    return BigInt(wp);
  }

  for (let c = 0; c < cycles; c++) {
    const bc = BigInt(c);
    if ((c & 3) === 2) {
      const fidx = (c * 13 + 7) & mask;
      let did = 0n;
      if (slots[fidx] !== 0n) {
        slots[fidx] = 0n;
        did = 1n;
      }
      used -= did;
      freeCount += did;
      chk = toI64((toI64(chk ^ BigInt(fidx)) + did) * FNV_PRIME);
    } else {
      const tag = bc + 100n;
      let found = -1;
      for (let i = 0; i < cap; i++) {
        if (slots[i] === 0n) {
          found = i;
          break;
        }
      }
      if (found >= 0) {
        slots[found] = tag;
        used += 1n;
        allocCount += 1n;
        chk = toI64(toI64(toI64(chk ^ BigInt(found)) ^ tag) * FNV_PRIME);
      } else {
        let reclaimed = 0n;
        for (let k = 0; k < cap >> 1; k++) {
          const eidx = k << 1;
          if (slots[eidx] !== 0n) {
            slots[eidx] = 0n;
            reclaimed += 1n;
          }
        }
        used = coalesce();
        freeCount += reclaimed;
        coalesceCount += 1n;
        chk = toI64(toI64(toI64(chk ^ BigInt(cap)) ^ used) * FNV_PRIME);
      }
    }
    if ((c & 31) === 31) {
      used = coalesce();
      coalesceCount += 1n;
      chk = toI64(toI64(chk ^ used) * FNV_PRIME);
    }
  }

  for (let i = 0; i < cap; i++) {
    chk = toI64(toI64(chk ^ slots[i]) * FNV_PRIME);
  }
  return { used, allocCount, freeCount, coalesceCount, checksum: chk, slots };
}

function main() {
  assert(
    fs.existsSync(LOWER_BIN),
    `noble-gpu-lower binary missing at ${LOWER_BIN} (build with CARGO_TARGET_DIR=${TARGET_DIR})`
  );

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'noble_hw35_'));
  try {
    console.log(
      '=== GPU-HW-35: Byte-Level .nssa (u8 Slices + Tagged enum/match) & Self-Hosting Step 1 ==='
    );

    // =========================================================================
    // PART 1: RESP/HTTP-Style Byte Wire Lexer (`wire_lexer.nssa`)
    // =========================================================================
    const lexerNssaPath = path.join(tmpDir, 'wire_lexer.nssa');
    const lexerOutDir = path.join(tmpDir, 'out_lexer');
    fs.writeFileSync(lexerNssaPath, WIRE_LEXER_NSSA);

    const lexBuild = runCmd(LOWER_BIN, [
      'build-nssa',
      lexerNssaPath,
      '--entry',
      'lex_resp_wire',
      '--out-dir',
      lexerOutDir,
      '--debug-dwarf',
    ]);
    assert(
      lexBuild.status === 0,
      `wire_lexer build-nssa failed (${lexBuild.status}):\n${lexBuild.stdout}\n${lexBuild.stderr}`
    );
    const lexJson = JSON.parse(lexBuild.stdout);
    assert(lexJson.status === 'ok', `unexpected wire_lexer build status: ${lexBuild.stdout}`);
    assert(lexJson.zero_alloca_verified === true, 'wire_lexer zero_alloca_verified must be true');
    assert(lexJson.affine_cert.proven_disjoint_buffers === true, 'wire_lexer affine_cert failed');
    assert(lexJson.llvm_audit.passed === true, 'wire_lexer llvm_audit failed');
    assert(
      Array.isArray(lexJson.enums) && lexJson.enums.some((e) => e.name === 'WireTok'),
      'wire_lexer enums summary missing WireTok'
    );
    assert(
      Array.isArray(lexJson.structs) && lexJson.structs.some((s) => s.name === 'LexStats'),
      'wire_lexer structs summary missing LexStats'
    );

    // Also compile wire_lexer's optimized LLVM IR with host target-cpu=native for apples-to-apples CPU ISA parity
    const lexNativeObj = path.join(lexerOutDir, 'lex_resp_wire.native.o');
    const llcNative = runCmd(`${LLVM21_BIN}/llc`, [
      '-O3',
      '-mcpu=native',
      '-function-sections',
      '-filetype=obj',
      lexJson.x86_64_o3_ll,
      '-o',
      lexNativeObj,
    ]);
    assert(llcNative.status === 0, `llc -mcpu=native failed: ${llcNative.stderr}`);

    // Alive2 v21.0 on enum-returning classifier helper `classify_wire_byte` AND `mix_byte`
    const aliveClassify = runCmd(ALIVE2_BIN, [
      '--func=classify_wire_byte',
      '--disable-poison-input',
      '--disable-undef-input',
      lexJson.x86_64_ll,
      lexJson.x86_64_o3_ll,
    ]);
    assert(
      aliveClassify.status === 0 &&
        aliveClassify.stdout.includes('Transformation seems to be correct!'),
      `Alive2 raw.ll vs o3.ll on classify_wire_byte failed:\n${aliveClassify.stdout}\n${aliveClassify.stderr}`
    );
    const aliveMix = runCmd(ALIVE2_BIN, [
      '--func=mix_byte',
      '--disable-poison-input',
      '--disable-undef-input',
      lexJson.x86_64_ll,
      lexJson.x86_64_o3_ll,
    ]);
    assert(
      aliveMix.status === 0 && aliveMix.stdout.includes('Transformation seems to be correct!'),
      `Alive2 raw.ll vs o3.ll on mix_byte failed:\n${aliveMix.stdout}\n${aliveMix.stderr}`
    );
    console.log(
      '  [PASS] wire_lexer.nssa: zero_alloca=true, affine_cert=true, llvm_audit=true, Alive2 v21.0 SOUND on `classify_wire_byte` (enum WireTok) & `mix_byte`'
    );

    // Generate 1 MB (1,048,576 bytes) real RESP stream & compute JS BigInt reference
    const respBuf = generateResp1MB();
    assert(respBuf.length === ONE_MB, `expected 1 MB RESP buffer, got ${respBuf.length}`);
    const respBinPath = path.join(tmpDir, 'resp_1mb.bin');
    fs.writeFileSync(respBinPath, respBuf);
    const jsLexRef = refLexRespWire(respBuf);

    // Build equivalent Rust 1.96 `-O -C target-cpu=native` staticlib
    const rustLexRs = path.join(tmpDir, 'wire_lexer_ref.rs');
    const rustLexLib = path.join(tmpDir, 'libwire_lexer_ref.a');
    fs.writeFileSync(
      rustLexRs,
      `#![no_std]
#[derive(Copy, Clone)]
enum WireTok {
    Bulk(i64),
    Simple(i64),
    Integer(i64),
    Err(i64),
}

#[inline(always)]
fn classify_wire_byte(b: i64) -> WireTok {
    match b {
        36 => WireTok::Bulk(b),
        43 => WireTok::Simple(b),
        58 => WireTok::Integer(b),
        _ => WireTok::Err(b),
    }
}

#[no_mangle]
pub unsafe extern "C" fn lex_resp_wire_rs(
    input: *const u8,
    out_stats: *mut i64,
    n: i64,
) -> i64 {
    let slice = core::slice::from_raw_parts(input, n as usize);
    let mut bulk: i64 = 0;
    let mut simple: i64 = 0;
    let mut ints: i64 = 0;
    let mut errs: i64 = 0;
    let mut h: i64 = 1469598103934665603;
    let mut at_start: i64 = 1;
    let mut prev_cr: i64 = 0;
    let mut in_bulk_body: i64 = 0;

    for &byte in slice {
        let b = byte as i64;
        let h1 = (h ^ b).wrapping_mul(1099511628211);
        let is_cr = (b == 13) as i64;
        let is_lf = (b == 10) as i64;
        let next_at_start = prev_cr & is_lf;
        if at_start != 0 {
            if in_bulk_body != 0 {
                in_bulk_body = 0;
                h = h1;
            } else {
                match classify_wire_byte(b) {
                    WireTok::Bulk(v) => {
                        bulk += 1;
                        in_bulk_body = 1;
                        h = h1 ^ v;
                    }
                    WireTok::Simple(v) => {
                        simple += 1;
                        in_bulk_body = 0;
                        h = h1.wrapping_add(v);
                    }
                    WireTok::Integer(v) => {
                        ints += 1;
                        in_bulk_body = 0;
                        h = h1 ^ v;
                    }
                    WireTok::Err(v) => {
                        errs += 1;
                        in_bulk_body = 0;
                        h = h1.wrapping_sub(v);
                    }
                }
            }
        } else {
            h = h1;
        }
        at_start = next_at_start;
        prev_cr = is_cr;
    }

    *out_stats.add(0) = bulk;
    *out_stats.add(1) = simple;
    *out_stats.add(2) = ints;
    *out_stats.add(3) = errs;
    h
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}
`
    );
    const rustcRes = runCmd(RUSTC_BIN, [
      '--crate-type=staticlib',
      '-O',
      '-C',
      'target-cpu=native',
      '-C',
      'panic=abort',
      rustLexRs,
      '-o',
      rustLexLib,
    ]);
    assert(
      rustcRes.status === 0,
      `rustc wire_lexer_ref.rs failed:\n${rustcRes.stdout}\n${rustcRes.stderr}`
    );

    // Build equivalent Clang 21 `-O3 -march=native` C object (separate translation unit for fair call boundary)
    const cLexSrc = path.join(tmpDir, 'wire_lexer_c.c');
    const cLexObj = path.join(tmpDir, 'wire_lexer_c.o');
    fs.writeFileSync(
      cLexSrc,
      `#include <stdint.h>

typedef enum { TOK_BULK = 0, TOK_SIMPLE = 1, TOK_INT = 2, TOK_ERR = 3 } WireTag;
typedef struct { WireTag tag; int64_t val; } WireTok;

static inline WireTok classify_wire_byte_c(int64_t b) {
    if (b == 36) return (WireTok){ TOK_BULK, b };
    if (b == 43) return (WireTok){ TOK_SIMPLE, b };
    if (b == 58) return (WireTok){ TOK_INT, b };
    return (WireTok){ TOK_ERR, b };
}

int64_t lex_resp_wire_c(const uint8_t* __restrict input, int64_t* __restrict out_stats, int64_t n) {
    int64_t bulk = 0, simple = 0, ints = 0, errs = 0;
    uint64_t h = 1469598103934665603ULL;
    int64_t at_start = 1, prev_cr = 0, in_bulk_body = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t b = (int64_t)input[i];
        uint64_t h1 = (h ^ (uint64_t)b) * 1099511628211ULL;
        int64_t is_cr = (b == 13);
        int64_t is_lf = (b == 10);
        int64_t next_at_start = prev_cr & is_lf;
        if (at_start) {
            if (in_bulk_body) {
                in_bulk_body = 0;
                h = h1;
            } else {
                WireTok tok = classify_wire_byte_c(b);
                switch (tok.tag) {
                    case TOK_BULK:
                        bulk += 1;
                        in_bulk_body = 1;
                        h = h1 ^ (uint64_t)tok.val;
                        break;
                    case TOK_SIMPLE:
                        simple += 1;
                        in_bulk_body = 0;
                        h = h1 + (uint64_t)tok.val;
                        break;
                    case TOK_INT:
                        ints += 1;
                        in_bulk_body = 0;
                        h = h1 ^ (uint64_t)tok.val;
                        break;
                    default:
                        errs += 1;
                        in_bulk_body = 0;
                        h = h1 - (uint64_t)tok.val;
                        break;
                }
            }
        } else {
            h = h1;
        }
        at_start = next_at_start;
        prev_cr = is_cr;
    }
    out_stats[0] = bulk;
    out_stats[1] = simple;
    out_stats[2] = ints;
    out_stats[3] = errs;
    return (int64_t)h;
}
`
    );
    const clangLexObjRes = runCmd(CLANG_BIN, [
      '-O3',
      '-march=native',
      '-c',
      cLexSrc,
      '-o',
      cLexObj,
    ]);
    assert(clangLexObjRes.status === 0, `clang wire_lexer_c.c failed: ${clangLexObjRes.stderr}`);

    // Link head-to-head benchmark & parity driver
    const benchDriverC = path.join(tmpDir, 'bench_wire_lexer.c');
    const benchDriverExe = path.join(tmpDir, 'bench_wire_lexer');
    fs.writeFileSync(
      benchDriverC,
      `#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

extern int64_t lex_resp_wire(const uint8_t* input, int64_t* out_stats, int64_t n);
extern int64_t lex_resp_wire_c(const uint8_t* input, int64_t* out_stats, int64_t n);
extern int64_t lex_resp_wire_rs(const uint8_t* input, int64_t* out_stats, int64_t n);

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static int cmp_double(const void* a, const void* b) {
    double da = *(const double*)a, db = *(const double*)b;
    return (da > db) - (da < db);
}

typedef int64_t (*lex_fn_t)(const uint8_t*, int64_t*, int64_t);

static double bench_median_ms(lex_fn_t fn, const uint8_t* buf, int64_t n, int64_t out[4], int64_t* out_sum) {
    // Warmup
    volatile int64_t sink = 0;
    for (int w = 0; w < 10; w++) {
        sink ^= fn(buf, out, n);
    }
    const int RUNS = 45;
    double times[45];
    for (int r = 0; r < RUNS; r++) {
        double t0 = now_sec();
        int64_t s = fn(buf, out, n);
        double t1 = now_sec();
        sink ^= s;
        *out_sum = s;
        times[r] = (t1 - t0) * 1000.0;
    }
    (void)sink;
    qsort(times, RUNS, sizeof(double), cmp_double);
    return times[RUNS / 2];
}

int main(int argc, char** argv) {
    if (argc < 2) return 2;
    FILE* f = fopen(argv[1], "rb");
    if (!f) return 3;
    uint8_t* buf = (uint8_t*)malloc(1048576);
    if (!buf) return 4;
    size_t nr = fread(buf, 1, 1048576, f);
    fclose(f);
    if (nr != 1048576) return 5;

    int64_t st_nssa[4] = {0}, st_c[4] = {0}, st_rs[4] = {0};
    int64_t sum_nssa = 0, sum_c = 0, sum_rs = 0;

    double ms_nssa = bench_median_ms(lex_resp_wire, buf, 1048576, st_nssa, &sum_nssa);
    double ms_c    = bench_median_ms(lex_resp_wire_c, buf, 1048576, st_c, &sum_c);
    double ms_rs   = bench_median_ms(lex_resp_wire_rs, buf, 1048576, st_rs, &sum_rs);

    int exact = (sum_nssa == sum_c && sum_nssa == sum_rs &&
                 memcmp(st_nssa, st_c, sizeof(st_nssa)) == 0 &&
                 memcmp(st_nssa, st_rs, sizeof(st_nssa)) == 0);

    printf("{\\n");
    printf("  \\"exact_parity\\": %s,\\n", exact ? "true" : "false");
    printf("  \\"nssa\\": { \\"bulk\\": %lld, \\"simple\\": %lld, \\"ints\\": %lld, \\"errs\\": %lld, \\"checksum\\": \\"%lld\\", \\"median_ms\\": %.4f, \\"mb_s\\": %.2f },\\n",
        (long long)st_nssa[0], (long long)st_nssa[1], (long long)st_nssa[2], (long long)st_nssa[3],
        (long long)sum_nssa, ms_nssa, 1.0 / (ms_nssa / 1000.0));
    printf("  \\"c_clang21_o3\\": { \\"bulk\\": %lld, \\"simple\\": %lld, \\"ints\\": %lld, \\"errs\\": %lld, \\"checksum\\": \\"%lld\\", \\"median_ms\\": %.4f, \\"mb_s\\": %.2f },\\n",
        (long long)st_c[0], (long long)st_c[1], (long long)st_c[2], (long long)st_c[3],
        (long long)sum_c, ms_c, 1.0 / (ms_c / 1000.0));
    printf("  \\"rust_196_o3\\": { \\"bulk\\": %lld, \\"simple\\": %lld, \\"ints\\": %lld, \\"errs\\": %lld, \\"checksum\\": \\"%lld\\", \\"median_ms\\": %.4f, \\"mb_s\\": %.2f }\\n",
        (long long)st_rs[0], (long long)st_rs[1], (long long)st_rs[2], (long long)st_rs[3],
        (long long)sum_rs, ms_rs, 1.0 / (ms_rs / 1000.0));
    printf("}\\n");
    free(buf);
    return exact ? 0 : 1;
}
`
    );
    const linkBench = runCmd(CLANG_BIN, [
      '-O3',
      '-march=native',
      benchDriverC,
      lexNativeObj,
      cLexObj,
      rustLexLib,
      '-o',
      benchDriverExe,
    ]);
    assert(linkBench.status === 0, `bench_wire_lexer link failed: ${linkBench.stderr}`);

    // Also link & verify the default `build-nssa` `.x86_64.o` directly to confirm zero mismatch
    const benchDefaultExe = path.join(tmpDir, 'bench_wire_lexer_default');
    const linkBenchDef = runCmd(CLANG_BIN, [
      '-O3',
      '-march=native',
      benchDriverC,
      lexJson.x86_64_obj,
      cLexObj,
      rustLexLib,
      '-o',
      benchDefaultExe,
    ]);
    assert(linkBenchDef.status === 0, `bench_wire_lexer_default link failed: ${linkBenchDef.stderr}`);

    const benchRun = runCmd(benchDriverExe, [respBinPath]);
    assert(
      benchRun.status === 0,
      `bench_wire_lexer failed (${benchRun.status}):\n${benchRun.stdout}\n${benchRun.stderr}`
    );
    const benchJson = JSON.parse(benchRun.stdout);
    assert(benchJson.exact_parity === true, `nssa vs C vs Rust parity mismatch: ${benchRun.stdout}`);
    assert(
      BigInt(benchJson.nssa.bulk) === jsLexRef.bulk &&
        BigInt(benchJson.nssa.simple) === jsLexRef.simple &&
        BigInt(benchJson.nssa.ints) === jsLexRef.ints &&
        BigInt(benchJson.nssa.errs) === jsLexRef.errs &&
        BigInt(benchJson.nssa.checksum) === jsLexRef.checksum,
      `nssa vs JS BigInt reference mismatch!\n  got: ${JSON.stringify(benchJson.nssa)}\n  ref: bulk=${jsLexRef.bulk} simple=${jsLexRef.simple} ints=${jsLexRef.ints} errs=${jsLexRef.errs} sum=${jsLexRef.checksum}`
    );

    const benchDefRun = runCmd(benchDefaultExe, [respBinPath]);
    assert(benchDefRun.status === 0, `default x86_64.o parity failed: ${benchDefRun.stdout}`);

    const ratioVsC = Number((benchJson.nssa.mb_s / benchJson.c_clang21_o3.mb_s).toFixed(3));
    const ratioVsRust = Number((benchJson.nssa.mb_s / benchJson.rust_196_o3.mb_s).toFixed(3));
    console.log(
      `  [PASS] 1 MB RESP wire lexing (bulk=${benchJson.nssa.bulk}, simple=${benchJson.nssa.simple}, ints=${benchJson.nssa.ints}, errs=${benchJson.nssa.errs}, checksum=${benchJson.nssa.checksum}):`
    );
    console.log(
      `         Bit-exact 4-way parity (.nssa == C == Rust == JS BigInt)`
    );
    console.log(
      `         .nssa: ${benchJson.nssa.median_ms} ms (${benchJson.nssa.mb_s} MB/s) | Clang 21 -O3: ${benchJson.c_clang21_o3.median_ms} ms (${benchJson.c_clang21_o3.mb_s} MB/s) | Rust 1.96 -O: ${benchJson.rust_196_o3.median_ms} ms (${benchJson.rust_196_o3.mb_s} MB/s)`
    );
    console.log(
      `         Throughput ratio: ${ratioVsC}x vs Clang 21 -O3, ${ratioVsRust}x vs Rust 1.96 -O`
    );

    // =========================================================================
    // PART 2: Verified Fixed-Pool Slab Arena Allocator (`slab_arena.nssa`)
    // =========================================================================
    const slabNssaPath = path.join(tmpDir, 'slab_arena.nssa');
    const slabOutDir = path.join(tmpDir, 'out_slab');
    fs.writeFileSync(slabNssaPath, SLAB_ARENA_NSSA);

    const slabBuild = runCmd(LOWER_BIN, [
      'build-nssa',
      slabNssaPath,
      '--entry',
      'slab_run_cycles',
      '--out-dir',
      slabOutDir,
      '--debug-dwarf',
    ]);
    assert(
      slabBuild.status === 0,
      `slab_arena build-nssa failed (${slabBuild.status}):\n${slabBuild.stdout}\n${slabBuild.stderr}`
    );
    const slabJson = JSON.parse(slabBuild.stdout);
    assert(slabJson.status === 'ok', `unexpected slab_arena build status: ${slabBuild.stdout}`);
    assert(slabJson.zero_alloca_verified === true, 'slab_arena zero_alloca_verified must be true');
    assert(slabJson.affine_cert.proven_disjoint_buffers === true, 'slab_arena affine_cert failed');
    assert(slabJson.llvm_audit.passed === true, 'slab_arena llvm_audit failed');
    assert(
      Array.isArray(slabJson.enums) && slabJson.enums.some((e) => e.name === 'AllocRes'),
      'slab_arena enums summary missing AllocRes'
    );
    assert(
      Array.isArray(slabJson.structs) && slabJson.structs.some((s) => s.name === 'SlabHdr'),
      'slab_arena structs summary missing SlabHdr'
    );

    // Alive2 v21.0 on `slab_check_alloc_tag` (enum AllocRes)
    const aliveSlab = runCmd(ALIVE2_BIN, [
      '--func=slab_check_alloc_tag',
      '--disable-poison-input',
      '--disable-undef-input',
      slabJson.x86_64_ll,
      slabJson.x86_64_o3_ll,
    ]);
    assert(
      aliveSlab.status === 0 && aliveSlab.stdout.includes('Transformation seems to be correct!'),
      `Alive2 raw.ll vs o3.ll on slab_check_alloc_tag failed:\n${aliveSlab.stdout}\n${aliveSlab.stderr}`
    );

    // Live execution with guard sentinels + C reference + JS BigInt reference
    const SLAB_CAP = 64;
    const SLAB_CYCLES = 1024;
    const jsSlabRef = refSlabRunCycles(SLAB_CAP, SLAB_CYCLES);

    const slabDriverC = path.join(tmpDir, 'slab_driver.c');
    const slabDriverExe = path.join(tmpDir, 'slab_driver');
    fs.writeFileSync(
      slabDriverC,
      `#include <stdint.h>
#include <stdio.h>
#include <string.h>

extern int64_t slab_run_cycles(int64_t* slots, int64_t* out_summary, int64_t cap, int64_t cycles);

static int64_t ref_coalesce(int64_t* slots, int64_t cap) {
    int64_t wp = 0;
    for (int64_t i = 0; i < cap; i++) {
        int64_t v = slots[i];
        if (v != 0) {
            if (wp != i) {
                slots[wp] = v;
                slots[i] = 0;
            }
            wp++;
        }
    }
    return wp;
}

static int64_t ref_slab_run_cycles(int64_t* slots, int64_t* out_summary, int64_t cap, int64_t cycles) {
    for (int64_t i = 0; i < cap; i++) slots[i] = 0;
    int64_t mask = cap - 1;
    int64_t used = 0, ac = 0, fc = 0, cc = 0;
    uint64_t chk = 1469598103934665603ULL;
    for (int64_t c = 0; c < cycles; c++) {
        if ((c & 3) == 2) {
            int64_t fidx = (c * 13 + 7) & mask;
            int64_t did = 0;
            if (slots[fidx] != 0) {
                slots[fidx] = 0;
                did = 1;
            }
            used -= did;
            fc += did;
            chk = ((chk ^ (uint64_t)fidx) + (uint64_t)did) * 1099511628211ULL;
        } else {
            int64_t tag = c + 100;
            int64_t found = -1;
            for (int64_t i = 0; i < cap; i++) {
                if (slots[i] == 0) { found = i; break; }
            }
            if (found >= 0) {
                slots[found] = tag;
                used += 1;
                ac += 1;
                chk = ((chk ^ (uint64_t)found) ^ (uint64_t)tag) * 1099511628211ULL;
            } else {
                int64_t reclaimed = 0;
                for (int64_t k = 0; k < (cap >> 1); k++) {
                    int64_t eidx = k << 1;
                    if (slots[eidx] != 0) {
                        slots[eidx] = 0;
                        reclaimed++;
                    }
                }
                used = ref_coalesce(slots, cap);
                fc += reclaimed;
                cc += 1;
                chk = ((chk ^ (uint64_t)cap) ^ (uint64_t)used) * 1099511628211ULL;
            }
        }
        if ((c & 31) == 31) {
            used = ref_coalesce(slots, cap);
            cc += 1;
            chk = (chk ^ (uint64_t)used) * 1099511628211ULL;
        }
    }
    for (int64_t i = 0; i < cap; i++) {
        chk = (chk ^ (uint64_t)slots[i]) * 1099511628211ULL;
    }
    out_summary[0] = used;
    out_summary[1] = ac;
    out_summary[2] = fc;
    out_summary[3] = cc;
    out_summary[4] = (int64_t)chk;
    return (int64_t)chk;
}

int main(void) {
    const int64_t GUARD_L = 0x1122334455667788LL;
    const int64_t GUARD_R = 0x7766554433221100LL;
    int64_t slots_mem[64 + 4];
    int64_t sum_mem[5 + 4];
    slots_mem[0] = GUARD_L; slots_mem[1] = GUARD_L;
    slots_mem[66] = GUARD_R; slots_mem[67] = GUARD_R;
    sum_mem[0] = GUARD_L; sum_mem[1] = GUARD_L;
    sum_mem[7] = GUARD_R; sum_mem[8] = GUARD_R;

    int64_t ret_nssa = slab_run_cycles(slots_mem + 2, sum_mem + 2, 64, 1024);

    int64_t ref_slots[64];
    int64_t ref_sum[5];
    int64_t ret_c = ref_slab_run_cycles(ref_slots, ref_sum, 64, 1024);

    int guards_ok = (slots_mem[0] == GUARD_L && slots_mem[1] == GUARD_L &&
                     slots_mem[66] == GUARD_R && slots_mem[67] == GUARD_R &&
                     sum_mem[0] == GUARD_L && sum_mem[1] == GUARD_L &&
                     sum_mem[7] == GUARD_R && sum_mem[8] == GUARD_R);
    int slots_exact = (memcmp(slots_mem + 2, ref_slots, sizeof(ref_slots)) == 0);
    int sum_exact = (ret_nssa == ret_c && memcmp(sum_mem + 2, ref_sum, sizeof(ref_sum)) == 0);
    // Verify coalesced invariant at end (cycle 1023 & 31 == 31 -> coalesced!):
    // slots[0..used) all nonzero, slots[used..64) all zero!
    int coalesced_dense = 1;
    for (int64_t i = 0; i < 64; i++) {
        int64_t v = slots_mem[2 + i];
        if (i < sum_mem[2] && v == 0) coalesced_dense = 0;
        if (i >= sum_mem[2] && v != 0) coalesced_dense = 0;
    }

    printf("{\\n");
    printf("  \\"guards_ok\\": %s,\\n", guards_ok ? "true" : "false");
    printf("  \\"slots_exact_vs_c\\": %s,\\n", slots_exact ? "true" : "false");
    printf("  \\"summary_exact_vs_c\\": %s,\\n", sum_exact ? "true" : "false");
    printf("  \\"coalesced_dense_invariant\\": %s,\\n", coalesced_dense ? "true" : "false");
    printf("  \\"used\\": %lld, \\"alloc_count\\": %lld, \\"free_count\\": %lld, \\"coalesce_count\\": %lld, \\"checksum\\": \\"%lld\\"\\n",
        (long long)sum_mem[2], (long long)sum_mem[3], (long long)sum_mem[4], (long long)sum_mem[5], (long long)ret_nssa);
    printf("}\\n");
    return (guards_ok && slots_exact && sum_exact && coalesced_dense) ? 0 : 1;
}
`
    );
    const linkSlab = runCmd(CLANG_BIN, [
      '-O2',
      slabDriverC,
      slabJson.x86_64_obj,
      '-o',
      slabDriverExe,
    ]);
    assert(linkSlab.status === 0, `slab_driver link failed: ${linkSlab.stderr}`);
    const slabRun = runCmd(slabDriverExe, []);
    assert(
      slabRun.status === 0,
      `slab_driver failed (${slabRun.status}):\n${slabRun.stdout}\n${slabRun.stderr}`
    );
    const slabRunJson = JSON.parse(slabRun.stdout);
    assert(slabRunJson.guards_ok === true, 'slab guard sentinels corrupted!');
    assert(slabRunJson.slots_exact_vs_c === true, 'slab slots mismatch vs C reference!');
    assert(slabRunJson.summary_exact_vs_c === true, 'slab summary mismatch vs C reference!');
    assert(slabRunJson.coalesced_dense_invariant === true, 'slab coalesced dense invariant violated!');
    assert(
      BigInt(slabRunJson.used) === jsSlabRef.used &&
        BigInt(slabRunJson.alloc_count) === jsSlabRef.allocCount &&
        BigInt(slabRunJson.free_count) === jsSlabRef.freeCount &&
        BigInt(slabRunJson.coalesce_count) === jsSlabRef.coalesceCount &&
        BigInt(slabRunJson.checksum) === jsSlabRef.checksum,
      `slab mismatch vs JS BigInt ref:\n  got: ${JSON.stringify(slabRunJson)}\n  ref: used=${jsSlabRef.used} ac=${jsSlabRef.allocCount} fc=${jsSlabRef.freeCount} cc=${jsSlabRef.coalesceCount} chk=${jsSlabRef.checksum}`
    );
    console.log(
      `  [PASS] slab_arena.nssa (cap=${SLAB_CAP}, cycles=${SLAB_CYCLES}): zero_alloca=true, Alive2 SOUND on \`slab_check_alloc_tag\`, guards_ok=true, coalesced_dense=true, allocs=${slabRunJson.alloc_count}, frees=${slabRunJson.free_count}, coalesces=${slabRunJson.coalesce_count}, used=${slabRunJson.used}, checksum=${slabRunJson.checksum} (bit-exact vs C & JS BigInt)`
    );

    // =========================================================================
    // PART 3: Negative Controls
    // =========================================================================

    // 3a. Non-exhaustive match (`E_ENUM_NON_EXHAUSTIVE`)
    const negNonExh = path.join(tmpDir, 'neg_non_exhaustive.nssa');
    fs.writeFileSync(
      negNonExh,
      `enum WireTok { Bulk(i64), Simple(i64), Integer(i64), Err(i64) }
fn bad(%t: WireTok) -> i64 {
  %r = match %t {
    WireTok::Bulk(%v) => { yield %v }
    WireTok::Simple(%v) => { yield %v }
  }
  ret %r
}
`
    );
    const resNonExh = runCmd(LOWER_BIN, [
      'build-nssa',
      negNonExh,
      '--entry',
      'bad',
      '--out-dir',
      path.join(tmpDir, 'neg_non_exh_out'),
    ]);
    assert(
      resNonExh.status !== 0 && resNonExh.stdout.includes('E_ENUM_NON_EXHAUSTIVE'),
      `expected E_ENUM_NON_EXHAUSTIVE, got: ${resNonExh.stdout}`
    );

    // 3b. Unknown variant (`E_ENUM_UNKNOWN_VARIANT`)
    const negUnkVar = path.join(tmpDir, 'neg_unknown_variant.nssa');
    fs.writeFileSync(
      negUnkVar,
      `enum WireTok { Bulk(i64), Simple(i64) }
fn bad(%x: i64) -> WireTok {
  %t = enum.new WireTok::Bogus(%x)
  ret %t
}
`
    );
    const resUnkVar = runCmd(LOWER_BIN, [
      'build-nssa',
      negUnkVar,
      '--entry',
      'bad',
      '--out-dir',
      path.join(tmpDir, 'neg_unk_var_out'),
    ]);
    assert(
      resUnkVar.status !== 0 && resUnkVar.stdout.includes('E_ENUM_UNKNOWN_VARIANT'),
      `expected E_ENUM_UNKNOWN_VARIANT, got: ${resUnkVar.stdout}`
    );

    // 3c. Overlapping `buf.u8` linear buffer call (`E_AFFINE_ALIAS_VIOLATION`)
    const negU8Alias = path.join(tmpDir, 'neg_u8_alias.nssa');
    fs.writeFileSync(
      negU8Alias,
      `fn copy_u8(buf.u8 %src, buf.u8 %dst) -> i64 {
  %b = buf.load.u8 %src, 0
  buf.store.u8 %dst, 0, %b
  ret %b
}
fn caller(buf.u8 %b0) -> i64 {
  %r = call copy_u8(%b0, %b0)
  ret %r
}
`
    );
    const resU8Alias = runCmd(LOWER_BIN, [
      'build-nssa',
      negU8Alias,
      '--entry',
      'caller',
      '--out-dir',
      path.join(tmpDir, 'neg_u8_alias_out'),
    ]);
    assert(
      resU8Alias.status !== 0 && resU8Alias.stdout.includes('E_AFFINE_ALIAS_VIOLATION'),
      `expected E_AFFINE_ALIAS_VIOLATION on buf.u8, got: ${resU8Alias.stdout}`
    );

    // 3d. OOB `slice.load.u8` / `slice.store.u8` safety + unsigned zero-extension (0..255)
    const oobU8Dir = path.join(tmpDir, 'oob_u8');
    const oobU8Nssa = path.join(tmpDir, 'oob_u8_guard.nssa');
    fs.writeFileSync(
      oobU8Nssa,
      `fn safe_u8_slice_probe(buf.u8 %b0, %off: i64, %len: i64, %idx: i64, %val: i64) -> i64 {
  %bs = slice.view.u8 %b0, %off, %len
  slice.store.u8 %bs, %idx, %val
  %got = slice.load.u8 %bs, %idx
  ret %got
}
`
    );
    const oobU8Build = runCmd(LOWER_BIN, [
      'build-nssa',
      oobU8Nssa,
      '--entry',
      'safe_u8_slice_probe',
      '--out-dir',
      oobU8Dir,
    ]);
    assert(
      oobU8Build.status === 0,
      `oob_u8 build-nssa failed:\n${oobU8Build.stdout}\n${oobU8Build.stderr}`
    );
    const oobU8Json = JSON.parse(oobU8Build.stdout);
    assert(oobU8Json.zero_alloca_verified === true, 'oob_u8 zero_alloca failed');

    const oobU8DriverC = path.join(oobU8Dir, 'oob_u8_driver.c');
    const oobU8DriverExe = path.join(oobU8Dir, 'oob_u8_driver');
    fs.writeFileSync(
      oobU8DriverC,
      `#include <stdint.h>
#include <stdio.h>
extern int64_t safe_u8_slice_probe(uint8_t* b0, int64_t off, int64_t len, int64_t idx, int64_t val);
int main(void) {
    // [guard0, guard1, e0, e1, e2, e3, guard2, guard3]
    uint8_t mem[8] = { 0xAA, 0xBB, 10, 20, 30, 40, 0xCC, 0xDD };
    // Valid in-bounds store & load with high-bit byte 0xE5 (229) -> must zero-extend to +229, NOT -27!
    int64_t v = safe_u8_slice_probe(mem, 2, 4, 1, 0x1E5);
    if (v != 229) return 1;
    if (mem[3] != 0xE5) return 2;
    // OOB idx = -1 -> must NOT touch mem[1] (0xBB) and return 0!
    if (safe_u8_slice_probe(mem, 2, 4, -1, 0x77) != 0) return 3;
    // OOB idx = 4 (== len) -> must NOT touch mem[6] (0xCC) and return 0!
    if (safe_u8_slice_probe(mem, 2, 4, 4, 0x77) != 0) return 4;
    // OOB idx = 5000000 -> must NOT segfault and return 0!
    if (safe_u8_slice_probe(mem, 2, 4, 5000000, 0x77) != 0) return 5;
    // Negative offset -> clamped empty slice -> must NOT touch mem[0] and return 0!
    if (safe_u8_slice_probe(mem, -2, 4, 0, 0x77) != 0) return 6;
    // Negative len -> clamped empty slice -> must return 0!
    if (safe_u8_slice_probe(mem, 2, -4, 0, 0x77) != 0) return 7;
    // Verify all 4 byte guard sentinels untouched!
    if (mem[0] != 0xAA || mem[1] != 0xBB || mem[6] != 0xCC || mem[7] != 0xDD) return 8;
    printf("OOB_U8_GUARD_OK\\n");
    return 0;
}
`
    );
    const oobU8Link = runCmd(CLANG_BIN, [
      '-O2',
      oobU8DriverC,
      oobU8Json.x86_64_obj,
      '-o',
      oobU8DriverExe,
    ]);
    assert(oobU8Link.status === 0, `oob_u8 link failed: ${oobU8Link.stderr}`);
    const oobU8Run = runCmd(oobU8DriverExe, []);
    assert(
      oobU8Run.status === 0 && oobU8Run.stdout.trim() === 'OOB_U8_GUARD_OK',
      `OOB u8 slice guard failed (rc=${oobU8Run.status}): ${oobU8Run.stdout}\n${oobU8Run.stderr}`
    );

    console.log(
      '  [PASS] Negative controls: E_ENUM_NON_EXHAUSTIVE, E_ENUM_UNKNOWN_VARIANT, E_AFFINE_ALIAS_VIOLATION (buf.u8), OOB slice.load.u8/slice.store.u8 guards + unsigned zero-ext (0xE5 -> 229)'
    );

    const summary = {
      status: 'pass',
      milestone: 'GPU-HW-35',
      module_1_wire_lexer: {
        source_file: 'wire_lexer.nssa',
        bytes_lexed: ONE_MB,
        zero_alloca_verified: lexJson.zero_alloca_verified,
        affine_disjoint_verified: lexJson.affine_cert.proven_disjoint_buffers,
        llvm_audit_passed: lexJson.llvm_audit.passed,
        alive2_v21: {
          classify_wire_byte_raw_vs_o3: 'sound',
          mix_byte_raw_vs_o3: 'sound',
        },
        exact_4way_parity: true,
        benchmark_1mb: {
          nssa: benchJson.nssa,
          c_clang21_o3_native: benchJson.c_clang21_o3,
          rust_196_o3_native: benchJson.rust_196_o3,
          nssa_vs_c_ratio: ratioVsC,
          nssa_vs_rust_ratio: ratioVsRust,
        },
      },
      module_2_slab_arena: {
        source_file: 'slab_arena.nssa',
        cap: SLAB_CAP,
        cycles: SLAB_CYCLES,
        zero_alloca_verified: slabJson.zero_alloca_verified,
        affine_disjoint_verified: slabJson.affine_cert.proven_disjoint_buffers,
        llvm_audit_passed: slabJson.llvm_audit.passed,
        alive2_v21: {
          slab_check_alloc_tag_raw_vs_o3: 'sound',
        },
        guards_ok: slabRunJson.guards_ok,
        coalesced_dense_invariant: slabRunJson.coalesced_dense_invariant,
        exact_3way_parity: true,
        used: slabRunJson.used,
        alloc_count: slabRunJson.alloc_count,
        free_count: slabRunJson.free_count,
        coalesce_count: slabRunJson.coalesce_count,
        checksum: slabRunJson.checksum,
      },
      negative_controls: {
        non_exhaustive_match_refused: 'E_ENUM_NON_EXHAUSTIVE',
        unknown_variant_refused: 'E_ENUM_UNKNOWN_VARIANT',
        u8_buffer_alias_refused: 'E_AFFINE_ALIAS_VIOLATION',
        oob_u8_slice_guards_and_zext: 'pass',
      },
    };
    console.log('\nGPU-HW-35 SUMMARY:');
    console.log(JSON.stringify(summary, null, 2));
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
}

main();
