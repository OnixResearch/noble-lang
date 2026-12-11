#![forbid(unsafe_code)]
//! Wave 16 Finding #3: Bounded Early-Exit `break_if` in `StoreWorld` SSA IR,
//! Register-Allocating Lowering, Pure Lean 4.35 Companion Proof (`NobleBoundedBreakSem.lean`),
//! and Live AMD Zen 5 `PROT_NONE` Fuzz + A/B Speedup Benchmark.
//!
//! Verifies:
//!   1. Canonical `.nssa` parsing with `break_if`, alpha-normalized BLAKE3 identity,
//!      `CheckedDefInit` definite-assignment and `E_SW_BREAK_OUTSIDE_LOOP` fail-closed controls.
//!   2. Bit-for-bit reference semantic parity (`eval_store_world_ssa`) between
//!      `bst_lookup_relptr_break` (with `break_if`) and `bst_lookup_relptr_full`
//!      (without `break_if`) across a full 256-node balanced 12 B relptr BST, misses,
//!      relocated base addresses, and invalid header controls (`-22`).
//!   3. Option B syntactic pre-flight gate (`preflight_check_option_b_lean_source`),
//!      exact `SWBreakProg` + `StoreWorldEntryPre` + 703-byte `bstBreakImageChunks` parity
//!      against `verification/gpu-lower/proofs/NobleBoundedBreakSem.lean`, and pinned
//!      Lean 4.35 triple-kernel toolchain verification.
//!   4. Live AMD Zen 5 `PROT_NONE` guarded-page + poisoned-stack-frame execution
//!      (6,000+ hardware calls: 0 mismatches, 0 SIGSEGV, 0 callee-saved clobbers) AND
//!      pinned CPU 2 A/B latency benchmark (`break_if` vs full-loop baseline vs Clang `-O3`).

use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::release::option_b_sandbox::preflight_check_option_b_lean_source;
use noble_pcc::release::PinnedToolchain;
use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, AstError, BuiltinCalleeResolver, LoadWidth, ScalarBinOp,
    StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
};

fn eval_store_world_ssa(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    mem: &mut BTreeMap<u64, u8>,
) -> Result<u64, AstError> {
    fn step(
        stmt: &StoreWorldStmt,
        slots: &mut [u64],
        mem: &mut BTreeMap<u64, u8>,
    ) -> Result<bool, AstError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(false),
            StoreWorldStmt::SetConst { dst, imm } => {
                slots[*dst] = *imm;
                Ok(false)
            }
            StoreWorldStmt::Copy { dst, src } => {
                slots[*dst] = slots[*src];
                Ok(false)
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                let (a, b) = (slots[*lhs], slots[*rhs]);
                slots[*dst] = match op {
                    ScalarBinOp::Add => a.wrapping_add(b),
                    ScalarBinOp::Sub => a.wrapping_sub(b),
                    ScalarBinOp::Mul => a.wrapping_mul(b),
                    ScalarBinOp::Band => a & b,
                    ScalarBinOp::Bor => a | b,
                    ScalarBinOp::Bxor => a ^ b,
                    ScalarBinOp::Shl => a.wrapping_shl((b & 63) as u32),
                    ScalarBinOp::Shr => a.wrapping_shr((b & 63) as u32),
                    ScalarBinOp::Eq => u64::from(a == b),
                    ScalarBinOp::Ne => u64::from(a != b),
                    ScalarBinOp::Ult => u64::from(a < b),
                    ScalarBinOp::Ule => u64::from(a <= b),
                    ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
                    ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
                };
                Ok(false)
            }
            StoreWorldStmt::Load { rc: _, width, dst, base, idx } => {
                let addr = slots[*base].wrapping_add(slots[*idx]);
                let n = width.byte_len();
                let mut acc = 0u64;
                for i in 0..n {
                    let b = u64::from(*mem.get(&addr.wrapping_add(i as u64)).unwrap_or(&0));
                    acc |= b << (i * 8);
                }
                slots[*dst] = acc;
                Ok(false)
            }
            StoreWorldStmt::LoadBE { rc: _, width, dst, base, idx } => {
                let addr = slots[*base].wrapping_add(slots[*idx]);
                let n = width.byte_len();
                let mut acc = 0u64;
                for i in 0..n {
                    let b = u64::from(*mem.get(&addr.wrapping_add(i as u64)).unwrap_or(&0));
                    acc = (acc << 8) | b;
                }
                slots[*dst] = acc;
                Ok(false)
            }
            StoreWorldStmt::Store { rc: _, width, base, idx, val } => {
                let addr = slots[*base].wrapping_add(slots[*idx]);
                let v = slots[*val];
                for i in 0..width.byte_len() {
                    mem.insert(addr.wrapping_add(i as u64), ((v >> (i * 8)) & 0xff) as u8);
                }
                Ok(false)
            }
            StoreWorldStmt::StoreBE { rc: _, width, base, idx, val } => {
                let addr = slots[*base].wrapping_add(slots[*idx]);
                let v = slots[*val];
                let n = width.byte_len();
                for i in 0..n {
                    mem.insert(addr.wrapping_add(i as u64), ((v >> ((n - 1 - i) * 8)) & 0xff) as u8);
                }
                Ok(false)
            }
            StoreWorldStmt::IfNz { cond, then_body, else_body } => {
                if slots[*cond] != 0 { step(then_body, slots, mem) } else { step(else_body, slots, mem) }
            }
            StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
                let cnt = slots[*count_slot];
                slots[*iter_slot] = 0;
                for i in 0..cnt {
                    if step(body, slots, mem)? {
                        break;
                    }
                    slots[*iter_slot] = i.wrapping_add(1);
                }
                Ok(false)
            }
            StoreWorldStmt::BreakIf { cond_slot } => Ok(slots[*cond_slot] != 0),
            StoreWorldStmt::Pair(a, b) => {
                if step(a, slots, mem)? { Ok(true) } else { step(b, slots, mem) }
            }
            StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => {
                Err(AstError::new("E_SW_EVAL", "leaf test evaluator does not support calls"))
            }
        }
    }
    let _ = (LoadWidth::U8, StoreWidth::U8);
    let mut slots = vec![0u64; prog.num_slots()];
    slots[0..4].copy_from_slice(&args);
    if step(prog.body(), &mut slots, mem)? {
        return Err(AstError::new("E_SW_BREAK_OUTSIDE_LOOP", "break escaped top level"));
    }
    Ok(slots[prog.ret_slot()])
}

const BST_BREAK_EXPECTED_FN: &str = "bst_lookup_relptr_break";
const BST_BREAK_EXPECTED_SSA_BLAKE3: &str =
    "a3f1a02c4b55c536e2c25e6a2f7bd8ff425dbed2806fc785d04ea6ecef397788";
const BST_BREAK_EXPECTED_RAW_BIN_LEN: usize = 703;
const BST_BREAK_EXPECTED_RAW_BIN_BLAKE3: &str =
    "cd0c75ba02ac05cd26f8cb6659ec027b78fef0f4908dd081f07585543de00ca2";

const BST_FULL_EXPECTED_SSA_BLAKE3: &str =
    "423d2cdcd7f05dedcea235b60a50e860e319170ab4a39bdea75f5e4a04aaee6f";

const PINNED_CLANG_WRAPPER: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";

const BST_MAGIC: u32 = 0x4E52_454C;
const ERR_NOT_FOUND: u64 = (-1_i64) as u64;
const ERR_INVALID: u64 = (-22_i64) as u64;

const BST_LOOKUP_RELPTR_BREAK_NSSA: &str = r#"@pre readable_const 0 4096
@pre writable_const 1 64
fn bst_lookup_relptr_break(buf.u8 %arena, buf.u8 %io, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c4 = const 4
  %c8 = const 8
  %c12 = const 12
  %c16 = const 16
  %c19 = const 19
  %c256 = const 256
  %c3072 = const 3072
  %c3076 = const 3076
  %c_magic = const 0x4E52454C
  %c_barrett12 = const 0xAAAB
  %c_u32_mask = const 0xFFFFFFFF
  %e_notfound = const -1
  %e_invalid = const -22

  let mut %rc = copy %e_invalid
  %h_magic = buf.load.u32 %arena, %c0
  %h_cnt = buf.load.u32 %arena, %c4
  %h_cap = buf.load.u32 %arena, %c8
  %h_res = buf.load.u32 %arena, %c12

  %m_ok = i64.eq %h_magic, %c_magic
  %r_ok = i64.eq %h_res, %c0
  %cap_ok = i64.ule %h_cap, %c256
  %cnt_le_cap = i64.ule %h_cnt, %h_cap
  %cnt_le_256 = i64.ule %h_cnt, %c256
  %hdra = i64.and %m_ok, %r_ok
  %hdrb = i64.and %cap_ok, %cnt_le_cap
  %hdr_ok = i64.and %hdra, %hdrb

  if %hdr_ok {
    if %cnt_le_256 {
      %cnt_bytes = i64.mul %h_cnt, %c12
      %end_off = i64.add %c16, %cnt_bytes
      %key = i64.and %arg, %c_u32_mask
      let mut %cur = copy %c16
      let mut %found = copy %e_notfound

      for %step in 0..%h_cnt {
        %cur_oob = i64.ugt %cur, %c3076
        break_if %cur_oob
        %nk = buf.load.u32 %arena, %cur
        %eq_k = i64.eq %key, %nk
        if %eq_k {
          %delta = i64.sub %cur, %c16
          %prod = i64.mul %delta, %c_barrett12
          %found = i64.shr %prod, %c19
          break_if %c1
        } else {
          %lt_k = i64.ult %key, %nk
          let mut %child_off = copy %c8
          if %lt_k {
            %child_off = copy %c4
          }
          %co = i64.add %cur, %child_off
          %rel = buf.load.u32 %arena, %co
          %rel_z = i64.eq %rel, %c0
          break_if %rel_z
          %rel_ge = i64.uge %rel, %c3072
          break_if %rel_ge
          %nx = i64.add %cur, %rel
          %nx_oob = i64.uge %nx, %end_off
          break_if %nx_oob
          %cur = copy %nx
        }
      }

      %rc = copy %found
    }
  }
  ret %rc
}
"#;

const BST_LOOKUP_RELPTR_FULL_NSSA: &str = r#"@pre readable_const 0 4096
@pre writable_const 1 64
fn bst_lookup_relptr_full(buf.u8 %arena, buf.u8 %io, %op: i64, %arg: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c4 = const 4
  %c8 = const 8
  %c12 = const 12
  %c16 = const 16
  %c19 = const 19
  %c256 = const 256
  %c3072 = const 3072
  %c3076 = const 3076
  %c_magic = const 0x4E52454C
  %c_barrett12 = const 0xAAAB
  %c_u32_mask = const 0xFFFFFFFF
  %e_notfound = const -1
  %e_invalid = const -22

  let mut %rc = copy %e_invalid
  %h_magic = buf.load.u32 %arena, %c0
  %h_cnt = buf.load.u32 %arena, %c4
  %h_cap = buf.load.u32 %arena, %c8
  %h_res = buf.load.u32 %arena, %c12

  %m_ok = i64.eq %h_magic, %c_magic
  %r_ok = i64.eq %h_res, %c0
  %cap_ok = i64.ule %h_cap, %c256
  %cnt_le_cap = i64.ule %h_cnt, %h_cap
  %cnt_le_256 = i64.ule %h_cnt, %c256
  %hdra = i64.and %m_ok, %r_ok
  %hdrb = i64.and %cap_ok, %cnt_le_cap
  %hdr_ok = i64.and %hdra, %hdrb

  if %hdr_ok {
    if %cnt_le_256 {
      %cnt_bytes = i64.mul %h_cnt, %c12
      %end_off = i64.add %c16, %cnt_bytes
      %key = i64.and %arg, %c_u32_mask
      let mut %cur = copy %c16
      let mut %done = copy %c0
      let mut %found = copy %e_notfound

      for %step in 0..%h_cnt {
        if %done {
        } else {
          %cur_safe = i64.ule %cur, %c3076
          if %cur_safe {
            %nk = buf.load.u32 %arena, %cur
            %eq_k = i64.eq %key, %nk
            if %eq_k {
              %delta = i64.sub %cur, %c16
              %prod = i64.mul %delta, %c_barrett12
              %found = i64.shr %prod, %c19
              %done = copy %c1
            } else {
              %lt_k = i64.ult %key, %nk
              let mut %child_off = copy %c8
              if %lt_k {
                %child_off = copy %c4
              }
              %co = i64.add %cur, %child_off
              %rel = buf.load.u32 %arena, %co
              %rel_nz = i64.ne %rel, %c0
              %rel_lt = i64.ult %rel, %c3072
              %nx = i64.add %cur, %rel
              %nx_ok = i64.ult %nx, %end_off
              %go_a = i64.and %rel_nz, %rel_lt
              %go = i64.and %go_a, %nx_ok
              if %go {
                %cur = copy %nx
              } else {
                %done = copy %c1
              }
            }
          } else {
            %done = copy %c1
          }
        }
      }

      %rc = copy %found
    }
  }
  ret %rc
}
"#;

/// Exact 748-byte canonical regalloc baseline (`bst_lookup_relptr_full` WITHOUT `break_if`)
/// compiled with `noble-lower compile-store-world-regalloc --canonical-linked-pcc` for A/B timing.
const BST_FULL_CANON_BIN: &[u8] = &[
    0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec,
    0x60, 0x49, 0x89, 0xfd, 0x49, 0x89, 0xf6, 0x48, 0x89, 0x55, 0xe8, 0x48, 0x89, 0x4d, 0xa8, 0x48,
    0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x45, 0xd0, 0x4c, 0x89, 0xe8,
    0x31, 0xc9, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xd8, 0x4c, 0x89, 0xe8, 0xb9, 0x04, 0x00,
    0x00, 0x00, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x89, 0xe8, 0xb9, 0x08, 0x00,
    0x00, 0x00, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc6, 0x4c, 0x89, 0xe8, 0xb9, 0x0c, 0x00, 0x00,
    0x00, 0x40, 0x8b, 0x04, 0x08, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xd8, 0xb9, 0x4c, 0x45,
    0x52, 0x4e, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc0, 0x48,
    0x8b, 0x45, 0xc8, 0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89,
    0x45, 0xd8, 0x4c, 0x89, 0xf0, 0xb9, 0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0,
    0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45, 0xe8, 0x4c, 0x89, 0xf1, 0x48, 0x39,
    0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x45, 0xb8, 0x48, 0x8b, 0x45, 0xe8, 0xb9,
    0x00, 0x01, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc6,
    0x48, 0x8b, 0x45, 0xc0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xb0, 0x48,
    0x8b, 0x45, 0xc8, 0x48, 0x8b, 0x4d, 0xb8, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xd8, 0x48, 0x8b,
    0x45, 0xb0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xc8, 0x48, 0x8b, 0x45,
    0xc8, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0xcf, 0x01, 0x00, 0x00, 0x4d, 0x85, 0xf6, 0x0f, 0x84, 0xc1,
    0x01, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xe8, 0xb9, 0x0c, 0x00, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1,
    0x49, 0x89, 0xc6, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xf1, 0x48, 0x01, 0xc8, 0x48, 0x89,
    0x45, 0xd8, 0x48, 0x8b, 0x45, 0xa8, 0x48, 0xb9, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00,
    0x48, 0x21, 0xc8, 0x49, 0x89, 0xc6, 0x41, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc9, 0x48,
    0xb8, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x45, 0xe0, 0x45, 0x31, 0xd2,
    0x4c, 0x89, 0xd0, 0x48, 0x8b, 0x4d, 0xe8, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0x57, 0x01, 0x00, 0x00,
    0x4d, 0x85, 0xc9, 0x0f, 0x84, 0x05, 0x00, 0x00, 0x00, 0xe9, 0x41, 0x01, 0x00, 0x00, 0x4c, 0x89,
    0xc0, 0xb9, 0x04, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x0f, 0xb6, 0xc0, 0x49,
    0x89, 0xc3, 0x4d, 0x85, 0xdb, 0x0f, 0x84, 0x1e, 0x01, 0x00, 0x00, 0x4c, 0x89, 0xe8, 0x4c, 0x89,
    0xc1, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xf0, 0x4c, 0x89, 0xd9, 0x48, 0x39,
    0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc4, 0x4d, 0x85, 0xe4, 0x0f, 0x84, 0x37,
    0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0xb9, 0x10, 0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x49, 0x89,
    0xc4, 0x4c, 0x89, 0xe0, 0xb9, 0xab, 0xaa, 0x00, 0x00, 0x48, 0x0f, 0xaf, 0xc1, 0x49, 0x89, 0xc7,
    0x4c, 0x89, 0xf8, 0xb9, 0x13, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe8, 0x48, 0x89, 0x45, 0xe0, 0x41,
    0xb9, 0x01, 0x00, 0x00, 0x00, 0xe9, 0xba, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xf0, 0x4c, 0x89, 0xd9,
    0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc4, 0xbb, 0x08, 0x00, 0x00,
    0x00, 0x4d, 0x85, 0xe4, 0x0f, 0x84, 0x0a, 0x00, 0x00, 0x00, 0xbb, 0x04, 0x00, 0x00, 0x00, 0xe9,
    0x00, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xc0, 0x48, 0x89, 0xd9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4,
    0x4c, 0x89, 0xe8, 0x4c, 0x89, 0xe1, 0x40, 0x8b, 0x04, 0x08, 0x49, 0x89, 0xc3, 0x4c, 0x89, 0xd8,
    0x31, 0xc9, 0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x0f, 0xb6, 0xc0, 0x49, 0x89, 0xc7, 0x4c, 0x89,
    0xd8, 0xb9, 0x00, 0x0c, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x48,
    0x89, 0x45, 0xf8, 0x4c, 0x89, 0xc0, 0x4c, 0x89, 0xd9, 0x48, 0x01, 0xc8, 0x49, 0x89, 0xc4, 0x4c,
    0x89, 0xe0, 0x48, 0x8b, 0x4d, 0xd8, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x0f, 0xb6, 0xc0, 0x49,
    0x89, 0xc3, 0x4c, 0x89, 0xf8, 0x48, 0x8b, 0x4d, 0xf8, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x45, 0xf0,
    0x48, 0x8b, 0x45, 0xf0, 0x4c, 0x89, 0xd9, 0x48, 0x21, 0xc8, 0x49, 0x89, 0xc7, 0x4d, 0x85, 0xff,
    0x0f, 0x84, 0x08, 0x00, 0x00, 0x00, 0x4d, 0x89, 0xe0, 0xe9, 0x06, 0x00, 0x00, 0x00, 0x41, 0xb9,
    0x01, 0x00, 0x00, 0x00, 0xe9, 0x06, 0x00, 0x00, 0x00, 0x41, 0xb9, 0x01, 0x00, 0x00, 0x00, 0x49,
    0xff, 0xc2, 0xe9, 0x99, 0xfe, 0xff, 0xff, 0x48, 0x8b, 0x45, 0xe0, 0x48, 0x89, 0x45, 0xd0, 0xe9,
    0x00, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x45, 0xd0, 0x48, 0x83, 0xc4,
    0x60, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3,
];

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("crates/noble-pcc has two parent directories to repo root")
        .to_path_buf()
}

fn write_u32_le(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u32) {
    let bytes = val.to_le_bytes();
    for (i, b) in bytes.into_iter().enumerate() {
        let off = u64::try_from(i).expect("4-byte offset fits u64");
        let target = addr.checked_add(off).expect("u32 write address overflow");
        let _ = mem.insert(target, b);
    }
}

fn read_u32_le(mem: &BTreeMap<u64, u8>, addr: u64) -> u32 {
    let mut bytes = [0u8; 4];
    for (i, slot) in bytes.iter_mut().enumerate() {
        let off = u64::try_from(i).expect("4-byte offset fits u64");
        let target = addr.checked_add(off).expect("u32 read address overflow");
        *slot = mem.get(&target).copied().unwrap_or(0);
    }
    u32::from_le_bytes(bytes)
}

fn insert_bst_node(mem: &mut BTreeMap<u64, u8>, base: u64, key: u32) {
    let cnt = read_u32_le(mem, base + 4);
    if cnt == 0 {
        write_u32_le(mem, base + 16, key);
        write_u32_le(mem, base + 20, 0);
        write_u32_le(mem, base + 24, 0);
        write_u32_le(mem, base + 4, 1);
        return;
    }
    let mut cur: u64 = 16;
    for _ in 0..cnt {
        let nk = read_u32_le(mem, base + cur);
        if key == nk {
            return;
        }
        let foff: u64 = if key < nk { 4 } else { 8 };
        let rel = read_u32_le(mem, base + cur + foff);
        if rel == 0 {
            let child = 16 + u64::from(cnt) * 12;
            write_u32_le(mem, base + child, key);
            write_u32_le(mem, base + child + 4, 0);
            write_u32_le(mem, base + child + 8, 0);
            let delta = u32::try_from(child - cur).expect("rel delta fits u32");
            write_u32_le(mem, base + cur + foff, delta);
            write_u32_le(mem, base + 4, cnt + 1);
            return;
        }
        cur += u64::from(rel);
    }
}

fn build_balanced_bst(mem: &mut BTreeMap<u64, u8>, base: u64, lo: i32, hi: i32) {
    if lo > hi {
        return;
    }
    let mid = (lo + hi) / 2;
    let key = u32::try_from(mid * 2 + 1).expect("positive key fits u32");
    insert_bst_node(mem, base, key);
    build_balanced_bst(mem, base, lo, mid - 1);
    build_balanced_bst(mem, base, mid + 1, hi);
}

fn fmt_lean_sw_break_stmt(stmt: &StoreWorldStmt, out: &mut String, indent: usize) {
    let pad = " ".repeat(indent);
    match stmt {
        StoreWorldStmt::Nop => out.push_str(".nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)"));
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push_str(&format!(".copy {dst} {src}"));
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor()));
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                ".load {} {} {dst} {base} {idx}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                ".loadBE {} {} {dst} {base} {idx}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                ".store {} {} {base} {idx} {val}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                ".storeBE {} {} {base} {idx} {val}",
                rc.lean_ctor(),
                width.lean_ctor()
            ));
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let joined = args
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                ".call {dst} {callee_idx} \"{callee_hash}\" [{joined}]"
            ));
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let joined = args
                .iter()
                .map(usize::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                ".callSW {dst} {callee_idx} \"{callee_hash}\" [{joined}]"
            ));
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push_str(&format!(".ifNz {cond}\n{pad}("));
            fmt_lean_sw_break_stmt(then_body, out, indent.saturating_add(2));
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_sw_break_stmt(else_body, out, indent.saturating_add(2));
            out.push(')');
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_lean_sw_break_stmt(body, out, indent.saturating_add(2));
            out.push(')');
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push_str(&format!(".breakIf {cond_slot}"));
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push_str(&format!(".pair\n{pad}("));
            fmt_lean_sw_break_stmt(a, out, indent.saturating_add(2));
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_sw_break_stmt(b, out, indent.saturating_add(2));
            out.push(')');
        }
    }
}

fn render_lean_bst_break_prog(parsed: &StoreWorldSsaProgram) -> String {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = parsed.entry_pre();
    assert_eq!(readable_const, &vec![(0usize, 4096u64)]);
    assert_eq!(writable_const, &vec![(1usize, 64u64)]);
    assert!(readable_slices.is_empty());
    assert!(writable_tables.is_empty());
    assert!(arg_bounds.is_empty());
    assert!(*has_world_token);

    let mut out = String::with_capacity(8192);
    out.push_str(&format!(
        "def bstBreakProg : SWBreakProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
        parsed.num_slots(),
        parsed.frame_bytes(),
        parsed.ret_slot()
    ));
    fmt_lean_sw_break_stmt(parsed.body(), &mut out, 6);
    out.push('\n');
    out
}

#[test]
fn bounded_break_ssa_identity_eval_and_fail_closed_controls() {
    let reg = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog_break = parse_store_world_ssa_with_resolver(BST_LOOKUP_RELPTR_BREAK_NSSA, &reg)
        .expect("parse bst_lookup_relptr_break.nssa");
    let prog_full = parse_store_world_ssa_with_resolver(BST_LOOKUP_RELPTR_FULL_NSSA, &reg)
        .expect("parse bst_lookup_relptr_full.nssa");

    assert_eq!(prog_break.fn_name(), BST_BREAK_EXPECTED_FN);
    assert_eq!(prog_break.ssa_blake3(), BST_BREAK_EXPECTED_SSA_BLAKE3);
    assert_eq!(prog_full.ssa_blake3(), BST_FULL_EXPECTED_SSA_BLAKE3);

    // Build a 256-node balanced 12B relptr BST at base1 and relocate exact bytes to base2:
    let base1: u64 = 0x0000_1000_0000;
    let base2: u64 = 0x0000_7FFF_CAFE_0000;
    let io_base: u64 = 0x0000_2000_0000;
    let mut mem = BTreeMap::new();
    write_u32_le(&mut mem, base1, BST_MAGIC);
    write_u32_le(&mut mem, base1 + 4, 0);
    write_u32_le(&mut mem, base1 + 8, 256);
    write_u32_le(&mut mem, base1 + 12, 0);
    build_balanced_bst(&mut mem, base1, 0, 255);
    assert_eq!(read_u32_le(&mem, base1 + 4), 256);

    for off in 0u64..(16 + 256 * 12) {
        let b = mem.get(&(base1 + off)).copied().unwrap_or(0);
        let _ = mem.insert(base2 + off, b);
    }

    // Verify exact parity on 64 representative keys (hits + misses) across both bases:
    for idx in 0u32..64 {
        let key = idx * 8 + (idx & 1);
        let r_b1 = eval_store_world_ssa(&prog_break, [base1, io_base, 2, u64::from(key)], &mut mem)
            .expect("eval break base1");
        let r_b2 = eval_store_world_ssa(&prog_break, [base2, io_base, 2, u64::from(key)], &mut mem)
            .expect("eval break base2");
        let r_f1 = eval_store_world_ssa(&prog_full, [base1, io_base, 2, u64::from(key)], &mut mem)
            .expect("eval full base1");
        assert_eq!(r_b1, r_f1, "break_if MUST match full loop on key={key}");
        assert_eq!(r_b1, r_b2, "relptr lookup MUST be base-relocation invariant on key={key}");
        if (key & 1) == 0 {
            assert_eq!(r_b1, ERR_NOT_FOUND);
        } else {
            assert!(r_b1 < 256);
        }
    }

    // Corrupt header magic -> -22 fail-closed:
    write_u32_le(&mut mem, base2, BST_MAGIC ^ 1);
    assert_eq!(
        eval_store_world_ssa(&prog_break, [base2, io_base, 2, 1], &mut mem).expect("bad hdr"),
        ERR_INVALID
    );

    // Fail-closed break_if outside loop:
    let bad_src = "fn bad_break(%c: i64) -> i64 {\n  break_if %c\n  ret %c\n}\n";
    assert_eq!(
        parse_store_world_ssa_with_resolver(bad_src, &reg)
            .expect_err("break_if outside loop must fail closed")
            .code,
        "E_SW_BREAK_OUTSIDE_LOOP"
    );
}

#[test]
fn bounded_break_lean_preflight_ast_parity_and_toolchain_pin() {
    let reg = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa_with_resolver(BST_LOOKUP_RELPTR_BREAK_NSSA, &reg)
        .expect("parse bst_lookup_relptr_break.nssa");
    let expected_prog = render_lean_bst_break_prog(&parsed);

    let lean_path = repo_root().join("verification/gpu-lower/proofs/NobleBoundedBreakSem.lean");
    let src = fs::read_to_string(&lean_path).expect("read NobleBoundedBreakSem.lean");

    let pf1 = preflight_check_option_b_lean_source(&src)
        .expect("NobleBoundedBreakSem.lean MUST pass syntactic pre-flight gate");
    let pf2 = preflight_check_option_b_lean_source(&src)
        .expect("second pre-flight pass MUST be deterministic");
    assert_eq!(pf1, pf2);
    assert_eq!(pf1.checked_bytes(), src.len());

    assert!(
        src.contains(&expected_prog),
        "NobleBoundedBreakSem.lean MUST embed the exact canonical SWBreakProg AST"
    );

    for required_thm in [
        "theorem evalSWBreakStmt_ofStoreWorldStmt",
        "theorem evalSWBreakStmt_frame_preserved",
        "theorem evalSWBreakForIters_le_bound",
        "theorem evalSWBreakForIters_lt_when_break",
        "theorem forLoop_breakIf_eq_guarded_skip_tail",
        "theorem validateRABreakLinked_sound",
        "theorem bstBreak_validated",
        "theorem bstBreak_safe",
        "theorem bstBreak_static_stack",
        "theorem bstBreak_regalloc_pcc_sound",
        "theorem bstBreak_regalloc_pcc_nonvacuous",
        "theorem neg_bstBreak_1bit_code_tamper_rejected",
    ] {
        assert!(
            src.contains(required_thm),
            "NobleBoundedBreakSem.lean missing required theorem `{required_thm}`"
        );
    }

    let toolchain =
        PinnedToolchain::verify(Path::new(DEFAULT_LEAN_BIN), &LeanTrustOptions::default())
            .expect("verify pinned Lean 4.35 triple-kernel toolchain");
    assert!(toolchain.lean_bin().exists());
}

struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn create(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after epoch")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "noble-{prefix}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create private temp dir");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))
            .expect("chmod 0700 private temp dir");
        Self { path: dir }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn extract_lean_byte_chunks(src: &str, def_name: &str) -> Vec<u8> {
    let marker = format!("def {def_name} : List (List UInt8) := [");
    let start = src
        .find(&marker)
        .expect("find bstBreakImageChunks definition in NobleBoundedBreakSem.lean");
    let body = &src[start + marker.len()..];
    let mut bytes = Vec::with_capacity(BST_BREAK_EXPECTED_RAW_BIN_LEN);
    let mut bracket_depth: usize = 1;
    let mut i: usize = 0;
    let raw = body.as_bytes();
    while i < raw.len() && bracket_depth > 0 {
        let ch = raw[i];
        if ch == b'[' {
            bracket_depth = bracket_depth.saturating_add(1);
            i = i.saturating_add(1);
        } else if ch == b']' {
            bracket_depth = bracket_depth.saturating_sub(1);
            i = i.saturating_add(1);
        } else if ch == b'0' && i.saturating_add(3) < raw.len() && raw[i.saturating_add(1)] == b'x'
        {
            let hex = std::str::from_utf8(&raw[i.saturating_add(2)..i.saturating_add(4)])
                .expect("valid ascii hex byte");
            let val = u8::from_str_radix(hex, 16).expect("parse hex byte");
            bytes.push(val);
            i = i.saturating_add(4);
        } else {
            i = i.saturating_add(1);
        }
    }
    bytes
}

const ZEN5_PROT_NONE_AB_HARNESS_C: &str = r#"#define _GNU_SOURCE
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

typedef int64_t (*kernel_fn_t)(uint8_t *arena, uint8_t *io, int64_t op, int64_t arg);

static int64_t call_kernel_checked(
    kernel_fn_t fn, uint8_t *arena, uint8_t *io, int64_t op, int64_t arg,
    uint64_t *clobbers_out
) {
    uint64_t sb[6], sa[6];
    int64_t ret = 0;
    volatile uint64_t poison[128];
    for (int i = 0; i < 128; i++) poison[i] = 0xA5A5A5A5DEADBEEFULL;
    (void)poison[0];
    __asm__ volatile(
        "movq %%rbx, 0(%[sb])\n\t"
        "movq %%rbp, 8(%[sb])\n\t"
        "movq %%r12, 16(%[sb])\n\t"
        "movq %%r13, 24(%[sb])\n\t"
        "movq %%r14, 32(%[sb])\n\t"
        "movq %%r15, 40(%[sb])\n\t"
        "movq %[a0], %%rdi\n\t"
        "movq %[a1], %%rsi\n\t"
        "movq %[a2], %%rdx\n\t"
        "movq %[a3], %%rcx\n\t"
        "call *%[fn]\n\t"
        "movq %%rax, %[ret]\n\t"
        "movq %%rbx, 0(%[sa])\n\t"
        "movq %%rbp, 8(%[sa])\n\t"
        "movq %%r12, 16(%[sa])\n\t"
        "movq %%r13, 24(%[sa])\n\t"
        "movq %%r14, 32(%[sa])\n\t"
        "movq %%r15, 40(%[sa])\n\t"
        : [ret] "=m"(ret)
        : [fn] "r"(fn), [a0] "m"(arena), [a1] "m"(io), [a2] "m"(op), [a3] "m"(arg),
          [sb] "r"(sb), [sa] "r"(sa)
        : "rax", "rdi", "rsi", "rdx", "rcx", "r8", "r9", "r10", "r11", "memory", "cc"
    );
    for (int i = 0; i < 6; i++) if (sb[i] != sa[i]) (*clobbers_out)++;
    return ret;
}

static uint8_t *load_exec_bin(const char *path, size_t *len_out) {
    FILE *f = fopen(path, "rb");
    if (!f) exit(10);
    fseek(f, 0, SEEK_END);
    size_t sz = (size_t)ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t map_sz = ((sz + 4095) / 4096) * 4096;
    uint8_t *p = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) exit(11);
    if (fread(p, 1, sz, f) != sz) exit(12);
    fclose(f);
    if (mprotect(p, map_sz, PROT_READ | PROT_EXEC) != 0) exit(13);
    *len_out = sz;
    return p;
}

static uint8_t *alloc_guarded(void) {
    uint8_t *b = mmap(NULL, 3 * 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (b == MAP_FAILED) exit(14);
    if (mprotect(b + 4096, 4096, PROT_READ | PROT_WRITE) != 0) exit(15);
    return b + 4096;
}

static uint32_t rd32(const uint8_t *b, size_t o) { uint32_t v; memcpy(&v, b + o, 4); return v; }
static void wr32(uint8_t *b, size_t o, uint32_t v) { memcpy(b + o, &v, 4); }
static uint64_t xs64(uint64_t *s) { uint64_t x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; *s = x; return x; }

__attribute__((noinline))
static int64_t ref_bst_lookup(uint8_t *arena, uint8_t *io, int64_t op, int64_t arg) {
    (void)io; (void)op;
    uint32_t m = rd32(arena, 0), cnt = rd32(arena, 4), cap = rd32(arena, 8), res = rd32(arena, 12);
    if (m != 0x4E52454Cu || res != 0 || cap > 256 || cnt > cap) return -22;
    uint64_t end = 16 + (uint64_t)cnt * 12;
    uint32_t key = (uint32_t)((uint64_t)arg & 0xFFFFFFFFu);
    uint64_t cur = 16;
    for (uint32_t s = 0; s < cnt; s++) {
        if (cur > 3076) return -1;
        uint32_t nk = rd32(arena, cur);
        if (key == nk) return (int64_t)((cur - 16) / 12);
        uint32_t rel = (key < nk) ? rd32(arena, cur + 4) : rd32(arena, cur + 8);
        if (rel == 0 || rel >= 3072 || cur + rel >= end) return -1;
        cur += rel;
    }
    return -1;
}

static void insert_bst(uint8_t *arena, uint32_t key) {
    uint32_t cnt = rd32(arena, 4);
    if (cnt == 0) {
        wr32(arena, 16, key); wr32(arena, 20, 0); wr32(arena, 24, 0);
        wr32(arena, 4, 1);
        return;
    }
    uint64_t cur = 16;
    for (uint32_t s = 0; s < cnt; s++) {
        uint32_t nk = rd32(arena, cur);
        if (key == nk) return;
        size_t foff = (key < nk) ? 4 : 8;
        uint32_t rel = rd32(arena, cur + foff);
        if (rel == 0) {
            uint64_t child = 16 + (uint64_t)cnt * 12;
            wr32(arena, child, key); wr32(arena, child + 4, 0); wr32(arena, child + 8, 0);
            wr32(arena, cur + foff, (uint32_t)(child - cur));
            wr32(arena, 4, cnt + 1);
            return;
        }
        cur += rel;
    }
}

static void build_balanced_256(uint8_t *arena, int lo, int hi) {
    if (lo > hi) return;
    int mid = (lo + hi) / 2;
    insert_bst(arena, (uint32_t)(mid * 2 + 1));
    build_balanced_256(arena, lo, mid - 1);
    build_balanced_256(arena, mid + 1, hi);
}

static uint64_t ns_now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static double bench_fn(kernel_fn_t fn, uint8_t *arena, uint8_t *io, const uint32_t *qs, int nq, int reps, int64_t *sum_out) {
    int64_t acc = 0;
    for (int w = 0; w < 256; w++) acc += fn(arena, io, 2, qs[w % nq]);
    uint64_t t0 = ns_now();
    for (int r = 0; r < reps; r++) {
        for (int i = 0; i < nq; i++) {
            acc += fn(arena, io, 2, qs[i]);
        }
    }
    uint64_t dt = ns_now() - t0;
    *sum_out = acc;
    return (double)dt / (double)((uint64_t)reps * (uint64_t)nq);
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    cpu_set_t cs; CPU_ZERO(&cs); CPU_SET(2, &cs);
    (void)sched_setaffinity(0, sizeof(cs), &cs);

    size_t len_break = 0, len_full = 0;
    kernel_fn_t fn_break = (kernel_fn_t)load_exec_bin(argv[1], &len_break);
    kernel_fn_t fn_full  = (kernel_fn_t)load_exec_bin(argv[2], &len_full);

    uint8_t *arena = alloc_guarded();
    uint8_t *arena_reloc = alloc_guarded();
    uint8_t *io = alloc_guarded();
    memset(arena, 0, 4096);
    memset(io, 0, 4096);
    wr32(arena, 0, 0x4E52454Cu); wr32(arena, 4, 0); wr32(arena, 8, 256); wr32(arena, 12, 0);
    build_balanced_256(arena, 0, 255);
    memcpy(arena_reloc, arena, 4096);

    uint64_t calls = 0, mismatches = 0, clobbers = 0;
    uint64_t rng = 0x5EED16B570001ULL;

    // 1. Exhaustive 521-key sweep (all 256 hits + 265 misses) on both guarded arenas
    for (uint32_t k = 0; k <= 520; k++) {
        int64_t er = ref_bst_lookup(arena, io, 2, k);
        int64_t rb1 = call_kernel_checked(fn_break, arena, io, 2, k, &clobbers);
        int64_t rb2 = call_kernel_checked(fn_break, arena_reloc, io, 2, k, &clobbers);
        int64_t rf1 = call_kernel_checked(fn_full, arena, io, 2, k, &clobbers);
        calls += 3;
        if (rb1 != er || rb2 != er || rf1 != er) mismatches++;
    }

    // 2. Randomized fuzz across 256-node balanced + random-insert + bad-header + corrupt-relptr trees (>= 6,000 calls)
    uint8_t *fuzz_arena = alloc_guarded();
    for (int round = 0; round < 200; round++) {
        memset(fuzz_arena, 0, 4096);
        uint32_t n = (uint32_t)(xs64(&rng) % 257);
        wr32(fuzz_arena, 0, 0x4E52454Cu);
        wr32(fuzz_arena, 4, 0);
        wr32(fuzz_arena, 8, n);
        wr32(fuzz_arena, 12, 0);
        for (uint32_t j = 0; j < n; j++) {
            insert_bst(fuzz_arena, (uint32_t)(xs64(&rng) % 1024));
        }
        // Inject occasional invalid header or corrupt link to verify fail-closed parity:
        if (round % 17 == 0) wr32(fuzz_arena, 0, 0xDEADBEEFu);
        else if (round % 19 == 0 && n > 2) wr32(fuzz_arena, 20, 4000u);
        else if (round % 23 == 0) wr32(fuzz_arena, 8, 300u);
        for (int q = 0; q < 24; q++) {
            uint64_t key = xs64(&rng);
            int64_t er = ref_bst_lookup(fuzz_arena, io, 2, (int64_t)key);
            int64_t rb = call_kernel_checked(fn_break, fuzz_arena, io, 2, (int64_t)key, &clobbers);
            int64_t rf = call_kernel_checked(fn_full, fuzz_arena, io, 2, (int64_t)key, &clobbers);
            calls += 2;
            if (rb != er || rf != er) mismatches++;
        }
    }

    // 3. Pinned CPU 2 A/B latency benchmark on 256-node balanced 12B relptr BST:
    uint32_t qs[512];
    for (int i = 0; i < 512; i++) qs[i] = (uint32_t)((i * 131 + 7) % 520);
    int64_t s_break = 0, s_full = 0, s_clang = 0;
    double ns_full  = bench_fn(fn_full,  arena, io, qs, 512, 1000, &s_full);
    double ns_break = bench_fn(fn_break, arena, io, qs, 512, 1000, &s_break);
    double ns_clang = bench_fn(ref_bst_lookup, arena, io, qs, 512, 1000, &s_clang);
    if (s_break != s_clang || s_full != s_clang) mismatches++;

    double speedup = ns_full / ns_break;
    printf("ZEN5_BOUNDED_BREAK_OK calls=%llu mismatches=%llu clobbers=%llu break_bytes=%zu full_bytes=%zu ns_break=%.2f ns_full=%.2f ns_clang=%.2f speedup=%.2f\n",
           (unsigned long long)calls, (unsigned long long)mismatches, (unsigned long long)clobbers,
           len_break, len_full, ns_break, ns_full, ns_clang, speedup);
    if (mismatches != 0 || clobbers != 0 || calls < 5000 || speedup < 4.0) return 3;
    return 0;
}
"#;

#[test]
fn bounded_break_zen5_prot_none_fuzz_and_ab_speedup() {
    let lean_path = repo_root().join("verification/gpu-lower/proofs/NobleBoundedBreakSem.lean");
    let src = fs::read_to_string(&lean_path).expect("read NobleBoundedBreakSem.lean");
    let break_bin = extract_lean_byte_chunks(&src, "bstBreakImageChunks");
    assert_eq!(break_bin.len(), BST_BREAK_EXPECTED_RAW_BIN_LEN);
    let actual_b3 = blake3::hash(&break_bin).to_hex().to_string();
    assert_eq!(
        actual_b3, BST_BREAK_EXPECTED_RAW_BIN_BLAKE3,
        "bstBreakImageChunks in NobleBoundedBreakSem.lean MUST match exact 703B canonical regalloc BLAKE3"
    );

    let tmp = PrivateTempDir::create("bounded-break-zen5");
    let break_path = tmp.path().join("bst_break_canon.bin");
    let full_path = tmp.path().join("bst_full_canon.bin");
    let c_path = tmp.path().join("zen5_bounded_break.c");
    let exe_path = tmp.path().join("zen5_bounded_break");

    fs::write(&break_path, &break_bin).expect("write bst_break_canon.bin");
    fs::write(&full_path, BST_FULL_CANON_BIN).expect("write bst_full_canon.bin");
    fs::write(&c_path, ZEN5_PROT_NONE_AB_HARNESS_C).expect("write C harness");

    let clang_bin = if Path::new(PINNED_CLANG_WRAPPER).exists() {
        PINNED_CLANG_WRAPPER
    } else {
        "clang"
    };
    let cc = Command::new(clang_bin)
        .env("NIX_ENFORCE_NO_NATIVE", "0")
        .arg("-O3")
        .arg("-march=native")
        .arg(&c_path)
        .arg("-o")
        .arg(&exe_path)
        .output()
        .expect("compile Zen 5 PROT_NONE A/B harness");
    assert!(
        cc.status.success(),
        "clang failed: {}",
        String::from_utf8_lossy(&cc.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(&break_path)
        .arg(&full_path)
        .output()
        .expect("run Zen 5 PROT_NONE A/B harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    println!("{stdout}");
    assert!(
        run.status.success(),
        "Zen 5 bounded_break harness failed (status={:?}): stdout={stdout} stderr={stderr}",
        run.status.code()
    );
    assert!(
        stdout.contains("ZEN5_BOUNDED_BREAK_OK")
            && stdout.contains("mismatches=0")
            && stdout.contains("clobbers=0"),
        "unexpected Zen 5 output: {stdout}"
    );
}
