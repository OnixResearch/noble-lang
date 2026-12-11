#![forbid(unsafe_code)]
//! Wave 15 Goose-Inspired Track #2:
//! End-to-End Verification & Semantic Parity Tests for Variable-Size Inline Packed Records
//! (`Shape..`), Narrow 4-Byte Position-Independent Relative Links (`T&<u32>?`),
//! In-Place Destination Construction, & Zero-Copy Fail-Closed `from_bytes`.
//!
//! Covers:
//!   - Canonical `.nssa` parsing (`kernels/data/packed_relptr_arena.nssa`), exact BLAKE3
//!     alpha-normalized identity, and `StoreWorldEntryPre` bounds.
//!   - Full reference execution via `eval_store_world_ssa`:
//!       * `op = 1` (`bst_insert_inplace`), duplicate handling, full `-11`, bad header `-22`.
//!       * `op = 2` (`bst_lookup`) across arbitrary relocated 64-bit base addresses.
//!       * `op = 3` (`verify_from_bytes`), exact byte-slice relocation invariance, exhaustive
//!         1-bit tamper rejection (`-22`) on every bit `0..31` of `left_rel`/`right_rel`,
//!         backward cycle rejection, OOB rejection, header corruption, and BST ordering violation.
//!       * `op = 4` (`packed_append_inplace`) for `Dot` (1 B), `Circle` (9 B), `Rect` (17 B),
//!         buffer overflow (`-11`), and invalid tag (`-22`).
//!       * `op = 5` (`packed_sum_eval`) exact sum parity, truncated stream (`-22`),
//!         invalid tag byte (`-22`), and `len > 4096` (`-22`).
//!       * Unknown `op` -> `-44` with zero memory mutation.
//!   - Option B syntactic pre-flight gate (`preflight_check_option_b_lean_source`), exact
//!     `StoreWorldProg` + `StoreWorldEntryPre` AST parity against
//!     `verification/gpu-lower/proofs/NoblePackedRelPtrE2E.lean`, and pinned Lean 4.35
//!     triple-kernel toolchain verification.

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

const PACKED_RELPTR_EXPECTED_FN: &str = "packed_relptr_arena_exec";
const PACKED_RELPTR_EXPECTED_SSA_BLAKE3: &str =
    "55e9dadf00ae84d6e549793f542b6578ba24c73a03f792b1acc3459380ef66de";
const PACKED_RELPTR_EXPECTED_RAW_BIN_LEN: usize = 5054;
const PACKED_RELPTR_EXPECTED_RAW_BIN_BLAKE3: &str =
    "1bf2d4650129f6121596ffaf45c87b97f346706811bf4275ed97b0f8f5801a07";
const PINNED_CLANG_WRAPPER: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
const PACKED_RELPTR_MAGIC: u32 = 0x4E52_454C;
const PACKED_RELPTR_ARENA_SIZE: u64 = 4096;
const PACKED_RELPTR_IO_SIZE: u64 = 4096;
const PACKED_RELPTR_STAGING_OFF: u64 = 3104;

const ERR_NOT_FOUND: u64 = (-1_i64) as u64;
const ERR_FULL: u64 = (-11_i64) as u64;
const ERR_INVALID: u64 = (-22_i64) as u64;
const ERR_BAD_OP: u64 = (-44_i64) as u64;

fn repo_root() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .parent()
        .and_then(Path::parent)
        .expect("crates/noble-pcc has two parent directories to repo root")
        .to_path_buf()
}

fn load_parsed_packed_relptr() -> StoreWorldSsaProgram {
    let nssa_path = repo_root().join("kernels/data/packed_relptr_arena.nssa");
    let src = fs::read_to_string(&nssa_path).expect("read kernels/data/packed_relptr_arena.nssa");
    parse_store_world_ssa_with_resolver(&src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
        .expect("parse packed_relptr_arena.nssa as StoreWorldSsaProgram")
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

fn write_u64_le(mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64) {
    let bytes = val.to_le_bytes();
    for (i, b) in bytes.into_iter().enumerate() {
        let off = u64::try_from(i).expect("8-byte offset fits u64");
        let target = addr.checked_add(off).expect("u64 write address overflow");
        let _ = mem.insert(target, b);
    }
}

fn init_bst_header(mem: &mut BTreeMap<u64, u8>, base: u64, cap: u32) {
    write_u32_le(mem, base, PACKED_RELPTR_MAGIC);
    write_u32_le(mem, base.checked_add(4).expect("addr"), 0);
    write_u32_le(mem, base.checked_add(8).expect("addr"), cap);
    write_u32_le(mem, base.checked_add(12).expect("addr"), 0);
}

fn fmt_lean_sw_stmt(stmt: &StoreWorldStmt, out: &mut String, indent: usize) {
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
            fmt_lean_sw_stmt(then_body, out, indent.saturating_add(2));
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_sw_stmt(else_body, out, indent.saturating_add(2));
            out.push(')');
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{pad}("));
            fmt_lean_sw_stmt(body, out, indent.saturating_add(2));
            out.push(')');
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push_str(&format!(".breakIf {cond_slot}"));
        }
        StoreWorldStmt::Pair(a, b) => {
            out.push_str(&format!(".pair\n{pad}("));
            fmt_lean_sw_stmt(a, out, indent.saturating_add(2));
            out.push_str(&format!(")\n{pad}("));
            fmt_lean_sw_stmt(b, out, indent.saturating_add(2));
            out.push(')');
        }
    }
}

fn render_lean_prog_and_pre(parsed: &StoreWorldSsaProgram) -> String {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = parsed.entry_pre();

    let mut out = String::with_capacity(16_384);
    out.push_str(&format!(
        "def packedRelPtrProg : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
        parsed.num_slots(),
        parsed.frame_bytes(),
        parsed.ret_slot()
    ));
    fmt_lean_sw_stmt(parsed.body(), &mut out, 6);
    out.push('\n');

    let r_const = readable_const
        .iter()
        .map(|(a, n)| format!("({a}, {n})"))
        .collect::<Vec<_>>()
        .join(", ");
    let w_const = writable_const
        .iter()
        .map(|(a, n)| format!("({a}, {n})"))
        .collect::<Vec<_>>()
        .join(", ");
    assert!(readable_slices.is_empty(), "expected no readable_slices");
    assert!(writable_tables.is_empty(), "expected no writable_tables");
    assert!(arg_bounds.is_empty(), "expected no arg_bounds");

    out.push_str(&format!(
        "\ndef packedRelPtrEntryPre : StoreWorldEntryPre where\n  readableConst := [{r_const}]\n  writableConst := [{w_const}]\n  readableSlices := []\n  writableTables := []\n  argBounds := []\n  hasWorldToken := {}\n",
        if *has_world_token { "true" } else { "false" }
    ));
    out
}

#[test]
fn packed_relptr_ssa_identity_eval_relocation_and_tamper_controls() {
    let parsed = load_parsed_packed_relptr();
    assert_eq!(parsed.fn_name(), PACKED_RELPTR_EXPECTED_FN);
    assert_eq!(
        parsed.entry_pre().writable_const,
        vec![(0, PACKED_RELPTR_ARENA_SIZE), (1, PACKED_RELPTR_IO_SIZE)]
    );
    assert!(parsed.entry_pre().has_world_token);
    assert_eq!(parsed.ssa_blake3(), PACKED_RELPTR_EXPECTED_SSA_BLAKE3);

    let base1: u64 = 0x0000_1000_0000;
    let io_base: u64 = 0x0000_2000_0000;
    let base2: u64 = 0x0000_7FFF_BEEF_0000;

    let mut mem = BTreeMap::new();
    init_bst_header(&mut mem, base1, 7);

    // 1. Insert 7 keys in-place into 12-byte relative-link BST
    let keys = [50u32, 20, 80, 10, 35, 65, 95];
    for &k in &keys {
        let rc = eval_store_world_ssa(&parsed, [base1, io_base, 1, u64::from(k)], &mut mem)
            .expect("op=1 insert");
        assert_eq!(rc, 0, "insert key {k} should succeed");
    }
    assert_eq!(read_u32_le(&mem, base1 + 4), 7);

    // Duplicate insert returns 0 without incrementing count
    let dup_rc = eval_store_world_ssa(&parsed, [base1, io_base, 1, 35], &mut mem)
        .expect("op=1 duplicate");
    assert_eq!(dup_rc, 0);
    assert_eq!(read_u32_le(&mem, base1 + 4), 7);

    // Full capacity insert returns -11
    let full_rc = eval_store_world_ssa(&parsed, [base1, io_base, 1, 100], &mut mem)
        .expect("op=1 full");
    assert_eq!(full_rc, ERR_FULL);

    // 2. Verify from_bytes (op=3) at base1
    let v1 = eval_store_world_ssa(&parsed, [base1, io_base, 3, 0], &mut mem)
        .expect("op=3 verify base1");
    assert_eq!(v1, 7);

    // 3. Position-independent relocation: copy exact [0..16 + 12*7) = 100 bytes to base2,
    //    fill trailing bytes with 0xCC, and verify bit-identical op=3 and op=2 results!
    let img_len: u64 = 16 + 7 * 12;
    for off in 0..img_len {
        let b = mem.get(&(base1 + off)).copied().unwrap_or(0);
        let _ = mem.insert(base2 + off, b);
    }
    for off in img_len..256 {
        let _ = mem.insert(base2 + off, 0xCC);
    }

    let v2 = eval_store_world_ssa(&parsed, [base2, io_base, 3, 0], &mut mem)
        .expect("op=3 verify relocated base2");
    assert_eq!(v2, 7);

    for (expected_idx, &k) in keys.iter().enumerate() {
        let idx1 = eval_store_world_ssa(&parsed, [base1, io_base, 2, u64::from(k)], &mut mem)
            .expect("op=2 lookup base1");
        let idx2 = eval_store_world_ssa(&parsed, [base2, io_base, 2, u64::from(k)], &mut mem)
            .expect("op=2 lookup base2");
        let exp = u64::try_from(expected_idx).expect("idx fits u64");
        assert_eq!(idx1, exp);
        assert_eq!(idx2, exp);
    }
    assert_eq!(
        eval_store_world_ssa(&parsed, [base2, io_base, 2, 77], &mut mem).expect("op=2 miss"),
        ERR_NOT_FOUND
    );

    // 4. Exhaustive 1-bit tamper on root left_rel & right_rel (all 64 single-bit flips -> -22!)
    for field_off in [20u64, 24u64] {
        let orig = read_u32_le(&mem, base2 + field_off);
        for bit in 0u32..32u32 {
            write_u32_le(&mut mem, base2 + field_off, orig ^ (1u32 << bit));
            let rc = eval_store_world_ssa(&parsed, [base2, io_base, 3, 0], &mut mem)
                .expect("op=3 1-bit tamper");
            assert_eq!(
                rc, ERR_INVALID,
                "1-bit flip at field_off={field_off} bit={bit} MUST fail closed -22"
            );
        }
        write_u32_le(&mut mem, base2 + field_off, orig);
    }

    // Explicit backward cycle, OOB, header corrupt, and BST ordering violation controls
    let orig_l0 = read_u32_le(&mem, base2 + 20);
    write_u32_le(&mut mem, base2 + 20, 0xFFFF_FFF4); // backward -12
    assert_eq!(
        eval_store_world_ssa(&parsed, [base2, io_base, 3, 0], &mut mem).expect("cycle"),
        ERR_INVALID
    );
    write_u32_le(&mut mem, base2 + 20, 7 * 12); // OOB forward
    assert_eq!(
        eval_store_world_ssa(&parsed, [base2, io_base, 3, 0], &mut mem).expect("oob"),
        ERR_INVALID
    );
    write_u32_le(&mut mem, base2 + 20, orig_l0);
    // BST ordering tamper: set left child key = root key (50)
    let left_child_off = 16 + u64::from(orig_l0);
    let orig_lck = read_u32_le(&mem, base2 + left_child_off);
    write_u32_le(&mut mem, base2 + left_child_off, 50);
    assert_eq!(
        eval_store_world_ssa(&parsed, [base2, io_base, 3, 0], &mut mem).expect("order"),
        ERR_INVALID
    );
    write_u32_le(&mut mem, base2 + left_child_off, orig_lck);

    // 5. Variable-size inline packed records (op=4 append + op=5 eval)
    let mut cursor: u64 = 0;
    // Dot (1 B): score 1
    write_u64_le(&mut mem, base1 + PACKED_RELPTR_STAGING_OFF, 0);
    cursor = eval_store_world_ssa(&parsed, [base1, io_base, 4, cursor], &mut mem).expect("dot");
    assert_eq!(cursor, 1);
    // Circle(7) (9 B): score 49
    write_u64_le(&mut mem, base1 + PACKED_RELPTR_STAGING_OFF, 1);
    write_u64_le(&mut mem, base1 + PACKED_RELPTR_STAGING_OFF + 8, 7);
    cursor = eval_store_world_ssa(&parsed, [base1, io_base, 4, cursor], &mut mem).expect("circle");
    assert_eq!(cursor, 10);
    // Rect(11, 13) (17 B): score 143
    write_u64_le(&mut mem, base1 + PACKED_RELPTR_STAGING_OFF, 2);
    write_u64_le(&mut mem, base1 + PACKED_RELPTR_STAGING_OFF + 8, 11);
    write_u64_le(&mut mem, base1 + PACKED_RELPTR_STAGING_OFF + 16, 13);
    cursor = eval_store_world_ssa(&parsed, [base1, io_base, 4, cursor], &mut mem).expect("rect");
    assert_eq!(cursor, 27); // 27 B vs 72 B padded 24B structs!

    // Eval full packed stream
    let score = eval_store_world_ssa(&parsed, [base1, io_base, 5, cursor], &mut mem)
        .expect("op=5 sum eval");
    assert_eq!(score, 1 + 49 + 143);

    // Truncated stream (len = 26) -> -22
    assert_eq!(
        eval_store_world_ssa(&parsed, [base1, io_base, 5, 26], &mut mem).expect("op=5 trunc"),
        ERR_INVALID
    );
    // Overflow on append -> -11; invalid tag on append -> -22
    assert_eq!(
        eval_store_world_ssa(&parsed, [base1, io_base, 4, 4080], &mut mem).expect("op=4 overflow"),
        ERR_FULL
    );
    write_u64_le(&mut mem, base1 + PACKED_RELPTR_STAGING_OFF, 3);
    assert_eq!(
        eval_store_world_ssa(&parsed, [base1, io_base, 4, 0], &mut mem).expect("op=4 bad tag"),
        ERR_INVALID
    );

    // Unknown op -> -44 with zero memory mutation
    let snapshot = mem.clone();
    let bad_rc = eval_store_world_ssa(&parsed, [base1, io_base, 99, 0], &mut mem)
        .expect("unknown op");
    assert_eq!(bad_rc, ERR_BAD_OP);
    assert_eq!(mem, snapshot, "unknown op MUST NOT mutate memory");
}

#[test]
fn packed_relptr_lean_preflight_ast_parity_and_toolchain_pin() {
    let parsed = load_parsed_packed_relptr();
    let expected_defs = render_lean_prog_and_pre(&parsed);

    let lean_path = repo_root().join("verification/gpu-lower/proofs/NoblePackedRelPtrE2E.lean");
    if !lean_path.exists() {
        panic!("missing {}", lean_path.display());
    }
    let src = fs::read_to_string(&lean_path).expect("read NoblePackedRelPtrE2E.lean");

    let pf1 = preflight_check_option_b_lean_source(&src)
        .expect("NoblePackedRelPtrE2E.lean MUST pass syntactic pre-flight gate");
    let pf2 = preflight_check_option_b_lean_source(&src)
        .expect("second pre-flight pass MUST be deterministic");
    assert_eq!(pf1, pf2);
    assert_eq!(pf1.checked_bytes(), src.len());

    assert!(
        src.contains(&expected_defs),
        "NoblePackedRelPtrE2E.lean MUST embed the exact canonical StoreWorldProg and StoreWorldEntryPre"
    );

    for required_thm in [
        "theorem packedRelPtr_validated",
        "theorem packedRelPtr_safe",
        "theorem packedRelPtr_static_stack",
        "theorem relptr_base_relocation_invariant",
        "theorem verify_from_bytes_acyclic_and_safe",
        "theorem single_bit_flip_not_div12",
        "theorem packed_records_density_and_eval_sound",
        "theorem packed_relptr_regalloc_pcc_sound",
        "theorem packed_relptr_regalloc_pcc_nonvacuous",
        "theorem packed_relptr_hardware_relocation_invariance",
        "theorem neg_packed_relptr_1bit_code_tamper_rejected",
    ] {
        assert!(
            src.contains(required_thm),
            "NoblePackedRelPtrE2E.lean missing required theorem `{required_thm}`"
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
        .expect("find packedRelPtrImageChunks definition in NoblePackedRelPtrE2E.lean");
    let body = &src[start + marker.len()..];
    let mut bytes = Vec::with_capacity(PACKED_RELPTR_EXPECTED_RAW_BIN_LEN);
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

const ZEN5_PROT_NONE_HARNESS_C: &str = r#"#define _GNU_SOURCE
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
    volatile uint64_t poison[256];
    for (int i = 0; i < 256; i++) poison[i] = 0xA5A5A5A5DEADBEEFULL;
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

static uint8_t *alloc_guarded(void) {
    uint8_t *b = mmap(NULL, 3 * 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (b == MAP_FAILED) exit(10);
    if (mprotect(b + 4096, 4096, PROT_READ | PROT_WRITE) != 0) exit(11);
    return b + 4096;
}

static uint32_t rd32(const uint8_t *b, size_t o) { uint32_t v; memcpy(&v, b + o, 4); return v; }
static void wr32(uint8_t *b, size_t o, uint32_t v) { memcpy(b + o, &v, 4); }
static uint64_t rd64(const uint8_t *b, size_t o) { uint64_t v; memcpy(&v, b + o, 8); return v; }
static void wr64(uint8_t *b, size_t o, uint64_t v) { memcpy(b + o, &v, 8); }
static uint64_t xs64(uint64_t *s) { uint64_t x = *s; x ^= x << 13; x ^= x >> 7; x ^= x << 17; *s = x; return x; }

static int64_t ref_exec(uint8_t *arena, uint8_t *io, int64_t op, int64_t arg) {
    if (op == 4) {
        uint64_t tag = rd64(arena, 3104), p0 = rd64(arena, 3112), p1 = rd64(arena, 3120), cur = (uint64_t)arg;
        if (tag == 0) { if (cur <= 4095) { io[cur] = 0; return (int64_t)(cur + 1); } return -11; }
        if (tag == 1) { if (cur <= 4087) { io[cur] = 1; wr64(io, cur + 1, p0); return (int64_t)(cur + 9); } return -11; }
        if (tag == 2) { if (cur <= 4079) { io[cur] = 2; wr64(io, cur + 1, p0); wr64(io, cur + 9, p1); return (int64_t)(cur + 17); } return -11; }
        return -22;
    }
    if (op == 5) {
        uint64_t len = (uint64_t)arg; if (len > 4096) return -22;
        uint64_t pos = 0, acc = 0;
        while (pos < len) {
            uint8_t t = io[pos];
            if (t == 0) { acc += 1; pos += 1; }
            else if (t == 1) { if (pos + 9 > len) return -22; uint64_t r = rd64(io, pos + 1); acc += r * r; pos += 9; }
            else if (t == 2) { if (pos + 17 > len) return -22; acc += rd64(io, pos + 1) * rd64(io, pos + 9); pos += 17; }
            else return -22;
        }
        return (int64_t)acc;
    }
    if (op >= 1 && op <= 3) {
        uint32_t m = rd32(arena, 0), cnt = rd32(arena, 4), cap = rd32(arena, 8), res = rd32(arena, 12);
        if (m != 0x4E52454Cu || res != 0 || cap > 256 || cnt > cap) return -22;
        uint64_t end = 16 + (uint64_t)cnt * 12;
        if (op == 2) {
            uint32_t key = (uint32_t)((uint64_t)arg & 0xFFFFFFFFu); uint64_t cur = 16;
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
        if (op == 1) {
            uint32_t key = (uint32_t)((uint64_t)arg & 0xFFFFFFFFu);
            if (cnt == 0) { if (cap == 0) return -11; wr32(arena, 16, key); wr32(arena, 20, 0); wr32(arena, 24, 0); wr32(arena, 4, 1); return 0; }
            uint64_t cur = 16, par = 16; int dir = 0, done = 0, dup = 0, bad = 0;
            for (uint32_t s = 0; s < cnt && !done; s++) {
                if (cur > 3076) { bad = 1; done = 1; break; }
                uint32_t nk = rd32(arena, cur);
                if (key == nk) { dup = 1; done = 1; }
                else if (key < nk) {
                    uint32_t lr = rd32(arena, cur + 4);
                    if (lr == 0) { par = cur; dir = 1; done = 1; }
                    else if (lr < 3072 && cur + lr < end) cur += lr;
                    else { bad = 1; done = 1; }
                } else {
                    uint32_t rr = rd32(arena, cur + 8);
                    if (rr == 0) { par = cur; dir = 2; done = 1; }
                    else if (rr < 3072 && cur + rr < end) cur += rr;
                    else { bad = 1; done = 1; }
                }
            }
            if (bad || !done) return -22;
            if (dup) return 0;
            if (cnt >= cap) return -11;
            if (end > 3076 || par > 3076 || par >= end) return -22;
            wr32(arena, end, key); wr32(arena, end + 4, 0); wr32(arena, end + 8, 0);
            wr32(arena, par + (dir == 1 ? 4 : 8), (uint32_t)(end - par));
            wr32(arena, 4, cnt + 1);
            return 0;
        }
        for (uint32_t i = 0; i < cnt; i++) {
            uint64_t noff = 16 + (uint64_t)i * 12;
            uint32_t nk = rd32(arena, noff), lr = rd32(arena, noff + 4), rr = rd32(arena, noff + 8);
            if (lr != 0 && (lr >= 3072 || (lr % 12) != 0 || noff + lr >= end || rd32(arena, noff + lr) >= nk)) return -22;
            if (rr != 0 && (rr >= 3072 || (rr % 12) != 0 || noff + rr >= end || rd32(arena, noff + rr) <= nk)) return -22;
        }
        return (int64_t)cnt;
    }
    return -44;
}

int main(int argc, char **argv) {
    if (argc < 2) return 1;
    FILE *f = fopen(argv[1], "rb"); if (!f) return 2;
    fseek(f, 0, SEEK_END); long sz = ftell(f); fseek(f, 0, SEEK_SET);
    size_t pages = ((size_t)sz + 4095) / 4096;
    uint8_t *cb = mmap(NULL, (pages + 2) * 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (cb == MAP_FAILED) return 3;
    uint8_t *code = cb + 4096;
    if (mprotect(code, pages * 4096, PROT_READ | PROT_WRITE) != 0) return 4;
    if (fread(code, 1, (size_t)sz, f) != (size_t)sz) return 5;
    fclose(f);
    if (mprotect(code, pages * 4096, PROT_READ | PROT_EXEC) != 0) return 6;
    kernel_fn_t kfn = (kernel_fn_t)code;

    uint8_t *arena = alloc_guarded(), *io = alloc_guarded(), *reloc = alloc_guarded();
    uint8_t ra[4096], ri[4096];
    uint64_t calls = 0, mm = 0, clob = 0, reloc_ok = 0, tamp_ok = 0, tamp_n = 0, rng = 0xCAFEBABE12345678ULL;

    for (int t = 0; t < 20; t++) {
        memset(arena, 0, 4096); memset(io, 0, 4096);
        uint32_t cap = (t == 0) ? 16 : 128;
        wr32(arena, 0, 0x4E52454Cu); wr32(arena, 4, 0); wr32(arena, 8, cap); wr32(arena, 12, 0);
        memcpy(ra, arena, 4096); memcpy(ri, io, 4096);
        uint32_t ins[256]; int ni = 0;
        for (int i = 0; i < (int)cap + 16; i++) {
            uint32_t k = (i % 7 == 0 && ni > 0) ? ins[xs64(&rng) % (uint64_t)ni] : (uint32_t)(xs64(&rng) % 100000);
            int64_t g = call_kernel_checked(kfn, arena, io, 1, (int64_t)k, &clob);
            int64_t e = ref_exec(ra, ri, 1, (int64_t)k);
            calls++;
            if (g != e || memcmp(arena, ra, 4096) != 0 || memcmp(io, ri, 4096) != 0) mm++;
            if (g == 0 && ni < 256) ins[ni++] = k;
        }
        uint32_t cnt = rd32(arena, 4); size_t img = 16 + (size_t)cnt * 12;
        if (call_kernel_checked(kfn, arena, io, 3, 0, &clob) != (int64_t)cnt) mm++;
        calls++;
        memset(reloc, 0xCC, 4096); memcpy(reloc, arena, img);
        if (call_kernel_checked(kfn, reloc, io, 3, 0, &clob) != (int64_t)cnt) mm++; else reloc_ok++;
        calls++;
        for (int i = 0; i < 80; i++) {
            uint32_t k = (i < 50 && ni > 0) ? ins[xs64(&rng) % (uint64_t)ni] : (uint32_t)(xs64(&rng) % 200000);
            int64_t g1 = call_kernel_checked(kfn, arena, io, 2, (int64_t)k, &clob);
            int64_t g2 = call_kernel_checked(kfn, reloc, io, 2, (int64_t)k, &clob);
            int64_t e = ref_exec(ra, ri, 2, (int64_t)k);
            calls += 2; reloc_ok++;
            if (g1 != e || g2 != e) mm++;
        }
        if (t == 0) {
            for (uint32_t n = 0; n < cnt && n < 3; n++) {
                for (int fld = 0; fld < 2; fld++) {
                    size_t fo = 16 + (size_t)n * 12 + (fld == 0 ? 4 : 8);
                    for (int b = 0; b < 32; b++) {
                        memcpy(reloc, arena, img);
                        wr32(reloc, fo, rd32(reloc, fo) ^ (1u << b));
                        calls++; tamp_n++;
                        if (call_kernel_checked(kfn, reloc, io, 3, 0, &clob) == -22) tamp_ok++; else mm++;
                    }
                }
            }
        }
        int64_t cur = 0;
        for (int r = 0; r < 180; r++) {
            uint64_t tag = xs64(&rng) % 3, p0 = xs64(&rng) % 1000, p1 = xs64(&rng) % 1000;
            wr64(arena, 3104, tag); wr64(arena, 3112, p0); wr64(arena, 3120, p1);
            wr64(ra, 3104, tag); wr64(ra, 3112, p0); wr64(ra, 3120, p1);
            int64_t g = call_kernel_checked(kfn, arena, io, 4, cur, &clob);
            int64_t e = ref_exec(ra, ri, 4, cur);
            calls++;
            if (g != e || memcmp(io, ri, 4096) != 0) mm++;
            if (g > 0) cur = g;
        }
        if (call_kernel_checked(kfn, arena, io, 5, cur, &clob) != ref_exec(ra, ri, 5, cur)) mm++;
        calls++;
        wr64(arena, 3104, 3);
        calls++; tamp_n++;
        if (call_kernel_checked(kfn, arena, io, 4, 0, &clob) == -22) tamp_ok++; else mm++;
        if (cur > 1) {
            io[0] = 9; calls++; tamp_n++;
            if (call_kernel_checked(kfn, arena, io, 5, cur, &clob) == -22) tamp_ok++; else mm++;
        }
        memcpy(ra, arena, 4096); memcpy(ri, io, 4096);
        int64_t bo = call_kernel_checked(kfn, arena, io, 99, 0, &clob); calls++;
        if (bo != -44 || memcmp(arena, ra, 4096) != 0 || memcmp(io, ri, 4096) != 0) mm++;
    }
    printf("LIVE_ZEN5_OK calls=%lu mismatches=%lu clobbers=%lu reloc=%lu tamper=%lu/%lu\n",
           (unsigned long)calls, (unsigned long)mm, (unsigned long)clob,
           (unsigned long)reloc_ok, (unsigned long)tamp_ok, (unsigned long)tamp_n);
    return (mm == 0 && clob == 0 && calls >= 5000) ? 0 : 9;
}
"#;

#[test]
fn packed_relptr_live_zen5_prot_none_fuzz_and_relocation_parity() {
    let lean_path = repo_root().join("verification/gpu-lower/proofs/NoblePackedRelPtrE2E.lean");
    let lean_src = fs::read_to_string(&lean_path).expect("read NoblePackedRelPtrE2E.lean");
    let bytes = extract_lean_byte_chunks(&lean_src, "packedRelPtrImageChunks");
    assert_eq!(bytes.len(), PACKED_RELPTR_EXPECTED_RAW_BIN_LEN);
    assert_eq!(
        blake3::hash(&bytes).to_hex().as_str(),
        PACKED_RELPTR_EXPECTED_RAW_BIN_BLAKE3
    );

    let tmp = PrivateTempDir::create("packed-relptr-zen5");
    let bin_path = tmp.path().join("packed_relptr.bin");
    let c_path = tmp.path().join("harness.c");
    let exe_path = tmp.path().join("harness");
    fs::write(&bin_path, &bytes).expect("write extracted machine bytes");
    fs::write(&c_path, ZEN5_PROT_NONE_HARNESS_C).expect("write Zen 5 PROT_NONE harness");

    let cc = if Path::new(PINNED_CLANG_WRAPPER).exists() {
        PINNED_CLANG_WRAPPER
    } else {
        "cc"
    };
    let build = Command::new(cc)
        .arg("-O2")
        .arg(&c_path)
        .arg("-o")
        .arg(&exe_path)
        .output()
        .expect("spawn C compiler for Zen 5 PROT_NONE harness");
    assert!(
        build.status.success(),
        "failed to compile Zen 5 harness: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(&bin_path)
        .output()
        .expect("execute live Zen 5 PROT_NONE fuzz harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "live Zen 5 PROT_NONE fuzz failed (exit {:?}): stdout={stdout} stderr={stderr}",
        run.status.code()
    );
    assert!(
        stdout.contains("LIVE_ZEN5_OK")
            && stdout.contains("mismatches=0")
            && stdout.contains("clobbers=0"),
        "unexpected Zen 5 harness output: {stdout}"
    );
}
