#![forbid(unsafe_code)]
//! Live E2E tests for Noble's Vein #9/#10 Reflective Store-Node Promotion:
//! - `kernels/parse/utf8_validate_core.nssa` (`noble_utf8_validate_core`) leaf store node
//! - `kernels/stdlib/json_scan_validate_store.nssa` (`noble_stdlib_json_scan_validate_store`)
//!   calling `noble_utf8_validate_core` via `call_sw`
//! - `noble store promote --original <orig> --promoted <promoted> --callee <callee> --store-dir <dir>`
//! - `noble spec why <spec_id> --store-dir <dir>` verified provenance roundtrip & fail-closed controls

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use noble_ssa_ast::{
    parse_store_world_ssa, parse_store_world_ssa_with_resolver, AstError, CalleeLookup,
    ResolvedBuiltinCallee, ResolvedSwImport, ResolvedSwTarget, ScalarBinOp, StoreWorldSsaProgram,
    StoreWorldStmt,
};
use noble_store_core::reflective_ablation::{
    verify_promotion_receipt_integrity, verify_why_provenance_integrity,
    ReflectivePromotionReceipt, ReflectiveWhyProvenance, ACTION_PROMOTE_STORE_NODE,
    E_PROMOTION_RECEIPT_DIGEST_MISMATCH, REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1,
    REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1,
};

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn unique_test_dir(tag: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!(
        "noble-store-utf8-json-promotion-e2e-{tag}-{}-{nanos}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create test temp dir");
    dir
}

struct SingleCalleeResolver<'a> {
    callee: &'a StoreWorldSsaProgram,
}

impl CalleeLookup for SingleCalleeResolver<'_> {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        _arity: usize,
        _callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        Err(AstError::new(
            "E_CALL_UNKNOWN_HASH",
            format!("no builtin `{hash_selector}`"),
        ))
    }

    fn resolve_sw(
        &self,
        hash_selector: &str,
        arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedSwTarget, AstError> {
        if hash_selector.trim() != self.callee.ssa_blake3() {
            return Err(AstError::new(
                "E_SW_CALLEE_UNKNOWN_HASH",
                format!(
                    "hash `{hash_selector}` != callee ssa_blake3 `{}`",
                    self.callee.ssa_blake3()
                ),
            ));
        }
        if arity != self.callee.arity() {
            return Err(AstError::new(
                "E_SW_CALLEE_ARITY_MISMATCH",
                format!("arity {arity} != {}", self.callee.arity()),
            ));
        }
        Ok(ResolvedSwTarget::V2Import(ResolvedSwImport {
            callee_idx,
            diagnostic_label: self.callee.fn_name().to_string(),
            import_id_hex: self.callee.ssa_blake3_hex().clone(),
            depth: self.callee.depth(),
            arity: self.callee.arity(),
            static_stack_bytes: self.callee.static_stack_bound_bytes(),
            entry_pre: self.callee.entry_pre().clone(),
        }))
    }
}

struct MemRegion {
    base: u64,
    bytes: Vec<u8>,
}

impl MemRegion {
    fn new(base: u64, len: usize) -> Self {
        Self {
            base,
            bytes: vec![0u8; len],
        }
    }

    fn contains(&self, addr: u64, len: u64) -> bool {
        let Some(end) = addr.checked_add(len) else {
            return false;
        };
        let reg_len = u64::try_from(self.bytes.len()).unwrap_or(u64::MAX);
        let Some(reg_end) = self.base.checked_add(reg_len) else {
            return false;
        };
        addr >= self.base && end <= reg_end
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Flow {
    Continue,
    Break,
}

fn mem_read(regions: &[MemRegion], addr: u64, len: usize) -> [u8; 8] {
    let len_u64 = u64::try_from(len).expect("len u64");
    let end = addr.checked_add(len_u64).expect("addr overflow");
    for reg in regions {
        let reg_end = reg.base + u64::try_from(reg.bytes.len()).expect("reg len");
        if addr >= reg.base && end <= reg_end {
            let off = usize::try_from(addr - reg.base).expect("off usize");
            let mut out = [0u8; 8];
            out[..len].copy_from_slice(&reg.bytes[off..off + len]);
            return out;
        }
    }
    panic!("OOB {len}-byte read at 0x{addr:x}");
}

fn mem_write(regions: &mut [MemRegion], addr: u64, data: &[u8]) {
    let len = data.len();
    let len_u64 = u64::try_from(len).expect("len u64");
    let end = addr.checked_add(len_u64).expect("addr overflow");
    for reg in regions {
        let reg_end = reg.base + u64::try_from(reg.bytes.len()).expect("reg len");
        if addr >= reg.base && end <= reg_end {
            let off = usize::try_from(addr - reg.base).expect("off usize");
            reg.bytes[off..off + len].copy_from_slice(data);
            return;
        }
    }
    panic!("OOB {len}-byte write at 0x{addr:x}");
}

fn eval_binop(op: ScalarBinOp, a: u64, b: u64) -> u64 {
    match op {
        ScalarBinOp::Add => a.wrapping_add(b),
        ScalarBinOp::Sub => a.wrapping_sub(b),
        ScalarBinOp::Mul => a.wrapping_mul(b),
        ScalarBinOp::Band => a & b,
        ScalarBinOp::Bor => a | b,
        ScalarBinOp::Bxor => a ^ b,
        ScalarBinOp::Shl => a.wrapping_shl(u32::from((b & 63).to_le_bytes()[0])),
        ScalarBinOp::Shr => a.wrapping_shr(u32::from((b & 63).to_le_bytes()[0])),
        ScalarBinOp::Eq => u64::from(a == b),
        ScalarBinOp::Ne => u64::from(a != b),
        ScalarBinOp::Ult => u64::from(a < b),
        ScalarBinOp::Ule => u64::from(a <= b),
        ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
        ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
    }
}

fn eval_stmt(
    stmt: &StoreWorldStmt,
    slots: &mut [u64],
    regions: &mut [MemRegion],
    sw_store: &BTreeMap<String, &StoreWorldSsaProgram>,
    depth: usize,
) -> Flow {
    match stmt {
        StoreWorldStmt::Nop => Flow::Continue,
        StoreWorldStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Flow::Continue
        }
        StoreWorldStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Flow::Continue
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = eval_binop(*op, slots[*lhs], slots[*rhs]);
            Flow::Continue
        }
        StoreWorldStmt::Load {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]);
            slots[*dst] = u64::from_le_bytes(mem_read(regions, addr, width.byte_len()));
            Flow::Continue
        }
        StoreWorldStmt::LoadBE {
            rc: _,
            width,
            dst,
            base,
            idx,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let raw = mem_read(regions, addr, n);
            let mut acc = 0u64;
            for b in &raw[..n] {
                acc = (acc << 8) | u64::from(*b);
            }
            slots[*dst] = acc;
            Flow::Continue
        }
        StoreWorldStmt::Store {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let le = slots[*val].to_le_bytes();
            mem_write(regions, addr, &le[..n]);
            Flow::Continue
        }
        StoreWorldStmt::StoreBE {
            rc: _,
            width,
            base,
            idx,
            val,
        } => {
            let n = width.byte_len();
            let addr = slots[*base].wrapping_add(slots[*idx]);
            let be = slots[*val].to_be_bytes();
            mem_write(regions, addr, &be[8 - n..8]);
            Flow::Continue
        }
        StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash,
            args: _,
        } => panic!("unexpected builtin call #{callee_hash}"),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash,
            args,
        } => {
            assert!(depth < 64, "call_sw depth overflow");
            let callee = *sw_store
                .get(callee_hash.as_str())
                .unwrap_or_else(|| panic!("callee #{callee_hash} missing in store"));
            let mut call_args = [0u64; 4];
            for (i, &s) in args.iter().take(4).enumerate() {
                call_args[i] = slots[s];
            }
            // Enforce callee readable_const & writable_const bounds + strict writable disjointness.
            for &(arg_idx, extent_len) in &callee.entry_pre().readable_const {
                let ptr = call_args[arg_idx];
                assert!(
                    regions.iter().any(|r| r.contains(ptr, extent_len)),
                    "callee readable arg {arg_idx} [0x{ptr:x}..+{extent_len}) OOB"
                );
            }
            let mut spans = Vec::new();
            for &(arg_idx, extent_len) in &callee.entry_pre().writable_const {
                let ptr = call_args[arg_idx];
                assert!(
                    regions.iter().any(|r| r.contains(ptr, extent_len)),
                    "callee writable arg {arg_idx} [0x{ptr:x}..+{extent_len}) OOB"
                );
                let end = ptr + extent_len;
                for &(prev_s, prev_e) in &spans {
                    assert!(
                        !(ptr < prev_e && prev_s < end),
                        "callee writable args alias: [0x{ptr:x}..0x{end:x}) vs [0x{prev_s:x}..0x{prev_e:x})"
                    );
                }
                spans.push((ptr, end));
            }
            slots[*dst] =
                eval_store_world_ssa_with_store(callee, call_args, regions, sw_store, depth + 1);
            Flow::Continue
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_stmt(then_body, slots, regions, sw_store, depth)
            } else {
                eval_stmt(else_body, slots, regions, sw_store, depth)
            }
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            let cnt = slots[*count_slot];
            assert!(cnt <= 1_000_000, "for loop cap exceeded: {cnt}");
            slots[*iter_slot] = 0;
            for i in 0..cnt {
                match eval_stmt(body, slots, regions, sw_store, depth) {
                    Flow::Continue => slots[*iter_slot] = i.wrapping_add(1),
                    Flow::Break => break,
                }
            }
            Flow::Continue
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            if slots[*cond_slot] != 0 {
                Flow::Break
            } else {
                Flow::Continue
            }
        }
        StoreWorldStmt::Pair(a, b) => match eval_stmt(a, slots, regions, sw_store, depth) {
            Flow::Continue => eval_stmt(b, slots, regions, sw_store, depth),
            Flow::Break => Flow::Break,
        },
    }
}

fn eval_store_world_ssa_with_store(
    prog: &StoreWorldSsaProgram,
    args: [u64; 4],
    regions: &mut [MemRegion],
    sw_store: &BTreeMap<String, &StoreWorldSsaProgram>,
    depth: usize,
) -> u64 {
    let mut slots = vec![0u64; prog.num_slots()];
    let n = prog.arity().min(4);
    slots[..n].copy_from_slice(&args[..n]);
    match eval_stmt(prog.body(), &mut slots, regions, sw_store, depth) {
        Flow::Continue => slots[prog.ret_slot()],
        Flow::Break => panic!("break_if escaped top-level body"),
    }
}

fn count_lines_and_non_ws_bytes(src: &str) -> (u64, u64) {
    let lines = u64::try_from(src.lines().count()).unwrap_or(0);
    let non_ws = src
        .lines()
        .map(|line| {
            let code = match line.find("//") {
                Some(pos) => &line[..pos],
                None => line,
            };
            u64::try_from(code.bytes().filter(|b| !b.is_ascii_whitespace()).count()).unwrap_or(0)
        })
        .sum();
    (lines, non_ws)
}

#[test]
fn json_scan_validate_store_linked_matches_original_and_rust_serde_utf8_bit_for_bit() {
    let root = repo_root();
    let callee_src = fs::read_to_string(root.join("kernels/parse/utf8_validate_core.nssa"))
        .expect("read utf8_validate_core.nssa");
    let orig_src = fs::read_to_string(root.join("kernels/stdlib/json_scan_validate.nssa"))
        .expect("read json_scan_validate.nssa");
    let promoted_src =
        fs::read_to_string(root.join("kernels/stdlib/json_scan_validate_store.nssa"))
            .expect("read json_scan_validate_store.nssa");

    let callee_prog = parse_store_world_ssa(&callee_src).expect("parse utf8_validate_core.nssa");
    let orig_prog = parse_store_world_ssa(&orig_src).expect("parse json_scan_validate.nssa");
    let resolver = SingleCalleeResolver {
        callee: &callee_prog,
    };
    let promoted_prog = parse_store_world_ssa_with_resolver(&promoted_src, &resolver)
        .expect("parse json_scan_validate_store.nssa with callee resolver");

    assert_eq!(callee_prog.fn_name(), "noble_utf8_validate_core");
    assert_eq!(
        promoted_prog.fn_name(),
        "noble_stdlib_json_scan_validate_store"
    );
    assert_eq!(
        promoted_prog.sw_imports().len(),
        1,
        "promoted kernel must have exactly 1 deduplicated call_sw store import"
    );
    assert_eq!(
        promoted_prog.sw_imports()[0].import_id_hex.as_str(),
        callee_prog.ssa_blake3(),
        "call_sw import hash must match noble_utf8_validate_core exact ssa_blake3"
    );
    assert!(
        callee_prog.entry_pre().writable_const.is_empty(),
        "utf8_validate_core must be strictly read-only with zero writable extents"
    );
    assert_eq!(
        callee_prog.entry_pre().readable_const,
        vec![(0, 64), (1, 65536)],
        "utf8_validate_core must declare 64 B ctx and 65536 B io readable extents"
    );
    assert_eq!(
        promoted_prog.entry_pre().writable_const,
        vec![(0, 128)],
        "json_scan_validate_store must preserve exact 128 B writable ctx ABI"
    );
    assert_eq!(
        promoted_prog.entry_pre().readable_const,
        vec![(1, 65536)],
        "json_scan_validate_store must preserve exact 65536 B readable io ABI"
    );

    let (orig_lines, orig_non_ws) = count_lines_and_non_ws_bytes(&orig_src);
    let (prom_lines, prom_non_ws) = count_lines_and_non_ws_bytes(&promoted_src);
    let saved_non_ws = orig_non_ws.saturating_sub(prom_non_ws);
    let saved_lines = orig_lines.saturating_sub(prom_lines);
    assert!(
        orig_non_ws > prom_non_ws && saved_non_ws >= 1000,
        "promoted kernel must save >= 1,000 real non_ws_bytes (orig={orig_non_ws}, prom={prom_non_ws}, saved={saved_non_ws})"
    );
    assert!(
        orig_lines > prom_lines && saved_lines >= 90,
        "promoted kernel must save >= 90 lines (orig={orig_lines}, prom={prom_lines}, saved={saved_lines})"
    );

    let empty_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    let mut sw_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    sw_store.insert(callee_prog.ssa_blake3().to_string(), &callee_prog);

    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_VALIDATE: u64 = 1;

    // 0. Standalone leaf sanity checks for `noble_utf8_validate_core` (zero mutation to %ctx or %io).
    {
        let leaf_cases: [(&str, &[u8], u64, Option<u64>, i64); 17] = [
            ("leaf_ascii", b"A", 0, None, 1),
            ("leaf_2b_min", &[0xC2, 0x80], 0, None, 2),
            ("leaf_2b_max", &[0xDF, 0xBF], 0, None, 2),
            ("leaf_3b_e0_min", &[0xE0, 0xA0, 0x80], 0, None, 3),
            ("leaf_3b_ed_max_pre_surr", &[0xED, 0x9F, 0xBF], 0, None, 3),
            ("leaf_4b_f0_min", &[0xF0, 0x90, 0x80, 0x80], 0, None, 4),
            ("leaf_4b_f4_max", &[0xF4, 0x8F, 0xBF, 0xBF], 0, None, 4),
            ("leaf_bad_stray_cont", &[0x80], 0, None, -4),
            ("leaf_bad_overlong_2b", &[0xC0, 0xAF], 0, None, -4),
            ("leaf_bad_overlong_3b", &[0xE0, 0x9F, 0xBF], 0, None, -5),
            ("leaf_bad_surrogate", &[0xED, 0xA0, 0x80], 0, None, -5),
            (
                "leaf_bad_overlong_4b",
                &[0xF0, 0x8F, 0xBF, 0xBF],
                0,
                None,
                -5,
            ),
            ("leaf_bad_gt_10ffff", &[0xF4, 0x90, 0x80, 0x80], 0, None, -5),
            ("leaf_bad_3rd_byte", &[0xE2, 0x82, 0x22], 0, None, -6),
            ("leaf_bad_4th_byte", &[0xF0, 0x9F, 0x98, 0x22], 0, None, -7),
            ("leaf_truncated_eof", &[0xF0, 0x9F, 0x98], 0, None, -2),
            ("leaf_oob_len", b"A", 0, Some(65_537), -1),
        ];

        for (label, bytes, start_pos, len_override, expected_rc) in leaf_cases {
            let mut leaf_mem = [
                MemRegion::new(CTX_BASE, 64),
                MemRegion::new(IO_BASE, 65_536),
            ];
            leaf_mem[0].bytes.fill(0x5A);
            leaf_mem[1].bytes.fill(0xA5);
            leaf_mem[1].bytes[..bytes.len()].copy_from_slice(bytes);
            let ctx_before = leaf_mem[0].bytes.clone();
            let io_before = leaf_mem[1].bytes.clone();
            let in_len = len_override.unwrap_or_else(|| u64::try_from(bytes.len()).expect("len"));

            let got = eval_store_world_ssa_with_store(
                &callee_prog,
                [CTX_BASE, IO_BASE, start_pos, in_len],
                &mut leaf_mem,
                &empty_store,
                0,
            );
            assert_eq!(got as i64, expected_rc, "{label}: leaf rc mismatch");
            assert_eq!(leaf_mem[0].bytes, ctx_before, "{label}: leaf mutated %ctx");
            assert_eq!(leaf_mem[1].bytes, io_before, "{label}: leaf mutated %io");
            if len_override.is_none() {
                assert_eq!(
                    got as i64 >= 0,
                    std::str::from_utf8(bytes).is_ok(),
                    "{label}: leaf validity disagreed with Rust std::str::from_utf8"
                );
            }
        }
    }

    // 1. Differential parity across 28 valid + adversarial RFC 8259 / RFC 3629 vectors.
    let run_both = |label: &str,
                    op: u64,
                    len_override: Option<u64>,
                    payload: &[u8],
                    expected_rc: i64,
                    check_rust_refs: bool| {
        let mut orig_mem = [
            MemRegion::new(CTX_BASE, 128),
            MemRegion::new(IO_BASE, 65_536),
        ];
        let mut prom_mem = [
            MemRegion::new(CTX_BASE, 128),
            MemRegion::new(IO_BASE, 65_536),
        ];

        // Poison untouched regions so any stray write or read past %len is immediately caught.
        orig_mem[0].bytes.fill(0xCC);
        prom_mem[0].bytes.fill(0xCC);
        orig_mem[1].bytes.fill(0xA5);
        let copy_len = payload.len().min(65_536);
        orig_mem[1].bytes[..copy_len].copy_from_slice(&payload[..copy_len]);
        let io_snapshot = orig_mem[1].bytes.clone();
        prom_mem[1].bytes.copy_from_slice(&io_snapshot);

        let len_arg = len_override.unwrap_or_else(|| u64::try_from(payload.len()).expect("len"));
        let orig_rc = eval_store_world_ssa_with_store(
            &orig_prog,
            [CTX_BASE, IO_BASE, op, len_arg],
            &mut orig_mem,
            &empty_store,
            0,
        );
        let prom_rc = eval_store_world_ssa_with_store(
            &promoted_prog,
            [CTX_BASE, IO_BASE, op, len_arg],
            &mut prom_mem,
            &sw_store,
            0,
        );

        assert_eq!(
            orig_rc as i64, expected_rc,
            "{label}: original json_scan_validate.nssa rc mismatch"
        );
        assert_eq!(
            prom_rc as i64, expected_rc,
            "{label}: promoted json_scan_validate_store.nssa rc mismatch"
        );
        assert_eq!(
            orig_mem[0].bytes, prom_mem[0].bytes,
            "{label}: full 128 B %ctx scratch/output state diverged"
        );
        assert_eq!(
            orig_mem[1].bytes, io_snapshot,
            "{label}: original mutated read-only %io"
        );
        assert_eq!(
            prom_mem[1].bytes, io_snapshot,
            "{label}: promoted mutated read-only %io"
        );

        if check_rust_refs {
            let serde_ok = serde_json::from_slice::<serde_json::Value>(payload).is_ok();
            assert_eq!(
                expected_rc == 0,
                serde_ok,
                "{label}: kernel rc={expected_rc} disagreed with Rust serde_json={serde_ok}"
            );
            if expected_rc == 0 {
                assert!(
                    std::str::from_utf8(payload).is_ok(),
                    "{label}: valid JSON must be valid Rust UTF-8"
                );
            }
        }
    };

    let depth64_ok = format!("{}{}", "[".repeat(64), "]".repeat(64));
    let depth65_too_deep = format!("{}{}", "[".repeat(65), "]".repeat(65));

    let vectors: Vec<(&str, u64, Option<u64>, Vec<u8>, i64, bool)> = vec![
        (
            "valid_ascii_string",
            OP_VALIDATE,
            None,
            br#""hello, world!""#.to_vec(),
            0,
            true,
        ),
        (
            "valid_utf8_2byte_multi",
            OP_VALIDATE,
            None,
            "\"caf\u{00E9} \u{00DF} \u{03A9} \u{07FF}\"".as_bytes().to_vec(),
            0,
            true,
        ),
        (
            "valid_utf8_3byte_boundaries",
            OP_VALIDATE,
            None,
            "\"\u{0800}\u{20AC}\u{4E2D}\u{6587}\u{D7FF}\u{E000}\u{FFFF}\""
                .as_bytes()
                .to_vec(),
            0,
            true,
        ),
        (
            "valid_utf8_4byte_boundaries",
            OP_VALIDATE,
            None,
            "\"\u{10000}\u{1F600}\u{1F680}\u{10FFFF}\""
                .as_bytes()
                .to_vec(),
            0,
            true,
        ),
        (
            "valid_escaped_quotes_and_unicode",
            OP_VALIDATE,
            None,
            br#""quote:\" slash:\\ solidus:\/ ctrl:\b\f\n\r\t hex:\u0041\u03B1\u20AC""#.to_vec(),
            0,
            true,
        ),
        (
            "valid_nested_utf8_keys_and_values",
            OP_VALIDATE,
            None,
            "{\"k\u{00E9}y\":[0,-0,42,-3.14159,1e+10,-2.5E-4,true,false,null,{}],\"\u{1F680}\":{\"nested\":[[],{\"ok\":true}]}}"
                .as_bytes()
                .to_vec(),
            0,
            true,
        ),
        (
            "valid_whitespace_padded_primitives",
            OP_VALIDATE,
            None,
            b" \t\r\n[ true , false , null , \"\" , {} ]\r\n\t ".to_vec(),
            0,
            true,
        ),
        (
            "valid_max_depth_64",
            OP_VALIDATE,
            None,
            depth64_ok.into_bytes(),
            0,
            true,
        ),
        (
            "reject_overlong_2byte_c0_af",
            OP_VALIDATE,
            None,
            b"\"a\xC0\xAFb\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_overlong_2byte_c1_bf",
            OP_VALIDATE,
            None,
            b"\"\xC1\xBF\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_stray_continuation_80",
            OP_VALIDATE,
            None,
            b"\"a\x80b\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_overlong_3byte_e0_9f_bf",
            OP_VALIDATE,
            None,
            b"\"\xE0\x9F\xBF\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_surrogate_ed_a0_80",
            OP_VALIDATE,
            None,
            b"\"\xED\xA0\x80\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_surrogate_ed_bf_bf_in_key",
            OP_VALIDATE,
            None,
            b"{\"\xED\xBF\xBF\":1}".to_vec(),
            -4,
            true,
        ),
        (
            "reject_overlong_4byte_f0_8f_bf_bf",
            OP_VALIDATE,
            None,
            b"\"\xF0\x8F\xBF\xBF\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_above_u10ffff_f4_90_80_80",
            OP_VALIDATE,
            None,
            b"\"\xF4\x90\x80\x80\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_invalid_lead_f5",
            OP_VALIDATE,
            None,
            b"\"\xF5\x80\x80\x80\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_bad_3rd_byte_in_3b",
            OP_VALIDATE,
            None,
            b"\"\xE2\x82\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_bad_4th_byte_in_4b",
            OP_VALIDATE,
            None,
            b"\"\xF0\x9F\x98\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_truncated_2byte_at_eof",
            OP_VALIDATE,
            None,
            b"\"\xC3".to_vec(),
            -2,
            true,
        ),
        (
            "reject_truncated_3byte_at_eof",
            OP_VALIDATE,
            None,
            b"\"\xE2\x82".to_vec(),
            -2,
            true,
        ),
        (
            "reject_truncated_4byte_at_eof",
            OP_VALIDATE,
            None,
            b"\"\xF0\x9F\x98".to_vec(),
            -2,
            true,
        ),
        (
            "reject_unescaped_control_char",
            OP_VALIDATE,
            None,
            b"\"line1\nline2\"".to_vec(),
            -4,
            true,
        ),
        (
            "reject_bad_unicode_escape_hex",
            OP_VALIDATE,
            None,
            br#""\u123G""#.to_vec(),
            -4,
            true,
        ),
        (
            "reject_trailing_garbage",
            OP_VALIDATE,
            None,
            br#"{"a":1} garbage"#.to_vec(),
            -3,
            true,
        ),
        (
            "reject_malformed_trailing_comma",
            OP_VALIDATE,
            None,
            b"[1, 2, ]".to_vec(),
            -3,
            true,
        ),
        (
            "reject_leading_zero_number",
            OP_VALIDATE,
            None,
            b"01".to_vec(),
            -5,
            true,
        ),
        (
            "reject_depth_65_exceeded",
            OP_VALIDATE,
            None,
            depth65_too_deep.into_bytes(),
            -6,
            false,
        ),
        (
            "reject_unknown_op_99",
            99,
            None,
            b"{}".to_vec(),
            -44,
            false,
        ),
        (
            "reject_oversized_len_65537",
            OP_VALIDATE,
            Some(65_537),
            b"{}".to_vec(),
            -1,
            false,
        ),
    ];

    assert!(vectors.len() >= 20, "must check >= 20 differential vectors");
    for (label, op, len_override, payload, expected_rc, check_rust_refs) in &vectors {
        run_both(
            label,
            *op,
            *len_override,
            payload,
            *expected_rc,
            *check_rust_refs,
        );
    }
}

#[test]
fn noble_store_promote_json_utf8_cli_and_why_provenance_e2e_with_negative_controls() {
    let root = repo_root();
    let orig_path = root.join("kernels/stdlib/json_scan_validate.nssa");
    let promoted_path = root.join("kernels/stdlib/json_scan_validate_store.nssa");
    let callee_path = root.join("kernels/parse/utf8_validate_core.nssa");
    let tmp_dir = unique_test_dir("cli");
    let store_dir = tmp_dir.join("store");

    // 1. Run `noble store promote` live (auto-detecting `noble_utf8_validate_core` -> json-utf8 profile).
    let out = Command::new(noble_bin())
        .arg("store")
        .arg("promote")
        .arg("--original")
        .arg(&orig_path)
        .arg("--promoted")
        .arg(&promoted_path)
        .arg("--callee")
        .arg(&callee_path)
        .arg("--store-dir")
        .arg(&store_dir)
        .arg("--json")
        .output()
        .expect("spawn noble store promote");
    assert!(
        out.status.success(),
        "`noble store promote` failed ({}):\nstdout:\n{}\nstderr:\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let receipt: ReflectivePromotionReceipt =
        serde_json::from_slice(&out.stdout).expect("parse ReflectivePromotionReceipt JSON");
    assert_eq!(receipt.schema, REFLECTIVE_PROMOTION_RECEIPT_SCHEMA_V1);
    assert_eq!(receipt.callee_name, "noble_utf8_validate_core");
    assert!(
        receipt.saved_non_ws_bytes >= 1000,
        "expected saved_non_ws_bytes >= 1000, got {}",
        receipt.saved_non_ws_bytes
    );
    assert!(
        receipt.saved_lines >= 90,
        "expected saved_lines >= 90, got {}",
        receipt.saved_lines
    );
    assert!(receipt.differential_parity_passed);
    assert!(
        receipt.differential_vectors_checked >= 15,
        "expected >= 15 RFC 8259 + RFC 3629 differential vectors, got {}",
        receipt.differential_vectors_checked
    );
    verify_promotion_receipt_integrity(&receipt)
        .expect("promotion receipt BLAKE3 integrity must verify");

    // Confirm persisted receipt file matches stdout bit-for-bit.
    let persisted_receipt_path = store_dir
        .join("promotions")
        .join(format!("{}.json", receipt.spec_id));
    assert!(
        persisted_receipt_path.is_file(),
        "persisted promotion receipt `{}` must exist",
        persisted_receipt_path.display()
    );
    let persisted_receipt: ReflectivePromotionReceipt = serde_json::from_slice(
        &fs::read(&persisted_receipt_path).expect("read persisted promotion receipt"),
    )
    .expect("parse persisted promotion receipt");
    assert_eq!(persisted_receipt, receipt);

    // 1b. Confirm explicit `--profile json-utf8` produces the exact same deterministic receipt!
    let store_dir_explicit = tmp_dir.join("store-explicit");
    let out_explicit = Command::new(noble_bin())
        .arg("store")
        .arg("promote")
        .arg("--original")
        .arg(&orig_path)
        .arg("--promoted")
        .arg(&promoted_path)
        .arg("--callee")
        .arg(&callee_path)
        .arg("--store-dir")
        .arg(&store_dir_explicit)
        .arg("--profile")
        .arg("json-utf8")
        .arg("--json")
        .output()
        .expect("spawn noble store promote --profile json-utf8");
    assert!(
        out_explicit.status.success(),
        "`noble store promote --profile json-utf8` failed ({}):\nstderr:\n{}",
        out_explicit.status,
        String::from_utf8_lossy(&out_explicit.stderr)
    );
    let receipt_explicit: ReflectivePromotionReceipt =
        serde_json::from_slice(&out_explicit.stdout).expect("parse explicit profile receipt");
    assert_eq!(receipt_explicit, receipt);

    // 2. Verify `noble spec why` roundtrip by BOTH exact spec_id and callee_name!
    for lookup in [receipt.spec_id.as_str(), receipt.callee_name.as_str()] {
        let why_out = Command::new(noble_bin())
            .arg("spec")
            .arg("why")
            .arg(lookup)
            .arg("--store-dir")
            .arg(&store_dir)
            .arg("--json")
            .output()
            .expect("spawn noble spec why");
        assert!(
            why_out.status.success(),
            "`noble spec why {lookup}` failed ({}):\nstdout:\n{}\nstderr:\n{}",
            why_out.status,
            String::from_utf8_lossy(&why_out.stdout),
            String::from_utf8_lossy(&why_out.stderr)
        );
        let prov: ReflectiveWhyProvenance =
            serde_json::from_slice(&why_out.stdout).expect("parse ReflectiveWhyProvenance JSON");
        assert_eq!(prov.schema, REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1);
        assert_eq!(prov.spec_id, receipt.spec_id);
        assert_eq!(prov.candidate_name, "noble_utf8_validate_core");
        assert_eq!(prov.recommended_action, ACTION_PROMOTE_STORE_NODE);
        assert_eq!(prov.est_removable_non_ws_bytes, receipt.saved_non_ws_bytes);
        assert_eq!(prov.est_removable_lines, receipt.saved_lines);
        assert_eq!(prov.ablation_witness_blake3, receipt.receipt_blake3);
        verify_why_provenance_integrity(&prov)
            .expect("persisted promotion provenance must pass BLAKE3 check");
    }

    // 3. Negative Control A: Wrong callee hash MUST fail closed with E_PROMOTE_CALLEE_HASH_MISMATCH!
    let bad_hash_promoted = tmp_dir.join("bad_hash_promoted.nssa");
    let promoted_src = fs::read_to_string(&promoted_path).expect("read promoted .nssa");
    let wrong_hash = format!(
        "{}{}",
        if receipt.callee_ssa_blake3.starts_with('0') {
            "1"
        } else {
            "0"
        },
        &receipt.callee_ssa_blake3[1..]
    );
    let bad_hash_src = promoted_src.replacen(&receipt.callee_ssa_blake3, &wrong_hash, 1);
    assert_ne!(bad_hash_src, promoted_src, "must mutate callee hash");
    fs::write(&bad_hash_promoted, bad_hash_src).expect("write bad hash promoted .nssa");

    let bad_hash_out = Command::new(noble_bin())
        .arg("store")
        .arg("promote")
        .arg("--original")
        .arg(&orig_path)
        .arg("--promoted")
        .arg(&bad_hash_promoted)
        .arg("--callee")
        .arg(&callee_path)
        .arg("--store-dir")
        .arg(tmp_dir.join("store-bad-hash"))
        .arg("--json")
        .output()
        .expect("spawn bad hash promote");
    assert!(
        !bad_hash_out.status.success(),
        "wrong callee hash MUST fail closed"
    );
    let bad_hash_stderr = String::from_utf8_lossy(&bad_hash_out.stderr);
    assert!(
        bad_hash_stderr.contains("E_PROMOTE_CALLEE_HASH_MISMATCH"),
        "expected E_PROMOTE_CALLEE_HASH_MISMATCH, got stderr:\n{bad_hash_stderr}"
    );

    // 4. Negative Control B: No subtractive gain (promoted >= original non-ws bytes) MUST fail closed!
    let bloated_promoted = tmp_dir.join("bloated_promoted.nssa");
    let mut padding = String::new();
    for idx in 0..200usize {
        padding.push_str(&format!("  %pad_{idx} = const {idx}\n"));
    }
    let bloated_src = promoted_src.replacen("  ret %rc", &format!("{padding}  ret %rc"), 1);
    assert_ne!(bloated_src, promoted_src, "must inject padding");
    fs::write(&bloated_promoted, bloated_src).expect("write bloated promoted .nssa");

    let bloated_out = Command::new(noble_bin())
        .arg("store")
        .arg("promote")
        .arg("--original")
        .arg(&orig_path)
        .arg("--promoted")
        .arg(&bloated_promoted)
        .arg("--callee")
        .arg(&callee_path)
        .arg("--store-dir")
        .arg(tmp_dir.join("store-bloated"))
        .arg("--json")
        .output()
        .expect("spawn bloated promote");
    assert!(
        !bloated_out.status.success(),
        "non-subtractive promotion MUST fail closed"
    );
    let bloated_stderr = String::from_utf8_lossy(&bloated_out.stderr);
    assert!(
        bloated_stderr.contains("E_PROMOTE_NO_SUBTRACTIVE_GAIN"),
        "expected E_PROMOTE_NO_SUBTRACTIVE_GAIN, got stderr:\n{bloated_stderr}"
    );

    // 5. Negative Control C: 1-byte tampered promotion receipt MUST fail closed!
    let mut tampered_receipt = receipt.clone();
    tampered_receipt.differential_vectors_checked = tampered_receipt
        .differential_vectors_checked
        .saturating_add(1);
    let err = verify_promotion_receipt_integrity(&tampered_receipt)
        .expect_err("tampered promotion receipt MUST fail BLAKE3 verification");
    assert_eq!(err.code, E_PROMOTION_RECEIPT_DIGEST_MISMATCH);

    let _ = fs::remove_dir_all(&tmp_dir);
}
