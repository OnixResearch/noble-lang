#![forbid(unsafe_code)]
//! Live E2E tests for Noble's First Real Reflective Store-Node Promotion:
//! - `kernels/crypto/blake3_streaming_tree_store.nssa` calling `noble_blake3_compress` via `call_sw`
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
        "noble-store-reflective-promotion-e2e-{tag}-{}-{nanos}",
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
            // Verify callee writable_const extents are strictly in-bounds and pairwise disjoint.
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

fn kat_message(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| u8::try_from(i % 251).unwrap_or(0))
        .collect()
}

fn count_code_non_ws_bytes(src: &str) -> u64 {
    src.lines()
        .map(|line| {
            let code = match line.find("//") {
                Some(pos) => &line[..pos],
                None => line,
            };
            u64::try_from(code.bytes().filter(|b| !b.is_ascii_whitespace()).count()).unwrap_or(0)
        })
        .sum()
}

#[test]
fn blake3_streaming_tree_store_linked_matches_rust_blake3_and_original_bit_for_bit() {
    let root = repo_root();
    let callee_src = fs::read_to_string(root.join("kernels/crypto/blake3_compress.nssa"))
        .expect("read blake3_compress.nssa");
    let orig_src = fs::read_to_string(root.join("kernels/crypto/blake3_streaming_tree.nssa"))
        .expect("read blake3_streaming_tree.nssa");
    let promoted_src =
        fs::read_to_string(root.join("kernels/crypto/blake3_streaming_tree_store.nssa"))
            .expect("read blake3_streaming_tree_store.nssa");

    let callee_prog = parse_store_world_ssa(&callee_src).expect("parse blake3_compress.nssa");
    let orig_prog = parse_store_world_ssa(&orig_src).expect("parse blake3_streaming_tree.nssa");
    let resolver = SingleCalleeResolver {
        callee: &callee_prog,
    };
    let promoted_prog = parse_store_world_ssa_with_resolver(&promoted_src, &resolver)
        .expect("parse blake3_streaming_tree_store.nssa with callee resolver");

    assert_eq!(callee_prog.fn_name(), "noble_blake3_compress");
    assert_eq!(promoted_prog.fn_name(), "blake3_streaming_tree_store_exec");
    assert_eq!(
        promoted_prog.sw_imports().len(),
        1,
        "promoted kernel must have exactly 1 call_sw store import"
    );
    assert_eq!(
        promoted_prog.sw_imports()[0].import_id_hex.as_str(),
        callee_prog.ssa_blake3(),
        "call_sw import hash must match noble_blake3_compress exact ssa_blake3"
    );
    assert_eq!(
        promoted_prog.entry_pre().writable_const,
        vec![(0, 2304), (1, 4096)],
        "promoted kernel must declare disjoint 2304 B ctx (2048 B state + 2x128 B callee scratch) and 4096 B io"
    );

    let orig_non_ws = count_code_non_ws_bytes(&orig_src);
    let prom_non_ws = count_code_non_ws_bytes(&promoted_src);
    assert!(
        orig_non_ws > prom_non_ws && orig_non_ws - prom_non_ws >= 5000,
        "promoted kernel must save >= 5,000 real non_ws_bytes (orig={orig_non_ws}, prom={prom_non_ws}, saved={})",
        orig_non_ws.saturating_sub(prom_non_ws)
    );

    let empty_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    let mut sw_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    sw_store.insert(callee_prog.ssa_blake3().to_string(), &callee_prog);

    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_INIT: u64 = 1;
    const OP_UPDATE: u64 = 2;
    const OP_FINALIZE: u64 = 3;
    const OP_XOF_BLOCK: u64 = 4;

    for len in [0usize, 1, 63, 64, 65, 1024, 1025, 2048, 4096] {
        let msg = kat_message(len);
        let mut orig_mem = [
            MemRegion::new(CTX_BASE, 2048),
            MemRegion::new(IO_BASE, 4096),
        ];
        let mut prom_mem = [
            MemRegion::new(CTX_BASE, 2304),
            MemRegion::new(IO_BASE, 4096),
        ];

        let o_init = eval_store_world_ssa_with_store(
            &orig_prog,
            [CTX_BASE, IO_BASE, OP_INIT, 0],
            &mut orig_mem,
            &empty_store,
            0,
        );
        let p_init = eval_store_world_ssa_with_store(
            &promoted_prog,
            [CTX_BASE, IO_BASE, OP_INIT, 0],
            &mut prom_mem,
            &sw_store,
            0,
        );
        assert_eq!(o_init, 0, "orig OP_INIT len={len}");
        assert_eq!(p_init, o_init, "prom OP_INIT len={len}");
        assert_eq!(orig_mem[0].bytes[..2048], prom_mem[0].bytes[..2048]);

        orig_mem[1].bytes[..len].copy_from_slice(&msg);
        prom_mem[1].bytes[..len].copy_from_slice(&msg);
        let len_u64 = u64::try_from(len).expect("len u64");
        let o_upd = eval_store_world_ssa_with_store(
            &orig_prog,
            [CTX_BASE, IO_BASE, OP_UPDATE, len_u64],
            &mut orig_mem,
            &empty_store,
            0,
        );
        let p_upd = eval_store_world_ssa_with_store(
            &promoted_prog,
            [CTX_BASE, IO_BASE, OP_UPDATE, len_u64],
            &mut prom_mem,
            &sw_store,
            0,
        );
        assert_eq!(o_upd, len_u64, "orig OP_UPDATE len={len}");
        assert_eq!(p_upd, o_upd, "prom OP_UPDATE len={len}");
        assert_eq!(
            orig_mem[0].bytes[..2048],
            prom_mem[0].bytes[..2048],
            "ctx state mismatch after OP_UPDATE len={len}"
        );

        let o_fin = eval_store_world_ssa_with_store(
            &orig_prog,
            [CTX_BASE, IO_BASE, OP_FINALIZE, 0],
            &mut orig_mem,
            &empty_store,
            0,
        );
        let p_fin = eval_store_world_ssa_with_store(
            &promoted_prog,
            [CTX_BASE, IO_BASE, OP_FINALIZE, 0],
            &mut prom_mem,
            &sw_store,
            0,
        );
        assert_eq!(o_fin, 64, "orig OP_FINALIZE len={len}");
        assert_eq!(p_fin, o_fin, "prom OP_FINALIZE len={len}");
        assert_eq!(
            orig_mem[0].bytes[..2048],
            prom_mem[0].bytes[..2048],
            "ctx state mismatch after OP_FINALIZE len={len}"
        );
        assert_eq!(
            orig_mem[1].bytes[..64],
            prom_mem[1].bytes[..64],
            "XOF block 0 mismatch vs original len={len}"
        );

        let mut got_xof = [0u8; 256];
        for blk_ctr in 0u64..4 {
            let o_xof = eval_store_world_ssa_with_store(
                &orig_prog,
                [CTX_BASE, IO_BASE, OP_XOF_BLOCK, blk_ctr],
                &mut orig_mem,
                &empty_store,
                0,
            );
            let p_xof = eval_store_world_ssa_with_store(
                &promoted_prog,
                [CTX_BASE, IO_BASE, OP_XOF_BLOCK, blk_ctr],
                &mut prom_mem,
                &sw_store,
                0,
            );
            assert_eq!(o_xof, 64, "orig XOF block {blk_ctr} len={len}");
            assert_eq!(p_xof, o_xof, "prom XOF block {blk_ctr} len={len}");
            assert_eq!(
                orig_mem[1].bytes[..64],
                prom_mem[1].bytes[..64],
                "XOF block {blk_ctr} mismatch vs original len={len}"
            );
            let off = usize::try_from(blk_ctr).expect("ctr") * 64;
            got_xof[off..off + 64].copy_from_slice(&prom_mem[1].bytes[..64]);
        }

        let mut crate_hasher = blake3::Hasher::new();
        crate_hasher.update(&msg);
        let crate_hash32 = crate_hasher.finalize();
        let mut crate_xof = [0u8; 256];
        crate_hasher.finalize_xof().fill(&mut crate_xof);

        assert_eq!(
            &got_xof[..32],
            crate_hash32.as_bytes(),
            "32-byte digest mismatch vs rust blake3::Hasher at len={len}"
        );
        assert_eq!(
            got_xof, crate_xof,
            "256-byte XOF mismatch vs rust blake3::Hasher at len={len}"
        );
    }
}

#[test]
fn noble_store_promote_cli_and_why_provenance_e2e_with_negative_controls() {
    let root = repo_root();
    let orig_path = root.join("kernels/crypto/blake3_streaming_tree.nssa");
    let promoted_path = root.join("kernels/crypto/blake3_streaming_tree_store.nssa");
    let callee_path = root.join("kernels/crypto/blake3_compress.nssa");
    let tmp_dir = unique_test_dir("cli");
    let store_dir = tmp_dir.join("store");

    // 1. Run `noble store promote` live on the real BLAKE3 streaming promotion.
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
    assert_eq!(receipt.callee_name, "noble_blake3_compress");
    assert!(
        receipt.saved_non_ws_bytes >= 5000,
        "expected saved_non_ws_bytes >= 5000, got {}",
        receipt.saved_non_ws_bytes
    );
    assert!(
        receipt.saved_lines > 0,
        "expected positive saved_lines, got {}",
        receipt.saved_lines
    );
    assert!(receipt.differential_parity_passed);
    assert!(receipt.differential_vectors_checked >= 9);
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
        assert_eq!(prov.candidate_name, "noble_blake3_compress");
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
    for idx in 0..800usize {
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
