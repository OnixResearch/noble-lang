#![forbid(unsafe_code)]
//! Live E2E tests for Noble's Vein #1 Reflective Store-Node Promotion:
//! - `kernels/crypto/keccak_f1600_perm.nssa` (`noble_keccak_f1600_perm`) leaf store node
//! - `kernels/crypto/lms_verify_store.nssa` (`lms_verify_store_exec`) calling `noble_keccak_f1600_perm` via `call_sw`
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
use noble_tools::lms_signer::{decode_hex as lms_decode_hex, TestLmsSigner};
use noble_verify_core::pqc_lms::{
    keccak_f1600, verify_lms_signature, LmsPublicKey, LmsSignature, E_LMS_BAD_PUBKEY_TYPE,
    E_LMS_BAD_SIG_TYPE, E_LMS_MSG_TOO_LONG, E_LMS_OOB_LEAF, E_LMS_ROOT_MISMATCH, LMS_PUBKEY_BYTES,
    LMS_SIGNATURE_BYTES,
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
        "noble-store-keccak-lms-promotion-e2e-{tag}-{}-{nanos}",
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
            // Enforce callee writable_const bounds & strict pairwise disjointness.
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
fn lms_verify_store_linked_matches_rust_pqc_lms_and_original_bit_for_bit() {
    let root = repo_root();
    let callee_src = fs::read_to_string(root.join("kernels/crypto/keccak_f1600_perm.nssa"))
        .expect("read keccak_f1600_perm.nssa");
    let orig_src = fs::read_to_string(root.join("kernels/crypto/lms_verify.nssa"))
        .expect("read lms_verify.nssa");
    let promoted_src = fs::read_to_string(root.join("kernels/crypto/lms_verify_store.nssa"))
        .expect("read lms_verify_store.nssa");

    let callee_prog = parse_store_world_ssa(&callee_src).expect("parse keccak_f1600_perm.nssa");
    let orig_prog = parse_store_world_ssa(&orig_src).expect("parse lms_verify.nssa");
    let resolver = SingleCalleeResolver {
        callee: &callee_prog,
    };
    let promoted_prog = parse_store_world_ssa_with_resolver(&promoted_src, &resolver)
        .expect("parse lms_verify_store.nssa with callee resolver");

    assert_eq!(callee_prog.fn_name(), "noble_keccak_f1600_perm");
    assert_eq!(promoted_prog.fn_name(), "lms_verify_store_exec");
    assert_eq!(
        promoted_prog.sw_imports().len(),
        1,
        "promoted kernel must have exactly 1 deduplicated call_sw store import"
    );
    assert_eq!(
        promoted_prog.sw_imports()[0].import_id_hex.as_str(),
        callee_prog.ssa_blake3(),
        "call_sw import hash must match noble_keccak_f1600_perm exact ssa_blake3"
    );
    assert_eq!(
        callee_prog.entry_pre().writable_const,
        vec![(0, 864), (1, 200)],
        "keccak_f1600_perm must declare disjoint 864 B ctx and 200 B io"
    );
    assert_eq!(
        promoted_prog.entry_pre().writable_const,
        vec![(0, 4096), (1, 4096)],
        "lms_verify_store must preserve exact 4096 B ctx and 4096 B io ABI"
    );

    let (orig_lines, orig_non_ws) = count_lines_and_non_ws_bytes(&orig_src);
    let (prom_lines, prom_non_ws) = count_lines_and_non_ws_bytes(&promoted_src);
    let saved_non_ws = orig_non_ws.saturating_sub(prom_non_ws);
    let saved_lines = orig_lines.saturating_sub(prom_lines);
    assert!(
        orig_non_ws > prom_non_ws && saved_non_ws >= 5500,
        "promoted kernel must save >= 5,500 real non_ws_bytes (orig={orig_non_ws}, prom={prom_non_ws}, saved={saved_non_ws})"
    );
    assert!(
        orig_lines > prom_lines && saved_lines >= 250,
        "promoted kernel must save >= 250 lines (orig={orig_lines}, prom={prom_lines}, saved={saved_lines})"
    );

    let empty_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    let mut sw_store: BTreeMap<String, &StoreWorldSsaProgram> = BTreeMap::new();
    sw_store.insert(callee_prog.ssa_blake3().to_string(), &callee_prog);

    const CTX_BASE: u64 = 0x1000_0000;
    const IO_BASE: u64 = 0x2000_0000;
    const OP_VERIFY: u64 = 1;
    const SIG_OFFSET: usize = 64;
    const MSG_OFFSET: usize = 1536;

    // 0. Standalone leaf sanity check: `noble_keccak_f1600_perm` op=2 matches `pqc_lms::keccak_f1600` bit-for-bit,
    //    and unknown op=99 returns -44 with zero memory mutation.
    {
        let mut ref_lanes = [0u64; 25];
        let mut leaf_mem = [MemRegion::new(CTX_BASE, 864), MemRegion::new(IO_BASE, 200)];
        for (i, lane) in ref_lanes.iter_mut().enumerate() {
            let v =
                0x0123_4567_89ab_cdefu64.wrapping_mul((i as u64) + 1) ^ 0xa5a5_5a5a_f0f0_0f0fu64;
            *lane = v;
            leaf_mem[0].bytes[i * 8..(i + 1) * 8].copy_from_slice(&v.to_le_bytes());
        }
        let io_before = leaf_mem[1].bytes.clone();
        let rc_bad = eval_store_world_ssa_with_store(
            &callee_prog,
            [CTX_BASE, IO_BASE, 99, 0],
            &mut leaf_mem,
            &empty_store,
            0,
        );
        assert_eq!(
            rc_bad as i64, -44,
            "unknown op on keccak_f1600_perm must return -44"
        );
        assert_eq!(leaf_mem[1].bytes, io_before);

        let rc_perm = eval_store_world_ssa_with_store(
            &callee_prog,
            [CTX_BASE, IO_BASE, 2, 0],
            &mut leaf_mem,
            &empty_store,
            0,
        );
        assert_eq!(rc_perm, 200, "op=2 on keccak_f1600_perm must return 200");
        assert_eq!(
            leaf_mem[1].bytes, io_before,
            "keccak_f1600_perm must never mutate %io"
        );

        keccak_f1600(&mut ref_lanes);
        for (i, &expected_lane) in ref_lanes.iter().enumerate() {
            let got = u64::from_le_bytes(
                leaf_mem[0].bytes[i * 8..(i + 1) * 8]
                    .try_into()
                    .expect("8 bytes"),
            );
            assert_eq!(got, expected_lane, "keccak_f1600_perm lane {i} mismatch");
        }
    }

    // Build real SP 800-208 LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8 keypair and vectors.
    let signer = TestLmsSigner::dev_ci_default();
    let pk_bytes = lms_decode_hex(&signer.public_key_hex()).expect("decode pk hex");
    assert_eq!(pk_bytes.len(), LMS_PUBKEY_BYTES);

    let sign_vec = |q: u32, nonce_seed: u8, msg: &[u8]| -> Vec<u8> {
        let mut nonce = [0u8; 32];
        for (i, b) in nonce.iter_mut().enumerate() {
            *b = nonce_seed.wrapping_add(u8::try_from(i).unwrap_or(0));
        }
        let raw = lms_decode_hex(&signer.sign_hex(q, &nonce, msg)).expect("decode sig hex");
        assert_eq!(raw.len(), LMS_SIGNATURE_BYTES);
        raw
    };

    let run_both = |label: &str,
                    op: u64,
                    msg_len_arg: u64,
                    pk_raw: &[u8],
                    sig_raw: &[u8],
                    msg: &[u8],
                    expected_rc: i64| {
        let mut orig_mem = [
            MemRegion::new(CTX_BASE, 4096),
            MemRegion::new(IO_BASE, 4096),
        ];
        let mut prom_mem = [
            MemRegion::new(CTX_BASE, 4096),
            MemRegion::new(IO_BASE, 4096),
        ];

        orig_mem[1].bytes[..pk_raw.len()].copy_from_slice(pk_raw);
        orig_mem[1].bytes[SIG_OFFSET..SIG_OFFSET + sig_raw.len()].copy_from_slice(sig_raw);
        let copy_len = msg.len().min(1024);
        orig_mem[1].bytes[MSG_OFFSET..MSG_OFFSET + copy_len].copy_from_slice(&msg[..copy_len]);
        let io_snapshot = orig_mem[1].bytes.clone();
        prom_mem[1].bytes.copy_from_slice(&io_snapshot);

        let orig_rc = eval_store_world_ssa_with_store(
            &orig_prog,
            [CTX_BASE, IO_BASE, op, msg_len_arg],
            &mut orig_mem,
            &empty_store,
            0,
        );
        let prom_rc = eval_store_world_ssa_with_store(
            &promoted_prog,
            [CTX_BASE, IO_BASE, op, msg_len_arg],
            &mut prom_mem,
            &sw_store,
            0,
        );

        assert_eq!(
            orig_rc as i64, expected_rc,
            "{label}: original lms_verify.nssa rc mismatch"
        );
        assert_eq!(
            prom_rc as i64, expected_rc,
            "{label}: promoted lms_verify_store.nssa rc mismatch"
        );
        assert_eq!(
            orig_mem[0].bytes, prom_mem[0].bytes,
            "{label}: full 4096 B %ctx scratch state diverged"
        );
        assert_eq!(
            orig_mem[1].bytes, io_snapshot,
            "{label}: original mutated read-only %io"
        );
        assert_eq!(
            prom_mem[1].bytes, io_snapshot,
            "{label}: promoted mutated read-only %io"
        );
    };

    // Vectors 1..4: Valid signatures at q = 0 (short), q = 5 (exact 136 B rate boundary),
    // q = 19 (200 B multi-block), q = 31 (max leaf, empty message).
    let msg_short = b"noble-wave18-keccak-lms-promotion-q0".to_vec();
    let msg_rate136: Vec<u8> = (0..136usize)
        .map(|i| u8::try_from((i * 13 + 5) & 0xff).unwrap_or(0))
        .collect();
    let msg_multiblock: Vec<u8> = (0..200usize)
        .map(|i| u8::try_from((i * 29 + 7) & 0xff).unwrap_or(0))
        .collect();
    let msg_empty: Vec<u8> = Vec::new();

    let sig_q0 = sign_vec(0, 0x11, &msg_short);
    let sig_q5 = sign_vec(5, 0x33, &msg_rate136);
    let sig_q19 = sign_vec(19, 0x55, &msg_multiblock);
    let sig_q31 = sign_vec(31, 0x77, &msg_empty);

    for (label, q, sig_raw, msg) in [
        ("valid_q0_short", 0u32, &sig_q0, &msg_short),
        ("valid_q5_rate136", 5u32, &sig_q5, &msg_rate136),
        ("valid_q19_multiblock", 19u32, &sig_q19, &msg_multiblock),
        ("valid_q31_empty", 31u32, &sig_q31, &msg_empty),
    ] {
        let pk = LmsPublicKey::from_bytes(&pk_bytes).expect("pqc_lms pk");
        let sig = LmsSignature::from_bytes(sig_raw).expect("pqc_lms sig");
        let verified = verify_lms_signature(&pk, &sig, msg).expect("pqc_lms verify valid");
        assert_eq!(verified.leaf_index_q(), q);
        run_both(
            label,
            OP_VERIFY,
            u64::try_from(msg.len()).expect("len u64"),
            &pk_bytes,
            sig_raw,
            msg,
            0,
        );
    }

    // Vector 5: Forged signature (1-bit flip in y[0]) -> -33 / E_LMS_ROOT_MISMATCH.
    {
        let mut forged = sig_q0.clone();
        forged[40] ^= 0x01;
        let pk = LmsPublicKey::from_bytes(&pk_bytes).expect("pk");
        let sig = LmsSignature::from_bytes(&forged).expect("sig parse");
        let err = verify_lms_signature(&pk, &sig, &msg_short).expect_err("forged must fail");
        assert_eq!(err.code, E_LMS_ROOT_MISMATCH);
        run_both(
            "forged_sig_bitflip",
            OP_VERIFY,
            u64::try_from(msg_short.len()).expect("len"),
            &pk_bytes,
            &forged,
            &msg_short,
            -33,
        );
    }

    // Vector 6: Tampered message (1-bit flip in msg[0]) -> -33 / E_LMS_ROOT_MISMATCH.
    {
        let mut bad_msg = msg_short.clone();
        bad_msg[0] ^= 0x80;
        let pk = LmsPublicKey::from_bytes(&pk_bytes).expect("pk");
        let sig = LmsSignature::from_bytes(&sig_q0).expect("sig");
        let err = verify_lms_signature(&pk, &sig, &bad_msg).expect_err("tampered msg must fail");
        assert_eq!(err.code, E_LMS_ROOT_MISMATCH);
        run_both(
            "tampered_msg_bitflip",
            OP_VERIFY,
            u64::try_from(bad_msg.len()).expect("len"),
            &pk_bytes,
            &sig_q0,
            &bad_msg,
            -33,
        );
    }

    // Vector 7: Bad pubkey LMS typecode -> -2 / E_LMS_BAD_PUBKEY_TYPE.
    {
        let mut bad_pk = pk_bytes.clone();
        bad_pk[3] ^= 0x01;
        let err = LmsPublicKey::from_bytes(&bad_pk).expect_err("bad pk lms type");
        assert_eq!(err.code, E_LMS_BAD_PUBKEY_TYPE);
        run_both(
            "bad_pubkey_lms_type",
            OP_VERIFY,
            u64::try_from(msg_short.len()).expect("len"),
            &bad_pk,
            &sig_q0,
            &msg_short,
            -2,
        );
    }

    // Vector 8: Bad pubkey OTS typecode -> -2 / E_LMS_BAD_PUBKEY_TYPE.
    {
        let mut bad_pk = pk_bytes.clone();
        bad_pk[7] ^= 0x01;
        let err = LmsPublicKey::from_bytes(&bad_pk).expect_err("bad pk ots type");
        assert_eq!(err.code, E_LMS_BAD_PUBKEY_TYPE);
        run_both(
            "bad_pubkey_ots_type",
            OP_VERIFY,
            u64::try_from(msg_short.len()).expect("len"),
            &bad_pk,
            &sig_q0,
            &msg_short,
            -2,
        );
    }

    // Vector 9: Bad signature OTS typecode -> -3 / E_LMS_BAD_SIG_TYPE.
    {
        let mut bad_sig = sig_q0.clone();
        bad_sig[7] ^= 0x01;
        let err = LmsSignature::from_bytes(&bad_sig).expect_err("bad sig ots type");
        assert_eq!(err.code, E_LMS_BAD_SIG_TYPE);
        run_both(
            "bad_sig_ots_type",
            OP_VERIFY,
            u64::try_from(msg_short.len()).expect("len"),
            &pk_bytes,
            &bad_sig,
            &msg_short,
            -3,
        );
    }

    // Vector 10: Bad signature LMS typecode -> -3 / E_LMS_BAD_SIG_TYPE.
    {
        let mut bad_sig = sig_q0.clone();
        bad_sig[1131] ^= 0x01;
        let err = LmsSignature::from_bytes(&bad_sig).expect_err("bad sig lms type");
        assert_eq!(err.code, E_LMS_BAD_SIG_TYPE);
        run_both(
            "bad_sig_lms_type",
            OP_VERIFY,
            u64::try_from(msg_short.len()).expect("len"),
            &pk_bytes,
            &bad_sig,
            &msg_short,
            -3,
        );
    }

    // Vector 11: Out-of-range leaf index q = 32 (>= 2^5) -> -4 / E_LMS_OOB_LEAF.
    {
        let mut oob_sig = sig_q0.clone();
        oob_sig[0..4].copy_from_slice(&32u32.to_be_bytes());
        let err = LmsSignature::from_bytes(&oob_sig).expect_err("q >= 32 must fail");
        assert_eq!(err.code, E_LMS_OOB_LEAF);
        run_both(
            "oob_leaf_q32",
            OP_VERIFY,
            u64::try_from(msg_short.len()).expect("len"),
            &pk_bytes,
            &oob_sig,
            &msg_short,
            -4,
        );
    }

    // Vector 12: Oversized msg_len = 1025 (> 1024) -> -1 / E_LMS_MSG_TOO_LONG.
    {
        let oversized = vec![0x5au8; 1025];
        let pk = LmsPublicKey::from_bytes(&pk_bytes).expect("pk");
        let sig = LmsSignature::from_bytes(&sig_q0).expect("sig");
        let err = verify_lms_signature(&pk, &sig, &oversized).expect_err("oversized must fail");
        assert_eq!(err.code, E_LMS_MSG_TOO_LONG);
        run_both(
            "oversized_msg_1025",
            OP_VERIFY,
            1025,
            &pk_bytes,
            &sig_q0,
            &oversized,
            -1,
        );
    }

    // Vector 13: Unknown op = 99 -> -44.
    {
        run_both(
            "unknown_op_99",
            99,
            u64::try_from(msg_short.len()).expect("len"),
            &pk_bytes,
            &sig_q0,
            &msg_short,
            -44,
        );
    }
}

#[test]
fn noble_store_promote_keccak_lms_cli_and_why_provenance_e2e_with_negative_controls() {
    let root = repo_root();
    let orig_path = root.join("kernels/crypto/lms_verify.nssa");
    let promoted_path = root.join("kernels/crypto/lms_verify_store.nssa");
    let callee_path = root.join("kernels/crypto/keccak_f1600_perm.nssa");
    let tmp_dir = unique_test_dir("cli");
    let store_dir = tmp_dir.join("store");

    // 1. Run `noble store promote` live (auto-detecting `noble_keccak_f1600_perm` -> LMS profile).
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
    assert_eq!(receipt.callee_name, "noble_keccak_f1600_perm");
    assert!(
        receipt.saved_non_ws_bytes >= 5500,
        "expected saved_non_ws_bytes >= 5500, got {}",
        receipt.saved_non_ws_bytes
    );
    assert!(
        receipt.saved_lines >= 250,
        "expected saved_lines >= 250, got {}",
        receipt.saved_lines
    );
    assert!(receipt.differential_parity_passed);
    assert!(
        receipt.differential_vectors_checked >= 10,
        "expected >= 10 SP 800-208 LMS differential vectors, got {}",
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

    // 1b. Confirm explicit `--profile lms-verify` produces the exact same deterministic receipt!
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
        .arg("lms-verify")
        .arg("--json")
        .output()
        .expect("spawn noble store promote --profile lms-verify");
    assert!(
        out_explicit.status.success(),
        "`noble store promote --profile lms-verify` failed ({}):\nstderr:\n{}",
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
        assert_eq!(prov.candidate_name, "noble_keccak_f1600_perm");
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
    for idx in 0..900usize {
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
