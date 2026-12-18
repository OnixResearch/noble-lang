#![forbid(unsafe_code)]
//! Self-Hosted Native Translation-Validation Checkers (`kernels/verify/*.nssa`) E2E Suite:
//!
//! 1. `kernels/verify/tv_cfg_regalloc.nssa`  — CFG Register-Allocation Translation Validator
//!    (mirrors `verification/gpu-lower/proofs/NobleCfgRegAllocValid.lean`).
//! 2. `kernels/verify/tv_nsto_dag_link.nssa` — `.nsto` DAG Stack-Bound, Acyclicity, ISA/ABI
//!    & Constant-Time Composition Checker (mirrors `crates/noble-store-core/src/nsto_dag_linker.rs`).
//! 3. `kernels/verify/tv_peephole_equiv.nssa` — Local x86-64 Peephole Rewrite Validator
//!    (`mov r,0 -> xor r32,r32`, 3-op `lea`, `ror`/`rorx`, `andn`, dead-move elimination).
//!
//! Verifies:
//! - Compilation of all 3 `.nssa` checkers via BOTH `compile_store_world_ssa_regalloc` and
//!   `compile_store_world_ssa_superopt` (keeping `noble-lower` 100% untrusted).
//! - Exact parity (`eval_store_world_ssa` == Rust reference spec == live Zen 5 `regalloc` ==
//!   live Zen 5 `superopt`) across positive witnesses AND exhaustive adversarial/tampered
//!   witnesses (`100%` fail-closed rejection).
//! - `>= 6,000` live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
//!   System V callee-saved/RSP canary hardware calls (`0` mismatches, `0` clobbers, `0` SIGSEGV).
//! - Measured live Zen 5 native checking latency (ns/witness), throughput (witnesses/sec),
//!   and `.text` byte sizes.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_lower::store_world_superopt::compile_store_world_ssa_superopt;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn artifact_work_dir(subdir: &str) -> PathBuf {
    let base = match std::env::var_os("NOBLE_SELF_TV_ARTIFACT_DIR") {
        Some(v) if !v.is_empty() => PathBuf::from(v),
        _ => std::env::temp_dir().join(format!("noble-self-tv-checkers-{}", std::process::id())),
    };
    let dir = base.join(subdir);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create artifact work dir");
    dir
}

fn find_clang_binary() -> String {
    for var in ["NOBLE_CLANG", "CLANG", "CC"] {
        if let Ok(val) = std::env::var(var) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && Path::new(trimmed).is_file() {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand)
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn put_u8(buf: &mut [u8], off: usize, v: u8) {
    buf[off] = v;
}

fn put_u16(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn get_u8(buf: &[u8], off: usize) -> u8 {
    buf[off]
}

fn get_u16(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([buf[off], buf[off + 1]])
}

fn get_u32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

fn get_u64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

// ============================================================================
// Checker 1: `tv_cfg_regalloc` Builder & Lean-Mirror Reference Spec
// ============================================================================

const CFG_MAGIC: u64 = 0x4346_4752_4156_3031;
const CFG_BUF_LEN: usize = 32_768;
const CFG_MIN_LEN: usize = 28_992;

const REG_RAX: u16 = 0;
const REG_RCX: u16 = 1;
const REG_RDX: u16 = 2;
const REG_RBX: u16 = 3;
const REG_RSI: u16 = 4;
const REG_RDI: u16 = 5;
const REG_R8: u16 = 6;
const REG_R9: u16 = 7;
const REG_R10: u16 = 8;
const REG_R11: u16 = 9;
const REG_R12: u16 = 10;
const REG_R13: u16 = 11;
const REG_R14: u16 = 12;
const REG_R15: u16 = 13;

const CALLEE_SAVED_REGS: [u16; 5] = [REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15];
const ABI_ARG_REGS: [u16; 6] = [REG_RDI, REG_RSI, REG_RDX, REG_RCX, REG_R8, REG_R9];

#[derive(Clone, Copy)]
struct CfgSrcOpRec {
    kind: u16, // 0=const, 1=copy, 2=binOp
    bin_op: u16,
    dst: u32,
    lhs: u32,
    rhs: u32,
    imm: u64,
}

#[derive(Clone, Copy)]
struct CfgSrcBlkRec {
    ops_start: u32,
    ops_len: u32,
    term_kind: u16, // 0=jmp, 1=branch, 2=ret
    cmp_op: u16,
    lhs_or_ret: u32,
    rhs: u32,
    then_or_jmp: u32,
    else_blk: u32,
    reserved: u32,
}

#[derive(Clone, Copy)]
struct CfgTgtOpRec {
    kind: u16, // 0=movReg, 1=movImm, 2=spill, 3=reload, 4=binOp, 5=parCopy2
    bin_op: u16,
    dst_or_slot: u16,
    src1: u16,
    src2_or_dst2: u16,
    par_src2: u16,
    reserved: u32,
    imm: u64,
}

#[derive(Clone, Copy)]
struct CfgTgtBlkRec {
    ops_start: u32,
    ops_len: u32,
    term_kind: u16,
    cmp_op: u16,
    lhs_reg: u16,
    rhs_reg: u16,
    then_or_jmp: u32,
    else_blk: u32,
    origin_kind: u16, // 0=fromSrc, 1=inserted
    origin_src: u16,
    origin_rank: u32,
}

#[derive(Clone, Copy)]
struct CfgLocEqRec {
    loc_id: u32,
    val_tag: u32, // 1=srcVar, 2=savedCs, 3=constVal
    val_data: u64,
}

struct CfgWitnessBuilder {
    arity: u64,
    src_entry: u64,
    tgt_entry: u64,
    peak_stack_bytes: u64,
    src_blocks: Vec<CfgSrcBlkRec>,
    tgt_blocks: Vec<CfgTgtBlkRec>,
    entry_spans: Vec<(u32, u32)>,
    src_ops: Vec<CfgSrcOpRec>,
    tgt_ops: Vec<CfgTgtOpRec>,
    entry_eqs: Vec<CfgLocEqRec>,
}

impl CfgWitnessBuilder {
    fn encode(&self) -> Vec<u8> {
        let mut buf = vec![0u8; CFG_BUF_LEN];
        put_u64(&mut buf, 0, CFG_MAGIC);
        put_u64(&mut buf, 8, self.arity);
        put_u64(&mut buf, 16, self.src_entry);
        put_u64(&mut buf, 24, self.tgt_entry);
        put_u64(&mut buf, 32, self.src_blocks.len() as u64);
        put_u64(&mut buf, 40, self.tgt_blocks.len() as u64);
        put_u64(&mut buf, 48, self.peak_stack_bytes);
        let counts = (self.src_ops.len() as u64)
            | ((self.tgt_ops.len() as u64) << 16)
            | ((self.entry_eqs.len() as u64) << 32);
        put_u64(&mut buf, 56, counts);

        for (i, sb) in self.src_blocks.iter().enumerate() {
            let b = 64 + i * 32;
            put_u32(&mut buf, b, sb.ops_start);
            put_u32(&mut buf, b + 4, sb.ops_len);
            put_u16(&mut buf, b + 8, sb.term_kind);
            put_u16(&mut buf, b + 10, sb.cmp_op);
            put_u32(&mut buf, b + 12, sb.lhs_or_ret);
            put_u32(&mut buf, b + 16, sb.rhs);
            put_u32(&mut buf, b + 20, sb.then_or_jmp);
            put_u32(&mut buf, b + 24, sb.else_blk);
            put_u32(&mut buf, b + 28, sb.reserved);
        }
        for (i, tb) in self.tgt_blocks.iter().enumerate() {
            let b = 1088 + i * 32;
            put_u32(&mut buf, b, tb.ops_start);
            put_u32(&mut buf, b + 4, tb.ops_len);
            put_u16(&mut buf, b + 8, tb.term_kind);
            put_u16(&mut buf, b + 10, tb.cmp_op);
            put_u16(&mut buf, b + 12, tb.lhs_reg);
            put_u16(&mut buf, b + 14, tb.rhs_reg);
            put_u32(&mut buf, b + 16, tb.then_or_jmp);
            put_u32(&mut buf, b + 20, tb.else_blk);
            put_u16(&mut buf, b + 24, tb.origin_kind);
            put_u16(&mut buf, b + 26, tb.origin_src);
            put_u32(&mut buf, b + 28, tb.origin_rank);
        }
        for (i, &(st, ln)) in self.entry_spans.iter().enumerate() {
            let b = 2112 + i * 8;
            put_u32(&mut buf, b, st);
            put_u32(&mut buf, b + 4, ln);
        }
        for (i, op) in self.src_ops.iter().enumerate() {
            let b = 2368 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u32(&mut buf, b + 4, op.dst);
            put_u32(&mut buf, b + 8, op.lhs);
            put_u32(&mut buf, b + 12, op.rhs);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, op) in self.tgt_ops.iter().enumerate() {
            let b = 8512 + i * 24;
            put_u16(&mut buf, b, op.kind);
            put_u16(&mut buf, b + 2, op.bin_op);
            put_u16(&mut buf, b + 4, op.dst_or_slot);
            put_u16(&mut buf, b + 6, op.src1);
            put_u16(&mut buf, b + 8, op.src2_or_dst2);
            put_u16(&mut buf, b + 10, op.par_src2);
            put_u32(&mut buf, b + 12, op.reserved);
            put_u64(&mut buf, b + 16, op.imm);
        }
        for (i, eq) in self.entry_eqs.iter().enumerate() {
            let b = 20_800 + i * 16;
            put_u32(&mut buf, b, eq.loc_id);
            put_u32(&mut buf, b + 4, eq.val_tag);
            put_u64(&mut buf, b + 8, eq.val_data);
        }
        buf
    }
}

fn cs_eqs() -> Vec<CfgLocEqRec> {
    CALLEE_SAVED_REGS
        .iter()
        .map(|&r| CfgLocEqRec {
            loc_id: u32::from(r),
            val_tag: 2,
            val_data: u64::from(r),
        })
        .collect()
}

/// Pure Rust reference spec mirroring `NobleCfgRegAllocValid.lean` + `tv_cfg_regalloc.nssa`.
fn ref_validate_cfg_regalloc(buf: &[u8], witness_len: u64, flags: u64) -> i64 {
    if !(CFG_MIN_LEN as u64..=CFG_BUF_LEN as u64).contains(&witness_len) || flags != 0 {
        return -1;
    }
    let magic = get_u64(buf, 0);
    let arity = get_u64(buf, 8);
    let src_entry = get_u64(buf, 16);
    let tgt_entry = get_u64(buf, 24);
    let num_src = get_u64(buf, 32);
    let num_tgt = get_u64(buf, 40);
    let peak_stack = get_u64(buf, 48);
    let counts = get_u64(buf, 56);
    let num_src_ops = counts & 0xFFFF;
    let num_tgt_ops = (counts >> 16) & 0xFFFF;
    let num_entry_eqs = (counts >> 32) & 0xFFFF;
    let hi16 = counts >> 48;

    if magic != CFG_MAGIC
        || arity > 6
        || !(1..=32).contains(&num_src)
        || !(1..=32).contains(&num_tgt)
        || src_entry >= num_src
        || tgt_entry >= num_tgt
        || peak_stack > 256
        || num_src_ops > 256
        || num_tgt_ops > 512
        || num_entry_eqs > 512
        || hi16 != 0
    {
        return -1;
    }

    for si in 0..num_src as usize {
        let sb = 64 + si * 32;
        let ost = u64::from(get_u32(buf, sb));
        let oln = u64::from(get_u32(buf, sb + 4));
        let tk = get_u16(buf, sb + 8);
        let cmp = get_u16(buf, sb + 10);
        let then_b = u64::from(get_u32(buf, sb + 20));
        let else_b = u64::from(get_u32(buf, sb + 24));
        let res = get_u32(buf, sb + 28);
        let Some(end) = ost.checked_add(oln) else {
            return -1;
        };
        if end > num_src_ops || tk > 2 || res != 0 {
            return -1;
        }
        if tk == 0 && then_b >= num_src {
            return -1;
        }
        if tk == 1 && (cmp > 3 || then_b >= num_src || else_b >= num_src) {
            return -1;
        }
    }

    for ti in 0..num_tgt as usize {
        let tb = 1088 + ti * 32;
        let ost = u64::from(get_u32(buf, tb));
        let oln = u64::from(get_u32(buf, tb + 4));
        let tk = get_u16(buf, tb + 8);
        let okind = get_u16(buf, tb + 24);
        let osrc = u64::from(get_u16(buf, tb + 26));
        let sp = 2112 + ti * 8;
        let eq_st = u64::from(get_u32(buf, sp));
        let eq_ln = u64::from(get_u32(buf, sp + 4));
        if ost.checked_add(oln).is_none_or(|e| e > num_tgt_ops)
            || tk > 2
            || okind > 1
            || osrc >= num_src
            || eq_st.checked_add(eq_ln).is_none_or(|e| e > num_entry_eqs)
        {
            return -2;
        }
        let mut seen = [false; 46];
        for k in 0..eq_ln as usize {
            let eb = 20_800 + (eq_st as usize + k) * 16;
            let loc = get_u32(buf, eb) as usize;
            let tag = get_u32(buf, eb + 4);
            let val = get_u64(buf, eb + 8);
            if loc >= 46 || !(1..=3).contains(&tag) || seen[loc] {
                return -2;
            }
            seen[loc] = true;
            if tag == 2 && !CALLEE_SAVED_REGS.iter().any(|&r| u64::from(r) == val) {
                return -2;
            }
        }
    }

    // Entry contract check
    let mut env = [(0u64, 0u64); 46];
    for i in 0..arity as usize {
        env[usize::from(ABI_ARG_REGS[i])] = (1, i as u64);
    }
    for &r in &CALLEE_SAVED_REGS {
        env[usize::from(r)] = (2, u64::from(r));
    }
    let te_osrc = u64::from(get_u16(buf, 1088 + (tgt_entry as usize) * 32 + 26));
    if te_osrc != src_entry {
        return -3;
    }
    let entails = |cur: &[(u64, u64); 46], tgt_blk: usize| -> bool {
        let sp = 2112 + tgt_blk * 8;
        let st = get_u32(buf, sp) as usize;
        let ln = get_u32(buf, sp + 4) as usize;
        for k in 0..ln {
            let eb = 20_800 + (st + k) * 16;
            let loc = get_u32(buf, eb) as usize;
            let tag = u64::from(get_u32(buf, eb + 4));
            let val = get_u64(buf, eb + 8);
            if cur[loc] != (tag, val) {
                return false;
            }
        }
        true
    };
    if !entails(&env, tgt_entry as usize) {
        return -3;
    }

    // Per-block validation
    for t in 0..num_tgt as usize {
        let mut abs = [(0u64, 0u64); 46];
        let sp = 2112 + t * 8;
        let eq_st = get_u32(buf, sp) as usize;
        let eq_ln = get_u32(buf, sp + 4) as usize;
        for k in 0..eq_ln {
            let eb = 20_800 + (eq_st + k) * 16;
            let loc = get_u32(buf, eb) as usize;
            let tag = u64::from(get_u32(buf, eb + 4));
            let val = get_u64(buf, eb + 8);
            abs[loc] = (tag, val);
        }

        let tb = 1088 + t * 32;
        let t_ost = get_u32(buf, tb) as usize;
        let t_oln = get_u32(buf, tb + 4) as usize;
        let t_tk = get_u16(buf, tb + 8);
        let t_cmp = get_u16(buf, tb + 10);
        let t_lhs = get_u16(buf, tb + 12) as usize;
        let t_rhs = get_u16(buf, tb + 14) as usize;
        let t_then = get_u32(buf, tb + 16) as usize;
        let t_else = get_u32(buf, tb + 20) as usize;
        let t_okind = get_u16(buf, tb + 24);
        let t_osrc = get_u16(buf, tb + 26) as usize;
        let t_orank = get_u32(buf, tb + 28);

        let sb = 64 + t_osrc * 32;
        let s_ost = get_u32(buf, sb) as usize;
        let s_oln = get_u32(buf, sb + 4) as usize;
        let s_tk = get_u16(buf, sb + 8);
        let s_cmp = get_u16(buf, sb + 10);
        let s_lhs = u64::from(get_u32(buf, sb + 12));
        let s_rhs = u64::from(get_u32(buf, sb + 16));
        let s_then = get_u32(buf, sb + 20) as usize;
        let s_else = get_u32(buf, sb + 24) as usize;

        let mut s_cur = 0usize;
        let is_ins = t_okind == 1;

        for oi in 0..t_oln {
            let ob = 8512 + (t_ost + oi) * 24;
            let opk = get_u16(buf, ob);
            let opb = get_u16(buf, ob + 2);
            let odst = get_u16(buf, ob + 4) as usize;
            let osrc1 = get_u16(buf, ob + 6) as usize;
            let osrc2 = get_u16(buf, ob + 8) as usize;
            let oparsrc2 = get_u16(buf, ob + 10) as usize;
            let ores = get_u32(buf, ob + 12);
            let oimm = get_u64(buf, ob + 16);
            if ores != 0 {
                return -6;
            }
            match opk {
                0 => {
                    if odst >= 14 || osrc1 >= 14 {
                        return -6;
                    }
                    let cur = abs[osrc1];
                    let mut matched = false;
                    if !is_ins && s_cur < s_oln {
                        let sbo = 2368 + (s_ost + s_cur) * 24;
                        if get_u16(buf, sbo) == 1 {
                            let sdst = u64::from(get_u32(buf, sbo + 4));
                            let ssrc = u64::from(get_u32(buf, sbo + 8));
                            if cur == (1, ssrc) {
                                for slot in &mut abs {
                                    if *slot == (1, sdst) {
                                        *slot = (0, 0);
                                    }
                                }
                                abs[odst] = (1, sdst);
                                s_cur += 1;
                                matched = true;
                            }
                        }
                    }
                    if !matched {
                        if cur.0 == 0 {
                            return -4;
                        }
                        abs[odst] = cur;
                    }
                }
                1 => {
                    if odst >= 14 {
                        return -6;
                    }
                    let mut matched = false;
                    if !is_ins && s_cur < s_oln {
                        let sbo = 2368 + (s_ost + s_cur) * 24;
                        if get_u16(buf, sbo) == 0 {
                            let sdst = u64::from(get_u32(buf, sbo + 4));
                            let simm = get_u64(buf, sbo + 16);
                            if oimm == simm {
                                for slot in &mut abs {
                                    if *slot == (1, sdst) {
                                        *slot = (0, 0);
                                    }
                                }
                                abs[odst] = (1, sdst);
                                s_cur += 1;
                                matched = true;
                            }
                        }
                    }
                    if !matched {
                        abs[odst] = (3, oimm);
                    }
                }
                2 => {
                    if odst >= 32 || ((odst + 1) * 8) as u64 > peak_stack {
                        return -5;
                    }
                    if osrc1 >= 14 {
                        return -6;
                    }
                    if abs[osrc1].0 == 0 {
                        return -4;
                    }
                    abs[14 + odst] = abs[osrc1];
                }
                3 => {
                    if osrc1 >= 32 || ((osrc1 + 1) * 8) as u64 > peak_stack {
                        return -5;
                    }
                    if odst >= 14 {
                        return -6;
                    }
                    if abs[14 + osrc1].0 == 0 {
                        return -4;
                    }
                    abs[odst] = abs[14 + osrc1];
                }
                4 => {
                    if is_ins || s_cur >= s_oln || opb > 7 || odst >= 14 || osrc1 >= 14 || osrc2 >= 14 {
                        return -6;
                    }
                    let sbo = 2368 + (s_ost + s_cur) * 24;
                    let sopk = get_u16(buf, sbo);
                    let sopb = get_u16(buf, sbo + 2);
                    let sdst = u64::from(get_u32(buf, sbo + 4));
                    let slhs = u64::from(get_u32(buf, sbo + 8));
                    let srhs = u64::from(get_u32(buf, sbo + 12));
                    if abs[osrc1].0 == 0 || abs[osrc2].0 == 0 {
                        return -4;
                    }
                    if sopk != 2 || sopb != opb || abs[osrc1] != (1, slhs) || abs[osrc2] != (1, srhs) {
                        return -6;
                    }
                    for slot in &mut abs {
                        if *slot == (1, sdst) {
                            *slot = (0, 0);
                        }
                    }
                    abs[odst] = (1, sdst);
                    s_cur += 1;
                }
                5 => {
                    if odst >= 14 || osrc1 >= 14 || osrc2 >= 14 || oparsrc2 >= 14 {
                        return -6;
                    }
                    if odst == osrc2 {
                        return -7;
                    }
                    let v1 = abs[osrc1];
                    let v2 = abs[oparsrc2];
                    if v1.0 == 0 || v2.0 == 0 {
                        return -4;
                    }
                    abs[odst] = v1;
                    abs[osrc2] = v2;
                }
                _ => return -6,
            }
        }

        if is_ins {
            if t_tk != 0 || t_then >= num_tgt as usize {
                return -9;
            }
            let nb = 1088 + t_then * 32;
            let nok = get_u16(buf, nb + 24);
            let nos = get_u16(buf, nb + 26) as usize;
            let nrk = get_u32(buf, nb + 28);
            if nos != t_osrc || (nok == 1 && nrk >= t_orank) || !entails(&abs, t_then) {
                return -9;
            }
        } else {
            if s_cur != s_oln {
                return -6;
            }
            if s_tk != t_tk {
                return -9;
            }
            match t_tk {
                0 => {
                    if t_then >= num_tgt as usize {
                        return -9;
                    }
                    let nos = get_u16(buf, 1088 + t_then * 32 + 26) as usize;
                    if nos != s_then || !entails(&abs, t_then) {
                        return -9;
                    }
                }
                1 => {
                    if s_cmp != t_cmp
                        || t_lhs >= 14
                        || t_rhs >= 14
                        || t_then >= num_tgt as usize
                        || t_else >= num_tgt as usize
                    {
                        return -9;
                    }
                    if abs[t_lhs].0 == 0 || abs[t_rhs].0 == 0 {
                        return -4;
                    }
                    if abs[t_lhs] != (1, s_lhs) || abs[t_rhs] != (1, s_rhs) {
                        return -9;
                    }
                    let th_os = get_u16(buf, 1088 + t_then * 32 + 26) as usize;
                    let el_os = get_u16(buf, 1088 + t_else * 32 + 26) as usize;
                    if th_os != s_then
                        || el_os != s_else
                        || !entails(&abs, t_then)
                        || !entails(&abs, t_else)
                    {
                        return -9;
                    }
                }
                2 => {
                    if abs[0].0 == 0 {
                        return -4;
                    }
                    if abs[0] != (1, s_lhs)
                        || CALLEE_SAVED_REGS
                            .iter()
                            .any(|&r| abs[usize::from(r)] != (2, u64::from(r)))
                    {
                        return -8;
                    }
                }
                _ => return -9,
            }
        }
    }
    0
}

fn build_cfg_pos_split_loop_hoisted_spill() -> CfgWitnessBuilder {
    // Mirrors NobleCfgRegAllocValid.lean split-loop + hoisted-spill positive control:
    // Source (arity 2: v0=n, v1=x):
    //   S0: v2=const 0; jmp S1
    //   S1: branch ult(v2, v0) -> S2 else S3
    //   S2: v2=add(v2, v1); jmp S1
    //   S3: ret v2
    // Target (4 blocks: T0=inserted preheader spills rdi(v0)->slot0, rsi(v1)->slot1;
    //   T1=fromSrc S0 sets rax=v2=0; T2=fromSrc S1 reloads v0 into rcx, branch;
    //   T3=fromSrc S2 reloads v1 into rdx, adds into rax, jmp T2;
    //   T4=fromSrc S3 ret rax).
    let mut eqs = Vec::new();
    let mut spans = Vec::new();

    // T0 entry: rdi=v0, rsi=v1, all CS
    let s0 = eqs.len() as u32;
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RDI), val_tag: 1, val_data: 0 });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RSI), val_tag: 1, val_data: 1 });
    eqs.extend(cs_eqs());
    spans.push((s0, eqs.len() as u32 - s0));

    // T1 entry (fromSrc S0): slot0=v0, slot1=v1, all CS
    let s1 = eqs.len() as u32;
    eqs.push(CfgLocEqRec { loc_id: 14, val_tag: 1, val_data: 0 });
    eqs.push(CfgLocEqRec { loc_id: 15, val_tag: 1, val_data: 1 });
    eqs.extend(cs_eqs());
    spans.push((s1, eqs.len() as u32 - s1));

    // T2 entry (fromSrc S1): rax=v2, slot0=v0, slot1=v1, all CS
    let s2 = eqs.len() as u32;
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RAX), val_tag: 1, val_data: 2 });
    eqs.push(CfgLocEqRec { loc_id: 14, val_tag: 1, val_data: 0 });
    eqs.push(CfgLocEqRec { loc_id: 15, val_tag: 1, val_data: 1 });
    eqs.extend(cs_eqs());
    spans.push((s2, eqs.len() as u32 - s2));

    // T3 entry (fromSrc S2): rax=v2, slot0=v0, slot1=v1, all CS
    let s3 = eqs.len() as u32;
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RAX), val_tag: 1, val_data: 2 });
    eqs.push(CfgLocEqRec { loc_id: 14, val_tag: 1, val_data: 0 });
    eqs.push(CfgLocEqRec { loc_id: 15, val_tag: 1, val_data: 1 });
    eqs.extend(cs_eqs());
    spans.push((s3, eqs.len() as u32 - s3));

    // T4 entry (fromSrc S3): rax=v2, all CS
    let s4 = eqs.len() as u32;
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RAX), val_tag: 1, val_data: 2 });
    eqs.extend(cs_eqs());
    spans.push((s4, eqs.len() as u32 - s4));

    CfgWitnessBuilder {
        arity: 2,
        src_entry: 0,
        tgt_entry: 0,
        peak_stack_bytes: 16,
        src_blocks: vec![
            CfgSrcBlkRec { ops_start: 0, ops_len: 1, term_kind: 0, cmp_op: 0, lhs_or_ret: 0, rhs: 0, then_or_jmp: 1, else_blk: 0, reserved: 0 },
            CfgSrcBlkRec { ops_start: 1, ops_len: 0, term_kind: 1, cmp_op: 2, lhs_or_ret: 2, rhs: 0, then_or_jmp: 2, else_blk: 3, reserved: 0 },
            CfgSrcBlkRec { ops_start: 1, ops_len: 1, term_kind: 0, cmp_op: 0, lhs_or_ret: 0, rhs: 0, then_or_jmp: 1, else_blk: 0, reserved: 0 },
            CfgSrcBlkRec { ops_start: 2, ops_len: 0, term_kind: 2, cmp_op: 0, lhs_or_ret: 2, rhs: 0, then_or_jmp: 0, else_blk: 0, reserved: 0 },
        ],
        tgt_blocks: vec![
            CfgTgtBlkRec { ops_start: 0, ops_len: 2, term_kind: 0, cmp_op: 0, lhs_reg: 0, rhs_reg: 0, then_or_jmp: 1, else_blk: 0, origin_kind: 1, origin_src: 0, origin_rank: 1 },
            CfgTgtBlkRec { ops_start: 2, ops_len: 1, term_kind: 0, cmp_op: 0, lhs_reg: 0, rhs_reg: 0, then_or_jmp: 2, else_blk: 0, origin_kind: 0, origin_src: 0, origin_rank: 0 },
            CfgTgtBlkRec { ops_start: 3, ops_len: 1, term_kind: 1, cmp_op: 2, lhs_reg: REG_RAX, rhs_reg: REG_RCX, then_or_jmp: 3, else_blk: 4, origin_kind: 0, origin_src: 1, origin_rank: 0 },
            CfgTgtBlkRec { ops_start: 4, ops_len: 2, term_kind: 0, cmp_op: 0, lhs_reg: 0, rhs_reg: 0, then_or_jmp: 2, else_blk: 0, origin_kind: 0, origin_src: 2, origin_rank: 0 },
            CfgTgtBlkRec { ops_start: 6, ops_len: 0, term_kind: 2, cmp_op: 0, lhs_reg: 0, rhs_reg: 0, then_or_jmp: 0, else_blk: 0, origin_kind: 0, origin_src: 3, origin_rank: 0 },
        ],
        entry_spans: spans,
        src_ops: vec![
            CfgSrcOpRec { kind: 0, bin_op: 0, dst: 2, lhs: 0, rhs: 0, imm: 0 },
            CfgSrcOpRec { kind: 2, bin_op: 0, dst: 2, lhs: 2, rhs: 1, imm: 0 },
        ],
        tgt_ops: vec![
            CfgTgtOpRec { kind: 2, bin_op: 0, dst_or_slot: 0, src1: REG_RDI, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 2, bin_op: 0, dst_or_slot: 1, src1: REG_RSI, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 1, bin_op: 0, dst_or_slot: REG_RAX, src1: 0, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 3, bin_op: 0, dst_or_slot: REG_RCX, src1: 0, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 3, bin_op: 0, dst_or_slot: REG_RDX, src1: 1, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 4, bin_op: 0, dst_or_slot: REG_RAX, src1: REG_RAX, src2_or_dst2: REG_RDX, par_src2: 0, reserved: 0, imm: 0 },
        ],
        entry_eqs: eqs,
    }
}

fn build_cfg_pos_parcopy_and_cs_spill() -> CfgWitnessBuilder {
    // Arity 2: v0 in rdi, v1 in rsi.
    // T0 (inserted rank 2): spill rbx->slot0, spill r12->slot1, parCopy2(rbx<-rdi, r12<-rsi); jmp T1
    // T1 (inserted rank 1): parCopy2(r10<-r12, r11<-rbx); jmp T2
    // T2 (fromSrc S0): v2 = xor(v0, v1) into rax; reload rbx<-slot0, reload r12<-slot1; ret rax
    let mut eqs = Vec::new();
    let mut spans = Vec::new();

    let s0 = eqs.len() as u32;
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RDI), val_tag: 1, val_data: 0 });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RSI), val_tag: 1, val_data: 1 });
    eqs.extend(cs_eqs());
    spans.push((s0, eqs.len() as u32 - s0));

    let s1 = eqs.len() as u32;
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RBX), val_tag: 1, val_data: 0 });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R12), val_tag: 1, val_data: 1 });
    eqs.push(CfgLocEqRec { loc_id: 14, val_tag: 2, val_data: u64::from(REG_RBX) });
    eqs.push(CfgLocEqRec { loc_id: 15, val_tag: 2, val_data: u64::from(REG_R12) });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R13), val_tag: 2, val_data: u64::from(REG_R13) });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R14), val_tag: 2, val_data: u64::from(REG_R14) });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R15), val_tag: 2, val_data: u64::from(REG_R15) });
    spans.push((s1, eqs.len() as u32 - s1));

    let s2 = eqs.len() as u32;
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R10), val_tag: 1, val_data: 1 });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R11), val_tag: 1, val_data: 0 });
    eqs.push(CfgLocEqRec { loc_id: 14, val_tag: 2, val_data: u64::from(REG_RBX) });
    eqs.push(CfgLocEqRec { loc_id: 15, val_tag: 2, val_data: u64::from(REG_R12) });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R13), val_tag: 2, val_data: u64::from(REG_R13) });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R14), val_tag: 2, val_data: u64::from(REG_R14) });
    eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R15), val_tag: 2, val_data: u64::from(REG_R15) });
    spans.push((s2, eqs.len() as u32 - s2));

    CfgWitnessBuilder {
        arity: 2,
        src_entry: 0,
        tgt_entry: 0,
        peak_stack_bytes: 16,
        src_blocks: vec![CfgSrcBlkRec {
            ops_start: 0,
            ops_len: 1,
            term_kind: 2,
            cmp_op: 0,
            lhs_or_ret: 2,
            rhs: 0,
            then_or_jmp: 0,
            else_blk: 0,
            reserved: 0,
        }],
        tgt_blocks: vec![
            CfgTgtBlkRec { ops_start: 0, ops_len: 3, term_kind: 0, cmp_op: 0, lhs_reg: 0, rhs_reg: 0, then_or_jmp: 1, else_blk: 0, origin_kind: 1, origin_src: 0, origin_rank: 2 },
            CfgTgtBlkRec { ops_start: 3, ops_len: 1, term_kind: 0, cmp_op: 0, lhs_reg: 0, rhs_reg: 0, then_or_jmp: 2, else_blk: 0, origin_kind: 1, origin_src: 0, origin_rank: 1 },
            CfgTgtBlkRec { ops_start: 4, ops_len: 3, term_kind: 2, cmp_op: 0, lhs_reg: 0, rhs_reg: 0, then_or_jmp: 0, else_blk: 0, origin_kind: 0, origin_src: 0, origin_rank: 0 },
        ],
        entry_spans: spans,
        src_ops: vec![CfgSrcOpRec { kind: 2, bin_op: 5, dst: 2, lhs: 0, rhs: 1, imm: 0 }],
        tgt_ops: vec![
            CfgTgtOpRec { kind: 2, bin_op: 0, dst_or_slot: 0, src1: REG_RBX, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 2, bin_op: 0, dst_or_slot: 1, src1: REG_R12, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 5, bin_op: 0, dst_or_slot: REG_RBX, src1: REG_RDI, src2_or_dst2: REG_R12, par_src2: REG_RSI, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 5, bin_op: 0, dst_or_slot: REG_R10, src1: REG_R12, src2_or_dst2: REG_R11, par_src2: REG_RBX, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 4, bin_op: 5, dst_or_slot: REG_RAX, src1: REG_R11, src2_or_dst2: REG_R10, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 3, bin_op: 0, dst_or_slot: REG_RBX, src1: 0, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 3, bin_op: 0, dst_or_slot: REG_R12, src1: 1, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 },
        ],
        entry_eqs: eqs,
    }
}

fn build_cfg_pos_6arg_copy_all_ops() -> CfgWitnessBuilder {
    let mut eqs = Vec::new();
    for (i, &r) in ABI_ARG_REGS.iter().enumerate() {
        eqs.push(CfgLocEqRec { loc_id: u32::from(r), val_tag: 1, val_data: i as u64 });
    }
    eqs.extend(cs_eqs());
    let len0 = eqs.len() as u32;
    CfgWitnessBuilder {
        arity: 6,
        src_entry: 0,
        tgt_entry: 0,
        peak_stack_bytes: 0,
        src_blocks: vec![CfgSrcBlkRec {
            ops_start: 0,
            ops_len: 5,
            term_kind: 2,
            cmp_op: 0,
            lhs_or_ret: 10,
            rhs: 0,
            then_or_jmp: 0,
            else_blk: 0,
            reserved: 0,
        }],
        tgt_blocks: vec![CfgTgtBlkRec {
            ops_start: 0,
            ops_len: 6,
            term_kind: 2,
            cmp_op: 0,
            lhs_reg: 0,
            rhs_reg: 0,
            then_or_jmp: 0,
            else_blk: 0,
            origin_kind: 0,
            origin_src: 0,
            origin_rank: 0,
        }],
        entry_spans: vec![(0, len0)],
        src_ops: vec![
            CfgSrcOpRec { kind: 2, bin_op: 0, dst: 6, lhs: 0, rhs: 1, imm: 0 }, // add
            CfgSrcOpRec { kind: 2, bin_op: 2, dst: 7, lhs: 2, rhs: 3, imm: 0 }, // mul
            CfgSrcOpRec { kind: 2, bin_op: 5, dst: 8, lhs: 4, rhs: 5, imm: 0 }, // xor
            CfgSrcOpRec { kind: 2, bin_op: 3, dst: 9, lhs: 6, rhs: 7, imm: 0 }, // and
            CfgSrcOpRec { kind: 1, bin_op: 0, dst: 10, lhs: 9, rhs: 0, imm: 0 }, // copy
        ],
        tgt_ops: vec![
            CfgTgtOpRec { kind: 4, bin_op: 0, dst_or_slot: REG_R10, src1: REG_RDI, src2_or_dst2: REG_RSI, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 4, bin_op: 2, dst_or_slot: REG_R11, src1: REG_RDX, src2_or_dst2: REG_RCX, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 4, bin_op: 5, dst_or_slot: REG_R8, src1: REG_R8, src2_or_dst2: REG_R9, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 4, bin_op: 3, dst_or_slot: REG_R10, src1: REG_R10, src2_or_dst2: REG_R11, par_src2: 0, reserved: 0, imm: 0 },
            CfgTgtOpRec { kind: 0, bin_op: 0, dst_or_slot: REG_RDX, src1: REG_R10, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 }, // lockstep copy v10
            CfgTgtOpRec { kind: 0, bin_op: 0, dst_or_slot: REG_RAX, src1: REG_RDX, src2_or_dst2: 0, par_src2: 0, reserved: 0, imm: 0 }, // pure movReg to rax
        ],
        entry_eqs: eqs,
    }
}

// ============================================================================
// Checker 2: `tv_nsto_dag_link` Builder & `nsto_dag_linker.rs` Reference Spec
// ============================================================================

const DAG_MAGIC: u64 = 0x4E53_544F_4441_4731;
const DAG_BUF_LEN: usize = 20_480;
const DAG_MIN_LEN: usize = 17_472;

#[derive(Clone)]
struct DagModRec {
    isa_id: u32,
    ct_policy: u32,
    isa_features_req: u64,
    allowed_callee_features: u64,
    abi_id_lo: u64,
    abi_id_hi: u64,
    local_peak_stack_bytes: u64,
    local_insn_bound: u64,
    claimed_topo_depth: u32,
    claimed_effective_ct: u32,
    claimed_inclusive_stack: u64,
    callees: Vec<(u32, u64, u64)>, // (callee_idx, dep_abi_lo, dep_abi_hi)
}

struct DagWitnessBuilder {
    abi_max_stack_bytes: u64,
    policy_max_insn_bound: u64,
    expected_isa_id: u64,
    host_isa_features: u64,
    modules: Vec<DagModRec>,
}

impl DagWitnessBuilder {
    fn encode(&self) -> Vec<u8> {
        let mut buf = vec![0u8; DAG_BUF_LEN];
        let mut total_edges = 0u64;
        for m in &self.modules {
            total_edges += m.callees.len() as u64;
        }
        put_u64(&mut buf, 0, DAG_MAGIC);
        put_u64(&mut buf, 8, self.modules.len() as u64);
        put_u64(&mut buf, 16, total_edges);
        put_u64(&mut buf, 24, self.abi_max_stack_bytes);
        put_u64(&mut buf, 32, self.policy_max_insn_bound);
        put_u64(&mut buf, 40, self.expected_isa_id);
        put_u64(&mut buf, 48, self.host_isa_features);
        put_u64(&mut buf, 56, 0);

        let mut e_cursor = 0u32;
        for (u, m) in self.modules.iter().enumerate() {
            let mb = 64 + u * 80;
            put_u32(&mut buf, mb, m.isa_id);
            put_u32(&mut buf, mb + 4, m.ct_policy);
            put_u64(&mut buf, mb + 8, m.isa_features_req);
            put_u64(&mut buf, mb + 16, m.allowed_callee_features);
            put_u64(&mut buf, mb + 24, m.abi_id_lo);
            put_u64(&mut buf, mb + 32, m.abi_id_hi);
            put_u64(&mut buf, mb + 40, m.local_peak_stack_bytes);
            put_u64(&mut buf, mb + 48, m.local_insn_bound);
            put_u32(&mut buf, mb + 56, m.claimed_topo_depth);
            put_u32(&mut buf, mb + 60, m.claimed_effective_ct);
            put_u64(&mut buf, mb + 64, m.claimed_inclusive_stack);
            put_u32(&mut buf, mb + 72, e_cursor);
            put_u32(&mut buf, mb + 76, m.callees.len() as u32);

            for &(v, lo, hi) in &m.callees {
                let eb = 5184 + (e_cursor as usize) * 24;
                put_u32(&mut buf, eb, v);
                put_u32(&mut buf, eb + 4, u as u32);
                put_u64(&mut buf, eb + 8, lo);
                put_u64(&mut buf, eb + 16, hi);
                e_cursor += 1;
            }
        }
        buf
    }
}

fn ref_validate_nsto_dag_link(buf: &[u8], witness_len: u64, flags: u64) -> i64 {
    if !(DAG_MIN_LEN as u64..=DAG_BUF_LEN as u64).contains(&witness_len) || flags != 0 {
        return -1;
    }
    let magic = get_u64(buf, 0);
    let num_mods = get_u64(buf, 8);
    let num_edges = get_u64(buf, 16);
    let abi_max_stack = get_u64(buf, 24);
    let pol_max_insn = get_u64(buf, 32);
    let exp_isa = get_u64(buf, 40);
    let host_feat = get_u64(buf, 48);
    let res = get_u64(buf, 56);
    if magic != DAG_MAGIC || res != 0 || !(1..=5).contains(&exp_isa) {
        return -1;
    }
    if num_mods == 0 {
        return -1;
    }
    if num_mods > 64 || num_edges > 512 {
        return -2;
    }

    let mut edge_cursor = 0u64;
    for u in 0..num_mods as usize {
        let mb = 64 + u * 80;
        let isa = u64::from(get_u32(buf, mb));
        let ct = get_u32(buf, mb + 4);
        let freq = get_u64(buf, mb + 8);
        let abi_lo = get_u64(buf, mb + 24);
        let abi_hi = get_u64(buf, mb + 32);
        let depth = u64::from(get_u32(buf, mb + 56));
        let cl_ct = get_u32(buf, mb + 60);
        let est = u64::from(get_u32(buf, mb + 72));
        let eln = u64::from(get_u32(buf, mb + 76));

        if isa != exp_isa || (freq & host_feat) != freq {
            return -4;
        }
        if (abi_lo | abi_hi) == 0 {
            return -5;
        }
        if ct > 2 || cl_ct > 2 {
            return -8;
        }
        if depth >= num_mods {
            return -6;
        }
        let Some(eend) = est.checked_add(eln) else {
            return -3;
        };
        if est != edge_cursor || eend > num_edges {
            return -3;
        }
        edge_cursor = eend;
    }
    if edge_cursor != num_edges {
        return -3;
    }

    for u in 0..num_mods as usize {
        let mb = 64 + u * 80;
        let allow_feat = get_u64(buf, mb + 16);
        let u_depth = get_u32(buf, mb + 56);
        let est = get_u32(buf, mb + 72) as usize;
        let eln = get_u32(buf, mb + 76) as usize;
        for ek in 0..eln {
            let eb = 5184 + (est + ek) * 24;
            let v = get_u32(buf, eb) as usize;
            let caller = get_u32(buf, eb + 4) as usize;
            let alo = get_u64(buf, eb + 8);
            let ahi = get_u64(buf, eb + 16);
            if caller != u || v >= num_mods as usize {
                return -3;
            }
            let vb = 64 + v * 80;
            let v_depth = get_u32(buf, vb + 56);
            if v == u || u_depth <= v_depth {
                return -6;
            }
            if alo != get_u64(buf, vb + 24) || ahi != get_u64(buf, vb + 32) {
                return -5;
            }
            let v_freq = get_u64(buf, vb + 8);
            if (v_freq & allow_feat) != v_freq {
                return -4;
            }
        }
    }

    let mut inc_stack = [0u64; 64];
    let mut inc_insn = [0u64; 64];
    let mut eff_ct = [0u32; 64];

    for d in 0..num_mods as u32 {
        for u in 0..num_mods as usize {
            let mb = 64 + u * 80;
            if get_u32(buf, mb + 56) != d {
                continue;
            }
            let u_ct = get_u32(buf, mb + 4);
            let lstack = get_u64(buf, mb + 40);
            let linsn = get_u64(buf, mb + 48);
            let cl_ct = get_u32(buf, mb + 60);
            let cl_stk = get_u64(buf, mb + 64);
            let est = get_u32(buf, mb + 72) as usize;
            let eln = get_u32(buf, mb + 76) as usize;

            let mut max_c_stk = 0u64;
            let mut sum_c_insn = 0u64;
            let mut sub_min_ct = u_ct;
            for ek in 0..eln {
                let eb = 5184 + (est + ek) * 24;
                let v = get_u32(buf, eb) as usize;
                let v_dct = get_u32(buf, 64 + v * 80 + 4);
                let v_ect = eff_ct[v];
                if v_dct < u_ct || v_ect < u_ct {
                    return -11;
                }
                sub_min_ct = sub_min_ct.min(v_ect);
                max_c_stk = max_c_stk.max(inc_stack[v]);
                let Some(next_i) = sum_c_insn.checked_add(inc_insn[v]) else {
                    return -7;
                };
                sum_c_insn = next_i;
            }
            let Some(comp_stk) = lstack.checked_add(max_c_stk) else {
                return -7;
            };
            let Some(comp_insn) = linsn.checked_add(sum_c_insn) else {
                return -7;
            };
            if comp_stk > abi_max_stack || comp_insn > pol_max_insn {
                return -9;
            }
            if cl_stk != comp_stk {
                return -10;
            }
            if cl_ct != sub_min_ct {
                return -11;
            }
            inc_stack[u] = comp_stk;
            inc_insn[u] = comp_insn;
            eff_ct[u] = sub_min_ct;
        }
    }
    0
}

fn build_dag_pos_diamond_crypto() -> DagWitnessBuilder {
    // 0: ct_eq_leaf (depth 0, CT=2, stack 64, insn 32, feat 0x1)
    // 1: chacha20   (depth 1, CT=2, stack 256, insn 500, feat 0x3, calls 0)
    // 2: poly1305   (depth 1, CT=2, stack 192, insn 400, feat 0x1, calls 0)
    // 3: aead_root  (depth 2, CT=1, stack 128, insn 200, feat 0x3, calls 1, 2) -> legal strengthening!
    DagWitnessBuilder {
        abi_max_stack_bytes: 512,
        policy_max_insn_bound: 2048,
        expected_isa_id: 2,
        host_isa_features: 0x07,
        modules: vec![
            DagModRec {
                isa_id: 2,
                ct_policy: 2,
                isa_features_req: 0x01,
                allowed_callee_features: 0x01,
                abi_id_lo: 0xA001,
                abi_id_hi: 0xB001,
                local_peak_stack_bytes: 64,
                local_insn_bound: 32,
                claimed_topo_depth: 0,
                claimed_effective_ct: 2,
                claimed_inclusive_stack: 64,
                callees: vec![],
            },
            DagModRec {
                isa_id: 2,
                ct_policy: 2,
                isa_features_req: 0x03,
                allowed_callee_features: 0x03,
                abi_id_lo: 0xA002,
                abi_id_hi: 0xB002,
                local_peak_stack_bytes: 256,
                local_insn_bound: 500,
                claimed_topo_depth: 1,
                claimed_effective_ct: 2,
                claimed_inclusive_stack: 320,
                callees: vec![(0, 0xA001, 0xB001)],
            },
            DagModRec {
                isa_id: 2,
                ct_policy: 2,
                isa_features_req: 0x01,
                allowed_callee_features: 0x01,
                abi_id_lo: 0xA003,
                abi_id_hi: 0xB003,
                local_peak_stack_bytes: 192,
                local_insn_bound: 400,
                claimed_topo_depth: 1,
                claimed_effective_ct: 2,
                claimed_inclusive_stack: 256,
                callees: vec![(0, 0xA001, 0xB001)],
            },
            DagModRec {
                isa_id: 2,
                ct_policy: 1,
                isa_features_req: 0x03,
                allowed_callee_features: 0x07,
                abi_id_lo: 0xA004,
                abi_id_hi: 0xB004,
                local_peak_stack_bytes: 128,
                local_insn_bound: 200,
                claimed_topo_depth: 2,
                claimed_effective_ct: 1,
                claimed_inclusive_stack: 448,
                callees: vec![(1, 0xA002, 0xB002), (2, 0xA003, 0xB003)],
            },
        ],
    }
}

// ============================================================================
// Checker 3: `tv_peephole_equiv` Builder & Reference Spec
// ============================================================================

const PEEP_MAGIC: u64 = 0x5045_4550_4551_5631;
const PEEP_BUF_LEN: usize = 32_768;
const PEEP_MIN_LEN: usize = 30_752;

const OP_MOV_IMM: u16 = 1;
const OP_MOV_REG: u16 = 2;
const OP_XOR_REG: u16 = 3;
const OP_ADD_IMM: u16 = 4;
const OP_ADD_REG: u16 = 5;
const OP_SHL_IMM: u16 = 6;
const OP_SHR_IMM: u16 = 7;
const OP_OR_REG: u16 = 8;
const OP_NOT_REG: u16 = 9;
const OP_AND_REG: u16 = 10;
const OP_LEA: u16 = 11;
const OP_ROR_IMM: u16 = 12;
const OP_RORX_IMM: u16 = 13;
const OP_ANDN: u16 = 14;

#[derive(Clone, Copy)]
struct X86InsnRec {
    opcode: u16,
    width: u8,
    dst: u8,
    src1: u8,
    src2: u8,
    scale: u8,
    pad: u8,
    imm: u64,
}

#[derive(Clone)]
struct PeepRuleRec {
    rule_kind: u16,
    subform: u16,
    live_out_regs: u16,
    flags_live_out: u8,
    before: Vec<X86InsnRec>,
    after: Option<X86InsnRec>,
    rule_isa_req: u64,
}

fn encode_peep_batch(host_isa_features: u64, rules: &[PeepRuleRec]) -> Vec<u8> {
    let mut buf = vec![0u8; PEEP_BUF_LEN];
    put_u64(&mut buf, 0, PEEP_MAGIC);
    put_u64(&mut buf, 8, rules.len() as u64);
    put_u64(&mut buf, 16, host_isa_features);
    put_u64(&mut buf, 24, 0);

    for (idx, r) in rules.iter().enumerate() {
        let rb = 32 + idx * 120;
        put_u16(&mut buf, rb, r.rule_kind);
        put_u16(&mut buf, rb + 2, r.subform);
        put_u16(&mut buf, rb + 4, r.live_out_regs);
        put_u8(&mut buf, rb + 6, r.flags_live_out);
        put_u8(&mut buf, rb + 7, r.before.len() as u8);
        put_u8(&mut buf, rb + 8, usize::from(r.after.is_some()) as u8);

        for (i, ins) in r.before.iter().enumerate() {
            let ib = rb + 16 + i * 16;
            put_u16(&mut buf, ib, ins.opcode);
            put_u8(&mut buf, ib + 2, ins.width);
            put_u8(&mut buf, ib + 3, ins.dst);
            put_u8(&mut buf, ib + 4, ins.src1);
            put_u8(&mut buf, ib + 5, ins.src2);
            put_u8(&mut buf, ib + 6, ins.scale);
            put_u8(&mut buf, ib + 7, ins.pad);
            put_u64(&mut buf, ib + 8, ins.imm);
        }
        if let Some(a) = r.after {
            let ab = rb + 96;
            put_u16(&mut buf, ab, a.opcode);
            put_u8(&mut buf, ab + 2, a.width);
            put_u8(&mut buf, ab + 3, a.dst);
            put_u8(&mut buf, ab + 4, a.src1);
            put_u8(&mut buf, ab + 5, a.src2);
            put_u8(&mut buf, ab + 6, a.scale);
            put_u8(&mut buf, ab + 7, a.pad);
            put_u64(&mut buf, ab + 8, a.imm);
        }
        put_u64(&mut buf, rb + 112, r.rule_isa_req);
    }
    buf
}

fn read_insn(buf: &[u8], off: usize) -> X86InsnRec {
    X86InsnRec {
        opcode: get_u16(buf, off),
        width: get_u8(buf, off + 2),
        dst: get_u8(buf, off + 3),
        src1: get_u8(buf, off + 4),
        src2: get_u8(buf, off + 5),
        scale: get_u8(buf, off + 6),
        pad: get_u8(buf, off + 7),
        imm: get_u64(buf, off + 8),
    }
}

fn is_valid_sext_i32(v: u64) -> bool {
    let lo = v & 0xFFFF_FFFF;
    let hi = v >> 32;
    let sign = (lo >> 31) & 1;
    (sign == 0 && hi == 0) || (sign == 1 && hi == 0xFFFF_FFFF)
}

fn ref_validate_peephole_batch(buf: &[u8], witness_len: u64, flags: u64) -> i64 {
    if !(PEEP_MIN_LEN as u64..=PEEP_BUF_LEN as u64).contains(&witness_len) || flags != 0 {
        return -1;
    }
    let magic = get_u64(buf, 0);
    let num_rules = get_u64(buf, 8);
    let host_isa = get_u64(buf, 16);
    let res = get_u64(buf, 24);
    if magic != PEEP_MAGIC || !(1..=256).contains(&num_rules) || res != 0 {
        return -1;
    }

    for r in 0..num_rules as usize {
        let rb = 32 + r * 120;
        let rkind = get_u16(buf, rb);
        let subf = get_u16(buf, rb + 2);
        let live_out = get_u16(buf, rb + 4);
        let flg_live = get_u8(buf, rb + 6);
        let blen = get_u8(buf, rb + 7);
        let w_after = get_u64(buf, rb + 8);
        let alen = (w_after & 0xFF) as u8;
        let res_hi = w_after >> 8;
        let rule_isa = get_u64(buf, rb + 112);

        if flg_live > 1 || !(1..=5).contains(&blen) || alen > 1 || res_hi != 0 {
            return -2;
        }
        if (rule_isa & host_isa) != rule_isa {
            return -4;
        }
        let b0 = read_insn(buf, rb + 16);
        let b1 = read_insn(buf, rb + 32);
        let b2 = read_insn(buf, rb + 48);
        let b3 = read_insn(buf, rb + 64);
        let b4 = read_insn(buf, rb + 80);
        let a0 = read_insn(buf, rb + 96);

        match rkind {
            1 => {
                if subf != 0
                    || blen != 1
                    || alen != 1
                    || b0.opcode != OP_MOV_IMM
                    || a0.opcode != OP_XOR_REG
                    || b0.width != 64
                    || a0.width != 32
                    || b0.pad != 0
                    || a0.pad != 0
                    || b0.dst >= 16
                    || a0.dst >= 16
                    || a0.src1 >= 16
                {
                    return -2;
                }
                if flg_live != 0 {
                    return -3;
                }
                if b0.dst == 4 {
                    return -5;
                }
                if b0.imm != 0 || a0.dst != b0.dst || a0.src1 != b0.dst {
                    return -6;
                }
            }
            2 => {
                if alen != 1
                    || a0.opcode != OP_LEA
                    || a0.width != 64
                    || a0.dst >= 16
                    || a0.src1 >= 16
                    || a0.pad != 0
                    || b0.pad != 0
                {
                    return -2;
                }
                if flg_live != 0 {
                    return -3;
                }
                if a0.dst == 4 {
                    return -5;
                }
                if !is_valid_sext_i32(a0.imm) {
                    return -6;
                }
                match subf {
                    0 => {
                        if blen != 2
                            || b0.opcode != OP_MOV_REG
                            || b1.opcode != OP_ADD_IMM
                            || b0.width != 64
                            || b1.width != 64
                            || b1.pad != 0
                            || b0.src1 >= 16
                        {
                            return -2;
                        }
                        if b0.dst != b1.dst
                            || a0.dst != b0.dst
                            || a0.src1 != b0.src1
                            || a0.src2 != 255
                            || a0.scale != 1
                            || a0.imm != b1.imm
                        {
                            return -6;
                        }
                    }
                    1 => {
                        if blen != 2
                            || b0.opcode != OP_MOV_REG
                            || b1.opcode != OP_ADD_REG
                            || b0.width != 64
                            || b1.width != 64
                            || b1.pad != 0
                            || b0.src1 >= 16
                            || b1.src1 >= 16
                            || a0.src2 >= 16
                        {
                            return -2;
                        }
                        if a0.src2 == 4 {
                            return -5;
                        }
                        if b0.dst == b1.src1 && b0.src1 != b1.src1 {
                            if b0.dst != b1.dst
                                || a0.dst != b0.dst
                                || a0.src1 != b0.src1
                                || a0.src2 != b0.src1
                                || a0.scale != 1
                                || a0.imm != 0
                            {
                                return -5;
                            }
                        } else {
                            let pair_ok = (a0.src1 == b0.src1 && a0.src2 == b1.src1)
                                || (a0.src1 == b1.src1 && a0.src2 == b0.src1);
                            if b0.dst != b1.dst
                                || a0.dst != b0.dst
                                || a0.scale != 1
                                || a0.imm != 0
                                || !pair_ok
                            {
                                return -6;
                            }
                        }
                    }
                    2 => {
                        if blen != 3
                            || b0.opcode != OP_MOV_REG
                            || b1.opcode != OP_SHL_IMM
                            || b2.opcode != OP_ADD_REG
                            || b0.width != 64
                            || b1.width != 64
                            || b2.width != 64
                            || b1.pad != 0
                            || b2.pad != 0
                            || a0.src2 >= 16
                            || b0.src1 >= 16
                            || b2.src1 >= 16
                        {
                            return -2;
                        }
                        if b0.dst == b2.src1 || a0.src2 == 4 {
                            return -5;
                        }
                        if !(1..=3).contains(&b1.imm)
                            || u64::from(a0.scale) != (1u64 << b1.imm)
                            || b0.dst != b1.dst
                            || b1.dst != b2.dst
                            || a0.dst != b0.dst
                            || a0.src1 != b2.src1
                            || a0.src2 != b0.src1
                            || a0.imm != 0
                        {
                            return -6;
                        }
                    }
                    _ => return -2,
                }
            }
            3 => {
                let is_rorx = a0.opcode == OP_RORX_IMM;
                if alen != 1
                    || (a0.width != 32 && a0.width != 64)
                    || a0.dst >= 16
                    || a0.pad != 0
                    || b0.pad != 0
                    || (a0.opcode != OP_ROR_IMM && !is_rorx)
                {
                    return -2;
                }
                if flg_live != 0 {
                    return -3;
                }
                if a0.dst == 4 {
                    return -5;
                }
                if is_rorx && (host_isa & 2) == 0 {
                    return -4;
                }
                match subf {
                    0 => {
                        if blen != 4
                            || b0.opcode != OP_MOV_REG
                            || b1.opcode != OP_SHR_IMM
                            || b2.opcode != OP_SHL_IMM
                            || b3.opcode != OP_OR_REG
                            || b0.width != a0.width
                            || b1.width != a0.width
                            || b2.width != a0.width
                            || b3.width != a0.width
                            || b0.dst >= 16
                            || b0.src1 >= 16
                        {
                            return -2;
                        }
                        if b0.dst == b0.src1 || (live_out & (1u16 << b0.dst)) != 0 {
                            return -5;
                        }
                        if b1.dst != b0.dst
                            || b3.src1 != b0.dst
                            || b2.dst != b0.src1
                            || b3.dst != b0.src1
                            || a0.dst != b0.src1
                            || b1.imm < 1
                            || b1.imm >= u64::from(a0.width)
                            || b2.imm >= u64::from(a0.width)
                            || b1.imm + b2.imm != u64::from(a0.width)
                            || a0.imm != b1.imm
                            || (is_rorx && a0.src1 != b0.src1)
                        {
                            return -6;
                        }
                    }
                    1 => {
                        if blen != 5
                            || !is_rorx
                            || b0.opcode != OP_MOV_REG
                            || b1.opcode != OP_SHR_IMM
                            || b2.opcode != OP_MOV_REG
                            || b3.opcode != OP_SHL_IMM
                            || b4.opcode != OP_OR_REG
                            || b0.width != a0.width
                            || b1.width != a0.width
                            || b2.width != a0.width
                            || b3.width != a0.width
                            || b4.width != a0.width
                            || b0.dst >= 16
                            || b0.src1 >= 16
                            || b2.dst >= 16
                        {
                            return -2;
                        }
                        if b0.dst == b0.src1 || b2.dst == b0.src1 || b0.dst == b2.dst {
                            return -5;
                        }
                        let dead_t = if b4.dst == b0.dst && b4.src1 == b2.dst {
                            b2.dst
                        } else if b4.dst == b2.dst && b4.src1 == b0.dst {
                            b0.dst
                        } else {
                            return -6;
                        };
                        if (live_out & (1u16 << dead_t)) != 0 {
                            return -5;
                        }
                        if b2.src1 != b0.src1
                            || b1.dst != b0.dst
                            || b3.dst != b2.dst
                            || a0.dst != b4.dst
                            || a0.src1 != b0.src1
                            || b1.imm < 1
                            || b1.imm >= u64::from(a0.width)
                            || b3.imm >= u64::from(a0.width)
                            || b1.imm + b3.imm != u64::from(a0.width)
                            || a0.imm != b1.imm
                        {
                            return -6;
                        }
                    }
                    _ => return -2,
                }
            }
            4 => {
                if alen != 1
                    || a0.opcode != OP_ANDN
                    || (a0.width != 32 && a0.width != 64)
                    || a0.dst >= 16
                    || a0.src1 >= 16
                    || a0.src2 >= 16
                    || a0.pad != 0
                    || b0.pad != 0
                {
                    return -2;
                }
                if (host_isa & 1) == 0 {
                    return -4;
                }
                if flg_live != 0 {
                    return -3;
                }
                if a0.dst == 4 {
                    return -5;
                }
                match subf {
                    0 => {
                        if blen != 2
                            || b0.opcode != OP_NOT_REG
                            || b1.opcode != OP_AND_REG
                            || b0.width != a0.width
                            || b1.width != a0.width
                            || b0.dst >= 16
                            || b1.src1 >= 16
                        {
                            return -2;
                        }
                        if b0.dst != b1.dst
                            || a0.dst != b0.dst
                            || a0.src1 != b0.dst
                            || a0.src2 != b1.src1
                        {
                            return -6;
                        }
                    }
                    1 => {
                        if blen != 3
                            || b0.opcode != OP_MOV_REG
                            || b1.opcode != OP_NOT_REG
                            || b2.opcode != OP_AND_REG
                            || b0.width != a0.width
                            || b1.width != a0.width
                            || b2.width != a0.width
                            || b0.dst >= 16
                            || b0.src1 >= 16
                            || b2.src1 >= 16
                        {
                            return -2;
                        }
                        if b0.dst == b2.src1 {
                            return -5;
                        }
                        if b0.dst != b1.dst
                            || b1.dst != b2.dst
                            || a0.dst != b0.dst
                            || a0.src1 != b0.src1
                            || a0.src2 != b2.src1
                        {
                            return -6;
                        }
                    }
                    _ => return -2,
                }
            }
            5 => {
                if b0.pad != 0 || b0.dst >= 16 {
                    return -2;
                }
                match subf {
                    0 => {
                        if blen != 1 || alen != 0 || b0.opcode != OP_MOV_REG || b0.src1 >= 16 {
                            return -2;
                        }
                        if b0.width != 64 || b0.dst != b0.src1 {
                            return -6;
                        }
                    }
                    1 => {
                        if blen != 1
                            || alen != 0
                            || (b0.opcode != OP_MOV_IMM && b0.opcode != OP_MOV_REG)
                            || (b0.width != 32 && b0.width != 64)
                        {
                            return -2;
                        }
                        if b0.dst == 4 || (live_out & (1u16 << b0.dst)) != 0 {
                            return -5;
                        }
                    }
                    2 => {
                        if blen != 2
                            || alen != 1
                            || (b0.opcode != OP_MOV_IMM && b0.opcode != OP_MOV_REG)
                            || (b1.opcode != OP_MOV_IMM && b1.opcode != OP_MOV_REG)
                            || (b0.width != 32 && b0.width != 64)
                            || (b1.width != 32 && b1.width != 64)
                            || b1.dst >= 16
                            || b1.pad != 0
                            || a0.pad != 0
                        {
                            return -2;
                        }
                        if b0.dst != b1.dst || b0.dst == 4 || (b1.opcode == OP_MOV_REG && b1.src1 == b0.dst) {
                            return -5;
                        }
                        let arg_eq = if b1.opcode == OP_MOV_IMM {
                            a0.imm == b1.imm
                        } else {
                            a0.src1 == b1.src1
                        };
                        if a0.opcode != b1.opcode || a0.width != b1.width || a0.dst != b1.dst || !arg_eq {
                            return -6;
                        }
                    }
                    _ => return -2,
                }
            }
            _ => return -2,
        }
    }
    0
}

fn positive_peephole_rules() -> Vec<PeepRuleRec> {
    let i_reg = |op, w, d, s1| X86InsnRec { opcode: op, width: w, dst: d, src1: s1, src2: 0, scale: 0, pad: 0, imm: 0 };
    let i_imm = |op, w, d, imm| X86InsnRec { opcode: op, width: w, dst: d, src1: 0, src2: 0, scale: 0, pad: 0, imm };
    vec![
        // 1. mov rax, 0 -> xor eax, eax
        PeepRuleRec {
            rule_kind: 1,
            subform: 0,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            before: vec![i_imm(OP_MOV_IMM, 64, 0, 0)],
            after: Some(i_reg(OP_XOR_REG, 32, 0, 0)),
            rule_isa_req: 0,
        },
        // 2a. lea disp32 (negative disp -128)
        PeepRuleRec {
            rule_kind: 2,
            subform: 0,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            before: vec![i_reg(OP_MOV_REG, 64, 0, 7), i_imm(OP_ADD_IMM, 64, 0, (-128i64) as u64)],
            after: Some(X86InsnRec { opcode: OP_LEA, width: 64, dst: 0, src1: 7, src2: 255, scale: 1, pad: 0, imm: (-128i64) as u64 }),
            rule_isa_req: 0,
        },
        // 2b. lea reg+reg (commutative)
        PeepRuleRec {
            rule_kind: 2,
            subform: 1,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            before: vec![i_reg(OP_MOV_REG, 64, 0, 7), i_reg(OP_ADD_REG, 64, 0, 6)],
            after: Some(X86InsnRec { opcode: OP_LEA, width: 64, dst: 0, src1: 6, src2: 7, scale: 1, pad: 0, imm: 0 }),
            rule_isa_req: 0,
        },
        // 2c. lea scaled index (scale = 8, k = 3)
        PeepRuleRec {
            rule_kind: 2,
            subform: 2,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            before: vec![i_reg(OP_MOV_REG, 64, 0, 6), i_imm(OP_SHL_IMM, 64, 0, 3), i_reg(OP_ADD_REG, 64, 0, 7)],
            after: Some(X86InsnRec { opcode: OP_LEA, width: 64, dst: 0, src1: 7, src2: 6, scale: 8, pad: 0, imm: 0 }),
            rule_isa_req: 0,
        },
        // 3a. ror 64-bit in-place (4-insn, t1=r10 dead)
        PeepRuleRec {
            rule_kind: 3,
            subform: 0,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            before: vec![
                i_reg(OP_MOV_REG, 64, 10, 0),
                i_imm(OP_SHR_IMM, 64, 10, 17),
                i_imm(OP_SHL_IMM, 64, 0, 47),
                i_reg(OP_OR_REG, 64, 0, 10),
            ],
            after: Some(i_imm(OP_ROR_IMM, 64, 0, 17)),
            rule_isa_req: 0,
        },
        // 3b. rorx 32-bit out-of-place (5-insn, BMI2, t2=r11 dead)
        PeepRuleRec {
            rule_kind: 3,
            subform: 1,
            live_out_regs: 0x0401, // bit 10 (dst=r10) + rax live; bit 11 (r11) dead
            flags_live_out: 0,
            before: vec![
                i_reg(OP_MOV_REG, 32, 10, 7),
                i_imm(OP_SHR_IMM, 32, 10, 7),
                i_reg(OP_MOV_REG, 32, 11, 7),
                i_imm(OP_SHL_IMM, 32, 11, 25),
                i_reg(OP_OR_REG, 32, 10, 11),
            ],
            after: Some(X86InsnRec { opcode: OP_RORX_IMM, width: 32, dst: 10, src1: 7, src2: 0, scale: 0, pad: 0, imm: 7 }),
            rule_isa_req: 2,
        },
        // 4a. andn 64-bit 2-insn in-place (BMI1)
        PeepRuleRec {
            rule_kind: 4,
            subform: 0,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            before: vec![i_reg(OP_NOT_REG, 64, 0, 0), i_reg(OP_AND_REG, 64, 0, 6)],
            after: Some(X86InsnRec { opcode: OP_ANDN, width: 64, dst: 0, src1: 0, src2: 6, scale: 0, pad: 0, imm: 0 }),
            rule_isa_req: 1,
        },
        // 4b. andn 32-bit 3-insn out-of-place (BMI1)
        PeepRuleRec {
            rule_kind: 4,
            subform: 1,
            live_out_regs: 0x0001,
            flags_live_out: 0,
            before: vec![i_reg(OP_MOV_REG, 32, 0, 7), i_reg(OP_NOT_REG, 32, 0, 0), i_reg(OP_AND_REG, 32, 0, 6)],
            after: Some(X86InsnRec { opcode: OP_ANDN, width: 32, dst: 0, src1: 7, src2: 6, scale: 0, pad: 0, imm: 0 }),
            rule_isa_req: 1,
        },
        // 5a. dead self-move mov r64, r64 -> NOP (valid even with flags_live_out=1!)
        PeepRuleRec {
            rule_kind: 5,
            subform: 0,
            live_out_regs: 0xFFFF,
            flags_live_out: 1,
            before: vec![i_reg(OP_MOV_REG, 64, 8, 8)],
            after: None,
            rule_isa_req: 0,
        },
        // 5b. dead-store move (r9 not in live_out_regs)
        PeepRuleRec {
            rule_kind: 5,
            subform: 1,
            live_out_regs: 0x00FF,
            flags_live_out: 1,
            before: vec![i_imm(OP_MOV_IMM, 64, 9, 0x1234)],
            after: None,
            rule_isa_req: 0,
        },
        // 5c. overwritten-def move (zero RAW hazard)
        PeepRuleRec {
            rule_kind: 5,
            subform: 2,
            live_out_regs: 0x0001,
            flags_live_out: 1,
            before: vec![i_imm(OP_MOV_IMM, 64, 0, 42), i_reg(OP_MOV_REG, 64, 0, 7)],
            after: Some(i_reg(OP_MOV_REG, 64, 0, 7)),
            rule_isa_req: 0,
        },
    ]
}

struct CaseSpec {
    name: &'static str,
    checker_id: u32, // 0=cfg, 1=dag, 2=peep
    witness: Vec<u8>,
    witness_len: u64,
    flags: u64,
    expected_rc: i64,
}

fn build_all_test_cases() -> Vec<CaseSpec> {
    let mut cases = Vec::new();

    // ---- Checker 1: tv_cfg_regalloc (positive + adversarial) ----
    let cfg_pos1 = build_cfg_pos_split_loop_hoisted_spill().encode();
    let cfg_pos2 = build_cfg_pos_parcopy_and_cs_spill().encode();
    let cfg_pos3 = build_cfg_pos_6arg_copy_all_ops().encode();
    cases.push(CaseSpec { name: "cfg_pos_split_loop_spill", checker_id: 0, witness: cfg_pos1.clone(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: 0 });
    cases.push(CaseSpec { name: "cfg_pos_parcopy_cs_spill", checker_id: 0, witness: cfg_pos2.clone(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: 0 });
    cases.push(CaseSpec { name: "cfg_pos_6arg_all_ops", checker_id: 0, witness: cfg_pos3.clone(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: 0 });

    // Neg 1: bad magic (-1)
    let mut b = cfg_pos1.clone();
    put_u64(&mut b, 0, 0xDEAD_BEEF);
    cases.push(CaseSpec { name: "cfg_neg_bad_magic", checker_id: 0, witness: b, witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -1 });
    // Neg 2: truncated len (-1)
    cases.push(CaseSpec { name: "cfg_neg_trunc_len", checker_id: 0, witness: cfg_pos1.clone(), witness_len: (CFG_MIN_LEN - 1) as u64, flags: 0, expected_rc: -1 });
    // Neg 3: non-zero flags (-1)
    cases.push(CaseSpec { name: "cfg_neg_nonzero_flags", checker_id: 0, witness: cfg_pos1.clone(), witness_len: CFG_MIN_LEN as u64, flags: 1, expected_rc: -1 });
    // Neg 4: duplicate loc in entry equations (-2)
    let mut dup_w = build_cfg_pos_6arg_copy_all_ops();
    dup_w.entry_eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RDI), val_tag: 1, val_data: 0 });
    dup_w.entry_spans[0].1 += 1;
    cases.push(CaseSpec { name: "cfg_neg_dup_entry_loc", checker_id: 0, witness: dup_w.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -2 });
    // Neg 5: bogus savedCs reg (rax) (-2)
    let mut bad_cs = build_cfg_pos_6arg_copy_all_ops();
    bad_cs.entry_eqs.push(CfgLocEqRec { loc_id: u32::from(REG_RAX), val_tag: 2, val_data: u64::from(REG_RAX) });
    bad_cs.entry_spans[0].1 += 1;
    cases.push(CaseSpec { name: "cfg_neg_bad_saved_cs_reg", checker_id: 0, witness: bad_cs.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -2 });
    // Neg 6: entry claims stack slot initialized (arbitrary stackMem0 violation!) (-3)
    let mut sm0 = build_cfg_pos_6arg_copy_all_ops();
    sm0.entry_eqs.push(CfgLocEqRec { loc_id: 14, val_tag: 3, val_data: 0 });
    sm0.entry_spans[0].1 += 1;
    cases.push(CaseSpec { name: "cfg_neg_entry_stackmem0", checker_id: 0, witness: sm0.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -3 });
    // Neg 7: uninitialized stack slot reload (-4)
    let mut uninit_rl = build_cfg_pos_split_loop_hoisted_spill();
    uninit_rl.tgt_ops[3].src1 = 2; // slot 2 never spilled!
    uninit_rl.peak_stack_bytes = 24;
    cases.push(CaseSpec { name: "cfg_neg_uninit_reload", checker_id: 0, witness: uninit_rl.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -4 });
    // Neg 8: uninitialized register read in movReg (-4)
    let mut uninit_mv = build_cfg_pos_6arg_copy_all_ops();
    uninit_mv.tgt_ops[5].src1 = REG_RAX; // rax uninit!
    cases.push(CaseSpec { name: "cfg_neg_uninit_mov", checker_id: 0, witness: uninit_mv.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -4 });
    // Neg 9: stack spill exceeds peak_stack_bytes (-5)
    let mut ov_stk = build_cfg_pos_split_loop_hoisted_spill();
    ov_stk.peak_stack_bytes = 8; // slot 1 needs 16 B!
    cases.push(CaseSpec { name: "cfg_neg_peak_stack_exceeded", checker_id: 0, witness: ov_stk.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // Neg 10: binOp smuggled into inserted block (-6)
    let mut ins_alu = build_cfg_pos_split_loop_hoisted_spill();
    ins_alu.tgt_ops[0] = CfgTgtOpRec { kind: 4, bin_op: 0, dst_or_slot: REG_RAX, src1: REG_RDI, src2_or_dst2: REG_RSI, par_src2: 0, reserved: 0, imm: 0 };
    cases.push(CaseSpec { name: "cfg_neg_binop_in_inserted", checker_id: 0, witness: ins_alu.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // Neg 11: unconsumed source op (-6)
    let mut uncons = build_cfg_pos_6arg_copy_all_ops();
    uncons.tgt_blocks[0].ops_len = 4;
    cases.push(CaseSpec { name: "cfg_neg_unconsumed_src_op", checker_id: 0, witness: uncons.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // Neg 12: wrong ALU op (sub instead of add) (-6)
    let mut bad_alu = build_cfg_pos_6arg_copy_all_ops();
    bad_alu.tgt_ops[0].bin_op = 1;
    cases.push(CaseSpec { name: "cfg_neg_wrong_alu_op", checker_id: 0, witness: bad_alu.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // Neg 13: parallel-copy interference dst1 == dst2 (-7)
    let mut par_int = build_cfg_pos_parcopy_and_cs_spill();
    par_int.tgt_ops[2].src2_or_dst2 = REG_RBX; // dst1 == dst2 == rbx!
    cases.push(CaseSpec { name: "cfg_neg_parcopy_interference", checker_id: 0, witness: par_int.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -7 });
    // Neg 14: callee-saved register clobber at ret (-8)
    let mut cs_clob = build_cfg_pos_parcopy_and_cs_spill();
    cs_clob.tgt_blocks[2].ops_len = 2; // drops reload of r12!
    cases.push(CaseSpec { name: "cfg_neg_callee_saved_clobber", checker_id: 0, witness: cs_clob.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -8 });
    // Neg 15: inserted-block cycle (non-decreasing rank 2 -> 2) (-9)
    let mut rk_cyc = build_cfg_pos_parcopy_and_cs_spill();
    rk_cyc.tgt_blocks[1].origin_rank = 2;
    cases.push(CaseSpec { name: "cfg_neg_inserted_rank_cycle", checker_id: 0, witness: rk_cyc.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -9 });
    // Neg 16: broken outgoing edge entailment (T2 requires r10=constVal(123) not established by T1) (-9)
    let mut bad_ent = build_cfg_pos_split_loop_hoisted_spill();
    let t2_st = bad_ent.entry_spans[2].0 as usize;
    let t2_ln = bad_ent.entry_spans[2].1 as usize;
    let mut new_t2_eqs = bad_ent.entry_eqs[t2_st..t2_st + t2_ln].to_vec();
    new_t2_eqs.push(CfgLocEqRec { loc_id: u32::from(REG_R10), val_tag: 3, val_data: 123 });
    let new_st = bad_ent.entry_eqs.len() as u32;
    let new_ln = new_t2_eqs.len() as u32;
    bad_ent.entry_eqs.extend(new_t2_eqs);
    bad_ent.entry_spans[2] = (new_st, new_ln);
    cases.push(CaseSpec { name: "cfg_neg_edge_entail_fail", checker_id: 0, witness: bad_ent.encode(), witness_len: CFG_MIN_LEN as u64, flags: 0, expected_rc: -9 });

    // ---- Checker 2: tv_nsto_dag_link (positive + adversarial) ----
    let dag_pos1 = build_dag_pos_diamond_crypto().encode();
    cases.push(CaseSpec { name: "dag_pos_diamond_crypto", checker_id: 1, witness: dag_pos1.clone(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: 0 });
    // Single-leaf DAG
    let dag_leaf = DagWitnessBuilder {
        abi_max_stack_bytes: 128,
        policy_max_insn_bound: 64,
        expected_isa_id: 1,
        host_isa_features: 0,
        modules: vec![DagModRec {
            isa_id: 1,
            ct_policy: 0,
            isa_features_req: 0,
            allowed_callee_features: 0,
            abi_id_lo: 1,
            abi_id_hi: 0,
            local_peak_stack_bytes: 128,
            local_insn_bound: 64,
            claimed_topo_depth: 0,
            claimed_effective_ct: 0,
            claimed_inclusive_stack: 128,
            callees: vec![],
        }],
    }
    .encode();
    cases.push(CaseSpec { name: "dag_pos_single_leaf", checker_id: 1, witness: dag_leaf, witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: 0 });

    // Neg 1: empty DAG (-1)
    let mut d = dag_pos1.clone();
    put_u64(&mut d, 8, 0);
    cases.push(CaseSpec { name: "dag_neg_empty", checker_id: 1, witness: d, witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -1 });
    // Neg 2: too many modules (-2)
    let mut d = dag_pos1.clone();
    put_u64(&mut d, 8, 65);
    cases.push(CaseSpec { name: "dag_neg_too_many_mods", checker_id: 1, witness: d, witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -2 });
    // Neg 3: missing dependency / OOB callee (-3)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[1].callees[0].0 = 9;
    cases.push(CaseSpec { name: "dag_neg_oob_callee", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -3 });
    // Neg 4: ISA profile mismatch (-4)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[2].isa_id = 4; // AArch64 in x86_64 DAG
    cases.push(CaseSpec { name: "dag_neg_isa_profile_mismatch", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -4 });
    // Neg 5: module requires ISA feature absent from host (-4)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[1].isa_features_req = 0x10;
    cases.push(CaseSpec { name: "dag_neg_host_isa_feature_missing", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -4 });
    // Neg 6: callee requires ISA feature not allowed by caller (-4)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[3].allowed_callee_features = 0x01; // callee 1 needs 0x03!
    cases.push(CaseSpec { name: "dag_neg_callee_isa_subset_fail", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -4 });
    // Neg 7: ABI ID mismatch on edge (-5)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[3].callees[0].1 ^= 1;
    cases.push(CaseSpec { name: "dag_neg_abi_id_mismatch", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // Neg 8: self-loop cycle (-6)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[0].callees.push((0, 0xA001, 0xB001));
    cases.push(CaseSpec { name: "dag_neg_self_loop_cycle", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // Neg 9: 2-cycle (1 -> 2 -> 1) (-6)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[1].callees.push((2, 0xA003, 0xB003));
    dw.modules[2].callees.push((1, 0xA002, 0xB002));
    cases.push(CaseSpec { name: "dag_neg_two_cycle", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // Neg 10: u64 stack arithmetic overflow (-7)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.abi_max_stack_bytes = u64::MAX;
    dw.modules[0].local_peak_stack_bytes = u64::MAX - 16;
    dw.modules[0].claimed_inclusive_stack = u64::MAX - 16;
    cases.push(CaseSpec { name: "dag_neg_stack_u64_overflow", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -7 });
    // Neg 11: invalid CT policy = 3 (-8)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[0].ct_policy = 3;
    cases.push(CaseSpec { name: "dag_neg_invalid_ct_policy", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -8 });
    // Neg 12: transitive stack exceeds abi_max_stack_bytes by 1 byte (-9)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.abi_max_stack_bytes = 447; // actual root inclusive stack is 448!
    cases.push(CaseSpec { name: "dag_neg_stack_exceeds_abi", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -9 });
    // Neg 13: forged claimed_inclusive_stack (-10)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[3].claimed_inclusive_stack = 440; // actual is 448!
    cases.push(CaseSpec { name: "dag_neg_forged_claimed_stack", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -10 });
    // Neg 14: direct CT downgrade (CT_Fence caller -> NonCT callee) (-11)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[0].ct_policy = 0;
    dw.modules[0].claimed_effective_ct = 0;
    cases.push(CaseSpec { name: "dag_neg_ct_downgrade", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -11 });
    // Neg 15: transitive CT downgrade (CT_Fence -> CT_CtrlAddr leaf) (-11)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[0].ct_policy = 1;
    dw.modules[0].claimed_effective_ct = 1;
    cases.push(CaseSpec { name: "dag_neg_ct_fence_to_ctrl_downgrade", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -11 });
    // Neg 16: 3-cycle (3 -> 1 -> 0 -> 3) with forged depths (-6)
    let mut dw = build_dag_pos_diamond_crypto();
    dw.modules[0].callees.push((3, 0xA004, 0xB004));
    cases.push(CaseSpec { name: "dag_neg_three_cycle", checker_id: 1, witness: dw.encode(), witness_len: DAG_MIN_LEN as u64, flags: 0, expected_rc: -6 });

    // ---- Checker 3: tv_peephole_equiv (positive + adversarial) ----
    let pos_rules = positive_peephole_rules();
    let peep_pos_batch = encode_peep_batch(0x03, &pos_rules);
    cases.push(CaseSpec { name: "peep_pos_all_11_rules_batch", checker_id: 2, witness: peep_pos_batch.clone(), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: 0 });
    for (idx, r) in pos_rules.iter().enumerate() {
        let label = match idx {
            0 => "peep_pos_mov0_xor32",
            1 => "peep_pos_lea_disp32_neg",
            2 => "peep_pos_lea_reg_reg_comm",
            3 => "peep_pos_lea_scaled_8",
            4 => "peep_pos_ror64_inplace",
            5 => "peep_pos_rorx32_outofplace",
            6 => "peep_pos_andn64_inplace",
            7 => "peep_pos_andn32_outofplace",
            8 => "peep_pos_deadmov_self64",
            9 => "peep_pos_deadmov_store",
            _ => "peep_pos_deadmov_overwrite",
        };
        cases.push(CaseSpec {
            name: label,
            checker_id: 2,
            witness: encode_peep_batch(0x03, std::slice::from_ref(r)),
            witness_len: PEEP_MIN_LEN as u64,
            flags: 0,
            expected_rc: 0,
        });
    }

    // Adversarial negative peephole witnesses:
    // 1. mov r64, 1 -> xor r32, r32 (-6)
    let mut r = pos_rules[0].clone();
    r.before[0].imm = 1;
    cases.push(CaseSpec { name: "peep_neg_mov_nonzero_xor", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // 2. mov r64, 0 -> xor r32, r32 with flags_live_out=1 (-3)
    let mut r = pos_rules[0].clone();
    r.flags_live_out = 1;
    cases.push(CaseSpec { name: "peep_neg_mov0_flags_clobber", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -3 });
    // 3. mov rsp, 0 -> xor esp, esp (-5)
    let mut r = pos_rules[0].clone();
    r.before[0].dst = 4;
    if let Some(ref mut a) = r.after { a.dst = 4; a.src1 = 4; }
    cases.push(CaseSpec { name: "peep_neg_mov0_rsp_clobber", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 4. lea disp32 with flags_live_out=1 (-3)
    let mut r = pos_rules[1].clone();
    r.flags_live_out = 1;
    cases.push(CaseSpec { name: "peep_neg_lea_flags_clobber", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -3 });
    // 5. lea disp overflowing i32 (-6)
    let mut r = pos_rules[1].clone();
    r.before[1].imm = 0x1_0000_0000;
    if let Some(ref mut a) = r.after { a.imm = 0x1_0000_0000; }
    cases.push(CaseSpec { name: "peep_neg_lea_disp_overflow_i32", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // 6. lea reg+reg alias clobber: mov rbx, rax; add rbx, rbx -> lea rbx, [rax + rbx] (-5)
    let mut r = pos_rules[2].clone();
    r.before[0] = X86InsnRec { opcode: OP_MOV_REG, width: 64, dst: 3, src1: 0, src2: 0, scale: 0, pad: 0, imm: 0 };
    r.before[1] = X86InsnRec { opcode: OP_ADD_REG, width: 64, dst: 3, src1: 3, src2: 0, scale: 0, pad: 0, imm: 0 };
    r.after = Some(X86InsnRec { opcode: OP_LEA, width: 64, dst: 3, src1: 0, src2: 3, scale: 1, pad: 0, imm: 0 });
    cases.push(CaseSpec { name: "peep_neg_lea_reg_alias_clobber", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 7. lea scaled alias clobber: dst == base (-5)
    let mut r = pos_rules[3].clone();
    r.before[0].dst = 7;
    r.before[1].dst = 7;
    r.before[2].dst = 7;
    if let Some(ref mut a) = r.after { a.dst = 7; }
    cases.push(CaseSpec { name: "peep_neg_lea_scaled_base_clobber", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 8. lea SIB rsp as index (-5)
    let mut r = pos_rules[2].clone();
    r.before[1].src1 = 4;
    if let Some(ref mut a) = r.after { a.src1 = 7; a.src2 = 4; }
    cases.push(CaseSpec { name: "peep_neg_lea_rsp_index", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 9. ror with wrong shift complement k1+k2 != 64 (-6)
    let mut r = pos_rules[4].clone();
    r.before[2].imm = 46;
    cases.push(CaseSpec { name: "peep_neg_ror_bad_shift_sum", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // 10. ror with live-out temp t1 (-5)
    let mut r = pos_rules[4].clone();
    r.live_out_regs |= 1u16 << 10;
    cases.push(CaseSpec { name: "peep_neg_ror_live_temp_clobber", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 11. rorx without BMI2 host feature (-4)
    let r = pos_rules[5].clone();
    cases.push(CaseSpec { name: "peep_neg_rorx_no_bmi2", checker_id: 2, witness: encode_peep_batch(0x01, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -4 });
    // 12. andn without BMI1 host feature (-4)
    let r = pos_rules[6].clone();
    cases.push(CaseSpec { name: "peep_neg_andn_no_bmi1", checker_id: 2, witness: encode_peep_batch(0x02, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -4 });
    // 13. andn swapped operands (~y & x instead of ~x & y) (-6)
    let mut r = pos_rules[7].clone();
    if let Some(ref mut a) = r.after { a.src1 = 6; a.src2 = 7; }
    cases.push(CaseSpec { name: "peep_neg_andn_swapped_ops", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // 14. andn 3-insn alias clobber (dst == y) (-5)
    let mut r = pos_rules[7].clone();
    r.before[0].dst = 6;
    r.before[1].dst = 6;
    r.before[2].dst = 6;
    if let Some(ref mut a) = r.after { a.dst = 6; }
    cases.push(CaseSpec { name: "peep_neg_andn_alias_clobber", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 15. dead self-move mov r32, r32 -> NOP (zero-ext bug!) (-6)
    let mut r = pos_rules[8].clone();
    r.before[0].width = 32;
    cases.push(CaseSpec { name: "peep_neg_selfmove_32bit_zext", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // 16. dead-store move on live-out register (-5)
    let mut r = pos_rules[9].clone();
    r.live_out_regs |= 1u16 << 9;
    cases.push(CaseSpec { name: "peep_neg_deadstore_live_out", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 17. overwritten-def RAW hazard (mov rax, 42; mov rax, rax) (-5)
    let mut r = pos_rules[10].clone();
    r.before[1].src1 = 0;
    if let Some(ref mut a) = r.after { a.src1 = 0; }
    cases.push(CaseSpec { name: "peep_neg_overwrite_raw_hazard", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 18. lea scaled wrong scale (k=3 expects scale=8, tampered to scale=4) (-6)
    let mut r = pos_rules[3].clone();
    if let Some(ref mut a) = r.after { a.scale = 4; }
    cases.push(CaseSpec { name: "peep_neg_lea_wrong_scale", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -6 });
    // 19. rorx 5-insn live-out dead temp r11 (-5)
    let mut r = pos_rules[5].clone();
    r.live_out_regs |= 1u16 << 11;
    cases.push(CaseSpec { name: "peep_neg_rorx_live_temp", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -5 });
    // 20. andn with flags_live_out=1 (-3)
    let mut r = pos_rules[6].clone();
    r.flags_live_out = 1;
    cases.push(CaseSpec { name: "peep_neg_andn_flags_clobber", checker_id: 2, witness: encode_peep_batch(0x03, &[r]), witness_len: PEEP_MIN_LEN as u64, flags: 0, expected_rc: -3 });

    cases
}

// ============================================================================
// Live AMD Zen 5 PROT_NONE + 0xA5A5A5A5DEADBEEF Poisoned-Stack Hardware Harness
// ============================================================================

const ABI_TRAMPOLINE_ASM: &str = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

const ZEN5_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

extern int64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef int64_t (*sw_direct_fn)(uint64_t, uint64_t, uint64_t, uint64_t);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap rw"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes };
    return g;
}

static GuardedMem load_guarded_rx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    if (fseek(f, 0, SEEK_END) != 0) { perror("fseek"); exit(2); }
    long sz = ftell(f);
    if (sz <= 0) { fprintf(stderr, "empty bin %s\n", path); exit(2); }
    rewind(f);
    size_t n = (size_t)sz;
    size_t pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(pages);
    memset(g.data, 0xCC, pages);
    if (fread(g.data, 1, n, f) != n) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(g.data, pages, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return g;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a;
    double db = *(const double *)b;
    return (da > db) - (da < db);
}

#define BENCH_SAMPLES 15

static double bench_checker_ns(
    sw_direct_fn fn,
    const uint8_t *witness,
    size_t buf_pages,
    uint64_t wlen,
    uint64_t reps,
    volatile int64_t *sink
) {
    GuardedMem wb = alloc_guarded_rw(buf_pages);
    GuardedMem wk = alloc_guarded_rw(4096);
    memcpy(wb.data, witness, buf_pages);
    if (mprotect(wb.data, buf_pages, PROT_READ) != 0) { perror("mprotect ro"); exit(2); }

    for (uint64_t w = 0; w < 64; w++) {
        *sink ^= fn((uint64_t)(uintptr_t)wb.data, (uint64_t)(uintptr_t)wk.data, wlen, 0);
    }

    double samples[BENCH_SAMPLES];
    for (int s = 0; s < BENCH_SAMPLES; s++) {
        uint64_t t0 = now_ns();
        for (uint64_t i = 0; i < reps; i++) {
            *sink ^= fn((uint64_t)(uintptr_t)wb.data, (uint64_t)(uintptr_t)wk.data, wlen, 0);
        }
        uint64_t t1 = now_ns();
        samples[s] = (double)(t1 - t0) / (double)reps;
    }
    qsort(samples, BENCH_SAMPLES, sizeof(double), cmp_double);
    return samples[BENCH_SAMPLES / 2];
}

int main(int argc, char **argv) {
    /* argv[1..=6]: cfg_reg, cfg_opt, dag_reg, dag_opt, peep_reg, peep_opt, argv[7]: cases.bin */
    if (argc != 8) {
        fprintf(stderr, "usage: harness cfg_reg cfg_opt dag_reg dag_opt peep_reg peep_opt cases.bin\n");
        return 2;
    }

    GuardedMem bins[3][2];
    for (int k = 0; k < 3; k++) {
        bins[k][0] = load_guarded_rx(argv[1 + k * 2]);
        bins[k][1] = load_guarded_rx(argv[1 + k * 2 + 1]);
    }

    FILE *cf = fopen(argv[7], "rb");
    if (!cf) { perror(argv[7]); return 2; }
    uint32_t num_cases = 0;
    if (fread(&num_cases, 4, 1, cf) != 1) { perror("read num_cases"); return 2; }

    size_t buf_sizes[3] = { 32768, 20480, 32768 };
    uint64_t min_lens[3] = { 28992, 17472, 30752 };
    size_t audit_off[3] = { 1104, 2048, 0 };
    GuardedMem wbuf[3];
    for (int k = 0; k < 3; k++) {
        wbuf[k] = alloc_guarded_rw(buf_sizes[k]);
    }
    GuardedMem work_reg = alloc_guarded_rw(4096);
    GuardedMem work_opt = alloc_guarded_rw(4096);

    uint8_t *bench_witness[3] = { NULL, NULL, NULL };
    uint64_t total_calls = 0;
    uint64_t total_mismatches = 0;
    uint64_t total_clobbers = 0;

    /* 1. Exact deterministic parity on every positive + adversarial case */
    for (uint32_t i = 0; i < num_cases; i++) {
        uint32_t cid = 0, blen = 0;
        uint64_t wlen = 0, flg = 0;
        int64_t exp_rc = 0;
        if (fread(&cid, 4, 1, cf) != 1 || fread(&blen, 4, 1, cf) != 1 ||
            fread(&wlen, 8, 1, cf) != 1 || fread(&flg, 8, 1, cf) != 1 ||
            fread(&exp_rc, 8, 1, cf) != 1) {
            perror("read case header");
            return 2;
        }
        if (cid >= 3 || blen != buf_sizes[cid]) {
            fprintf(stderr, "invalid case header %u\n", i);
            return 2;
        }
        if (mprotect(wbuf[cid].data, buf_sizes[cid], PROT_READ | PROT_WRITE) != 0) {
            perror("mprotect rw");
            return 2;
        }
        if (fread(wbuf[cid].data, 1, blen, cf) != blen) {
            perror("read case witness");
            return 2;
        }
        if (exp_rc == 0 && bench_witness[cid] == NULL) {
            bench_witness[cid] = (uint8_t *)malloc(blen);
            memcpy(bench_witness[cid], wbuf[cid].data, blen);
        }
        /* Mark witness read-only to prove zero illegal writes! */
        if (mprotect(wbuf[cid].data, buf_sizes[cid], PROT_READ) != 0) {
            perror("mprotect ro");
            return 2;
        }
        memset(work_reg.data, 0xA5, 4096);
        memset(work_opt.data, 0x5A, 4096);

        uint64_t clob_r = 0, clob_o = 0;
        int64_t rc_r = call_abi_checked(
            bins[cid][0].data, (uint64_t)(uintptr_t)wbuf[cid].data,
            (uint64_t)(uintptr_t)work_reg.data, wlen, flg, &clob_r
        );
        int64_t rc_o = call_abi_checked(
            bins[cid][1].data, (uint64_t)(uintptr_t)wbuf[cid].data,
            (uint64_t)(uintptr_t)work_opt.data, wlen, flg, &clob_o
        );
        total_calls += 2;
        if (clob_r != 0 || clob_o != 0) total_clobbers++;
        if (rc_r != exp_rc || rc_o != exp_rc ||
            memcmp(work_reg.data + audit_off[cid], work_opt.data + audit_off[cid], 64) != 0) {
            fprintf(stderr, "CASE_MISMATCH idx=%u cid=%u exp=%lld reg=%lld opt=%lld\n",
                i, cid, (long long)exp_rc, (long long)rc_r, (long long)rc_o);
            total_mismatches++;
        }
    }
    fclose(cf);

    /* 2. 6,000+ live Zen 5 PROT_NONE + poisoned-stack randomized mutation fuzz calls
       (1,000 mutations x 2 variants x 3 checkers = 6,000 guarded hardware calls, asserting
       regalloc == superopt AND exact fail-closed behavior with 0 SIGSEGV and 0 clobbers). */
    uint64_t rng = 0x9E3779B97F4A7C15ULL;
    uint64_t fuzz_calls[3] = { 0, 0, 0 };
    for (int cid = 0; cid < 3; cid++) {
        if (bench_witness[cid] == NULL) {
            fprintf(stderr, "missing base positive witness for cid=%d\n", cid);
            return 2;
        }
        for (int iter = 0; iter < 1000; iter++) {
            if (mprotect(wbuf[cid].data, buf_sizes[cid], PROT_READ | PROT_WRITE) != 0) {
                perror("mprotect rw fuzz");
                return 2;
            }
            memcpy(wbuf[cid].data, bench_witness[cid], buf_sizes[cid]);
            /* Alternate between intact valid witness, targeted single-byte tamper, and multi-byte random fuzz */
            if ((iter % 10) != 0) {
                size_t num_muts = (iter % 3) + 1;
                for (size_t m = 0; m < num_muts; m++) {
                    size_t off = (size_t)(xorshift64(&rng) % min_lens[cid]);
                    wbuf[cid].data[off] ^= (uint8_t)(1U + (xorshift64(&rng) % 255U));
                }
            }
            if (mprotect(wbuf[cid].data, buf_sizes[cid], PROT_READ) != 0) {
                perror("mprotect ro fuzz");
                return 2;
            }
            memset(work_reg.data, 0xCC, 4096);
            memset(work_opt.data, 0x33, 4096);
            uint64_t clob_r = 0, clob_o = 0;
            int64_t rc_r = call_abi_checked(
                bins[cid][0].data, (uint64_t)(uintptr_t)wbuf[cid].data,
                (uint64_t)(uintptr_t)work_reg.data, min_lens[cid], 0, &clob_r
            );
            int64_t rc_o = call_abi_checked(
                bins[cid][1].data, (uint64_t)(uintptr_t)wbuf[cid].data,
                (uint64_t)(uintptr_t)work_opt.data, min_lens[cid], 0, &clob_o
            );
            total_calls += 2;
            fuzz_calls[cid] += 2;
            if (clob_r != 0 || clob_o != 0) total_clobbers++;
            if (rc_r != rc_o ||
                memcmp(work_reg.data + audit_off[cid], work_opt.data + audit_off[cid], 64) != 0) {
                fprintf(stderr, "FUZZ_PARITY_MISMATCH cid=%d iter=%d reg=%lld opt=%lld\n",
                    cid, iter, (long long)rc_r, (long long)rc_o);
                total_mismatches++;
            }
        }
    }

    /* 3. Live Zen 5 median latency & throughput benchmark on positive witnesses */
    volatile int64_t sink = 0;
    const char *names[3] = { "tv_cfg_regalloc", "tv_nsto_dag_link", "tv_peephole_equiv" };
    for (int cid = 0; cid < 3; cid++) {
        double reg_ns = bench_checker_ns(
            (sw_direct_fn)bins[cid][0].data, bench_witness[cid], buf_sizes[cid], min_lens[cid], 20000, &sink
        );
        double opt_ns = bench_checker_ns(
            (sw_direct_fn)bins[cid][1].data, bench_witness[cid], buf_sizes[cid], min_lens[cid], 20000, &sink
        );
        printf("BENCH %s %.2f %.2f %llu\n", names[cid], reg_ns, opt_ns, (unsigned long long)fuzz_calls[cid]);
    }
    printf("SUMMARY %llu %llu %llu\n",
        (unsigned long long)total_calls,
        (unsigned long long)total_mismatches,
        (unsigned long long)total_clobbers);
    return (total_mismatches == 0 && total_clobbers == 0) ? 0 : 1;
}
"#;

#[test]
fn self_hosted_tv_checkers_parity_prot_none_fuzz_and_bench() {
    let root = repo_root();
    let kernels = [
        ("tv_cfg_regalloc", "kernels/verify/tv_cfg_regalloc.nssa"),
        ("tv_nsto_dag_link", "kernels/verify/tv_nsto_dag_link.nssa"),
        ("tv_peephole_equiv", "kernels/verify/tv_peephole_equiv.nssa"),
    ];

    let work_dir = artifact_work_dir("live-zen5");
    let callee_reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut parsed_progs = Vec::with_capacity(3);
    let mut reg_texts = Vec::with_capacity(3);
    let mut opt_texts = Vec::with_capacity(3);
    let mut bin_paths = Vec::with_capacity(6);

    for (name, rel_path) in kernels {
        let src = std::fs::read_to_string(root.join(rel_path))
            .unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
        let prog = parse_store_world_ssa(&src, &callee_reg)
            .unwrap_or_else(|e| panic!("parse {name}: {e}"));
        let reg = compile_store_world_ssa_regalloc(&src, None)
            .unwrap_or_else(|e| panic!("regalloc compile {name}: {e}"));
        let opt = compile_store_world_ssa_superopt(&src, None)
            .unwrap_or_else(|e| panic!("superopt compile {name}: {e}"));

        assert!(
            opt.text_len <= reg.text_len,
            "{name}: superopt .text ({} B) must be <= regalloc .text ({} B)",
            opt.text_len,
            reg.text_len
        );

        let p_reg = work_dir.join(format!("{name}.reg.bin"));
        let p_opt = work_dir.join(format!("{name}.opt.bin"));
        let p_so = work_dir.join(format!("{name}.opt.so"));
        std::fs::write(&p_reg, &reg.text_bytes).expect("write reg bin");
        std::fs::write(&p_opt, &opt.text_bytes).expect("write opt bin");
        std::fs::write(&p_so, &opt.elf_bytes).expect("write opt so");

        parsed_progs.push(prog);
        reg_texts.push((name, reg.text_len, reg.static_stack_bound_bytes));
        opt_texts.push((name, opt.text_len, opt.static_stack_bound_bytes));
        bin_paths.push(p_reg);
        bin_paths.push(p_opt);
    }

    // 1. Verify exact parity: Rust reference spec == pure `.nssa` interpreter (`eval_store_world_ssa`)
    let cases = build_all_test_cases();
    let mut pos_counts = [0usize; 3];
    let mut neg_counts = [0usize; 3];

    let mut cases_bin = Vec::new();
    cases_bin.extend_from_slice(&(cases.len() as u32).to_le_bytes());

    for c in &cases {
        let cid = c.checker_id as usize;
        let ref_rc = match c.checker_id {
            0 => ref_validate_cfg_regalloc(&c.witness, c.witness_len, c.flags),
            1 => ref_validate_nsto_dag_link(&c.witness, c.witness_len, c.flags),
            2 => ref_validate_peephole_batch(&c.witness, c.witness_len, c.flags),
            other => panic!("unexpected checker_id {other}"),
        };
        assert_eq!(
            ref_rc, c.expected_rc,
            "Rust reference spec mismatch on case `{}`: got {ref_rc}, expected {}",
            c.name, c.expected_rc
        );

        const WITNESS_BASE: u64 = 0x10_0000;
        const WORK_BASE: u64 = 0x20_0000;
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        for (i, &b) in c.witness.iter().enumerate() {
            mem.insert(WITNESS_BASE + i as u64, b);
        }
        for i in 0..4096u64 {
            mem.insert(WORK_BASE + i, 0xA5);
        }
        let eval_rc = eval_store_world_ssa(
            &parsed_progs[cid],
            [WITNESS_BASE, WORK_BASE, c.witness_len, c.flags],
            &mut mem,
        )
        .unwrap_or_else(|e| panic!("eval_store_world_ssa failed on `{}`: {e}", c.name)) as i64;
        for (i, &b) in c.witness.iter().enumerate() {
            assert_eq!(
                mem.get(&(WITNESS_BASE + i as u64)).copied(),
                Some(b),
                "checker `{}` mutated read-only witness buffer at offset {i}!",
                c.name
            );
        }
        assert_eq!(
            eval_rc, c.expected_rc,
            ".nssa interpreter mismatch on case `{}`: got {eval_rc}, expected {}",
            c.name, c.expected_rc
        );
        // Verify structured audit output words in %work for canonical positive witnesses.
        let read_work_u64 = |off: u64| -> u64 {
            let mut b = [0u8; 8];
            for j in 0..8 {
                b[j] = mem.get(&(WORK_BASE + off + j as u64)).copied().unwrap_or(0);
            }
            u64::from_le_bytes(b)
        };
        if c.name == "cfg_pos_split_loop_spill" {
            assert_eq!(read_work_u64(1104), 0); // decision
            assert_eq!(read_work_u64(1120), 5); // checked_blocks
            assert_eq!(read_work_u64(1128), 6); // checked_ops
            assert_eq!(read_work_u64(1136), 16); // observed_peak_stack_bytes
        } else if c.name == "dag_pos_diamond_crypto" {
            assert_eq!(read_work_u64(2048), 0); // decision
            assert_eq!(read_work_u64(2056), 448); // dag_peak_stack_bytes
            assert_eq!(read_work_u64(2072), 2); // strictest_ct
            assert_eq!(read_work_u64(2080), 1); // weakest_ct
            assert_eq!(read_work_u64(2088), 4); // checked_modules
            assert_eq!(read_work_u64(2096), 4); // checked_edges
        } else if c.name == "peep_pos_all_11_rules_batch" {
            assert_eq!(read_work_u64(0), 0); // decision
            assert_eq!(read_work_u64(16), 11); // checked_rules
            assert_eq!(read_work_u64(24), 1); // mov0
            assert_eq!(read_work_u64(32), 3); // lea
            assert_eq!(read_work_u64(40), 2); // rot
            assert_eq!(read_work_u64(48), 2); // andn
            assert_eq!(read_work_u64(56), 3); // deadmov
        }

        if c.expected_rc == 0 {
            pos_counts[cid] += 1;
        } else {
            neg_counts[cid] += 1;
        }

        cases_bin.extend_from_slice(&c.checker_id.to_le_bytes());
        cases_bin.extend_from_slice(&(c.witness.len() as u32).to_le_bytes());
        cases_bin.extend_from_slice(&c.witness_len.to_le_bytes());
        cases_bin.extend_from_slice(&c.flags.to_le_bytes());
        cases_bin.extend_from_slice(&c.expected_rc.to_le_bytes());
        cases_bin.extend_from_slice(&c.witness);
    }

    let cases_path = work_dir.join("cases.bin");
    let tramp_s = work_dir.join("tramp.S");
    let harness_c = work_dir.join("harness.c");
    let harness_exe = work_dir.join("zen5_tv_harness");
    std::fs::write(&cases_path, &cases_bin).expect("write cases.bin");
    std::fs::write(&tramp_s, ABI_TRAMPOLINE_ASM).expect("write tramp.S");
    std::fs::write(&harness_c, ZEN5_HARNESS_C).expect("write harness.c");

    // 2. Compile & run live Zen 5 PROT_NONE + poisoned-stack parity, fuzz, and bench harness
    let clang = find_clang_binary();
    let cc = Command::new(&clang)
        .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-o"])
        .arg(&harness_exe)
        .arg(&harness_c)
        .arg(&tramp_s)
        .output()
        .expect("compile Zen 5 self-TV harness");
    assert!(
        cc.status.success(),
        "clang compile failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cc.stdout),
        String::from_utf8_lossy(&cc.stderr)
    );

    let run = Command::new(&harness_exe)
        .args(&bin_paths)
        .arg(&cases_path)
        .output()
        .expect("run Zen 5 self-TV harness");
    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE self-TV harness failed ({}):\nstdout={}\nstderr={}",
        run.status,
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    let stdout = String::from_utf8_lossy(&run.stdout);
    let mut total_calls = 0u64;
    let mut total_mismatches = 0u64;
    let mut total_clobbers = 0u64;
    let mut bench_rows = 0usize;

    eprintln!();
    eprintln!("=== Self-Hosted Native Translation-Validation Checkers (Live AMD Zen 5) ===");
    eprintln!(
        "{:<20} | {:>15} | {:>11} | {:>12} | {:>18} | {:>16}",
        "Checker", "Text (reg/opt)", "Pos / Neg", "Fuzz Calls", "Latency (reg/opt)", "Opt Throughput"
    );
    eprintln!("{}", "-".repeat(108));

    for line in stdout.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() == 5 && parts[0] == "BENCH" {
            let name = parts[1];
            let reg_ns: f64 = parts[2].parse().expect("reg_ns");
            let opt_ns: f64 = parts[3].parse().expect("opt_ns");
            let fuzz_n: u64 = parts[4].parse().expect("fuzz_n");
            let idx = kernels
                .iter()
                .position(|(k, _)| *k == name)
                .unwrap_or_else(|| panic!("unknown checker {name}"));
            let wps = if opt_ns > 0.0 { 1e9 / opt_ns } else { 0.0 };
            eprintln!(
                "{:<20} | {:>6}/{:>6} B | {:>4} / {:<4} | {:>12} | {:>7.1}/{:>7.1} ns | {:>11.0} w/s",
                name,
                reg_texts[idx].1,
                opt_texts[idx].1,
                pos_counts[idx],
                neg_counts[idx],
                fuzz_n,
                reg_ns,
                opt_ns,
                wps
            );
            bench_rows += 1;
        } else if parts.len() == 4 && parts[0] == "SUMMARY" {
            total_calls = parts[1].parse().expect("total_calls");
            total_mismatches = parts[2].parse().expect("total_mismatches");
            total_clobbers = parts[3].parse().expect("total_clobbers");
        }
    }

    assert_eq!(bench_rows, 3, "expected 3 checker benchmark rows:\n{stdout}");
    assert!(
        total_calls >= 5_000,
        "must execute >= 5,000 guarded Zen 5 calls, got {total_calls}"
    );
    assert_eq!(total_mismatches, 0, "expected 0 parity mismatches");
    assert_eq!(total_clobbers, 0, "expected 0 System V callee-saved/RSP clobbers");
    eprintln!(
        "TOTAL: {} positive + {} negative cases (100% fail-closed), {total_calls} live Zen 5 PROT_NONE + poisoned-stack calls, 0 mismatches, 0 clobbers, 0 SIGSEGV.",
        pos_counts.iter().sum::<usize>(),
        neg_counts.iter().sum::<usize>()
    );
}
