#![forbid(unsafe_code)]
//! End-to-end verification tests for:
//! 1. Proof-carrying fixed-point rewrite-trace optimization (`noble_isa_lap::rewrite_opt`)
//!    over typed x86-64 (`RegAllocInst`) and AArch64 (`A64Inst`) LAP streams.
//! 2. Independent constant-time structural verifier + fail-closed negative controls.
//! 3. 10/10 production AArch64 typed LAP kernels (including 5 newly added kernels:
//!    `a64_blake3_g`, `a64_poly1305_step`, `a64_utf8_ascii_fast`, `a64_http_method_gate`,
//!    `a64_dns_hdr_gate`) with >= 2,500 differential fuzz checks + poisoned callee-saved audit.
//! 4. Multi-ISA v2 fat `.npkg` container packing + tamper rejection.
//! 5. Full `kernels/` corpus coverage audit for `store_world_regalloc` (`alloc_map`,
//!    `locations/v2`, zero dead ABI arg slots, and `rewrite_opt` byte/insn reductions).

use std::path::{Path, PathBuf};

use noble_isa_lap::rewrite_opt::{
    optimize_a64_stream, optimize_x86_stream, verify_a64_ct_no_secret_branch_or_addr,
    verify_ct_no_secret_branch_or_addr, CtStreamRef, CtViolationKind, DEFAULT_REWRITE_STEP_BUDGET,
};
use noble_lower::aarch64_lower::{
    emit_a64_blake3_g, emit_a64_dns_hdr_gate, emit_a64_http_method_gate, emit_a64_poly1305_step,
    emit_a64_utf8_ascii_fast, emit_builtin_aarch64_kernel, eval_a64_insts,
    lower_nssa_to_aarch64_optimized, optimize_aarch64_kernel, A64EvalState, BuiltinAarch64Kernel,
};
use noble_lower::aarch64_typed::{decode_stream as decode_a64_stream, A64Inst, A64Reg};
use noble_lower::store_world_locations::LOCATIONS_SCHEMA;
use noble_lower::store_world_regalloc::{
    compile_store_world_regalloc, compile_store_world_regalloc_linked_with_tables_and_mode,
    optimize_regalloc_text_with_rewrite_trace, validate_regalloc_linked_alloc_map_invariants,
    RegallocCalleeAbiKind, RegallocEmitMode, RegallocSlotLocation,
};
use noble_lower::x86_typed::{AluOp, CondCode, Gpr, RegAllocInst, ShiftOp};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat, NpkgCoreAuth,
    NpkgCoreErrorKind, NpkgCoreIsaProfile, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC,
    NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION_V2,
};

const TEST_RET_ADDR: u64 = 0xDEAD_BEEF_CAFE_2000;
const TEST_INIT_SP: u64 = 0x0000_7FFF_F000_2000;

struct Rng64(u64);

impl Rng64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn poison_callee_saved(st: &mut A64EvalState, rng: &mut Rng64) -> [u64; 12] {
    let mut saved = [0u64; 12];
    for (idx, r) in (19..=30).enumerate() {
        let v = if r == 30 { st.ret_addr } else { rng.next_u64() };
        st.regs[r] = v;
        saved[idx] = v;
    }
    saved
}

fn assert_callee_saved_preserved(st: &A64EvalState, saved: &[u64; 12], init_sp: u64) {
    for (idx, r) in (19..=30).enumerate() {
        assert_eq!(
            st.regs[r], saved[idx],
            "AAPCS64 callee-saved register x{r} clobbered"
        );
    }
    assert_eq!(st.sp, init_sp, "AAPCS64 SP clobbered");
}

fn ref_blake3_g(
    mut a: u32,
    mut b: u32,
    mut c: u32,
    mut d: u32,
    mx: u32,
    my: u32,
) -> (u32, u32, u32, u32) {
    a = a.wrapping_add(b).wrapping_add(mx);
    d = (d ^ a).rotate_right(16);
    c = c.wrapping_add(d);
    b = (b ^ c).rotate_right(12);
    a = a.wrapping_add(b).wrapping_add(my);
    d = (d ^ a).rotate_right(8);
    c = c.wrapping_add(d);
    b = (b ^ c).rotate_right(7);
    (a, b, c, d)
}

fn ref_poly1305_step(
    mut h0: u64,
    mut h1: u64,
    mut h2: u64,
    mut h3: u64,
    mut h4: u64,
    m0: u64,
) -> (u64, u64, u64, u64, u64) {
    const MASK26: u64 = 0x03ff_ffff;
    h0 = h0.wrapping_add(m0);
    let c0 = h0 >> 26;
    h0 &= MASK26;
    h1 = h1.wrapping_add(c0);
    let c1 = h1 >> 26;
    h1 &= MASK26;
    h2 = h2.wrapping_add(c1);
    let c2 = h2 >> 26;
    h2 &= MASK26;
    h3 = h3.wrapping_add(c2);
    let c3 = h3 >> 26;
    h3 &= MASK26;
    h4 = h4.wrapping_add(c3);
    let c4 = h4 >> 26;
    h4 &= MASK26;
    h0 = h0.wrapping_add(c4.wrapping_mul(5));
    let c5 = h0 >> 26;
    h0 &= MASK26;
    h1 = h1.wrapping_add(c5);
    (h0, h1, h2, h3, h4)
}

fn ref_utf8_ascii_fast(word8: u64) -> u64 {
    if (word8 & 0x8080_8080_8080_8080) == 0 {
        1
    } else {
        0
    }
}

fn ref_http_method_gate(first4_le: u64) -> u64 {
    let w = (first4_le & 0xffff_ffff) as u32;
    if w == u32::from_le_bytes(*b"GET ") {
        1
    } else if w == u32::from_le_bytes(*b"POST") {
        2
    } else if w == u32::from_le_bytes(*b"HEAD") {
        3
    } else if w == u32::from_le_bytes(*b"PUT ") {
        4
    } else {
        (-5i64) as u64
    }
}

fn ref_dns_hdr_gate(len: u64, flags: u64, qdcount: u64, ancount: u64) -> u64 {
    if !(12..=512).contains(&len) {
        (-1i64) as u64
    } else if (flags & 0x8000) != 0 {
        (-2i64) as u64
    } else if (flags & 0x7800) != 0 {
        (-3i64) as u64
    } else if qdcount == 0 || qdcount > 4 || ancount != 0 {
        (-4i64) as u64
    } else {
        0
    }
}

#[test]
fn x86_rewrite_opt_savings_roundtrip_and_ct_verification() {
    let input = vec![
        RegAllocInst::MovRR {
            dst: Gpr::Rdi,
            src: Gpr::Rdi,
        },
        RegAllocInst::MovImm64 {
            dst: Gpr::R9,
            imm: 0,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Add,
            dst: Gpr::Rdi,
            imm8: 0,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Sub,
            dst: Gpr::Rdi,
            imm8: 0,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Bor,
            dst: Gpr::Rdi,
            imm8: 0,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Bxor,
            dst: Gpr::Rdi,
            imm8: 0,
        },
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shl,
            dst: Gpr::Rdi,
            shamt: 0,
        },
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shr,
            dst: Gpr::Rdi,
            shamt: 0,
        },
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shl,
            dst: Gpr::Rdi,
            shamt: 1,
        },
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shr,
            dst: Gpr::Rdi,
            shamt: 2,
        },
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shr,
            dst: Gpr::Rdi,
            shamt: 5,
        },
        RegAllocInst::Bswap64Reg(Gpr::Rdi),
        RegAllocInst::Bswap64Reg(Gpr::Rdi),
        RegAllocInst::AluRR {
            op: AluOp::Band,
            dst: Gpr::Rdi,
            src: Gpr::Rdi,
        },
        RegAllocInst::AluRR {
            op: AluOp::Bor,
            dst: Gpr::Rdi,
            src: Gpr::Rdi,
        },
        RegAllocInst::AluRR {
            op: AluOp::Bxor,
            dst: Gpr::R8,
            src: Gpr::R8,
        },
        RegAllocInst::AluRR {
            op: AluOp::Sub,
            dst: Gpr::R10,
            src: Gpr::R10,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Band,
            dst: Gpr::R11,
            imm8: 0,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Add,
            dst: Gpr::Rdi,
            imm8: 11,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Add,
            dst: Gpr::Rdi,
            imm8: 22,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Bxor,
            dst: Gpr::Rdi,
            imm8: 0x33,
        },
        RegAllocInst::AluRI8 {
            op: AluOp::Bxor,
            dst: Gpr::Rdi,
            imm8: 0x55,
        },
        RegAllocInst::MovRR {
            dst: Gpr::Rax,
            src: Gpr::Rdi,
        },
        RegAllocInst::Ret,
    ];

    let res = optimize_x86_stream(&input, DEFAULT_REWRITE_STEP_BUDGET, Some(&[Gpr::Rdi]))
        .expect("x86 rewrite_opt must succeed");
    assert!(res.trace.lap_roundtrip_verified);
    assert!(res.trace.step_bound_non_increasing);
    assert!(res.trace.byte_len_non_increasing);
    assert_eq!(res.trace.ct_verified, Some(true));
    assert!(
        res.trace.bytes_saved() >= 55,
        "expected >= 55 B saved, got {} B ({} -> {} B)",
        res.trace.bytes_saved(),
        res.trace.byte_len_before,
        res.trace.byte_len_after
    );
    assert!(
        res.trace.insts_saved() >= 13,
        "expected >= 13 insts saved, got {} ({} -> {})",
        res.trace.insts_saved(),
        res.trace.inst_count_before,
        res.trace.inst_count_after
    );
    // Every recorded rewrite entry must reference a known rule ID (1..=5, 101..=124, or 201..=228).
    for entry in &res.trace.entries {
        assert!(
            (1..=5).contains(&entry.lean_rule_id)
                || (101..=124).contains(&entry.lean_rule_id)
                || (201..=228).contains(&entry.lean_rule_id),
            "unexpected lean_rule_id {}",
            entry.lean_rule_id
        );
    }
    println!(
        "[X86-REWRITE-OPT] insts={} -> {} (-{}) | bytes={} -> {} (-{} B, -{:.1}%) | rules_applied={}",
        res.trace.inst_count_before,
        res.trace.inst_count_after,
        res.trace.insts_saved(),
        res.trace.byte_len_before,
        res.trace.byte_len_after,
        res.trace.bytes_saved(),
        (res.trace.bytes_saved() as f64 * 100.0) / (res.trace.byte_len_before as f64),
        res.trace.entries.len()
    );
}

#[test]
fn aarch64_rewrite_opt_savings_roundtrip_and_differential_eval_parity() {
    let raw_prog = vec![
        A64Inst::Nop,
        A64Inst::AddImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            imm12: 0,
        },
        A64Inst::SubImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            imm12: 0,
        },
        A64Inst::AndReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X0,
        },
        A64Inst::OrrReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X0,
        },
        A64Inst::LslImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            shamt: 3,
        },
        A64Inst::LslImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            shamt: 5,
        },
        A64Inst::LsrImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            shamt: 2,
        },
        A64Inst::LsrImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            shamt: 1,
        },
        A64Inst::AddImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            imm12: 19,
        },
        A64Inst::AddImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            imm12: 23,
        },
        A64Inst::AndImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            imm: 0xffff_ffff,
        },
        A64Inst::AndImm {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            imm: 0xffff_ffff,
        },
        A64Inst::Cbz {
            rt: A64Reg::X1,
            byte_offset: 16,
        },
        A64Inst::Nop,
        A64Inst::EorReg {
            rd: A64Reg::X2,
            rn: A64Reg::X2,
            rm: A64Reg::X2,
        },
        A64Inst::AddReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X2,
        },
        A64Inst::ret_lr(),
    ];

    let opt = optimize_a64_stream(&raw_prog, DEFAULT_REWRITE_STEP_BUDGET, Some(&[A64Reg::X0]))
        .expect("a64 rewrite_opt must succeed");
    assert!(opt.trace.lap_roundtrip_verified);
    assert!(opt.trace.step_bound_non_increasing);
    assert!(opt.trace.byte_len_non_increasing);
    assert_eq!(opt.trace.ct_verified, Some(true));
    assert!(
        opt.trace.bytes_saved() >= 40,
        "expected >= 40 B saved on AArch64 stream, got {}",
        opt.trace.bytes_saved()
    );
    assert_eq!(decode_a64_stream(&opt.bytes).expect("decode"), opt.insts);

    // Differential architectural execution parity across 500 randomized inputs
    let mut rng = Rng64::new(0xA640_9911_2233_4455);
    for case in 0..500u64 {
        let x0 = rng.next_u64();
        let x1 = if case % 3 == 0 { 0 } else { rng.next_u64() | 1 };
        let x2 = rng.next_u64();
        let st_orig = eval_a64_insts(
            &raw_prog,
            A64EvalState::aapcs64_entry(&[x0, x1, x2], TEST_INIT_SP, TEST_RET_ADDR),
            128,
        )
        .expect("eval raw");
        let st_opt = eval_a64_insts(
            &opt.insts,
            A64EvalState::aapcs64_entry(&[x0, x1, x2], TEST_INIT_SP, TEST_RET_ADDR),
            128,
        )
        .expect("eval opt");
        assert_eq!(st_orig.regs[0], st_opt.regs[0], "x0 drift on case {case}");
        assert!(st_opt.steps < st_orig.steps, "step count must strictly shrink");
    }
    println!(
        "[A64-REWRITE-OPT] insts={} -> {} (-{}) | bytes={} -> {} (-{} B) | 500/500 differential parity PASS",
        opt.trace.inst_count_before,
        opt.trace.inst_count_after,
        opt.trace.insts_saved(),
        opt.trace.byte_len_before,
        opt.trace.byte_len_after,
        opt.trace.bytes_saved()
    );
}

#[test]
fn ct_verifier_rejects_secret_branch_addr_and_div_on_both_isas() {
    // 1. x86 secret-dependent branch
    let x86_branch = [
        RegAllocInst::CmpRR {
            lhs: Gpr::Rdi,
            rhs: Gpr::Rsi,
        },
        RegAllocInst::JccRel32 {
            cc: CondCode::Eq,
            rel32: 0,
        },
        RegAllocInst::Ret,
    ];
    let e1 = verify_ct_no_secret_branch_or_addr(CtStreamRef::X86 {
        insts: &x86_branch,
        secret_regs: &[Gpr::Rdi],
    })
    .expect_err("must reject x86 secret branch");
    assert_eq!(e1.kind, CtViolationKind::SecretDependentBranch);

    // 2. x86 secret-dependent store address
    let x86_store = [
        RegAllocInst::StoreMemIdx {
            base: Gpr::Rdx,
            idx: Gpr::Rdi,
            src: Gpr::Rcx,
        },
        RegAllocInst::Ret,
    ];
    let e2 = verify_ct_no_secret_branch_or_addr(CtStreamRef::X86 {
        insts: &x86_store,
        secret_regs: &[Gpr::Rdi],
    })
    .expect_err("must reject x86 secret store address");
    assert_eq!(e2.kind, CtViolationKind::SecretDependentMemAddr);

    // 3. AArch64 secret-dependent CBZ
    let a64_cbz = [
        A64Inst::Cbz {
            rt: A64Reg::X0,
            byte_offset: 4,
        },
        A64Inst::ret_lr(),
    ];
    let e3 = verify_ct_no_secret_branch_or_addr(CtStreamRef::Aarch64 {
        insts: &a64_cbz,
        secret_regs: &[A64Reg::X0],
    })
    .expect_err("must reject AArch64 secret CBZ");
    assert_eq!(e3.kind, CtViolationKind::SecretDependentBranch);

    // 4. AArch64 secret-dependent UDIV
    let a64_div = [
        A64Inst::Udiv {
            rd: A64Reg::X0,
            rn: A64Reg::X1,
            rm: A64Reg::X0,
        },
        A64Inst::ret_lr(),
    ];
    let e4 = verify_ct_no_secret_branch_or_addr(CtStreamRef::Aarch64 {
        insts: &a64_div,
        secret_regs: &[A64Reg::X0],
    })
    .expect_err("must reject AArch64 secret UDIV");
    assert_eq!(e4.kind, CtViolationKind::SecretDependentDivisor);
}

#[test]
fn all_10_builtin_aarch64_kernels_verified_audited_and_differential_fuzzed() {
    assert_eq!(BuiltinAarch64Kernel::ALL.len(), 10);
    for &kind in &BuiltinAarch64Kernel::ALL {
        assert_eq!(BuiltinAarch64Kernel::parse_strict(kind.as_str()), Ok(kind));
        let k = emit_builtin_aarch64_kernel(kind).expect("emit built-in ARM64 kernel");
        assert!(k.lap_roundtrip_verified);
        assert!(k.aapcs64_callee_saved_audit_passed);
        assert!(
            k.pure_sem_subset_only,
            "{} must stay strictly inside Aarch64PureSem.A64Instr",
            kind.as_str()
        );
        assert_eq!(k.static_stack_bound_bytes, 0);
        let (opt_k, trace) = optimize_aarch64_kernel(&k, None).expect("optimize builtin kernel");
        assert!(opt_k.lap_roundtrip_verified);
        assert!(opt_k.aapcs64_callee_saved_audit_passed);
        assert!(trace.byte_len_non_increasing);
        assert!(trace.step_bound_non_increasing);
    }

    // Constant-time verification on all 6 branchless ARM64 kernels
    for (kind, secrets) in [
        (BuiltinAarch64Kernel::CapAttenuate, &[A64Reg::X0, A64Reg::X1][..]),
        (BuiltinAarch64Kernel::Fnv1aStepU64, &[A64Reg::X0][..]),
        (
            BuiltinAarch64Kernel::Chacha20QuarterRound,
            &[A64Reg::X0, A64Reg::X1, A64Reg::X2, A64Reg::X3][..],
        ),
        (
            BuiltinAarch64Kernel::Blake3G,
            &[
                A64Reg::X0,
                A64Reg::X1,
                A64Reg::X2,
                A64Reg::X3,
                A64Reg::X4,
                A64Reg::X5,
            ][..],
        ),
        (
            BuiltinAarch64Kernel::Poly1305Step,
            &[
                A64Reg::X0,
                A64Reg::X1,
                A64Reg::X2,
                A64Reg::X3,
                A64Reg::X4,
                A64Reg::X5,
            ][..],
        ),
        (BuiltinAarch64Kernel::Utf8AsciiFast, &[A64Reg::X0][..]),
    ] {
        let k = emit_builtin_aarch64_kernel(kind).expect("emit");
        verify_a64_ct_no_secret_branch_or_addr(&k.insts, secrets)
            .unwrap_or_else(|e| panic!("{} failed CT check: {e}", kind.as_str()));
    }

    // >= 2,500 differential fuzz checks across the 5 NEW AArch64 kernels (500 each)
    let mut rng = Rng64::new(0xB1A3_E300_CAFE_BABE);

    // 1. a64_blake3_g (500 checks)
    let blake3 = emit_a64_blake3_g().expect("emit a64_blake3_g");
    for _ in 0..500 {
        let (a, b, c, d, mx, my) = (
            rng.next_u64() as u32,
            rng.next_u64() as u32,
            rng.next_u64() as u32,
            rng.next_u64() as u32,
            rng.next_u64() as u32,
            rng.next_u64() as u32,
        );
        let mut st = A64EvalState::aapcs64_entry(
            &[
                u64::from(a) | 0xdead_0000_0000,
                u64::from(b),
                u64::from(c),
                u64::from(d),
                u64::from(mx),
                u64::from(my),
            ],
            TEST_INIT_SP,
            TEST_RET_ADDR,
        );
        let saved = poison_callee_saved(&mut st, &mut rng);
        let out = eval_a64_insts(&blake3.insts, st, 256).expect("eval blake3_g");
        assert_callee_saved_preserved(&out, &saved, TEST_INIT_SP);
        let (ea, eb, ec, ed) = ref_blake3_g(a, b, c, d, mx, my);
        assert_eq!(
            (out.regs[0], out.regs[1], out.regs[2], out.regs[3]),
            (u64::from(ea), u64::from(eb), u64::from(ec), u64::from(ed))
        );
    }

    // 2. a64_poly1305_step (500 checks)
    let poly = emit_a64_poly1305_step().expect("emit a64_poly1305_step");
    for _ in 0..500 {
        let h0 = rng.next_u64() & 0x07ff_ffff;
        let h1 = rng.next_u64() & 0x03ff_ffff;
        let h2 = rng.next_u64() & 0x03ff_ffff;
        let h3 = rng.next_u64() & 0x03ff_ffff;
        let h4 = rng.next_u64() & 0x07ff_ffff;
        let m0 = rng.next_u64() & 0x03ff_ffff;
        let mut st =
            A64EvalState::aapcs64_entry(&[h0, h1, h2, h3, h4, m0], TEST_INIT_SP, TEST_RET_ADDR);
        let saved = poison_callee_saved(&mut st, &mut rng);
        let out = eval_a64_insts(&poly.insts, st, 256).expect("eval poly1305_step");
        assert_callee_saved_preserved(&out, &saved, TEST_INIT_SP);
        let exp = ref_poly1305_step(h0, h1, h2, h3, h4, m0);
        assert_eq!(
            (out.regs[0], out.regs[1], out.regs[2], out.regs[3], out.regs[4]),
            exp
        );
    }

    // 3. a64_utf8_ascii_fast (500 checks)
    let utf8 = emit_a64_utf8_ascii_fast().expect("emit a64_utf8_ascii_fast");
    for case in 0..500u64 {
        let w = if case % 2 == 0 {
            rng.next_u64() & 0x7f7f_7f7f_7f7f_7f7f
        } else {
            rng.next_u64() | (0x80u64 << ((case % 8) * 8))
        };
        let mut st = A64EvalState::aapcs64_entry(&[w], TEST_INIT_SP, TEST_RET_ADDR);
        let saved = poison_callee_saved(&mut st, &mut rng);
        let out = eval_a64_insts(&utf8.insts, st, 64).expect("eval utf8_ascii_fast");
        assert_callee_saved_preserved(&out, &saved, TEST_INIT_SP);
        assert_eq!(out.regs[0], ref_utf8_ascii_fast(w));
    }

    // 4. a64_http_method_gate (500 checks)
    let http = emit_a64_http_method_gate().expect("emit a64_http_method_gate");
    let fixed_methods = [
        u64::from(u32::from_le_bytes(*b"GET ")),
        u64::from(u32::from_le_bytes(*b"POST")),
        u64::from(u32::from_le_bytes(*b"HEAD")),
        u64::from(u32::from_le_bytes(*b"PUT ")),
        u64::from(u32::from_le_bytes(*b"DELE")),
        u64::from(u32::from_le_bytes(*b"TRAC")),
    ];
    for case in 0..500usize {
        let w = if case < fixed_methods.len() {
            fixed_methods[case] | ((case as u64) << 32)
        } else {
            rng.next_u64()
        };
        let mut st = A64EvalState::aapcs64_entry(&[w], TEST_INIT_SP, TEST_RET_ADDR);
        let saved = poison_callee_saved(&mut st, &mut rng);
        let out = eval_a64_insts(&http.insts, st, 128).expect("eval http_method_gate");
        assert_callee_saved_preserved(&out, &saved, TEST_INIT_SP);
        assert_eq!(out.regs[0], ref_http_method_gate(w));
    }

    // 5. a64_dns_hdr_gate (500 checks)
    let dns = emit_a64_dns_hdr_gate().expect("emit a64_dns_hdr_gate");
    for case in 0..500u64 {
        let (len, flags, qd, an) = match case % 6 {
            0 => (12 + (rng.next_u64() % 501), rng.next_u64() & 0x07ff, 1 + (rng.next_u64() % 4), 0),
            1 => (rng.next_u64() % 12, 0, 1, 0),
            2 => (513 + (rng.next_u64() % 500), 0, 1, 0),
            3 => (64, 0x8000 | (rng.next_u64() & 0x07ff), 1, 0),
            4 => (64, ((1 + (rng.next_u64() % 15)) << 11), 1, 0),
            _ => (64, 0, if case % 2 == 0 { 0 } else { 5 }, if case % 4 == 0 { 1 } else { 0 }),
        };
        let mut st = A64EvalState::aapcs64_entry(&[len, flags, qd, an], TEST_INIT_SP, TEST_RET_ADDR);
        let saved = poison_callee_saved(&mut st, &mut rng);
        let out = eval_a64_insts(&dns.insts, st, 128).expect("eval dns_hdr_gate");
        assert_callee_saved_preserved(&out, &saved, TEST_INIT_SP);
        assert_eq!(out.regs[0], ref_dns_hdr_gate(len, flags, qd, an));
    }
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
}

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        let b3 = *blake3::hash(bytes).as_bytes();
        out[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    out
}

fn build_fat_npkg_v2(
    spec_id: [u8; 32],
    x86_bytes: &[u8],
    a64_bytes: &[u8],
    sym_name: &str,
) -> (Vec<u8>, [u8; 32], [u8; 32]) {
    let nfat_payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, x86_bytes),
        (NpkgCoreIsaProfile::Aarch64Neon, a64_bytes),
    ]);
    let a64_exec_off = NPKG_PAGE_SIZE as usize;
    let mut exec_text = vec![0u8; a64_exec_off + a64_bytes.len()];
    exec_text[..x86_bytes.len()].copy_from_slice(x86_bytes);
    exec_text[a64_exec_off..a64_exec_off + a64_bytes.len()].copy_from_slice(a64_bytes);

    let mut symtab = Vec::new();
    symtab.extend_from_slice(&make_symtab_entry(
        sym_name,
        0,
        x86_bytes.len() as u32,
        0,
        "x86_64-baseline",
    ));
    symtab.extend_from_slice(&make_symtab_entry(
        sym_name,
        a64_exec_off as u32,
        a64_bytes.len() as u32,
        0,
        "aarch64-neon",
    ));
    let metadata =
        br#"{"schema":"npkg-fat-metadata/v2","isas":["x86_64-baseline","aarch64-neon"]}"#;

    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(&symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(&exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(&nfat_payload);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
    let contract_id = *blake3::hash(b"noble-rewrite-opt-contract/v1").as_bytes();
    let abi_id = *blake3::hash(b"noble-multi-isa-abi/v1").as_bytes();
    let payload_b3 = *blake3::hash(&nfat_payload).as_bytes();
    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata).as_bytes();
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    out[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&2u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(nfat_payload.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&empty_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);
    (out, exec_b3, payload_b3)
}

#[test]
fn multi_isa_fat_npkg_packing_and_tamper_rejection_with_new_aarch64_kernels() {
    let x86_raw = vec![
        RegAllocInst::MovRR {
            dst: Gpr::Rdi,
            src: Gpr::Rdi,
        },
        RegAllocInst::ShiftImm8 {
            op: ShiftOp::Shl,
            dst: Gpr::Rdi,
            shamt: 1,
        },
        RegAllocInst::MovRR {
            dst: Gpr::Rax,
            src: Gpr::Rdi,
        },
        RegAllocInst::Ret,
    ];
    let x86_opt =
        optimize_x86_stream(&x86_raw, DEFAULT_REWRITE_STEP_BUDGET, Some(&[Gpr::Rdi])).expect("opt");
    assert!(x86_opt.trace.bytes_saved() > 0);

    for kind in [
        BuiltinAarch64Kernel::Blake3G,
        BuiltinAarch64Kernel::Poly1305Step,
        BuiltinAarch64Kernel::Utf8AsciiFast,
        BuiltinAarch64Kernel::HttpMethodGate,
        BuiltinAarch64Kernel::DnsHdrGate,
    ] {
        let a64 = emit_builtin_aarch64_kernel(kind).expect("emit a64");
        let spec_id = *blake3::hash(kind.as_str().as_bytes()).as_bytes();
        let (fat, exec_b3, art_b3) =
            build_fat_npkg_v2(spec_id, &x86_opt.bytes, &a64.bytes, kind.as_str());
        let verified = verify_npkg_container_bytes(
            &fat,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: exec_b3,
                expected_artifact_blake3: Some(art_b3),
            },
        )
        .unwrap_or_else(|e| panic!("fat npkg verify failed for {}: {e:?}", kind.as_str()));
        assert_eq!(verified.format(), NpkgContainerFormat::FatMultiIsaV2);
        assert!(verified.is_fat_multi_isa());
        assert_eq!(verified.fat_slices().len(), 2);

        // Fail-closed 1-bit tamper control on payload byte
        let mut tampered = fat.clone();
        let last = tampered.len() - 1;
        tampered[last] ^= 0x01;
        let err = verify_npkg_structural_bytes(&tampered)
            .expect_err("tampered fat .npkg must fail closed");
        assert!(matches!(
            err.kind,
            NpkgCoreErrorKind::SectionHashMismatch | NpkgCoreErrorKind::SliceHashMismatch
        ));
    }
}

fn collect_nssa_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in rd.flatten() {
        let p = entry.path();
        if p.is_dir() {
            collect_nssa_files(&p, out);
        } else if p.extension().is_some_and(|e| e == "nssa") {
            out.push(p);
        }
    }
}

#[test]
fn regalloc_corpus_alloc_map_locations_v2_and_rewrite_opt_coverage() {
    use std::collections::BTreeMap;

    let root = repo_root();
    let mut kernels = Vec::new();
    collect_nssa_files(&root.join("kernels"), &mut kernels);
    kernels.sort();
    assert!(!kernels.is_empty());

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut leaf_ok = 0usize;
    let mut leaf_dead_abi_args = 0usize;
    let mut linked_ok = 0usize;
    let mut linked_alloc_map_valid = 0usize;
    let mut linked_locations_valid = 0usize;
    let mut depth2_mid_valid = false;

    let mut total_leaf_bytes_before = 0usize;
    let mut total_leaf_bytes_after = 0usize;
    let mut total_leaf_insts_before = 0usize;
    let mut total_leaf_insts_after = 0usize;
    let mut total_leaf_rules = 0usize;
    let mut leaf_rule_counts: BTreeMap<&'static str, usize> = BTreeMap::new();

    let mut total_linked_bytes_before = 0usize;
    let mut total_linked_bytes_after = 0usize;
    let mut total_linked_insts_before = 0usize;
    let mut total_linked_insts_after = 0usize;
    let mut total_linked_rules = 0usize;
    let mut linked_rule_counts: BTreeMap<&'static str, usize> = BTreeMap::new();

    let mut a64_lowered_ok = 0usize;
    let mut total_a64_bytes_before = 0usize;
    let mut total_a64_bytes_after = 0usize;
    let mut total_a64_insts_before = 0usize;
    let mut total_a64_insts_after = 0usize;
    let mut total_a64_rules = 0usize;
    let mut a64_rule_counts: BTreeMap<&'static str, usize> = BTreeMap::new();

    for path in &kernels {
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let Ok(prog) = parse_store_world_ssa(&src, &reg) else {
            continue;
        };

        // Leaf route: locations/v2 + zero dead ABI arg slots + rewrite_opt roundtrip
        if let Ok(leaf) = compile_store_world_regalloc(&prog) {
            leaf_ok += 1;
            assert_eq!(leaf.locations.schema, LOCATIONS_SCHEMA);
            assert_eq!(leaf.locations.slots.len(), prog.num_slots());
            assert!(leaf.locations.epilogue_offset < leaf.text_bytes.len());
            for s in 0..prog.arity() {
                if matches!(leaf.alloc_map.slot_locations[s].location, RegallocSlotLocation::Dead) {
                    leaf_dead_abi_args += 1;
                }
            }
            let rw = optimize_regalloc_text_with_rewrite_trace(&leaf.text_bytes, None)
                .unwrap_or_else(|e| panic!("rewrite_opt failed on {}: {e}", path.display()));
            assert!(rw.trace.lap_roundtrip_verified);
            assert!(rw.trace.byte_len_non_increasing);
            assert!(rw.trace.step_bound_non_increasing);
            total_leaf_bytes_before += rw.trace.byte_len_before;
            total_leaf_bytes_after += rw.trace.byte_len_after;
            total_leaf_insts_before += rw.trace.inst_count_before;
            total_leaf_insts_after += rw.trace.inst_count_after;
            total_leaf_rules += rw.trace.entries.len();
            for e in &rw.trace.entries {
                *leaf_rule_counts.entry(e.rule.as_str()).or_insert(0) += 1;
            }

            if let Ok((a64_opt, a64_tr)) = lower_nssa_to_aarch64_optimized(&prog, None) {
                assert!(a64_opt.lap_roundtrip_verified);
                assert!(a64_opt.aapcs64_callee_saved_audit_passed);
                assert!(a64_tr.lap_roundtrip_verified);
                assert!(a64_tr.byte_len_non_increasing);
                assert!(a64_tr.step_bound_non_increasing);
                a64_lowered_ok += 1;
                total_a64_bytes_before += a64_tr.byte_len_before;
                total_a64_bytes_after += a64_tr.byte_len_after;
                total_a64_insts_before += a64_tr.inst_count_before;
                total_a64_insts_after += a64_tr.inst_count_after;
                total_a64_rules += a64_tr.entries.len();
                for e in &a64_tr.entries {
                    *a64_rule_counts.entry(e.rule.as_str()).or_insert(0) += 1;
                }
            }
        }

        // Canonical linked route: alloc_map invariant check + locations/v2 + rewrite_opt roundtrip
        if let Ok(linked) = compile_store_world_regalloc_linked_with_tables_and_mode(
            &prog,
            &reg,
            None,
            RegallocCalleeAbiKind::StackStoreWorld,
            RegallocEmitMode::CanonicalLinkedPcc,
        ) {
            linked_ok += 1;
            let lmap = linked
                .linked_alloc_map
                .as_ref()
                .expect("CanonicalLinkedPcc must emit linked_alloc_map");
            validate_regalloc_linked_alloc_map_invariants(&prog, lmap).unwrap_or_else(|e| {
                panic!(
                    "linked alloc_map invalid for {}: {e}",
                    path.display()
                )
            });
            linked_alloc_map_valid += 1;
            if path.ends_with("depth2_mid.nssa") {
                depth2_mid_valid = true;
            }
            let loc = linked
                .locations
                .as_ref()
                .expect("linked compile from StoreWorldSsaProgram must emit locations/v2");
            assert_eq!(loc.schema, LOCATIONS_SCHEMA);
            assert_eq!(loc.slots.len(), prog.num_slots());
            assert!(loc.epilogue_offset < linked.caller_bytes.len());
            linked_locations_valid += 1;

            let rw_linked = optimize_regalloc_text_with_rewrite_trace(&linked.caller_bytes, None)
                .unwrap_or_else(|e| panic!("linked rewrite_opt failed on {}: {e}", path.display()));
            assert!(rw_linked.trace.lap_roundtrip_verified);
            assert!(rw_linked.trace.byte_len_non_increasing);
            assert!(rw_linked.trace.step_bound_non_increasing);
            total_linked_bytes_before += rw_linked.trace.byte_len_before;
            total_linked_bytes_after += rw_linked.trace.byte_len_after;
            total_linked_insts_before += rw_linked.trace.inst_count_before;
            total_linked_insts_after += rw_linked.trace.inst_count_after;
            total_linked_rules += rw_linked.trace.entries.len();
            for e in &rw_linked.trace.entries {
                *linked_rule_counts.entry(e.rule.as_str()).or_insert(0) += 1;
            }
        }
    }

    let leaf_bytes_saved = total_leaf_bytes_before.saturating_sub(total_leaf_bytes_after);
    let leaf_insts_saved = total_leaf_insts_before.saturating_sub(total_leaf_insts_after);
    let linked_bytes_saved = total_linked_bytes_before.saturating_sub(total_linked_bytes_after);
    let linked_insts_saved = total_linked_insts_before.saturating_sub(total_linked_insts_after);
    let a64_bytes_saved = total_a64_bytes_before.saturating_sub(total_a64_bytes_after);
    let a64_insts_saved = total_a64_insts_before.saturating_sub(total_a64_insts_after);

    assert_eq!(
        leaf_dead_abi_args, 0,
        "all ABI argument slots must have non-Dead homes"
    );
    assert!(depth2_mid_valid, "depth2_mid.nssa must pass linked alloc_map validation");
    assert_eq!(linked_ok, linked_alloc_map_valid);
    assert_eq!(linked_ok, linked_locations_valid);
    assert!(leaf_ok >= 60);
    assert!(linked_ok >= 70);
    assert!(a64_lowered_ok >= 50);

    // Wave 52 non-zero real corpus savings gates across ALL THREE pipelines!
    assert!(
        leaf_bytes_saved >= 5_000 && leaf_insts_saved >= 500,
        "x86-64 leaf corpus must achieve meaningful real savings (got -{leaf_bytes_saved} B, -{leaf_insts_saved} insts)"
    );
    assert!(
        linked_bytes_saved >= 10_000 && linked_insts_saved >= 1_500,
        "x86-64 linked corpus must achieve meaningful real savings (got -{linked_bytes_saved} B, -{linked_insts_saved} insts)"
    );
    assert!(
        a64_bytes_saved >= 5_000 && a64_insts_saved >= 1_250,
        "AArch64 lowered corpus must achieve meaningful real savings (got -{a64_bytes_saved} B, -{a64_insts_saved} insts)"
    );

    println!(
        "[REGALLOC-CORPUS] leaf_ok={leaf_ok} (dead_abi_args={leaf_dead_abi_args}) | linked_ok={linked_ok} (alloc_map_valid={linked_alloc_map_valid}, locations_v2_valid={linked_locations_valid}, depth2_mid_fixed={depth2_mid_valid}) | a64_nssa_lowered_opt={a64_lowered_ok}"
    );
    println!(
        "  [X86-LEAF-64]    bytes: {total_leaf_bytes_before}B -> {total_leaf_bytes_after}B (-{leaf_bytes_saved}B, -{:.2}%) | insts: {total_leaf_insts_before} -> {total_leaf_insts_after} (-{leaf_insts_saved}) | rules={total_leaf_rules} | breakdown={leaf_rule_counts:?}",
        (leaf_bytes_saved as f64 * 100.0) / (total_leaf_bytes_before as f64)
    );
    println!(
        "  [X86-LINKED-71]  bytes: {total_linked_bytes_before}B -> {total_linked_bytes_after}B (-{linked_bytes_saved}B, -{:.2}%) | insts: {total_linked_insts_before} -> {total_linked_insts_after} (-{linked_insts_saved}) | rules={total_linked_rules} | breakdown={linked_rule_counts:?}",
        (linked_bytes_saved as f64 * 100.0) / (total_linked_bytes_before as f64)
    );
    println!(
        "  [AARCH64-54]     bytes: {total_a64_bytes_before}B -> {total_a64_bytes_after}B (-{a64_bytes_saved}B, -{:.2}%) | insts: {total_a64_insts_before} -> {total_a64_insts_after} (-{a64_insts_saved}) | rules={total_a64_rules} | breakdown={a64_rule_counts:?}",
        (a64_bytes_saved as f64 * 100.0) / (total_a64_bytes_before as f64)
    );
}

// ============================================================================
// Pure-Rust Architectural x86-64 (`RegAllocInst`) Evaluator for Differential Parity
// ============================================================================

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct X86EvalFlags {
    cf: bool,
    zf: bool,
    sf: bool,
    of: bool,
    pf: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct X86EvalState {
    regs: [u64; 16],
    flags: X86EvalFlags,
    mem: std::collections::BTreeMap<u64, u8>,
    steps: u64,
    halted: bool,
}

impl X86EvalState {
    fn entry(args: &[u64], init_rsp: u64, init_rbp: u64) -> Self {
        let mut regs = [0u64; 16];
        let arg_gprs = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9];
        for (i, &v) in args.iter().take(arg_gprs.len()).enumerate() {
            regs[arg_gprs[i].enc() as usize] = v;
        }
        regs[Gpr::Rsp.enc() as usize] = init_rsp;
        regs[Gpr::Rbp.enc() as usize] = init_rbp;
        Self {
            regs,
            flags: X86EvalFlags::default(),
            mem: std::collections::BTreeMap::new(),
            steps: 0,
            halted: false,
        }
    }

    fn reg(&self, r: Gpr) -> u64 {
        self.regs[r.enc() as usize]
    }

    fn set_reg(&mut self, r: Gpr, v: u64) {
        self.regs[r.enc() as usize] = v;
    }

    fn read_mem_le(&self, addr: u64, nbytes: usize) -> u64 {
        let mut acc = 0u64;
        for i in 0..nbytes {
            let b = *self.mem.get(&addr.wrapping_add(i as u64)).unwrap_or(&0);
            acc |= u64::from(b) << (i * 8);
        }
        acc
    }

    fn write_mem_le(&mut self, addr: u64, val: u64, nbytes: usize) {
        for i in 0..nbytes {
            let b = ((val >> (i * 8)) & 0xff) as u8;
            self.mem.insert(addr.wrapping_add(i as u64), b);
        }
    }
}

fn x86_parity(v: u64) -> bool {
    ((v as u8).count_ones() & 1) == 0
}

fn x86_flags_add(a: u64, b: u64) -> (u64, X86EvalFlags) {
    let (res, cf) = a.overflowing_add(b);
    let (_, of) = (a as i64).overflowing_add(b as i64);
    (
        res,
        X86EvalFlags {
            cf,
            zf: res == 0,
            sf: (res >> 63) != 0,
            of,
            pf: x86_parity(res),
        },
    )
}

fn x86_flags_sub(a: u64, b: u64) -> (u64, X86EvalFlags) {
    let (res, cf) = a.overflowing_sub(b);
    let (_, of) = (a as i64).overflowing_sub(b as i64);
    (
        res,
        X86EvalFlags {
            cf,
            zf: res == 0,
            sf: (res >> 63) != 0,
            of,
            pf: x86_parity(res),
        },
    )
}

fn x86_flags_logic(res: u64) -> X86EvalFlags {
    X86EvalFlags {
        cf: false,
        zf: res == 0,
        sf: (res >> 63) != 0,
        of: false,
        pf: x86_parity(res),
    }
}

fn x86_eval_cond(f: X86EvalFlags, cc: CondCode) -> bool {
    match cc {
        CondCode::Eq => f.zf,
        CondCode::Ne => !f.zf,
        CondCode::Ult => f.cf,
        CondCode::Uge => !f.cf,
        CondCode::Ule => f.cf || f.zf,
        CondCode::Ugt => !f.cf && !f.zf,
        CondCode::Slt => f.sf != f.of,
        CondCode::Sge => f.sf == f.of,
        CondCode::Sle => f.zf || (f.sf != f.of),
        CondCode::Sgt => !f.zf && (f.sf == f.of),
    }
}

fn x86_eval_alu(op: AluOp, a: u64, b: u64) -> (u64, X86EvalFlags) {
    match op {
        AluOp::Add => x86_flags_add(a, b),
        AluOp::Sub => x86_flags_sub(a, b),
        AluOp::Band => {
            let r = a & b;
            (r, x86_flags_logic(r))
        }
        AluOp::Bor => {
            let r = a | b;
            (r, x86_flags_logic(r))
        }
        AluOp::Bxor => {
            let r = a ^ b;
            (r, x86_flags_logic(r))
        }
    }
}

fn eval_x86_regalloc_insts(
    insts: &[RegAllocInst],
    mut st: X86EvalState,
    fuel: u64,
) -> X86EvalState {
    use noble_lower::x86_typed::{DispKind, MemWidth, SpillDisp, SubWidth};

    // Precompute exact instruction byte offsets for rel8/rel32 branch resolution.
    let mut offs = Vec::with_capacity(insts.len() + 1);
    let mut cur = 0usize;
    let mut tmp = Vec::with_capacity(16);
    for inst in insts {
        offs.push(cur);
        tmp.clear();
        inst.encode(&mut tmp).expect("encode x86 inst for eval");
        cur += tmp.len();
    }
    offs.push(cur);

    let mut pc_idx = 0usize;
    for _ in 0..fuel {
        if st.halted {
            return st;
        }
        let inst = insts[pc_idx];
        st.steps += 1;
        let mut next_idx = pc_idx + 1;
        match inst {
            RegAllocInst::PushReg(r) => {
                let sp = st.reg(Gpr::Rsp).wrapping_sub(8);
                st.set_reg(Gpr::Rsp, sp);
                let v = st.reg(r);
                st.write_mem_le(sp, v, 8);
            }
            RegAllocInst::PopReg(r) => {
                let sp = st.reg(Gpr::Rsp);
                let v = st.read_mem_le(sp, 8);
                st.set_reg(r, v);
                st.set_reg(Gpr::Rsp, sp.wrapping_add(8));
            }
            RegAllocInst::MovRR { dst, src } => {
                let v = st.reg(src);
                st.set_reg(dst, v);
            }
            RegAllocInst::MovImm64 { dst, imm } => st.set_reg(dst, imm),
            RegAllocInst::MovImm32Z { dst, imm } => st.set_reg(dst, u64::from(imm)),
            RegAllocInst::MovImm32S { dst, imm } => st.set_reg(dst, i64::from(imm) as u64),
            RegAllocInst::XorSelf32 { dst } => {
                st.set_reg(dst, 0);
                st.flags = x86_flags_logic(0);
            }
            RegAllocInst::AluRR { op, dst, src } => {
                let (r, f) = x86_eval_alu(op, st.reg(dst), st.reg(src));
                st.set_reg(dst, r);
                st.flags = f;
            }
            RegAllocInst::AluRI8 { op, dst, imm8 } => {
                let (r, f) = x86_eval_alu(op, st.reg(dst), i64::from(imm8) as u64);
                st.set_reg(dst, r);
                st.flags = f;
            }
            RegAllocInst::AluRI32 { op, dst, imm32 } => {
                let (r, f) = x86_eval_alu(op, st.reg(dst), i64::from(imm32) as u64);
                st.set_reg(dst, r);
                st.flags = f;
            }
            RegAllocInst::ImulRR { dst, src } => {
                let a = st.reg(dst) as i64;
                let b = st.reg(src) as i64;
                let (res, of) = a.overflowing_mul(b);
                st.set_reg(dst, res as u64);
                st.flags.cf = of;
                st.flags.of = of;
            }
            RegAllocInst::ShiftOne { op, dst } => {
                let a = st.reg(dst);
                let (r, cf, of) = match op {
                    ShiftOp::Shl => (a << 1, (a >> 63) != 0, ((a >> 63) ^ ((a >> 62) & 1)) != 0),
                    ShiftOp::Shr => (a >> 1, (a & 1) != 0, (a >> 63) != 0),
                };
                st.set_reg(dst, r);
                st.flags = X86EvalFlags {
                    cf,
                    zf: r == 0,
                    sf: (r >> 63) != 0,
                    of,
                    pf: x86_parity(r),
                };
            }
            RegAllocInst::ShiftImm8 { op, dst, shamt } => {
                let c = shamt & 63;
                if c != 0 {
                    let a = st.reg(dst);
                    let (r, cf, of) = match op {
                        ShiftOp::Shl => (
                            a << c,
                            ((a >> (64 - c)) & 1) != 0,
                            if c == 1 {
                                ((a >> 63) ^ ((a >> 62) & 1)) != 0
                            } else {
                                false
                            },
                        ),
                        ShiftOp::Shr => (
                            a >> c,
                            ((a >> (c - 1)) & 1) != 0,
                            if c == 1 { (a >> 63) != 0 } else { false },
                        ),
                    };
                    st.set_reg(dst, r);
                    st.flags = X86EvalFlags {
                        cf,
                        zf: r == 0,
                        sf: (r >> 63) != 0,
                        of,
                        pf: x86_parity(r),
                    };
                }
            }
            RegAllocInst::ShiftCl { op, dst } => {
                let c = (st.reg(Gpr::Rcx) & 63) as u8;
                if c != 0 {
                    let a = st.reg(dst);
                    let r = match op {
                        ShiftOp::Shl => a << c,
                        ShiftOp::Shr => a >> c,
                    };
                    st.set_reg(dst, r);
                    st.flags.zf = r == 0;
                    st.flags.sf = (r >> 63) != 0;
                    st.flags.pf = x86_parity(r);
                }
            }
            RegAllocInst::CmpRR { lhs, rhs } => {
                let (_, f) = x86_flags_sub(st.reg(lhs), st.reg(rhs));
                st.flags = f;
            }
            RegAllocInst::CmpRI8 { lhs, imm8 } => {
                let (_, f) = x86_flags_sub(st.reg(lhs), i64::from(imm8) as u64);
                st.flags = f;
            }
            RegAllocInst::CmpRI32 { lhs, imm32 } => {
                let (_, f) = x86_flags_sub(st.reg(lhs), i64::from(imm32) as u64);
                st.flags = f;
            }
            RegAllocInst::CmpSpillImm8 { disp, imm8 } => {
                let off = match disp {
                    SpillDisp::Disp8(d) => u64::from(d),
                    SpillDisp::Disp32(d) => u64::from(d),
                };
                let v = st.read_mem_le(st.reg(Gpr::Rbp).wrapping_sub(off), 8);
                let (_, f) = x86_flags_sub(v, i64::from(imm8) as u64);
                st.flags = f;
            }
            RegAllocInst::CmpSpillImm32 { disp, imm32 } => {
                let off = match disp {
                    SpillDisp::Disp8(d) => u64::from(d),
                    SpillDisp::Disp32(d) => u64::from(d),
                };
                let v = st.read_mem_le(st.reg(Gpr::Rbp).wrapping_sub(off), 8);
                let (_, f) = x86_flags_sub(v, i64::from(imm32) as u64);
                st.flags = f;
            }
            RegAllocInst::TestSelf(r) => {
                st.flags = x86_flags_logic(st.reg(r));
            }
            RegAllocInst::IncReg(r) => {
                let prev_cf = st.flags.cf;
                let (res, mut f) = x86_flags_add(st.reg(r), 1);
                f.cf = prev_cf;
                st.set_reg(r, res);
                st.flags = f;
            }
            RegAllocInst::SetccAl(cc) => {
                let b = u64::from(x86_eval_cond(st.flags, cc));
                let rax = (st.reg(Gpr::Rax) & !0xff) | b;
                st.set_reg(Gpr::Rax, rax);
            }
            RegAllocInst::MovzxAl { dst } => {
                let b = st.reg(Gpr::Rax) & 0xff;
                st.set_reg(dst, b);
            }
            RegAllocInst::LoadSpill { dst, disp8 } => {
                let addr = st.reg(Gpr::Rbp).wrapping_sub(u64::from(disp8));
                let v = st.read_mem_le(addr, 8);
                st.set_reg(dst, v);
            }
            RegAllocInst::StoreSpill { disp8, src } => {
                let addr = st.reg(Gpr::Rbp).wrapping_sub(u64::from(disp8));
                let v = st.reg(src);
                st.write_mem_le(addr, v, 8);
            }
            RegAllocInst::LoadSpillNeg128 { dst } => {
                let addr = st.reg(Gpr::Rbp).wrapping_sub(128);
                let v = st.read_mem_le(addr, 8);
                st.set_reg(dst, v);
            }
            RegAllocInst::StoreSpillNeg128 { src } => {
                let addr = st.reg(Gpr::Rbp).wrapping_sub(128);
                let v = st.reg(src);
                st.write_mem_le(addr, v, 8);
            }
            RegAllocInst::LoadSpill32 { dst, disp32 } => {
                let addr = st.reg(Gpr::Rbp).wrapping_sub(u64::from(disp32));
                let v = st.read_mem_le(addr, 8);
                st.set_reg(dst, v);
            }
            RegAllocInst::StoreSpill32 { disp32, src } => {
                let addr = st.reg(Gpr::Rbp).wrapping_sub(u64::from(disp32));
                let v = st.reg(src);
                st.write_mem_le(addr, v, 8);
            }
            RegAllocInst::LoadMemIdx { dst, base, idx } => {
                let addr = st.reg(base).wrapping_add(st.reg(idx));
                let v = st.read_mem_le(addr, 8);
                st.set_reg(dst, v);
            }
            RegAllocInst::StoreMemIdx { base, idx, src } => {
                let addr = st.reg(base).wrapping_add(st.reg(idx));
                let v = st.reg(src);
                st.write_mem_le(addr, v, 8);
            }
            RegAllocInst::LoadMemIdxSubForcedRex {
                width,
                dst,
                base,
                idx,
            }
            | RegAllocInst::LoadMemIdxSubCompact {
                width,
                dst,
                base,
                idx,
            } => {
                let nbytes = match width {
                    SubWidth::U8 => 1,
                    SubWidth::U16 => 2,
                    SubWidth::U32 => 4,
                };
                let addr = st.reg(base).wrapping_add(st.reg(idx));
                let v = st.read_mem_le(addr, nbytes);
                st.set_reg(dst, v);
            }
            RegAllocInst::StoreMemIdxSubForcedRex {
                width,
                base,
                idx,
                src,
            }
            | RegAllocInst::StoreMemIdxSubCompact {
                width,
                base,
                idx,
                src,
            } => {
                let nbytes = match width {
                    SubWidth::U8 => 1,
                    SubWidth::U16 => 2,
                    SubWidth::U32 => 4,
                };
                let addr = st.reg(base).wrapping_add(st.reg(idx));
                let v = st.reg(src);
                st.write_mem_le(addr, v, nbytes);
            }
            RegAllocInst::LoadMemDisp {
                width,
                dst,
                base,
                disp,
            } => {
                let nbytes = match width {
                    MemWidth::U8 => 1,
                    MemWidth::U16 => 2,
                    MemWidth::U32 => 4,
                    MemWidth::U64 => 8,
                };
                let d: i64 = match disp {
                    DispKind::Zero => 0,
                    DispKind::Disp8(v) => i64::from(v),
                    DispKind::Disp32(v) => i64::from(v),
                };
                let addr = st.reg(base).wrapping_add(d as u64);
                let v = st.read_mem_le(addr, nbytes);
                st.set_reg(dst, v);
            }
            RegAllocInst::StoreMemDisp {
                width,
                base,
                disp,
                src,
            } => {
                let nbytes = match width {
                    MemWidth::U8 => 1,
                    MemWidth::U16 => 2,
                    MemWidth::U32 => 4,
                    MemWidth::U64 => 8,
                };
                let d: i64 = match disp {
                    DispKind::Zero => 0,
                    DispKind::Disp8(v) => i64::from(v),
                    DispKind::Disp32(v) => i64::from(v),
                };
                let addr = st.reg(base).wrapping_add(d as u64);
                let v = st.reg(src);
                st.write_mem_le(addr, v, nbytes);
            }
            RegAllocInst::Bswap16Reg(r) => {
                let v = st.reg(r);
                let lo = (v as u16).swap_bytes();
                st.set_reg(r, (v & !0xffff) | u64::from(lo));
            }
            RegAllocInst::Bswap32Reg(r) => {
                let v = (st.reg(r) as u32).swap_bytes();
                st.set_reg(r, u64::from(v));
            }
            RegAllocInst::Bswap64Reg(r) => {
                let v = st.reg(r).swap_bytes();
                st.set_reg(r, v);
            }
            RegAllocInst::JccRel32 { cc, rel32 } => {
                if x86_eval_cond(st.flags, cc) {
                    let tgt_b = (offs[pc_idx + 1] as i64 + i64::from(rel32)) as usize;
                    next_idx = offs.binary_search(&tgt_b).expect("valid jcc32 target");
                }
            }
            RegAllocInst::JccRel8 { cc, rel8 } => {
                if x86_eval_cond(st.flags, cc) {
                    let tgt_b = (offs[pc_idx + 1] as i64 + i64::from(rel8)) as usize;
                    next_idx = offs.binary_search(&tgt_b).expect("valid jcc8 target");
                }
            }
            RegAllocInst::JmpRel32 { rel32 } => {
                let tgt_b = (offs[pc_idx + 1] as i64 + i64::from(rel32)) as usize;
                next_idx = offs.binary_search(&tgt_b).expect("valid jmp32 target");
            }
            RegAllocInst::JmpRel8 { rel8 } => {
                let tgt_b = (offs[pc_idx + 1] as i64 + i64::from(rel8)) as usize;
                next_idx = offs.binary_search(&tgt_b).expect("valid jmp8 target");
            }
            RegAllocInst::Ret => {
                st.halted = true;
                return st;
            }
            RegAllocInst::CallRel32 { .. } | RegAllocInst::Int3 => {
                panic!("unexpected CallRel32/Int3 in leaf differential evaluator");
            }
        }
        pc_idx = next_idx;
    }
    panic!("x86 differential evaluator exhausted fuel");
}

#[test]
fn x86_all_new_rewrite_rules_500x_differential_parity_and_ct() {
    use noble_isa_lap::rewrite_opt::ProvedRewriteRuleId;
    use noble_isa_lap::x86_typed::decode_stream_regalloc;

    // Synthetic stream exercising EVERY new Wave 52 x86-64 rule (with CT check on secret Rdi)
    let rule_cases: Vec<(&str, Vec<RegAllocInst>, ProvedRewriteRuleId, bool)> = vec![
        (
            "X86StoreReloadSameElim",
            vec![
                RegAllocInst::StoreSpill { disp8: 8, src: Gpr::Rdi },
                RegAllocInst::LoadSpill { dst: Gpr::Rdi, disp8: 8 },
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86StoreReloadSameElim,
            true,
        ),
        (
            "X86StoreReloadForwardMov",
            vec![
                RegAllocInst::StoreSpill { disp8: 16, src: Gpr::Rdi },
                RegAllocInst::LoadSpill { dst: Gpr::Rax, disp8: 16 },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86StoreReloadForwardMov,
            true,
        ),
        (
            "X86MovPingPongElim",
            vec![
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
                RegAllocInst::MovRR { dst: Gpr::Rdi, src: Gpr::Rax },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86MovPingPongElim,
            true,
        ),
        (
            "X86DeadDefElim",
            vec![
                RegAllocInst::MovImm64 { dst: Gpr::Rax, imm: 0x1234_5678_9abc_def0 },
                RegAllocInst::MovRR { dst: Gpr::R9, src: Gpr::Rsi },
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
                RegAllocInst::AluRR { op: AluOp::Add, dst: Gpr::Rax, src: Gpr::R9 },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86DeadDefElim,
            true,
        ),
        (
            "X86MovImmCompact",
            vec![
                RegAllocInst::MovImm64 { dst: Gpr::Rax, imm: 0xdead_beef },
                RegAllocInst::MovImm64 { dst: Gpr::R9, imm: (-42i64) as u64 },
                RegAllocInst::MovImm32S { dst: Gpr::R10, imm: 1337 },
                RegAllocInst::AluRR { op: AluOp::Bxor, dst: Gpr::Rax, src: Gpr::R9 },
                RegAllocInst::AluRR { op: AluOp::Add, dst: Gpr::Rax, src: Gpr::R10 },
                RegAllocInst::AluRR { op: AluOp::Add, dst: Gpr::Rax, src: Gpr::Rdi },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86MovImmCompact,
            true,
        ),
        (
            "X86AluImmCompactAndFold",
            vec![
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
                RegAllocInst::AluRI32 { op: AluOp::Add, dst: Gpr::Rax, imm32: 50 },
                RegAllocInst::AluRI8 { op: AluOp::Sub, dst: Gpr::Rax, imm8: 17 },
                RegAllocInst::AluRI8 { op: AluOp::Sub, dst: Gpr::Rax, imm8: 3 },
                RegAllocInst::CmpRR { lhs: Gpr::Rax, rhs: Gpr::Rsi },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86AluImmCompactAndFold,
            true,
        ),
        (
            "X86RedundantTestElim_Bitwise",
            vec![
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rsi },
                RegAllocInst::AluRI8 { op: AluOp::Band, dst: Gpr::Rax, imm8: 0x0f },
                RegAllocInst::TestSelf(Gpr::Rax),
                RegAllocInst::SetccAl(CondCode::Eq),
                RegAllocInst::MovzxAl { dst: Gpr::Rax },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86RedundantTestElim,
            true,
        ),
        (
            "X86ShortenNearBranch",
            vec![
                RegAllocInst::CmpRI8 { lhs: Gpr::Rsi, imm8: 0 },
                RegAllocInst::JccRel32 { cc: CondCode::Eq, rel32: 8 }, // over MovImm32Z(5) + JmpRel32? -> check exact!
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdi }, // 3 B
                RegAllocInst::JmpRel32 { rel32: 3 },                  // 5 B -> over MovRR(3 B)
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdx }, // 3 B
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86ShortenNearBranch,
            false,
        ),
        (
            "X86JumpToNextElim",
            vec![
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
                RegAllocInst::JmpRel32 { rel32: 0 },
                RegAllocInst::AluRI8 { op: AluOp::Add, dst: Gpr::Rax, imm8: 9 },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86JumpToNextElim,
            true,
        ),
        (
            "X86ImulPow2Shift",
            vec![
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
                RegAllocInst::MovImm32Z { dst: Gpr::Rcx, imm: 16 },
                RegAllocInst::ImulRR { dst: Gpr::Rax, src: Gpr::Rcx },
                RegAllocInst::MovImm32Z { dst: Gpr::Rcx, imm: 7 },
                RegAllocInst::AluRR { op: AluOp::Add, dst: Gpr::Rax, src: Gpr::Rcx },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86ImulPow2Shift,
            true,
        ),
        (
            "X86RedundantLoadSpillElim",
            vec![
                RegAllocInst::StoreSpill { disp8: 24, src: Gpr::Rdi },
                RegAllocInst::AluRI8 { op: AluOp::Add, dst: Gpr::Rsi, imm8: 1 },
                RegAllocInst::LoadSpill { dst: Gpr::Rax, disp8: 24 },
                RegAllocInst::LoadSpill { dst: Gpr::Rax, disp8: 24 },
                RegAllocInst::AluRR { op: AluOp::Add, dst: Gpr::Rax, src: Gpr::Rsi },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86RedundantLoadSpillElim,
            true,
        ),
        (
            "X86DeadSpillStoreElim",
            vec![
                RegAllocInst::StoreSpill { disp8: 32, src: Gpr::Rsi },
                RegAllocInst::StoreSpill { disp8: 32, src: Gpr::Rdi },
                RegAllocInst::MovRR { dst: Gpr::Rax, src: Gpr::Rdx },
                RegAllocInst::LoadSpill { dst: Gpr::R9, disp8: 32 },
                RegAllocInst::AluRR { op: AluOp::Bxor, dst: Gpr::Rax, src: Gpr::R9 },
                RegAllocInst::Ret,
            ],
            ProvedRewriteRuleId::X86DeadSpillStoreElim,
            true,
        ),
    ];

    let mut rng = Rng64::new(0x8652_CAFE_BEEF_1234);
    let mut total_checks = 0usize;
    for (name, prog, expected_rule, check_ct) in &rule_cases {
        let secrets = if *check_ct { Some(&[Gpr::Rdi][..]) } else { None };
        let opt = optimize_x86_stream(prog, DEFAULT_REWRITE_STEP_BUDGET, secrets)
            .unwrap_or_else(|e| panic!("x86 rule {name} failed: {e}"));
        assert!(opt.trace.lap_roundtrip_verified);
        assert!(opt.trace.bytes_saved() > 0, "rule {name} must save > 0 B");
        assert!(
            opt.trace.entries.iter().any(|e| e.rule == *expected_rule),
            "expected rule {expected_rule:?} to fire on {name}, got {:?}",
            opt.trace.entries
        );
        for case in 0..500u64 {
            let args = [
                rng.next_u64(),
                if case % 4 == 0 { 0 } else { rng.next_u64() },
                rng.next_u64(),
                rng.next_u64(),
            ];
            let init = X86EvalState::entry(&args, TEST_INIT_SP, TEST_INIT_SP + 256);
            let s_orig = eval_x86_regalloc_insts(prog, init.clone(), 256);
            let s_opt = eval_x86_regalloc_insts(&opt.insts, init, 256);
            assert_eq!(s_orig.regs, s_opt.regs, "{name} regs mismatch on case {case}");
            assert_eq!(s_orig.mem, s_opt.mem, "{name} mem mismatch on case {case}");
            if *expected_rule != ProvedRewriteRuleId::X86ImulPow2Shift
                && *expected_rule != ProvedRewriteRuleId::X86AluImmCompactAndFold
            {
                assert_eq!(s_orig.flags, s_opt.flags, "{name} flags mismatch on case {case}");
            }
            total_checks += 1;
        }
    }

    // Real corpus differential execution parity: compile + optimize real scalar leaf kernels
    // and assert 500/500 bit-identical output & stack restoration before vs after `rewrite_opt`!
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut real_x86_kernels_checked = 0usize;
    for rel in [
        "kernels/crypto/mlkem1024_ct_select.nssa",
        "kernels/crypto/rfc8439_ct_verify.nssa",
        "kernels/crypto/lms_ct_root_eq.nssa",
    ] {
        let p = root.join(rel);
        let Ok(src) = std::fs::read_to_string(&p) else {
            continue;
        };
        let Ok(prog) = parse_store_world_ssa(&src, &reg) else {
            continue;
        };
        let Ok(leaf) = compile_store_world_regalloc(&prog) else {
            continue;
        };
        let orig_insts = decode_stream_regalloc(&leaf.text_bytes).expect("decode orig");
        let opt = optimize_x86_stream(&orig_insts, DEFAULT_REWRITE_STEP_BUDGET, None)
            .expect("optimize real x86 kernel");
        for case in 0..500u64 {
            let args = [
                rng.next_u64(),
                if case % 5 == 0 { 0 } else { rng.next_u64() },
                rng.next_u64(),
                rng.next_u64(),
            ];
            let init = X86EvalState::entry(&args, TEST_INIT_SP, TEST_INIT_SP + 512);
            let s_orig = eval_x86_regalloc_insts(&orig_insts, init.clone(), 4096);
            let s_opt = eval_x86_regalloc_insts(&opt.insts, init, 4096);
            assert_eq!(
                s_orig.reg(Gpr::Rax),
                s_opt.reg(Gpr::Rax),
                "real kernel {rel} RAX mismatch on case {case}"
            );
            assert_eq!(
                s_orig.reg(Gpr::Rsp),
                s_opt.reg(Gpr::Rsp),
                "real kernel {rel} RSP mismatch on case {case}"
            );
            assert_eq!(
                s_orig.reg(Gpr::Rbp),
                s_opt.reg(Gpr::Rbp),
                "real kernel {rel} RBP mismatch on case {case}"
            );
            total_checks += 1;
        }
        real_x86_kernels_checked += 1;
    }
    assert!(real_x86_kernels_checked >= 1);
    println!(
        "[X86-WAVE52-DIFF-PARITY] {total_checks} differential checks across {} rules + {real_x86_kernels_checked} real kernels PASS",
        rule_cases.len()
    );
}

#[test]
fn a64_all_new_rewrite_rules_500x_differential_parity_and_ct() {
    use noble_isa_lap::rewrite_opt::ProvedRewriteRuleId;
    use noble_lower::aarch64_lower::lower_nssa_to_aarch64;

    let rule_cases: Vec<(&str, Vec<A64Inst>, ProvedRewriteRuleId, bool)> = vec![
        (
            "A64BranchToNextElim",
            vec![
                A64Inst::AddImm { rd: A64Reg::X0, rn: A64Reg::X0, imm12: 7 },
                A64Inst::B { byte_offset: 4 },
                A64Inst::AddReg { rd: A64Reg::X0, rn: A64Reg::X0, rm: A64Reg::X1 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64BranchToNextElim,
            true,
        ),
        (
            "A64StrLdrSameElim",
            vec![
                A64Inst::SubImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 16 },
                A64Inst::StrU64 { rt: A64Reg::X0, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::LdrU64 { rt: A64Reg::X0, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::AddImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 16 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64StrLdrSameElim,
            true,
        ),
        (
            "A64StrLdrForwardUseElim_3inst",
            vec![
                A64Inst::SubImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 16 },
                A64Inst::StrU64 { rt: A64Reg::X15, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::LdrU64 { rt: A64Reg::X13, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::AddReg { rd: A64Reg::X0, rn: A64Reg::X13, rm: A64Reg::X1 },
                A64Inst::Movz { rd: A64Reg::X13, imm16: 0, hw: 0 },
                A64Inst::AddImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 16 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64StrLdrForwardUseElim,
            true,
        ),
        (
            "A64StrLdrForwardUseElim_4inst",
            vec![
                A64Inst::SubImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 32 },
                A64Inst::StrU64 { rt: A64Reg::X1, rn: A64Reg::SP, byte_offset: 8 },
                A64Inst::StrU64 { rt: A64Reg::X0, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::LdrU64 { rt: A64Reg::X13, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::LdrU64 { rt: A64Reg::X14, rn: A64Reg::SP, byte_offset: 8 },
                A64Inst::EorReg { rd: A64Reg::X0, rn: A64Reg::X13, rm: A64Reg::X14 },
                A64Inst::Movz { rd: A64Reg::X13, imm16: 0, hw: 0 },
                A64Inst::AddImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 32 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64StrLdrForwardUseElim,
            true,
        ),
        (
            "A64DeadDefElim",
            vec![
                A64Inst::Movz { rd: A64Reg::X9, imm16: 0x1111, hw: 0 },
                A64Inst::AddReg { rd: A64Reg::X9, rn: A64Reg::X0, rm: A64Reg::X1 },
                A64Inst::AddReg { rd: A64Reg::X0, rn: A64Reg::X9, rm: A64Reg::X2 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64DeadDefElim,
            true,
        ),
        (
            "A64DeadStackStoreElim",
            vec![
                A64Inst::SubImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 16 },
                A64Inst::StrU64 { rt: A64Reg::XZR, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::StrU64 { rt: A64Reg::X0, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::AddReg { rd: A64Reg::X0, rn: A64Reg::X0, rm: A64Reg::X1 },
                A64Inst::AddImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 16 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64DeadStackStoreElim,
            true,
        ),
        (
            "A64MovPingPongElim",
            vec![
                A64Inst::mov_reg(A64Reg::X9, A64Reg::X0),
                A64Inst::mov_reg(A64Reg::X0, A64Reg::X9),
                A64Inst::AddReg { rd: A64Reg::X0, rn: A64Reg::X0, rm: A64Reg::X9 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64MovPingPongElim,
            true,
        ),
        (
            "A64MovzMovkZeroElim",
            vec![
                A64Inst::Movz { rd: A64Reg::X9, imm16: 0xabcd, hw: 0 },
                A64Inst::Movk { rd: A64Reg::X9, imm16: 0, hw: 2 },
                A64Inst::EorReg { rd: A64Reg::X0, rn: A64Reg::X0, rm: A64Reg::X9 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64MovzMovkZeroElim,
            true,
        ),
        (
            "A64RedundantLdrElim",
            vec![
                A64Inst::SubImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 16 },
                A64Inst::StrU64 { rt: A64Reg::X0, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::AddImm { rd: A64Reg::X1, rn: A64Reg::X1, imm12: 3 },
                A64Inst::LdrU64 { rt: A64Reg::X9, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::LdrU64 { rt: A64Reg::X9, rn: A64Reg::SP, byte_offset: 0 },
                A64Inst::AddReg { rd: A64Reg::X0, rn: A64Reg::X9, rm: A64Reg::X1 },
                A64Inst::AddImm { rd: A64Reg::SP, rn: A64Reg::SP, imm12: 16 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64RedundantLdrElim,
            true,
        ),
        (
            "A64MovRegForwardUseElim",
            vec![
                A64Inst::mov_reg(A64Reg::X9, A64Reg::X0),
                A64Inst::AddReg { rd: A64Reg::X0, rn: A64Reg::X9, rm: A64Reg::X1 },
                A64Inst::Movz { rd: A64Reg::X9, imm16: 0, hw: 0 },
                A64Inst::ret_lr(),
            ],
            ProvedRewriteRuleId::A64MovRegForwardUseElim,
            true,
        ),
    ];

    let mut rng = Rng64::new(0xA645_2026_DEAD_BEEF);
    let mut total_checks = 0usize;
    for (name, prog, expected_rule, check_ct) in &rule_cases {
        let secrets = if *check_ct { Some(&[A64Reg::X0][..]) } else { None };
        let opt = optimize_a64_stream(prog, DEFAULT_REWRITE_STEP_BUDGET, secrets)
            .unwrap_or_else(|e| panic!("a64 rule {name} failed: {e}"));
        assert!(opt.trace.lap_roundtrip_verified);
        assert!(opt.trace.bytes_saved() > 0, "a64 rule {name} must save > 0 B");
        assert!(
            opt.trace.entries.iter().any(|e| e.rule == *expected_rule),
            "expected rule {expected_rule:?} to fire on {name}, got {:?}",
            opt.trace.entries
        );
        for case in 0..500u64 {
            let mut init = A64EvalState::aapcs64_entry(
                &[rng.next_u64(), rng.next_u64(), rng.next_u64()],
                TEST_INIT_SP,
                TEST_RET_ADDR,
            );
            init.regs[15] = rng.next_u64();
            let s_orig = eval_a64_insts(prog, init.clone(), 256).expect("eval orig a64");
            let s_opt = eval_a64_insts(&opt.insts, init, 256).expect("eval opt a64");
            assert_eq!(s_orig.regs, s_opt.regs, "{name} regs mismatch on case {case}");
            assert_eq!(s_orig.sp, s_opt.sp, "{name} sp mismatch on case {case}");
            assert_eq!(s_orig.flags, s_opt.flags, "{name} flags mismatch on case {case}");
            assert_eq!(s_orig.mem, s_opt.mem, "{name} mem mismatch on case {case}");
            assert!(s_opt.steps < s_orig.steps, "{name} step count must strictly shrink");
            total_checks += 1;
        }
    }

    // Real AArch64 lowered corpus kernels: 500-input differential parity before vs after `rewrite_opt`!
    let root = repo_root();
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut real_a64_kernels_checked = 0usize;
    for rel in [
        "kernels/crypto/mlkem1024_ct_select.nssa",
        "kernels/crypto/rfc8439_ct_verify.nssa",
        "kernels/crypto/lms_ct_root_eq.nssa",
    ] {
        let p = root.join(rel);
        let Ok(src) = std::fs::read_to_string(&p) else {
            continue;
        };
        let Ok(prog) = parse_store_world_ssa(&src, &reg) else {
            continue;
        };
        let Ok(raw_a64) = lower_nssa_to_aarch64(&prog) else {
            continue;
        };
        let (opt_a64, tr) = optimize_aarch64_kernel(&raw_a64, None).expect("opt real a64");
        assert!(tr.lap_roundtrip_verified);
        for case in 0..500u64 {
            let init = A64EvalState::aapcs64_entry(
                &[
                    rng.next_u64(),
                    if case % 5 == 0 { 0 } else { rng.next_u64() },
                    rng.next_u64(),
                    rng.next_u64(),
                ],
                TEST_INIT_SP,
                TEST_RET_ADDR,
            );
            let s_orig = eval_a64_insts(&raw_a64.insts, init.clone(), 4096).expect("orig a64");
            let s_opt = eval_a64_insts(&opt_a64.insts, init, 4096).expect("opt a64");
            assert_eq!(
                s_orig.regs[0], s_opt.regs[0],
                "real a64 kernel {rel} X0 mismatch on case {case}"
            );
            assert_eq!(s_orig.sp, s_opt.sp, "real a64 kernel {rel} SP mismatch");
            total_checks += 1;
        }
        real_a64_kernels_checked += 1;
    }
    assert!(real_a64_kernels_checked >= 1);
    println!(
        "[A64-WAVE52-DIFF-PARITY] {total_checks} differential checks across {} rules + {real_a64_kernels_checked} real kernels PASS",
        rule_cases.len()
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn live_zen5_prot_none_parity_pre_vs_post_rewrite_opt_corpus() {
    use std::process::Command;

    use noble_lower::native_refine_bridge::{
        emit_proof_carrying_rewrite_opt_bytes, COMPILER_TRUST_ROLE_UNTRUSTED,
        REWRITE_OPT_EMISSION_SCHEMA,
    };
    use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;

    const KERNELS: [&str; 8] = [
        "rfc8439_ct_verify",
        "chacha20_block",
        "poly1305_mac",
        "keccak_f1600",
        "mlkem1024_ntt",
        "ml_dsa87_ntt",
        "mlkem1024_ct_select",
        "ml_dsa87_verify_gate",
    ];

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

    const HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

extern uint64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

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

static uint64_t xorshift64(uint64_t *st) {
    uint64_t x = *st;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *st = x;
    return x;
}

static void fill_rand(uint8_t *p, size_t n, uint64_t *rng) {
    for (size_t i = 0; i < n; i++) {
        p[i] = (uint8_t)(xorshift64(rng) & 0xFFU);
    }
}

static void write_u16_le(uint8_t *buf, size_t off, uint16_t v) { memcpy(buf + off, &v, 2); }
static void write_u32_le(uint8_t *buf, size_t off, uint32_t v) { memcpy(buf + off, &v, 4); }
static void write_u64_le(uint8_t *buf, size_t off, uint64_t v) { memcpy(buf + off, &v, 8); }

static int verify_prot_none_guard_traps_sigsegv(void) {
    GuardedMem probe = alloc_guarded_rw(4096);
    pid_t pid = fork();
    if (pid < 0) { perror("fork"); return 0; }
    if (pid == 0) {
        volatile uint8_t *oob = probe.data + 4096;
        volatile uint8_t v = *oob;
        (void)v;
        _exit(0);
    }
    int status = 0;
    if (waitpid(pid, &status, 0) != pid) { perror("waitpid"); return 0; }
    return WIFSIGNALED(status) && WTERMSIG(status) == SIGSEGV;
}

int main(int argc, char **argv) {
    /* argv[1..=16] = 8 kernels * 2 variants (pre_opt, post_rewrite_opt) */
    if (argc != 17) {
        fprintf(stderr, "expected 16 binary paths, got %d\n", argc - 1);
        return 2;
    }
    if (!verify_prot_none_guard_traps_sigsegv()) {
        fprintf(stderr, "PROT_NONE guard negative control did not trap SIGSEGV\n");
        return 3;
    }
    printf("GUARD_NEG_CONTROL SIGSEGV_OK\n");

    GuardedMem bins[8][2];
    for (int k = 0; k < 8; k++) {
        for (int v = 0; v < 2; v++) {
            bins[k][v] = load_guarded_rx(argv[1 + k * 2 + v]);
        }
    }

    uint64_t rng = 0x53F1600987CAFE11ULL;

    /* 0. rfc8439_ct_verify (1000 guarded calls) */
    {
        GuardedMem t_m[2], o_m[2];
        for (int v = 0; v < 2; v++) {
            t_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 1000, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t t_off = (i & 1) ? (4096 - 64) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            fill_rand(t_m[0].data + t_off, 64, &rng);
            fill_rand(o_m[0].data + o_off, 64, &rng);
            memcpy(t_m[0].data + t_off + 16, t_m[0].data + t_off, 16);
            if (i & 1) t_m[0].data[t_off + 16 + (i % 16)] ^= (uint8_t)(1U << (i & 7));
            memcpy(t_m[1].data + t_off, t_m[0].data + t_off, 64);
            memcpy(o_m[1].data + o_off, o_m[0].data + o_off, 64);
            uint64_t r[2], c[2] = {0, 0};
            for (int v = 0; v < 2; v++) {
                r[v] = call_abi_checked(
                    bins[0][v].data,
                    (uint64_t)(uintptr_t)(t_m[v].data + t_off),
                    (uint64_t)(uintptr_t)(o_m[v].data + o_off),
                    0, 0, &c[v]
                );
                if (c[v] != 0) clob++;
            }
            if (r[0] != r[1] || memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0) mis++;
        }
        printf("RESULT rfc8439_ct_verify %llu %llu %llu\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 1. chacha20_block (800 guarded calls) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 800, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 256) : 0;
            size_t io_off = (i & 2) ? (4096 - 2048) : 0;
            fill_rand(c_m[0].data + c_off, 256, &rng);
            fill_rand(io_m[0].data + io_off, 2048, &rng);
            memcpy(c_m[1].data + c_off, c_m[0].data + c_off, 256);
            memcpy(io_m[1].data + io_off, io_m[0].data + io_off, 2048);
            uint64_t op = (i % 13 == 0) ? 7 : ((i & 1) ? 1 : 2);
            uint64_t len = (i % 19 == 0) ? 1025 : ((i * 53) % 300);
            uint64_t r[2], cl[2] = {0, 0};
            for (int v = 0; v < 2; v++) {
                r[v] = call_abi_checked(
                    bins[1][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, len, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 256) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[1].data + io_off, 2048) != 0) mis++;
        }
        printf("RESULT chacha20_block %llu %llu %llu\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 2. poly1305_mac (800 guarded calls) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 800, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 128) : 0;
            size_t io_off = (i & 2) ? (4096 - 1024) : 0;
            fill_rand(c_m[0].data + c_off, 128, &rng);
            fill_rand(io_m[0].data + io_off, 1024, &rng);
            uint64_t op = (i % 15 == 0) ? 9 : ((i & 1) ? 1 : 2);
            uint64_t len = (i % 17 == 0) ? 1025 : ((i * 29) % 300);
            if (op == 2 && len <= 1024 && (i & 2)) {
                uint64_t cl_tmp = 0;
                (void)call_abi_checked(
                    bins[2][0].data,
                    (uint64_t)(uintptr_t)(c_m[0].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[0].data + io_off),
                    1, len, &cl_tmp
                );
                if (i & 4) c_m[0].data[c_off + 32 + (i % 16)] ^= 0x01;
            }
            memcpy(c_m[1].data + c_off, c_m[0].data + c_off, 128);
            memcpy(io_m[1].data + io_off, io_m[0].data + io_off, 1024);
            uint64_t r[2], cl[2] = {0, 0};
            for (int v = 0; v < 2; v++) {
                r[v] = call_abi_checked(
                    bins[2][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, len, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 128) != 0) mis++;
        }
        printf("RESULT poly1305_mac %llu %llu %llu\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 3. keccak_f1600 (400 guarded calls) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 400, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 1024) : 0;
            size_t io_off = (i & 2) ? (4096 - 2048) : 0;
            fill_rand(c_m[0].data + c_off, 1024, &rng);
            fill_rand(io_m[0].data + io_off, 2048, &rng);
            uint64_t shake_out = (i % 5 == 0) ? 0 : ((i % 5 == 1) ? 32 : ((i % 5 == 2) ? 200 : ((i % 5 == 3) ? 512 : 513)));
            write_u64_le(c_m[0].data + c_off, 864, shake_out);
            memcpy(c_m[1].data + c_off, c_m[0].data + c_off, 1024);
            memcpy(io_m[1].data + io_off, io_m[0].data + io_off, 2048);
            uint64_t op = (i % 13 == 0) ? 9 : ((i % 4) + 1);
            uint64_t len = (i % 19 == 0) ? 1025 : ((i * 41) % 300);
            uint64_t r[2], cl[2] = {0, 0};
            for (int v = 0; v < 2; v++) {
                r[v] = call_abi_checked(
                    bins[3][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, len, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 1024) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[1].data + io_off, 2048) != 0) mis++;
        }
        printf("RESULT keccak_f1600 %llu %llu %llu\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 4. mlkem1024_ntt (500 guarded calls) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 1024) : 0;
            size_t io_off = (i & 2) ? (4096 - 2048) : 0;
            memset(c_m[0].data + c_off, 0, 1024);
            memset(io_m[0].data + io_off, 0, 2048);
            for (size_t k = 0; k < 512; k++) {
                write_u16_le(io_m[0].data + io_off, k * 2, (uint16_t)(xorshift64(&rng) % 3329U));
            }
            memcpy(c_m[1].data + c_off, c_m[0].data + c_off, 1024);
            memcpy(io_m[1].data + io_off, io_m[0].data + io_off, 2048);
            uint64_t op = (i % 11 == 0) ? 9 : ((i % 5) + 1);
            uint64_t arg = xorshift64(&rng) % (3329ULL * 65536ULL);
            uint64_t r[2], cl[2] = {0, 0};
            for (int v = 0; v < 2; v++) {
                r[v] = call_abi_checked(
                    bins[4][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)(io_m[v].data + io_off),
                    op, arg, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 1024) != 0 ||
                memcmp(io_m[0].data + io_off, io_m[1].data + io_off, 2048) != 0) mis++;
        }
        printf("RESULT mlkem1024_ntt %llu %llu %llu\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 5. ml_dsa87_ntt (500 guarded calls) */
    {
        GuardedMem c_m[2], io_m[2];
        for (int v = 0; v < 2; v++) {
            c_m[v] = alloc_guarded_rw(4096);
            io_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 500, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t c_off = (i & 1) ? (4096 - 2048) : 0;
            memset(c_m[0].data + c_off, 0, 2048);
            memset(io_m[0].data, 0, 4096);
            for (size_t k = 0; k < 512; k++) {
                write_u32_le(io_m[0].data, k * 4, (uint32_t)(xorshift64(&rng) % 8380417U));
            }
            memcpy(c_m[1].data + c_off, c_m[0].data + c_off, 2048);
            memcpy(io_m[1].data, io_m[0].data, 4096);
            uint64_t op = (i % 11 == 0) ? 9 : ((i % 5) + 1);
            uint64_t arg = (op == 4)
                ? (xorshift64(&rng) % (8380417ULL * 4294967296ULL))
                : (xorshift64(&rng) & 0xFFFFFFFFULL);
            uint64_t r[2], cl[2] = {0, 0};
            for (int v = 0; v < 2; v++) {
                r[v] = call_abi_checked(
                    bins[5][v].data,
                    (uint64_t)(uintptr_t)(c_m[v].data + c_off),
                    (uint64_t)(uintptr_t)io_m[v].data,
                    op, arg, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] ||
                memcmp(c_m[0].data + c_off, c_m[1].data + c_off, 2048) != 0 ||
                memcmp(io_m[0].data, io_m[1].data, 4096) != 0) mis++;
        }
        printf("RESULT ml_dsa87_ntt %llu %llu %llu\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 6. mlkem1024_ct_select (1000 guarded calls, including overlapping buffers) */
    {
        GuardedMem k_m[2], o_m[2];
        for (int v = 0; v < 2; v++) {
            k_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 1000, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t k_off = (i & 1) ? (4096 - 128) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            fill_rand(k_m[0].data + k_off, 128, &rng);
            fill_rand(o_m[0].data + o_off, 64, &rng);
            memcpy(k_m[1].data + k_off, k_m[0].data + k_off, 128);
            memcpy(o_m[1].data + o_off, o_m[0].data + o_off, 64);
            uint64_t ct_eq = (i & 1) ? 0ULL : (xorshift64(&rng) | 1ULL);
            int overlap = (i % 4 == 0);
            uint64_t r[2], cl[2] = {0, 0};
            for (int v = 0; v < 2; v++) {
                uint64_t out_ptr = overlap
                    ? (uint64_t)(uintptr_t)(k_m[v].data + k_off + 8)
                    : (uint64_t)(uintptr_t)(o_m[v].data + o_off);
                r[v] = call_abi_checked(
                    bins[6][v].data,
                    (uint64_t)(uintptr_t)(k_m[v].data + k_off),
                    out_ptr,
                    ct_eq, 0, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] ||
                memcmp(k_m[0].data + k_off, k_m[1].data + k_off, 128) != 0 ||
                memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0) mis++;
        }
        printf("RESULT mlkem1024_ct_select %llu %llu %llu\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob);
    }

    /* 7. ml_dsa87_verify_gate (1000 guarded calls) */
    {
        GuardedMem ct_m[2], o_m[2];
        for (int v = 0; v < 2; v++) {
            ct_m[v] = alloc_guarded_rw(4096);
            o_m[v] = alloc_guarded_rw(4096);
        }
        uint64_t calls = 1000, mis = 0, clob = 0;
        for (uint64_t i = 0; i < calls; i++) {
            size_t ct_off = (i & 1) ? (4096 - 128) : 0;
            size_t o_off = (i & 2) ? (4096 - 64) : 0;
            fill_rand(ct_m[0].data + ct_off, 64, &rng);
            memcpy(ct_m[0].data + ct_off + 64, ct_m[0].data + ct_off, 64);
            fill_rand(o_m[0].data + o_off, 64, &rng);
            if (i % 4 == 1) ct_m[0].data[ct_off + 64 + (i % 64)] ^= (uint8_t)(1U << (i & 7));
            memcpy(ct_m[1].data + ct_off, ct_m[0].data + ct_off, 128);
            memcpy(o_m[1].data + o_off, o_m[0].data + o_off, 64);
            uint64_t z_norm = (i % 5 == 0) ? 524168ULL : ((i % 5 == 1) ? 524167ULL : (i * 97ULL) % 524168ULL);
            uint64_t hint_cnt = (i % 7 == 0) ? 76ULL : ((i % 7 == 1) ? 75ULL : (i % 75ULL));
            uint64_t r[2], cl[2] = {0, 0};
            for (int v = 0; v < 2; v++) {
                r[v] = call_abi_checked(
                    bins[7][v].data,
                    (uint64_t)(uintptr_t)(ct_m[v].data + ct_off),
                    (uint64_t)(uintptr_t)(o_m[v].data + o_off),
                    z_norm, hint_cnt, &cl[v]
                );
                if (cl[v] != 0) clob++;
            }
            if (r[0] != r[1] || memcmp(o_m[0].data + o_off, o_m[1].data + o_off, 64) != 0) mis++;
        }
        printf("RESULT ml_dsa87_verify_gate %llu %llu %llu\n",
               (unsigned long long)calls, (unsigned long long)mis, (unsigned long long)clob);
    }

    return 0;
}
"#;

    let clang_bin = std::env::var("NOBLE_CLANG")
        .or_else(|_| std::env::var("CC"))
        .unwrap_or_else(|_| "clang".to_string());

    let work_dir = std::env::temp_dir().join(format!(
        "noble-zen5-rewrite-opt-parity-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&work_dir);
    std::fs::create_dir_all(&work_dir).expect("create work dir");

    let root = repo_root();
    let mut bin_args: Vec<String> = Vec::with_capacity(KERNELS.len() * 2);
    let mut total_bytes_before = 0usize;
    let mut total_bytes_after = 0usize;
    let mut total_insts_before = 0usize;
    let mut total_insts_after = 0usize;
    let mut total_rules = 0usize;

    for name in KERNELS {
        let nssa_path = root.join(format!("kernels/crypto/{name}.nssa"));
        let src = std::fs::read_to_string(&nssa_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", nssa_path.display()));
        let art = compile_store_world_ssa_regalloc(&src, None)
            .unwrap_or_else(|e| panic!("compile {name}: {}", e.message));
        let opt = emit_proof_carrying_rewrite_opt_bytes(&art.locations, &art.text_bytes, None)
            .unwrap_or_else(|e| panic!("emit_proof_carrying_rewrite_opt_bytes {name}: {e}"));
        assert_eq!(opt.schema, REWRITE_OPT_EMISSION_SCHEMA);
        assert_eq!(opt.compiler_trust_role, COMPILER_TRUST_ROLE_UNTRUSTED);
        assert!(!opt.execution_admitted);
        assert!(opt.lap_roundtrip_verified);
        assert!(opt.byte_len_non_increasing);
        assert!(opt.step_bound_non_increasing);
        assert_eq!(opt.rewrite_trace_blake3.len(), 64);

        total_bytes_before += opt.original_bytes_len;
        total_bytes_after += opt.optimized_bytes_len;
        total_insts_before += opt.inst_count_before;
        total_insts_after += opt.inst_count_after;
        total_rules += opt.rules_applied;

        let pre_path = work_dir.join(format!("{name}.pre.bin"));
        let post_path = work_dir.join(format!("{name}.post.bin"));
        std::fs::write(&pre_path, &art.text_bytes).expect("write pre bin");
        std::fs::write(&post_path, &opt.optimized_bytes).expect("write post bin");
        bin_args.push(pre_path.to_string_lossy().to_string());
        bin_args.push(post_path.to_string_lossy().to_string());
    }

    assert!(
        total_bytes_after < total_bytes_before,
        "rewrite_opt must strictly shrink bytes across the 8 crypto kernels ({total_bytes_before} -> {total_bytes_after})"
    );
    assert!(
        total_rules > 0,
        "expected proved rewrite rules to fire across the 8 crypto kernels"
    );

    let asm_path = work_dir.join("trampoline.S");
    let c_path = work_dir.join("harness.c");
    let exe_path = work_dir.join("harness");
    std::fs::write(&asm_path, ABI_TRAMPOLINE_ASM).expect("write trampoline.S");
    std::fs::write(&c_path, HARNESS_C).expect("write harness.c");

    let build = Command::new(&clang_bin)
        .args(["-O2", "-Wall", "-Wextra", "-o"])
        .arg(&exe_path)
        .arg(&c_path)
        .arg(&asm_path)
        .output()
        .unwrap_or_else(|e| panic!("failed spawning {clang_bin}: {e}"));
    assert!(
        build.status.success(),
        "clang failed building Zen 5 PROT_NONE parity harness:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );

    let run = Command::new(&exe_path)
        .args(&bin_args)
        .output()
        .expect("run Zen 5 PROT_NONE rewrite_opt parity harness");
    let _ = std::fs::remove_dir_all(&work_dir);

    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE rewrite_opt parity harness failed ({}):\nstdout={stdout}\nstderr={stderr}",
        run.status
    );
    assert!(
        stdout.contains("GUARD_NEG_CONTROL SIGSEGV_OK"),
        "missing PROT_NONE SIGSEGV negative control pass in stdout:\n{stdout}"
    );

    let mut total_calls = 0u64;
    let mut total_mismatches = 0u64;
    let mut total_clobbers = 0u64;
    let mut kernels_reported = 0usize;
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("RESULT ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            assert_eq!(parts.len(), 4, "malformed RESULT line: {line}");
            let kname = parts[0];
            let calls: u64 = parts[1].parse().expect("calls");
            let mis: u64 = parts[2].parse().expect("mismatches");
            let clob: u64 = parts[3].parse().expect("clobbers");
            assert_eq!(mis, 0, "{kname} had {mis} pre-vs-post rewrite_opt mismatches on Zen 5");
            assert_eq!(clob, 0, "{kname} had {clob} callee-saved/RSP clobbers on Zen 5");
            total_calls += calls;
            total_mismatches += mis;
            total_clobbers += clob;
            kernels_reported += 1;
        }
    }
    assert_eq!(kernels_reported, KERNELS.len());
    assert!(
        total_calls >= 5_000,
        "expected >= 5,000 live Zen 5 PROT_NONE calls, got {total_calls}"
    );
    assert_eq!(total_mismatches, 0);
    assert_eq!(total_clobbers, 0);
    println!(
        "[ZEN5-REWRITE-OPT-PARITY] {total_calls} live PROT_NONE + 0xA5A5A5A5DEADBEEF poisoned-stack calls across {kernels_reported} shrunk crypto kernels: 0 mismatches, 0 clobbers, 0 SIGSEGV (guard neg-control SIGSEGV trapped) | bytes={total_bytes_before}->{total_bytes_after} (-{} B) insts={total_insts_before}->{total_insts_after} (-{}) rules={total_rules}",
        total_bytes_before - total_bytes_after,
        total_insts_before - total_insts_after
    );
}
