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
    // Every recorded rewrite entry must reference a proved Lean rule ID in 1..=5 or 101..=124.
    for entry in &res.trace.entries {
        assert!(
            (1..=5).contains(&entry.lean_rule_id) || (101..=124).contains(&entry.lean_rule_id),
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
    let mut total_x86_bytes_before = 0usize;
    let mut total_x86_bytes_after = 0usize;
    let mut total_x86_rules_applied = 0usize;
    let mut a64_lowered_ok = 0usize;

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
            total_x86_bytes_before += rw.trace.byte_len_before;
            total_x86_bytes_after += rw.trace.byte_len_after;
            total_x86_rules_applied += rw.trace.entries.len();

            if let Ok((a64_opt, a64_tr)) = lower_nssa_to_aarch64_optimized(&prog, None) {
                assert!(a64_opt.lap_roundtrip_verified);
                assert!(a64_opt.aapcs64_callee_saved_audit_passed);
                assert!(a64_tr.byte_len_non_increasing);
                a64_lowered_ok += 1;
            }
        }

        // Canonical linked route: alloc_map invariant check + locations/v2 report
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
        }
    }

    assert_eq!(
        leaf_dead_abi_args, 0,
        "all ABI argument slots must have non-Dead homes"
    );
    assert!(depth2_mid_valid, "depth2_mid.nssa must pass linked alloc_map validation");
    assert_eq!(linked_ok, linked_alloc_map_valid);
    assert_eq!(linked_ok, linked_locations_valid);
    assert!(leaf_ok >= 60);
    assert!(linked_ok >= 70);
    println!(
        "[REGALLOC-CORPUS] leaf_ok={leaf_ok} (dead_abi_args={leaf_dead_abi_args}) | linked_ok={linked_ok} (alloc_map_valid={linked_alloc_map_valid}, locations_v2_valid={linked_locations_valid}, depth2_mid_fixed={depth2_mid_valid}) | rewrite_opt_x86_corpus: {total_x86_bytes_before}B -> {total_x86_bytes_after}B (-{}B, rules={total_x86_rules_applied}) | a64_nssa_lowered_opt={a64_lowered_ok}",
        total_x86_bytes_before.saturating_sub(total_x86_bytes_after)
    );
}
