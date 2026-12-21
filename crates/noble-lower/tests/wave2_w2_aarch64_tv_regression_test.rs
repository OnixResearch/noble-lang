//! Regression tests for Wave-2 Worker W2:
//! - L1-H2: Mandatory AArch64 Translation Validation (`A64TvWitness`, symbolic + differential TV,
//!   static decoded-stream CFG/SP-16B/callee-saved checks, cryptographic `blake3(machine_bytes)`
//!   binding, 1-instruction semantic bug negative controls on both `.nssa` and `aarch64_superopt`).
//! - L1-C2 cross-crate parity: `noble_isa_lap::aarch64_typed::compile_store_world_ssa_to_aarch64`
//!   executed directly via `noble_lower::aarch64_lower::eval_a64_insts` (including `Stp`/`Ldp`).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use noble_isa_lap::aarch64_typed::{
    compile_store_world_ssa_to_aarch64, decode_stream, encode_stream, A64Inst, A64PairMode, A64Reg,
};
use noble_lower::aarch64_lower::{
    audit_aapcs64_callee_saved, eval_a64_insts, lower_nssa_to_aarch64,
    lower_nssa_to_aarch64_optimized, verify_a64_static_cfg_and_sp,
    verify_a64_translation_validation, A64EvalState, A64TvMode, Aarch64LowerError,
};
use noble_lower::aarch64_superopt::{
    emit_superopt_aarch64_kernel, verify_superopt_a64_tv, Aarch64SuperoptKernelReceipt,
    SuperoptAarch64Kernel,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa_args, parse_store_world_ssa};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn l1_h2_straight_line_nssa_gets_symbolic_and_differential_witness_and_rejects_tamper() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let src = r#"
fn a64_tv_straight_line(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64, %f: i64) -> i64 {
  %k1 = const 1315423911
  %x0 = i64.add %a, %b
  %x1 = i64.xor %c, %d
  %x2 = i64.mul %e, %k1
  %x3 = i64.add %x0, %x1
  %x4 = i64.xor %x2, %f
  %cmp = i64.ult %x3, %x4
  %out = i64.add %x3, %cmp
  ret %out
}
"#;
    let prog = parse_store_world_ssa(src, &reg).expect("parse straight-line kernel");

    // Both unoptimized and rewrite-optimized lowerings MUST pass mandatory TV with symbolic proof!
    let raw = lower_nssa_to_aarch64(&prog).expect("lower_nssa_to_aarch64");
    assert_eq!(raw.tv_witness.mode, A64TvMode::SymbolicAndDifferential);
    assert!(raw.tv_witness.symbolic_verified);
    assert!(raw.tv_witness.static_cfg_verified);
    assert!(raw.tv_witness.sp_16b_aligned);
    assert!(raw.tv_witness.differential_cases_passed >= 30);
    assert_eq!(
        raw.tv_witness.source_ir_blake3.as_ref().map(|h| h.as_str()),
        Some(prog.ssa_blake3())
    );
    raw.tv_witness
        .verify_bytes(&raw.bytes)
        .expect("A64TvWitness must verify exact emitted bytes");

    let (opt, _trace) =
        lower_nssa_to_aarch64_optimized(&prog, None).expect("lower_nssa_to_aarch64_optimized");
    assert_eq!(opt.tv_witness.mode, A64TvMode::SymbolicAndDifferential);
    assert!(opt.tv_witness.symbolic_verified);
    opt.tv_witness
        .verify_bytes(&opt.bytes)
        .expect("optimized A64TvWitness must verify exact emitted bytes");

    // 1-bit tamper in emitted AArch64 machine words MUST invalidate `A64TvWitness::verify_bytes`!
    let mut tampered_bytes = raw.bytes.clone();
    tampered_bytes[0] ^= 0x01;
    let tamper_err = raw
        .tv_witness
        .verify_bytes(&tampered_bytes)
        .expect_err("1-bit mutation in AArch64 machine code MUST fail witness verification");
    assert_eq!(tamper_err.code(), "E_A64_LOWER_TV_FAILED");

    // Metadata tampering inside witness struct MUST ALSO fail `verify_bytes`!
    let mut tampered_witness = raw.tv_witness.clone();
    tampered_witness.differential_cases_passed += 1;
    let meta_err = tampered_witness
        .verify_bytes(&raw.bytes)
        .expect_err("tampered witness metadata MUST fail witness_blake3 check");
    assert_eq!(meta_err.code(), "E_A64_LOWER_TV_FAILED");

    // Negative control: inject a 1-instruction semantic bug (`AddReg` -> `SubReg`) into the
    // decoded AArch64 instruction stream and re-encode: TV MUST reject fail-closed!
    let mut buggy_insts = decode_stream(&raw.bytes).expect("decode emitted A64");
    let mut flipped = false;
    for inst in &mut buggy_insts {
        if let A64Inst::AddReg { rd, rn, rm } = *inst {
            *inst = A64Inst::SubReg { rd, rn, rm };
            flipped = true;
            break;
        }
    }
    assert!(flipped, "must locate an AddReg instruction to mutate");
    let buggy_bytes = encode_stream(&buggy_insts).expect("re-encode buggy A64 stream");
    let tv_err =
        verify_a64_translation_validation(&prog, &buggy_bytes, raw.static_stack_bound_bytes)
            .expect_err("1-instruction Add->Sub semantic bug MUST fail closed in AArch64 TV");
    assert_eq!(tv_err.code(), "E_A64_LOWER_TV_FAILED");
}

#[test]
fn l1_h2_rising_tide_6arg_and_looped_spilled_kernels_pass_tv_and_reject_one_inst_bug() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let src = fs::read_to_string(repo_root().join("kernels/fleet/rising_tide_promotion_gate.nssa"))
        .expect("read rising_tide_promotion_gate.nssa");
    let prog = parse_store_world_ssa(&src, &reg).expect("parse rising_tide_promotion_gate");

    let lowered = lower_nssa_to_aarch64(&prog).expect("lower rising_tide_promotion_gate");
    assert_eq!(
        lowered.tv_witness.mode,
        A64TvMode::DifferentialDecodedStream
    );
    assert!(lowered.tv_witness.differential_cases_passed >= 30);
    lowered
        .tv_witness
        .verify_bytes(&lowered.bytes)
        .expect("rising_tide A64TvWitness valid");

    let (opt, _) =
        lower_nssa_to_aarch64_optimized(&prog, None).expect("optimized rising_tide_promotion_gate");
    opt.tv_witness
        .verify_bytes(&opt.bytes)
        .expect("optimized rising_tide A64TvWitness valid");

    // Inject a 1-instruction semantic bug into EVERY live `Movn` return-code site in rising_tide
    // (skipping the first `Movn`, which is the dead initial `let mut %decision = -1` overwritten on
    // every branch): EVERY SINGLE live error-code site (-4, -2, -3, -5, -1, -6) MUST be caught!
    let base_insts = decode_stream(&lowered.bytes).expect("decode rising_tide");
    let movn_indices: Vec<usize> = base_insts
        .iter()
        .enumerate()
        .filter_map(|(idx, inst)| matches!(inst, A64Inst::Movn { .. }).then_some(idx))
        .collect();
    assert_eq!(
        movn_indices.len(),
        7,
        "expected 1 dead init + 6 live Movn error-code sites in rising_tide"
    );
    for &idx in &movn_indices[1..] {
        if let A64Inst::Movn { rd, imm16, hw } = base_insts[idx] {
            let mut buggy = base_insts.clone();
            buggy[idx] = A64Inst::Movn {
                rd,
                imm16: imm16.wrapping_add(1),
                hw,
            };
            let buggy_bytes = encode_stream(&buggy).expect("encode buggy rising_tide");
            let err = verify_a64_translation_validation(
                &prog,
                &buggy_bytes,
                lowered.static_stack_bound_bytes,
            )
            .expect_err("1-instruction return-code bug in rising_tide MUST be rejected by TV");
            assert_eq!(
                err.code(),
                "E_A64_LOWER_TV_FAILED",
                "1-instruction return-code bug at inst {idx} in rising_tide MUST be rejected by TV"
            );
        }
    }

    // Cross-verify `noble_isa_lap::aarch64_typed::compile_store_world_ssa_to_aarch64` via `eval_a64_insts`!
    let typed_art =
        compile_store_world_ssa_to_aarch64(&src).expect("compile rising_tide via aarch64_typed");
    let typed_insts = decode_stream(&typed_art.text_bytes).expect("decode aarch64_typed stream");
    let cases: [([u64; 6], i64); 6] = [
        ([0x3, 0x3, 0, 0, 1, 0], -4),
        ([0x3, 0x3, 1, 0, 0, 1], -2),
        ([0x3, 0x0, 0, 0, 0, 1], 0),
        ([0x3, 0x0, 0, 0, 0, 2], -6),
        ([0x0, 0x3, 0, 0, 0, 0], -5),
        ([0x3, 0x7, 0, 0, 0, 0], 0),
    ];
    for (args, expected) in cases {
        let mut ir_mem = BTreeMap::new();
        let ir_got = eval_store_world_ssa_args(&prog, &args, &mut ir_mem)
            .expect("eval rising_tide IR") as i64;
        assert_eq!(ir_got, expected);

        const SP0: u64 = 0x0008_0000;
        const RET0: u64 = 0xDEAD_BEEF_0000_0000;
        let mut st = A64EvalState::aapcs64_entry(&args, SP0, RET0);
        for off in 1..=256u64 {
            st.mem.insert(SP0 - off, 0xDD);
        }
        let post = eval_a64_insts(&typed_insts, st, 20_000).expect("eval_a64_insts aarch64_typed");
        assert!(post.halted);
        assert_eq!(post.sp, SP0);
        assert_eq!(post.regs[0] as i64, expected);
    }
}

#[test]
fn l1_h2_static_cfg_sp_audit_rejects_unaligned_frame_oob_branch_and_imbalanced_sp() {
    // 1. Non-16B-aligned frame size rejected.
    let err_align = verify_a64_static_cfg_and_sp(&[A64Inst::ret_lr()], 8)
        .expect_err("8-byte SP frame must fail 16-byte alignment check");
    assert_eq!(err_align.code(), "E_A64_LOWER_SP_IMBALANCE");

    // 2. Out-of-bounds branch target rejected.
    let err_oob =
        verify_a64_static_cfg_and_sp(&[A64Inst::B { byte_offset: 64 }, A64Inst::ret_lr()], 0)
            .expect_err("OOB branch target must fail static CFG verification");
    assert_eq!(err_oob.code(), "E_A64_LOWER_TV_FAILED");

    // 3. Path-dependent SP imbalance (one branch restores SP, other skips restore) rejected.
    let imbalanced = vec![
        A64Inst::SubImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: 16,
        },
        A64Inst::Cbz {
            rt: A64Reg::X0,
            byte_offset: 8,
        },
        A64Inst::AddImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: 16,
        },
        A64Inst::ret_lr(),
    ];
    let err_sp = verify_a64_static_cfg_and_sp(&imbalanced, 16)
        .expect_err("path-dependent SP imbalance before RET must fail closed");
    assert!(matches!(
        err_sp,
        Aarch64LowerError::StackPointerViolation { .. }
    ));
}

#[test]
fn l1_h2_superopt_all_four_kernels_carry_bound_tv_witnesses_and_reject_one_inst_bugs() {
    for kind in SuperoptAarch64Kernel::ALL {
        let kernel = emit_superopt_aarch64_kernel(kind)
            .unwrap_or_else(|e| panic!("emit {} failed: {e}", kind.as_str()));
        assert_eq!(kernel.tv_witness.mode, A64TvMode::StaticDecodedAndReference);
        assert!(kernel.tv_witness.static_cfg_verified);
        assert!(kernel.tv_witness.sp_16b_aligned);
        assert!(kernel.tv_witness.differential_cases_passed >= 5);
        kernel
            .tv_witness
            .verify_bytes(&kernel.bytes)
            .expect("superopt A64TvWitness must verify exact bytes");

        // Receipt binds witness digest cleanly.
        let receipt = Aarch64SuperoptKernelReceipt::from_lowered(kind, &kernel);
        assert_eq!(receipt.tv_witness_blake3, kernel.tv_witness.witness_blake3);
        assert_eq!(
            receipt.tv_differential_cases,
            kernel.tv_witness.differential_cases_passed
        );

        // 1-bit tamper invalidates witness.
        let mut tampered = kernel.bytes.clone();
        tampered[4] ^= 0x80;
        assert_eq!(
            kernel
                .tv_witness
                .verify_bytes(&tampered)
                .expect_err("tampered superopt bytes must fail witness check")
                .code(),
            "E_A64_LOWER_TV_FAILED"
        );

        // Inject a 1-instruction semantic bug: overwrite `x0` with `movz x0, #0x1337` right before
        // the epilogue `ret` (keeping SP/callee-saved/CFG valid!) and verify `verify_superopt_a64_tv`
        // catches the semantic divergence fail-closed!
        let mut buggy = decode_stream(&kernel.bytes).expect("decode superopt");
        let last_idx = buggy.len() - 1;
        assert!(matches!(buggy[last_idx], A64Inst::Ret { .. }));
        // Replace the instruction immediately before the final RET if it isn't SP adjustment,
        // or insert a bug at the first Movn/AddReg/EorReg/SubReg in the stream.
        let mut injected = false;
        for inst in &mut buggy {
            match *inst {
                A64Inst::Movn {
                    rd: A64Reg::X0,
                    imm16,
                    hw,
                } => {
                    *inst = A64Inst::Movn {
                        rd: A64Reg::X0,
                        imm16: imm16.wrapping_add(7),
                        hw,
                    };
                    injected = true;
                    break;
                }
                _ => {}
            }
        }
        assert!(injected, "must inject semantic bug in {}", kind.as_str());
        let buggy_bytes = encode_stream(&buggy).expect("re-encode buggy superopt");
        let err = verify_superopt_a64_tv(kind, &buggy_bytes, kernel.static_stack_bound_bytes)
            .expect_err("1-instruction semantic bug in superopt kernel MUST fail TV");
        assert_eq!(err.code(), "E_A64_LOWER_TV_FAILED");
    }
}

#[test]
fn l1_h2_gate_hardening_rejects_oob_stp_ldp_dead_traps_uninit_caller_reg_and_unaligned_witness() {
    // (a) OOB and negative-offset `Stp` / `Ldp` on `SP` MUST be rejected by `verify_a64_static_cfg_and_sp`.
    for bad_pair in [
        // Negative signed offset accessing below SP frame
        A64Inst::Stp {
            rt1: A64Reg::X0,
            rt2: A64Reg::X1,
            rn: A64Reg::SP,
            byte_offset: -16,
            mode: A64PairMode::SignedOffset,
        },
        A64Inst::Ldp {
            rt1: A64Reg::X0,
            rt2: A64Reg::X1,
            rn: A64Reg::SP,
            byte_offset: -16,
            mode: A64PairMode::SignedOffset,
        },
        // Positive OOB offset (`8 + 16 = 24 > 16 B` frame)
        A64Inst::Stp {
            rt1: A64Reg::X0,
            rt2: A64Reg::X1,
            rn: A64Reg::SP,
            byte_offset: 8,
            mode: A64PairMode::SignedOffset,
        },
        A64Inst::Ldp {
            rt1: A64Reg::X0,
            rt2: A64Reg::X1,
            rn: A64Reg::SP,
            byte_offset: 16,
            mode: A64PairMode::SignedOffset,
        },
    ] {
        let stream = vec![
            A64Inst::SubImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12: 16,
            },
            bad_pair,
            A64Inst::AddImm {
                rd: A64Reg::SP,
                rn: A64Reg::SP,
                imm12: 16,
            },
            A64Inst::ret_lr(),
        ];
        let err = verify_a64_static_cfg_and_sp(&stream, 16)
            .expect_err("OOB/negative-offset Stp/Ldp on SP MUST fail closed");
        assert!(
            matches!(err, Aarch64LowerError::StackPointerViolation { .. }),
            "expected StackPointerViolation for {bad_pair:?}, got {err:?}"
        );
    }

    // (b) Unreachable `Svc` / `Brk` / `Br` hidden after `Ret` MUST be rejected by BOTH
    //     `audit_aapcs64_callee_saved` AND `verify_a64_static_cfg_and_sp`!
    for dead_gadget in [
        A64Inst::Svc { imm16: 0 },
        A64Inst::Brk { imm16: 1 },
        A64Inst::Br { rn: A64Reg::X0 },
    ] {
        let stream = vec![A64Inst::ret_lr(), dead_gadget];
        let err_audit = audit_aapcs64_callee_saved(&stream, 0)
            .expect_err("dead-code gadget after Ret MUST fail audit_aapcs64_callee_saved");
        assert_eq!(err_audit.code(), "E_A64_LOWER_TV_FAILED");

        let err_cfg = verify_a64_static_cfg_and_sp(&stream, 0)
            .expect_err("dead-code gadget after Ret MUST fail verify_a64_static_cfg_and_sp");
        assert_eq!(err_cfg.code(), "E_A64_LOWER_TV_FAILED");
    }

    // (c) Reading an uninitialized caller-saved register (`x9`) MUST fail BOTH symbolic AND
    //     differential TV (`x0 + x9` vs IR `x0 + 0 = x0`) because `x9` is `None` symbolically
    //     and poisoned with non-zero canary `0xDEAD_C0DE_0000_0009` differentially!
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let id_src = r#"
fn id_one(%a: i64) -> i64 {
  ret %a
}
"#;
    let id_prog = parse_store_world_ssa(id_src, &reg).expect("parse id_one");
    let uninit_reg_insts = vec![
        A64Inst::AddReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X9,
        },
        A64Inst::ret_lr(),
    ];
    let uninit_bytes = encode_stream(&uninit_reg_insts).expect("encode uninit-x9 stream");
    let uninit_err = verify_a64_translation_validation(&id_prog, &uninit_bytes, 0)
        .expect_err("reading uninitialized caller-saved x9 MUST fail closed in TV");
    assert_eq!(uninit_err.code(), "E_A64_LOWER_TV_FAILED");

    // Even when `eor x9, x9, x9` cancels the runtime canary to 0 (passing differential TV),
    // symbolic TV MUST independently refuse `symbolic_verified` on uninitialized `x9`!
    let uninit_sym_only_insts = vec![
        A64Inst::EorReg {
            rd: A64Reg::X9,
            rn: A64Reg::X9,
            rm: A64Reg::X9,
        },
        A64Inst::AddReg {
            rd: A64Reg::X0,
            rn: A64Reg::X0,
            rm: A64Reg::X9,
        },
        A64Inst::ret_lr(),
    ];
    let uninit_sym_bytes =
        encode_stream(&uninit_sym_only_insts).expect("encode uninit-x9 eor stream");
    let sym_witness = verify_a64_translation_validation(&id_prog, &uninit_sym_bytes, 0)
        .expect("eor x9,x9,x9 still matches runtime semantics differentially");
    assert!(
        !sym_witness.symbolic_verified,
        "symbolic TV MUST NOT certify a stream that reads uninitialized register x9"
    );
    assert_eq!(sym_witness.mode, A64TvMode::DifferentialDecodedStream);

    // Also verify `A64TvWitness::verify_bytes` rejects forged non-16B-aligned `static_stack_bound_bytes`.
    let clean = lower_nssa_to_aarch64(&id_prog).expect("lower id_one");
    let mut bad_align_witness = clean.tv_witness.clone();
    bad_align_witness.static_stack_bound_bytes = 8;
    let align_err = bad_align_witness
        .verify_bytes(&clean.bytes)
        .expect_err("non-16B-aligned static_stack_bound_bytes MUST fail verify_bytes");
    assert_eq!(align_err.code(), "E_A64_LOWER_TV_FAILED");

    // (d) `Stp`/`Ldp` pre-index and post-index writeback on protected AAPCS64 base registers
    //     (`x19`, `x29`/FP) MUST be rejected with `CalleeSavedViolation` by BOTH
    //     `audit_aapcs64_callee_saved` AND `verify_a64_static_cfg_and_sp`!
    for (bad_inst, expected_reg) in [
        (
            A64Inst::Stp {
                rt1: A64Reg::X0,
                rt2: A64Reg::X1,
                rn: A64Reg::X19,
                byte_offset: 16,
                mode: A64PairMode::PreIndex,
            },
            A64Reg::X19,
        ),
        (
            A64Inst::Ldp {
                rt1: A64Reg::X0,
                rt2: A64Reg::X1,
                rn: A64Reg::FP,
                byte_offset: 16,
                mode: A64PairMode::PostIndex,
            },
            A64Reg::FP,
        ),
        (
            A64Inst::Stp {
                rt1: A64Reg::X0,
                rt2: A64Reg::X1,
                rn: A64Reg::FP,
                byte_offset: -16,
                mode: A64PairMode::PostIndex,
            },
            A64Reg::FP,
        ),
        (
            A64Inst::Ldp {
                rt1: A64Reg::X0,
                rt2: A64Reg::X1,
                rn: A64Reg::X19,
                byte_offset: -16,
                mode: A64PairMode::PreIndex,
            },
            A64Reg::X19,
        ),
    ] {
        let stream = vec![bad_inst, A64Inst::ret_lr()];
        let err_audit = audit_aapcs64_callee_saved(&stream, 0)
            .expect_err("writeback Ldp/Stp on protected base reg MUST fail audit");
        assert_eq!(
            err_audit,
            Aarch64LowerError::CalleeSavedViolation {
                pc_offset: 0,
                reg: expected_reg,
            }
        );
        let err_cfg = verify_a64_static_cfg_and_sp(&stream, 0)
            .expect_err("writeback Ldp/Stp on protected base reg MUST fail CFG/SP audit");
        assert_eq!(
            err_cfg,
            Aarch64LowerError::CalleeSavedViolation {
                pc_offset: 0,
                reg: expected_reg,
            }
        );
    }
}
