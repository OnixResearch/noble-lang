#![forbid(unsafe_code)]
//! Comprehensive Lean 4.35 ↔ Rust AArch64 Adapted-LAP Differential Corpus, Refusal Suite,
//! Structural Zero-Raw Gate & Multi-ISA Fat `.npkg` v2 Container Test (`aarch64_typed`).
//!
//! Verifies:
//! 1. All 58 constructors of `A64Inst` (25 `Aarch64PureSem.A64Instr` + 33 extended ARMv8-A,
//!    ZERO `Raw` constructor) roundtrip `encode_word -> decode_word -> encode_word` and
//!    `encode_stream -> decode_stream` across >= 3,000 test cases covering all 32 registers
//!    (`x0..x30`, `sp`/`xzr`), all 15 `A64Cond` codes, all 12 `A64BarrierOpt` options, all 3
//!    `A64PairMode` modes, and immediate/shift/bitmask/displacement/branch boundaries.
//! 2. Fail-closed refusal of every invalid operand class and invalid machine word.
//! 3. Live Lean 4.35 differential check invoking `verification/gpu-lower/proofs/Aarch64EncodingDiff.lean`
//!    against canonical `Aarch64PureSem.decodeA64` / `fetchDecodeA64` (>= 2,000 cases covering all
//!    25 Lean-modeled constructors + negative controls), compiling `.olean` files strictly into a
//!    content-addressed `/tmp` directory (NEVER inside `verification/gpu-lower/proofs/`).
//! 4. Structural gate `lap_zero_raw_aarch64_emitter_sites` confirming ZERO hand-assembled AArch64
//!    hex opcodes remain in `crates/noble-lower/src/bin/noble-multi-isa.rs`.
//! 5. End-to-end Multi-ISA fat `.npkg` v2 container test compiling canonical `.nssa` kernels to
//!    BOTH typed x86-64 (`x86_typed`) and typed AArch64 (`aarch64_typed`), verifying both streams
//!    roundtrip through their respective LAP decoders, packing them into a v2 fat `.npkg` with an
//!    `NFAT` directory, verifying through `noble_verify_core::npkg_core::verify_npkg_container_bytes`,
//!    and confirming fail-closed 1-bit tamper rejection on both ISA slices.

use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use noble_lower::aarch64_typed::{
    compile_store_world_ssa_to_aarch64, decode_bitmask64, decode_stream, decode_word, encode,
    encode_bitmask64, encode_stream, encode_word, A64BarrierOpt, A64Cond, A64DecodeError,
    A64EncodeError, A64Inst, A64PairMode, A64Reg,
};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_lower::x86_typed::{decode_stream_regalloc, encode_stream as x86_encode_stream};
use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat, NpkgCoreAuth,
    NpkgCoreErrorKind, NpkgCoreIsaProfile, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC,
    NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION_V2,
};

const OS_SIP_EXEC_SSA: &str = include_str!("../../../kernels/os/os_sip_exec.nssa");
const OS_KV_ENGINE_SSA: &str = include_str!("../../../kernels/os/os_kv_engine.nssa");

fn bytes_to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn imm19_field(byte_offset: i32) -> u32 {
    ((byte_offset >> 2) as u32) & 0x0007_FFFF
}

/// Representative valid `N=1` 64-bit single-cyclic-run logical bitmasks covering:
/// `r=0` (low masks), `r=1`/`r=63` (wrap-around MSB/LSB), mid-word masks, single-bit, and 63-bit.
fn sample_bitmasks64() -> Vec<u64> {
    let mut masks = Vec::new();
    for &(immr, imms) in &[
        (0u8, 0u8),  // 0x0000_0000_0000_0001
        (0, 4),      // 0x0000_0000_0000_001f
        (0, 7),      // 0x0000_0000_0000_00ff
        (0, 15),     // 0x0000_0000_0000_ffff
        (0, 31),     // 0x0000_0000_ffff_ffff
        (0, 62),     // 0x7fff_ffff_ffff_ffff
        (1, 0),      // 0x8000_0000_0000_0000
        (1, 4),      // wrap-around across bit 63..0
        (1, 62),     // 0xffff_ffff_ffff_fffe
        (4, 7),      // wrap-around 8-bit mask
        (16, 15),    // 0xffff_0000_0000_0000
        (32, 31),    // 0xffff_ffff_0000_0000
        (48, 15),    // 0x0000_0000_ffff_0000
        (60, 3),     // 0x0000_0000_0000_00f0
        (63, 0),     // 0x0000_0000_0000_0002
        (63, 62),    // 0xffff_ffff_ffff_fffd
    ] {
        let m = decode_bitmask64(immr, imms).expect("valid (immr, imms)");
        assert_eq!(encode_bitmask64(m), Some((immr, imms)));
        masks.push(m);
    }
    masks
}

/// Build >= 3,500 instructions exercising all 58 `A64Inst` constructors and boundary operands.
fn build_full_roundtrip_corpus() -> Vec<A64Inst> {
    let mut insts = Vec::with_capacity(4096);

    let key_regs = [
        A64Reg::X0,
        A64Reg::X1,
        A64Reg::X2,
        A64Reg::X7,
        A64Reg::X9,
        A64Reg::X15,
        A64Reg::X18,
        A64Reg::X19,
        A64Reg::X28,
        A64Reg::FP,
        A64Reg::LR,
        A64Reg::SpZr,
    ];
    let imm12_bounds: [u16; 8] = [0, 1, 7, 16, 42, 255, 2048, 4095];
    let imm16_bounds: [u16; 6] = [0, 1, 0x00ff, 0x1234, 0x8000, 0xffff];
    let br19_bounds: [i32; 9] = [
        -1_048_576, -65_536, -4096, -4, 0, 4, 8, 4096, 1_048_572,
    ];
    let br26_bounds: [i32; 9] = [
        -134_217_728,
        -1_048_576,
        -4096,
        -4,
        0,
        4,
        16,
        1_048_576,
        134_217_724,
    ];
    let masks = sample_bitmasks64();

    // Group A: 8 shifted-register ALU constructors across all 32 regs & combinations
    for &r in &A64Reg::ALL {
        let rn = A64Reg::ALL[((r.enc() as usize) + 1) % 32];
        let rm = A64Reg::ALL[((r.enc() as usize) + 7) % 32];
        insts.push(A64Inst::AddReg { rd: r, rn, rm });
        insts.push(A64Inst::AddsReg { rd: r, rn, rm });
        insts.push(A64Inst::SubReg { rd: r, rn, rm });
        insts.push(A64Inst::SubsReg { rd: r, rn, rm });
        insts.push(A64Inst::AndReg { rd: r, rn, rm });
        insts.push(A64Inst::OrrReg { rd: r, rn, rm });
        insts.push(A64Inst::EorReg { rd: r, rn, rm });
        insts.push(A64Inst::AndsReg { rd: r, rn, rm });
    }
    for &rd in &[A64Reg::X0, A64Reg::X15, A64Reg::X30, A64Reg::XZR] {
        for &rn in &[A64Reg::X0, A64Reg::X9, A64Reg::X29, A64Reg::XZR] {
            for &rm in &[A64Reg::X1, A64Reg::X16, A64Reg::X30, A64Reg::XZR] {
                insts.push(A64Inst::AddReg { rd, rn, rm });
                insts.push(A64Inst::SubReg { rd, rn, rm });
                insts.push(A64Inst::SubsReg { rd, rn, rm });
                insts.push(A64Inst::OrrReg { rd, rn, rm });
            }
        }
    }

    // Group B: 4 Add/Sub immediate constructors
    for &rd in &key_regs {
        for &imm12 in &imm12_bounds {
            let rn = if rd == A64Reg::SP {
                A64Reg::SP
            } else {
                A64Reg::X1
            };
            insts.push(A64Inst::AddImm { rd, rn, imm12 });
            insts.push(A64Inst::AddsImm { rd, rn, imm12 });
            insts.push(A64Inst::SubImm { rd, rn, imm12 });
            insts.push(A64Inst::SubsImm { rd, rn, imm12 });
        }
    }

    // Group C: 4 Logical immediate constructors
    for &rd in &[A64Reg::X0, A64Reg::X9, A64Reg::X19, A64Reg::X30, A64Reg::SP] {
        for &imm in &masks {
            insts.push(A64Inst::AndImm {
                rd,
                rn: A64Reg::X1,
                imm,
            });
            insts.push(A64Inst::OrrImm {
                rd,
                rn: A64Reg::X2,
                imm,
            });
            insts.push(A64Inst::EorImm {
                rd,
                rn: A64Reg::X3,
                imm,
            });
            insts.push(A64Inst::AndsImm {
                rd,
                rn: A64Reg::X4,
                imm,
            });
        }
    }

    // Group D: 6 DP 2-source + MUL constructors across all 32 regs
    for &r in &A64Reg::ALL {
        let rn = A64Reg::ALL[((r.enc() as usize) + 3) % 32];
        let rm = A64Reg::ALL[((r.enc() as usize) + 11) % 32];
        insts.push(A64Inst::LslReg { rd: r, rn, rm });
        insts.push(A64Inst::LsrReg { rd: r, rn, rm });
        insts.push(A64Inst::AsrReg { rd: r, rn, rm });
        insts.push(A64Inst::Udiv { rd: r, rn, rm });
        insts.push(A64Inst::Sdiv { rd: r, rn, rm });
        insts.push(A64Inst::Mul { rd: r, rn, rm });
    }

    // Group E: 3 Immediate shift constructors (ALL valid shift amounts!)
    for shamt in 1u8..=63 {
        let rd = A64Reg::ALL[(shamt as usize) % 32];
        let rn = A64Reg::ALL[((shamt as usize) + 5) % 32];
        insts.push(A64Inst::LslImm { rd, rn, shamt });
    }
    for shamt in 0u8..=63 {
        let rd = A64Reg::ALL[(shamt as usize) % 32];
        let rn = A64Reg::ALL[((shamt as usize) + 9) % 32];
        insts.push(A64Inst::LsrImm { rd, rn, shamt });
        insts.push(A64Inst::AsrImm { rd, rn, shamt });
    }

    // Group F: 3 Move wide immediate constructors across all 4 hw lanes
    for &rd in &key_regs {
        for hw in 0u8..4 {
            for &imm16 in &imm16_bounds {
                insts.push(A64Inst::Movz { rd, imm16, hw });
                insts.push(A64Inst::Movn { rd, imm16, hw });
                insts.push(A64Inst::Movk { rd, imm16, hw });
            }
        }
    }

    // Group G: CSINC across all 15 conditions & key regs + CSET aliases
    for cond in A64Cond::ALL {
        for &rd in &[A64Reg::X0, A64Reg::X9, A64Reg::X19, A64Reg::XZR] {
            insts.push(A64Inst::Csinc {
                rd,
                rn: A64Reg::X1,
                rm: A64Reg::X2,
                cond,
            });
            insts.push(A64Inst::Csinc {
                rd,
                rn: A64Reg::XZR,
                rm: A64Reg::XZR,
                cond,
            });
        }
        if cond != A64Cond::Al {
            insts.push(A64Inst::cset(A64Reg::X0, cond).expect("invertible cond"));
        }
    }

    // Group H: 8 Branch constructors
    for &byte_offset in &br26_bounds {
        insts.push(A64Inst::B { byte_offset });
        insts.push(A64Inst::Bl { byte_offset });
    }
    for cond in A64Cond::ALL {
        for &byte_offset in &br19_bounds {
            insts.push(A64Inst::BCond { cond, byte_offset });
        }
    }
    for &rt in &A64Reg::ALL {
        for &byte_offset in &[-1_048_576, -4, 0, 8, 1_048_572] {
            insts.push(A64Inst::Cbz { rt, byte_offset });
            insts.push(A64Inst::Cbnz { rt, byte_offset });
        }
    }
    for &rn in &A64Reg::ALL {
        insts.push(A64Inst::Br { rn });
        insts.push(A64Inst::Blr { rn });
        insts.push(A64Inst::Ret { rn });
    }

    // Group I: 8 Unsigned-offset Load / Store constructors
    for &rt in &key_regs {
        for &rn in &[A64Reg::X0, A64Reg::X19, A64Reg::SP] {
            for &scaled in &[0u16, 1, 2, 15, 255, 4095] {
                insts.push(A64Inst::LdrU8 {
                    rt,
                    rn,
                    byte_offset: scaled,
                });
                insts.push(A64Inst::StrU8 {
                    rt,
                    rn,
                    byte_offset: scaled,
                });
                insts.push(A64Inst::LdrU16 {
                    rt,
                    rn,
                    byte_offset: scaled * 2,
                });
                insts.push(A64Inst::StrU16 {
                    rt,
                    rn,
                    byte_offset: scaled * 2,
                });
                insts.push(A64Inst::LdrU32 {
                    rt,
                    rn,
                    byte_offset: scaled * 4,
                });
                insts.push(A64Inst::StrU32 {
                    rt,
                    rn,
                    byte_offset: scaled * 4,
                });
                insts.push(A64Inst::LdrU64 {
                    rt,
                    rn,
                    byte_offset: scaled * 8,
                });
                insts.push(A64Inst::StrU64 {
                    rt,
                    rn,
                    byte_offset: scaled * 8,
                });
            }
        }
    }

    // Group J: 2 Load / Store Pair constructors across all 3 modes & offset bounds
    for mode in A64PairMode::ALL {
        for &byte_offset in &[-512i16, -128, -16, -8, 0, 8, 16, 128, 504] {
            for &(rt1, rt2, rn) in &[
                (A64Reg::FP, A64Reg::LR, A64Reg::SP),
                (A64Reg::X19, A64Reg::X20, A64Reg::SP),
                (A64Reg::X0, A64Reg::X1, A64Reg::X2),
                (A64Reg::XZR, A64Reg::X30, A64Reg::X15),
            ] {
                insts.push(A64Inst::Ldp {
                    rt1,
                    rt2,
                    rn,
                    byte_offset,
                    mode,
                });
                insts.push(A64Inst::Stp {
                    rt1,
                    rt2,
                    rn,
                    byte_offset,
                    mode,
                });
            }
        }
    }

    // Group K: 2 PC-relative addressing constructors
    for &rd in &key_regs {
        for &off in &[-1_048_576, -4096, -1, 0, 1, 12, 4096, 1_048_575] {
            insts.push(A64Inst::Adr {
                rd,
                byte_offset: off,
            });
            insts.push(A64Inst::Adrp {
                rd,
                page_offset: off,
            });
        }
    }

    // Group L: 9 Exception, Hint & Barrier constructors
    for &imm16 in &imm16_bounds {
        insts.push(A64Inst::Svc { imm16 });
        insts.push(A64Inst::Hvc { imm16 });
        insts.push(A64Inst::Brk { imm16 });
    }
    insts.push(A64Inst::Nop);
    insts.push(A64Inst::Wfe);
    insts.push(A64Inst::Wfi);
    for opt in A64BarrierOpt::ALL {
        insts.push(A64Inst::Dmb(opt));
        insts.push(A64Inst::Dsb(opt));
        insts.push(A64Inst::Isb(opt));
    }

    insts
}

#[test]
fn aarch64_bidirectional_roundtrip_and_refusals() {
    assert_eq!(A64Inst::CONSTRUCTOR_COUNT, 58);
    assert_eq!(A64Inst::LEAN_MIRRORED_CONSTRUCTOR_COUNT, 25);

    let corpus = build_full_roundtrip_corpus();
    println!(
        "[aarch64_typed] roundtrip_cases={} constructors={} lean_mirrored={}",
        corpus.len(),
        A64Inst::CONSTRUCTOR_COUNT,
        A64Inst::LEAN_MIRRORED_CONSTRUCTOR_COUNT
    );
    assert!(
        corpus.len() >= 3000,
        "roundtrip corpus must cover >= 3,000 cases, got {}",
        corpus.len()
    );

    // Exhaustive `encode_word -> decode_word -> encode_word` roundtrip on every corpus instruction.
    for (idx, inst) in corpus.iter().enumerate() {
        let word = encode_word(inst)
            .unwrap_or_else(|e| panic!("encode_word failed on case #{idx} ({inst:?}): {e}"));
        let decoded = decode_word(word).unwrap_or_else(|e| {
            panic!("decode_word failed on case #{idx} ({inst:?}, 0x{word:08x}): {e}")
        });
        assert_eq!(
            decoded, *inst,
            "structural roundtrip mismatch on case #{idx} (0x{word:08x})"
        );
        let reencoded = encode_word(&decoded).expect("re-encode decoded inst");
        assert_eq!(reencoded, word, "bit-level roundtrip mismatch on case #{idx}");
        assert_eq!(encode(inst).expect("encode bytes"), word.to_le_bytes());
    }

    // Full stream roundtrip.
    let stream = encode_stream(&corpus).expect("encode full corpus stream");
    assert_eq!(stream.len(), corpus.len() * 4);
    let decoded_stream = decode_stream(&stream).expect("decode full corpus stream");
    assert_eq!(decoded_stream, corpus);

    // Exhaustive bitmask64 bijection across all 4,032 valid (immr, imms) pairs.
    let mut bitmask_count = 0usize;
    for immr in 0u8..64 {
        for imms in 0u8..63 {
            let mask = decode_bitmask64(immr, imms).expect("valid pair");
            assert_eq!(encode_bitmask64(mask), Some((immr, imms)));
            bitmask_count += 1;
        }
    }
    assert_eq!(bitmask_count, 64 * 63);

    // Register & condition boundary checks
    assert_eq!(A64Reg::from_enc(0), Ok(A64Reg::X0));
    assert_eq!(A64Reg::from_enc(31), Ok(A64Reg::SpZr));
    assert_eq!(
        A64Reg::from_enc(32),
        Err(A64EncodeError::InvalidRegisterEncoding { enc: 32 })
    );
    assert_eq!(A64Cond::from_enc(0xf), None);
    assert_eq!(A64Cond::from_enc(16), None);
    assert_eq!(
        A64Cond::Al.invert(),
        Err(A64EncodeError::NonInvertibleCondition { cond: A64Cond::Al })
    );
    assert_eq!(
        A64Inst::cset(A64Reg::X0, A64Cond::Al),
        Err(A64EncodeError::NonInvertibleCondition { cond: A64Cond::Al })
    );

    // Negative operand-refusal controls (encode)
    assert!(matches!(
        encode_word(&A64Inst::AddImm {
            rd: A64Reg::X0,
            rn: A64Reg::X1,
            imm12: 4096,
        }),
        Err(A64EncodeError::Imm12OutOfRange { imm12: 4096, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::SubImm {
            rd: A64Reg::SP,
            rn: A64Reg::SP,
            imm12: u16::MAX,
        }),
        Err(A64EncodeError::Imm12OutOfRange { .. })
    ));
    for bad_mask in [
        0u64,
        u64::MAX,
        0x5555_5555_5555_5555,
        0x0000_0000_0000_0101,
        0x8000_0000_0000_0002,
    ] {
        assert!(matches!(
            encode_word(&A64Inst::AndImm {
                rd: A64Reg::X0,
                rn: A64Reg::X1,
                imm: bad_mask,
            }),
            Err(A64EncodeError::InvalidLogicalBitmask { imm, .. }) if imm == bad_mask
        ));
    }
    assert!(matches!(
        encode_word(&A64Inst::LslImm {
            rd: A64Reg::X0,
            rn: A64Reg::X1,
            shamt: 0,
        }),
        Err(A64EncodeError::ShiftOutOfRange { shamt: 0, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::LslImm {
            rd: A64Reg::X0,
            rn: A64Reg::X1,
            shamt: 64,
        }),
        Err(A64EncodeError::ShiftOutOfRange { shamt: 64, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::LsrImm {
            rd: A64Reg::X0,
            rn: A64Reg::X1,
            shamt: 64,
        }),
        Err(A64EncodeError::ShiftOutOfRange { shamt: 64, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::AsrImm {
            rd: A64Reg::X0,
            rn: A64Reg::X1,
            shamt: 64,
        }),
        Err(A64EncodeError::ShiftOutOfRange { shamt: 64, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::Movz {
            rd: A64Reg::X0,
            imm16: 1,
            hw: 4,
        }),
        Err(A64EncodeError::HwOutOfRange { hw: 4, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::B { byte_offset: 2 }),
        Err(A64EncodeError::UnalignedBranchOffset { byte_offset: 2, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::B {
            byte_offset: 134_217_728
        }),
        Err(A64EncodeError::BranchOffsetOutOfRange { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::Bl {
            byte_offset: -134_217_732
        }),
        Err(A64EncodeError::BranchOffsetOutOfRange { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::BCond {
            cond: A64Cond::Eq,
            byte_offset: -2,
        }),
        Err(A64EncodeError::UnalignedBranchOffset { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::BCond {
            cond: A64Cond::Eq,
            byte_offset: 1_048_576,
        }),
        Err(A64EncodeError::BranchOffsetOutOfRange { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::Cbz {
            rt: A64Reg::X0,
            byte_offset: -1_048_580,
        }),
        Err(A64EncodeError::BranchOffsetOutOfRange { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::LdrU8 {
            rt: A64Reg::X0,
            rn: A64Reg::X1,
            byte_offset: 4096,
        }),
        Err(A64EncodeError::MemOffsetOutOfRange { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::LdrU16 {
            rt: A64Reg::X0,
            rn: A64Reg::X1,
            byte_offset: 3,
        }),
        Err(A64EncodeError::UnalignedMemOffset { align: 2, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::LdrU32 {
            rt: A64Reg::X0,
            rn: A64Reg::X1,
            byte_offset: 6,
        }),
        Err(A64EncodeError::UnalignedMemOffset { align: 4, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::LdrU64 {
            rt: A64Reg::X0,
            rn: A64Reg::X1,
            byte_offset: 4,
        }),
        Err(A64EncodeError::UnalignedMemOffset { align: 8, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::StrU64 {
            rt: A64Reg::X0,
            rn: A64Reg::X1,
            byte_offset: 32768,
        }),
        Err(A64EncodeError::MemOffsetOutOfRange { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::Stp {
            rt1: A64Reg::FP,
            rt2: A64Reg::LR,
            rn: A64Reg::SP,
            byte_offset: 4,
            mode: A64PairMode::PreIndex,
        }),
        Err(A64EncodeError::UnalignedMemOffset { align: 8, .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::Ldp {
            rt1: A64Reg::FP,
            rt2: A64Reg::LR,
            rn: A64Reg::SP,
            byte_offset: 512,
            mode: A64PairMode::PostIndex,
        }),
        Err(A64EncodeError::MemOffsetOutOfRange { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::Adr {
            rd: A64Reg::X0,
            byte_offset: 1_048_576,
        }),
        Err(A64EncodeError::PcRelOffsetOutOfRange { .. })
    ));
    assert!(matches!(
        encode_word(&A64Inst::Adrp {
            rd: A64Reg::X0,
            page_offset: -1_048_577,
        }),
        Err(A64EncodeError::PcRelOffsetOutOfRange { .. })
    ));

    // Negative controls (decode)
    for bad_word in [
        0x0000_0000u32, // UDF #0
        0xFFFF_FFFF,    // invalid
        0x5400_000F,    // B.NV (cond = 0xf)
        0x5400_0010,    // B.cond with reserved bit 4 = 1
        0x9A9F_F7E0,    // CSINC with cond = 0xf
        0xD65F_03C1,    // RET with nonzero low 5 bits
        0xD340_0000,    // UBFM with immr=0, imms=0 (not LSL/LSR)
        0xD503_309F,    // DSB with reserved CRm=0
        0x9200_1020,    // AND imm with N=0
    ] {
        assert!(
            matches!(
                decode_word(bad_word),
                Err(A64DecodeError::UnknownOrInvalidWord { word, .. }) if word == bad_word
            ),
            "expected decode_word(0x{bad_word:08x}) to fail closed"
        );
    }
    assert_eq!(
        decode_stream(&[0x1f, 0x20, 0x03]),
        Err(A64DecodeError::UnalignedStreamLength { len: 3 })
    );
}

// ============================================================================
// Live Lean 4.35 Differential Verification Against `Aarch64PureSem.decodeA64`
// ============================================================================

struct LeanDiffCase {
    word: u32,
    expected_le_hex: String,
    lean_query: String,
}

fn build_lean_a64_differential_corpus() -> Vec<LeanDiffCase> {
    let mut cases = Vec::with_capacity(2800);
    let mut push_inst = |inst: A64Inst, tag_and_args: String| {
        let word = encode_word(&inst).expect("Rust encode_word must succeed on corpus case");
        let bytes = encode(&inst).expect("Rust encode bytes");
        cases.push(LeanDiffCase {
            word,
            expected_le_hex: bytes_to_hex(&bytes),
            lean_query: format!("{word:08x} {tag_and_args}"),
        });
    };

    let key_regs = [
        A64Reg::X0,
        A64Reg::X1,
        A64Reg::X2,
        A64Reg::X7,
        A64Reg::X9,
        A64Reg::X15,
        A64Reg::X19,
        A64Reg::X28,
        A64Reg::FP,
        A64Reg::LR,
        A64Reg::SpZr,
    ];
    let imm12_vals: [u16; 7] = [0, 1, 8, 42, 255, 2048, 4095];
    let imm16_vals: [u16; 6] = [0, 1, 29, 0x1234, 0x8000, 0xffff];
    let br19_vals: [i32; 7] = [-1_048_576, -4096, -4, 0, 4, 8, 1_048_572];
    let masks = sample_bitmasks64();

    // 1-3 & 7-9 & 13-14. All 8 3-register Lean constructors across all 32 register encodings
    for &r in &A64Reg::ALL {
        let rn = A64Reg::ALL[((r.enc() as usize) + 1) % 32];
        let rm = A64Reg::ALL[((r.enc() as usize) + 13) % 32];
        push_inst(
            A64Inst::AddReg { rd: r, rn, rm },
            format!("add_reg {} {} {}", r.enc(), rn.enc(), rm.enc()),
        );
        push_inst(
            A64Inst::SubReg { rd: r, rn, rm },
            format!("sub_reg {} {} {}", r.enc(), rn.enc(), rm.enc()),
        );
        push_inst(
            A64Inst::SubsReg { rd: r, rn, rm },
            format!("subs_reg {} {} {}", r.enc(), rn.enc(), rm.enc()),
        );
        push_inst(
            A64Inst::AndReg { rd: r, rn, rm },
            format!("and_reg {} {} {}", r.enc(), rn.enc(), rm.enc()),
        );
        push_inst(
            A64Inst::OrrReg { rd: r, rn, rm },
            format!("orr_reg {} {} {}", r.enc(), rn.enc(), rm.enc()),
        );
        push_inst(
            A64Inst::EorReg { rd: r, rn, rm },
            format!("eor_reg {} {} {}", r.enc(), rn.enc(), rm.enc()),
        );
        push_inst(
            A64Inst::LslReg { rd: r, rn, rm },
            format!("lsl_reg {} {} {}", r.enc(), rn.enc(), rm.enc()),
        );
        push_inst(
            A64Inst::LsrReg { rd: r, rn, rm },
            format!("lsr_reg {} {} {}", r.enc(), rn.enc(), rm.enc()),
        );
    }

    // 4-6. addImm, subImm, subsImm
    for &rd in &key_regs {
        for &rn in &[A64Reg::X0, A64Reg::X9, A64Reg::SP] {
            for &imm12 in &imm12_vals {
                push_inst(
                    A64Inst::AddImm { rd, rn, imm12 },
                    format!("add_imm {} {} {imm12}", rd.enc(), rn.enc()),
                );
                push_inst(
                    A64Inst::SubImm { rd, rn, imm12 },
                    format!("sub_imm {} {} {imm12}", rd.enc(), rn.enc()),
                );
                push_inst(
                    A64Inst::SubsImm { rd, rn, imm12 },
                    format!("subs_imm {} {} {imm12}", rd.enc(), rn.enc()),
                );
            }
        }
    }

    // 10-12. andImm, orrImm, eorImm
    for &rd in &[A64Reg::X0, A64Reg::X9, A64Reg::X19, A64Reg::SP] {
        for &rn in &[A64Reg::X1, A64Reg::X10, A64Reg::XZR] {
            for &imm in &masks {
                push_inst(
                    A64Inst::AndImm { rd, rn, imm },
                    format!("and_imm {} {} {imm:016x}", rd.enc(), rn.enc()),
                );
                push_inst(
                    A64Inst::OrrImm { rd, rn, imm },
                    format!("orr_imm {} {} {imm:016x}", rd.enc(), rn.enc()),
                );
                push_inst(
                    A64Inst::EorImm { rd, rn, imm },
                    format!("eor_imm {} {} {imm:016x}", rd.enc(), rn.enc()),
                );
            }
        }
    }

    // 15-16. lslImm (1..=63) & lsrImm (0..=63)
    for shamt in 1u8..=63 {
        let rd = A64Reg::ALL[(shamt as usize) % 32];
        let rn = A64Reg::ALL[((shamt as usize) + 3) % 32];
        push_inst(
            A64Inst::LslImm { rd, rn, shamt },
            format!("lsl_imm {} {} {shamt}", rd.enc(), rn.enc()),
        );
    }
    for shamt in 0u8..=63 {
        let rd = A64Reg::ALL[(shamt as usize) % 32];
        let rn = A64Reg::ALL[((shamt as usize) + 5) % 32];
        push_inst(
            A64Inst::LsrImm { rd, rn, shamt },
            format!("lsr_imm {} {} {shamt}", rd.enc(), rn.enc()),
        );
    }

    // 17-18. movz & movn across all 4 hw lanes
    for &rd in &key_regs {
        for hw in 0u8..4 {
            for &imm16 in &imm16_vals {
                push_inst(
                    A64Inst::Movz { rd, imm16, hw },
                    format!("movz {} {imm16} {hw}", rd.enc()),
                );
                push_inst(
                    A64Inst::Movn { rd, imm16, hw },
                    format!("movn {} {imm16} {hw}", rd.enc()),
                );
            }
        }
    }

    // 19. csinc across all 15 A64Cond codes
    for cond in A64Cond::ALL {
        for &rd in &[A64Reg::X0, A64Reg::X9, A64Reg::X19, A64Reg::XZR] {
            for &(rn, rm) in &[
                (A64Reg::X1, A64Reg::X2),
                (A64Reg::XZR, A64Reg::XZR),
                (A64Reg::X10, A64Reg::XZR),
            ] {
                push_inst(
                    A64Inst::Csinc { rd, rn, rm, cond },
                    format!(
                        "csinc {} {} {} {}",
                        rd.enc(),
                        rn.enc(),
                        rm.enc(),
                        cond.name()
                    ),
                );
            }
        }
    }

    // 20-22. bCond (all 15 conds), cbz, cbnz
    for cond in A64Cond::ALL {
        for &byte_offset in &br19_vals {
            push_inst(
                A64Inst::BCond { cond, byte_offset },
                format!("b_cond {} {}", cond.name(), imm19_field(byte_offset)),
            );
        }
    }
    for &rt in &A64Reg::ALL {
        for &byte_offset in &[-1_048_576, -4, 0, 8, 1_048_572] {
            push_inst(
                A64Inst::Cbz { rt, byte_offset },
                format!("cbz {} {}", rt.enc(), imm19_field(byte_offset)),
            );
            push_inst(
                A64Inst::Cbnz { rt, byte_offset },
                format!("cbnz {} {}", rt.enc(), imm19_field(byte_offset)),
            );
        }
    }

    // 23-24. ldrU64 & strU64
    for &rt in &key_regs {
        for &rn in &[A64Reg::X0, A64Reg::X19, A64Reg::SP] {
            for &uimm12 in &[0u16, 1, 2, 7, 16, 511, 4095] {
                push_inst(
                    A64Inst::LdrU64 {
                        rt,
                        rn,
                        byte_offset: uimm12 * 8,
                    },
                    format!("ldr_u64 {} {} {uimm12}", rt.enc(), rn.enc()),
                );
                push_inst(
                    A64Inst::StrU64 {
                        rt,
                        rn,
                        byte_offset: uimm12 * 8,
                    },
                    format!("str_u64 {} {} {uimm12}", rt.enc(), rn.enc()),
                );
            }
        }
    }

    // 25. ret across all 32 register encodings
    for &rn in &A64Reg::ALL {
        push_inst(A64Inst::Ret { rn }, format!("ret {}", rn.enc()));
    }

    // Negative controls confirmed `none` in Aarch64PureSem.decodeA64
    for bad_word in [
        0x0000_0000u32,
        0xFFFF_FFFF,
        0x5400_000F,
        0x5400_0010,
        0x9A9F_F7E0,
        0xD65F_03C1,
        0xD340_0000,
        0x9200_1020,
    ] {
        cases.push(LeanDiffCase {
            word: bad_word,
            expected_le_hex: bytes_to_hex(&bad_word.to_le_bytes()),
            lean_query: format!("{bad_word:08x} none"),
        });
    }

    cases
}

fn find_lean_binary() -> Option<PathBuf> {
    if let Ok(explicit) = std::env::var("NOBLE_LEAN_BIN") {
        let p = PathBuf::from(explicit);
        if p.is_file() {
            return Some(p);
        }
    }
    let pinned = PathBuf::from(
        "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean",
    );
    if pinned.is_file() {
        return Some(pinned);
    }
    if let Ok(output) = Command::new("which").arg("lean").output() {
        if output.status.success() {
            let s = String::from_utf8_lossy(&output.stdout).trim().to_string();
            if !s.is_empty() {
                let p = PathBuf::from(s);
                if p.is_file() {
                    return Some(p);
                }
            }
        }
    }
    None
}

static A64_OLEAN_BUILD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

fn ensure_a64_diff_oleans(lean_bin: &Path, proof_dir: &Path) -> PathBuf {
    let _guard = A64_OLEAN_BUILD_LOCK
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let src_path = proof_dir.join("Aarch64PureSem.lean");
    let src_bytes = std::fs::read(&src_path).expect("read Aarch64PureSem.lean");
    let mut hasher = blake3::Hasher::new();
    hasher.update(lean_bin.to_string_lossy().as_bytes());
    hasher.update(b"Aarch64PureSem");
    hasher.update(&src_bytes);
    let cache_key = &hasher.finalize().to_hex()[..16];
    let olean_dir = std::env::temp_dir().join(format!("noble-a64-diff-oleans-{cache_key}"));
    std::fs::create_dir_all(&olean_dir).expect("create temp olean dir");

    let olean_out = olean_dir.join("Aarch64PureSem.olean");
    if !olean_out.is_file() {
        let output = Command::new(lean_bin)
            .env("LEAN_PATH", &olean_dir)
            .arg("-R")
            .arg(proof_dir)
            .arg("-o")
            .arg(&olean_out)
            .arg(&src_path)
            .output()
            .expect("spawn lean for Aarch64PureSem.lean");
        assert!(
            output.status.success(),
            "failed compiling Aarch64PureSem.lean:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
    }
    olean_dir
}

#[test]
fn lean435_live_aarch64_encoding_differential() {
    let cases = build_lean_a64_differential_corpus();
    println!(
        "[aarch64_typed] lean435_diff_cases={} (all 25 Aarch64PureSem.A64Instr + 8 negative controls)",
        cases.len()
    );
    assert!(
        cases.len() >= 2000,
        "Lean AArch64 differential corpus must cover >= 2,000 cases, got {}",
        cases.len()
    );

    let require_lean = std::env::var("NOBLE_REQUIRE_LEAN_DIFF")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);
    let Some(lean_bin) = find_lean_binary() else {
        assert!(
            !require_lean,
            "NOBLE_REQUIRE_LEAN_DIFF=1 set but no Lean 4.35 binary found"
        );
        return;
    };

    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root")
        .to_path_buf();
    let proof_dir = repo_root.join("verification/gpu-lower/proofs");
    let driver = proof_dir.join("Aarch64EncodingDiff.lean");
    assert!(driver.is_file(), "missing {}", driver.display());

    let olean_dir = ensure_a64_diff_oleans(&lean_bin, &proof_dir);

    let mut child = Command::new(&lean_bin)
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&driver)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn lean --run Aarch64EncodingDiff.lean");

    {
        let mut stdin = child.stdin.take().expect("child stdin");
        for (idx, c) in cases.iter().enumerate() {
            if writeln!(stdin, "{idx} {}", c.lean_query).is_err() {
                break;
            }
        }
    }

    let output = child.wait_with_output().expect("wait lean diff driver");
    assert!(
        output.status.success(),
        "Lean AArch64 differential driver failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut results = BTreeMap::new();
    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let parts: Vec<&str> = trimmed.split_whitespace().collect();
        assert_eq!(
            parts.len(),
            3,
            "unexpected Lean output line `{trimmed}`"
        );
        let id: usize = parts[0].parse().expect("numeric id");
        let matched = parts[1] == "1";
        let le_hex = parts[2].to_string();
        results.insert(id, (matched, le_hex));
    }

    assert_eq!(
        results.len(),
        cases.len(),
        "Lean driver returned {} results for {} queries",
        results.len(),
        cases.len()
    );

    for (idx, c) in cases.iter().enumerate() {
        let (matched, le_hex) = results
            .get(&idx)
            .unwrap_or_else(|| panic!("missing Lean result for case #{idx}"));
        assert!(
            *matched,
            "Lean Aarch64PureSem.decodeA64 mismatch on case #{idx} (word=0x{:08x}, query=`{}`)",
            c.word, c.lean_query
        );
        assert_eq!(
            le_hex, &c.expected_le_hex,
            "LE byte mismatch on case #{idx} (word=0x{:08x})",
            c.word
        );
    }

    // Verify zero stray .olean files were written inside verification/gpu-lower/proofs/
    for entry in std::fs::read_dir(&proof_dir).expect("read proof_dir") {
        let path = entry.expect("dir entry").path();
        assert_ne!(
            path.extension().and_then(|e| e.to_str()),
            Some("olean"),
            "stray .olean written into proofs dir: {}",
            path.display()
        );
    }
}

// ============================================================================
// Structural Gate: Zero Raw AArch64 Opcode Assembly in `noble-multi-isa.rs`
// ============================================================================

#[test]
fn lap_zero_raw_aarch64_emitter_sites() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let multi_isa_path = manifest_dir.join("src/bin/noble-multi-isa.rs");
    let a64_typed_path = manifest_dir.join("../noble-isa-lap/src/aarch64_typed.rs");
    let a64_facade_path = manifest_dir.join("src/aarch64_typed.rs");
    let diff_test_path = manifest_dir.join("tests/aarch64_typed_differential.rs");

    let multi_isa_src = std::fs::read_to_string(&multi_isa_path).expect("read noble-multi-isa.rs");
    let a64_typed_src =
        std::fs::read_to_string(&a64_typed_path).expect("read noble-isa-lap/src/aarch64_typed.rs");
    let a64_facade_src =
        std::fs::read_to_string(&a64_facade_path).expect("read noble-lower/src/aarch64_typed.rs");
    let diff_test_src =
        std::fs::read_to_string(&diff_test_path).expect("read aarch64_typed_differential.rs");

    // 1. Zero #[allow(...)] across all AArch64 LAP & multi-ISA files.
    for (name, src) in [
        ("noble-isa-lap/src/aarch64_typed.rs", a64_typed_src.as_str()),
        ("noble-lower/src/aarch64_typed.rs", a64_facade_src.as_str()),
        ("noble-multi-isa.rs", multi_isa_src.as_str()),
        ("aarch64_typed_differential.rs", diff_test_src.as_str()),
    ] {
        for (line_no, line) in src.lines().enumerate() {
            let trimmed = line.trim();
            assert!(
                !trimmed.starts_with("#[allow("),
                "forbidden #[allow(...)] at {name}:{}: {trimmed}",
                line_no + 1
            );
        }
    }

    // 2. Zero Raw constructor in A64Inst enum (scanning non-comment code lines).
    let a64_code_only: String = a64_typed_src
        .lines()
        .map(|l| l.split("//").next().unwrap_or(""))
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !a64_code_only.contains("Raw(") && !a64_code_only.contains("Raw {"),
        "A64Inst must NEVER define a Raw constructor!"
    );

    // 3. Extract Target 2 (AArch64) region of noble-multi-isa.rs and ban all raw opcodes / raw u32 emit.
    let start_marker = "// Target 2: AArch64";
    let end_marker = "// Target 3:";
    let start_idx = multi_isa_src
        .find(start_marker)
        .expect("Target 2 AArch64 section present");
    let end_idx = multi_isa_src[start_idx..]
        .find(end_marker)
        .map(|rel| start_idx + rel)
        .expect("Target 3 section present");
    let a64_section = &multi_isa_src[start_idx..end_idx];

    assert!(
        !a64_section.contains("fn emit(&mut self, insn: u32)"),
        "A64Asm must NOT retain a raw `fn emit(&mut self, insn: u32)` method"
    );

    let forbidden_a64_hex_prefixes = [
        "0xD280", "0xF280", "0xD503", "0x8B00", "0xCB00", "0x9B00", "0x8A00", "0xAA00", "0xCA00",
        "0x9AC0", "0x9100", "0xD100", "0xEB00", "0xF100", "0x9A9F", "0x3940", "0x7940", "0xB940",
        "0xF940", "0x3900", "0x7900", "0xB900", "0xF900", "0xA9BF", "0xA8C1", "0xD65F", "0xD400",
        "0xB500", "0xB400", "0x9400", "0x1400", "0x5400",
    ];
    for pat in forbidden_a64_hex_prefixes {
        assert!(
            !a64_section.contains(pat),
            "found forbidden raw AArch64 hex opcode `{pat}` in Target 2 of noble-multi-isa.rs"
        );
    }
}

// ============================================================================
// Multi-ISA Fat `.npkg` v2 Container Test (`x86_64` + `aarch64` from Same `.nssa`)
// ============================================================================

fn align_up_usize(v: usize, align: usize) -> usize {
    v.div_ceil(align) * align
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
        let off = align_up_usize(out.len(), 16);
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

fn build_fat_v2_npkg(
    spec_id: [u8; 32],
    symtab: &[u8],
    symtab_count: u32,
    metadata: &[u8],
    exec_text: &[u8],
    nfat_payload: &[u8],
) -> Vec<u8> {
    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(symtab);
    let metadata_off = align_up_usize(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata);
    let exec_text_off = align_up_usize(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text);
    let payload_off = align_up_usize(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(nfat_payload);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
    let contract_id = *blake3::hash(b"noble-multi-isa-contract/v1").as_bytes();
    let abi_id = *blake3::hash(b"noble-multi-isa-abi/v1").as_bytes();
    let payload_b3 = *blake3::hash(nfat_payload).as_bytes();
    let symtab_b3 = *blake3::hash(symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata).as_bytes();
    let exec_b3 = *blake3::hash(exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    out[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&symtab_count.to_le_bytes());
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
    out
}

#[test]
fn multi_isa_fat_npkg_v2_x86_64_and_aarch64_roundtrip() {
    for (kernel_label, ssa_src) in [
        ("os_sip_exec", OS_SIP_EXEC_SSA),
        ("os_kv_engine", OS_KV_ENGINE_SSA),
    ] {
        // 1. Compile the SAME `.nssa` kernel to BOTH typed x86-64 AND typed AArch64!
        let x86_art = compile_store_world_ssa_regalloc(ssa_src, None)
            .unwrap_or_else(|e| panic!("x86_64 compile `{kernel_label}` failed: {e}"));
        let a64_art = compile_store_world_ssa_to_aarch64(ssa_src)
            .unwrap_or_else(|e| panic!("aarch64 compile `{kernel_label}` failed: {e}"));

        assert_eq!(x86_art.fn_name, a64_art.fn_name);
        assert!(x86_art.text_bytes.len() > 64);
        assert!(a64_art.text_bytes.len() > 64);
        assert_eq!(a64_art.text_bytes.len() % 4, 0);

        // 2. Verify BOTH instruction streams roundtrip 100% through their respective LAP decoders!
        let x86_decoded = decode_stream_regalloc(&x86_art.text_bytes).unwrap_or_else(|e| {
            panic!("x86_typed decode_stream_regalloc failed for `{kernel_label}`: {e}")
        });
        let x86_reencoded = x86_encode_stream(&x86_decoded)
            .expect("x86_typed re-encode decoded regalloc stream");
        assert_eq!(
            x86_reencoded, x86_art.text_bytes,
            "x86-64 LAP roundtrip mismatch for `{kernel_label}`"
        );

        let a64_decoded = decode_stream(&a64_art.text_bytes).unwrap_or_else(|e| {
            panic!("aarch64_typed decode_stream failed for `{kernel_label}`: {e}")
        });
        let a64_reencoded =
            encode_stream(&a64_decoded).expect("aarch64_typed re-encode decoded stream");
        assert_eq!(
            a64_reencoded, a64_art.text_bytes,
            "AArch64 LAP roundtrip mismatch for `{kernel_label}`"
        );

        // 3. Pack BOTH ISA slices into a real v2 fat `.npkg` container!
        let spec_id = *blake3::hash(ssa_src.as_bytes()).as_bytes();
        let nfat_payload = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Baseline, &x86_art.text_bytes),
            (NpkgCoreIsaProfile::Aarch64Neon, &a64_art.text_bytes),
        ]);

        let a64_exec_off = align_up_usize(x86_art.text_bytes.len(), NPKG_PAGE_SIZE as usize);
        let mut exec_text = vec![0u8; a64_exec_off + a64_art.text_bytes.len()];
        exec_text[..x86_art.text_bytes.len()].copy_from_slice(&x86_art.text_bytes);
        exec_text[a64_exec_off..a64_exec_off + a64_art.text_bytes.len()]
            .copy_from_slice(&a64_art.text_bytes);

        let mut symtab = Vec::new();
        symtab.extend_from_slice(&make_symtab_entry(
            &x86_art.fn_name,
            0,
            x86_art.text_bytes.len() as u32,
            x86_art.static_stack_bound_bytes as u32,
            NpkgCoreIsaProfile::X86_64Baseline.as_str(),
        ));
        symtab.extend_from_slice(&make_symtab_entry(
            &a64_art.fn_name,
            a64_exec_off as u32,
            a64_art.text_bytes.len() as u32,
            a64_art.stack_bound_bytes,
            NpkgCoreIsaProfile::Aarch64Neon.as_str(),
        ));

        let meta_json = format!(
            "{{\"schema\":\"npkg-fat-metadata/v1\",\"kernel\":\"{kernel_label}\",\"isa_count\":2}}"
        );
        let container = build_fat_v2_npkg(
            spec_id,
            &symtab,
            2,
            meta_json.as_bytes(),
            &exec_text,
            &nfat_payload,
        );

        // 4. Verify the fat v2 `.npkg` through pure `#![no_std]` `noble_verify_core::npkg_core`!
        let exec_b3 = *blake3::hash(&exec_text).as_bytes();
        let art_b3 = *blake3::hash(&nfat_payload).as_bytes();
        let view = verify_npkg_container_bytes(
            &container,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: exec_b3,
                expected_artifact_blake3: Some(art_b3),
            },
        )
        .unwrap_or_else(|e| panic!("verify_npkg_container_bytes failed for `{kernel_label}`: {e}"));

        assert_eq!(view.format(), NpkgContainerFormat::FatMultiIsaV2);
        assert!(view.is_fat_multi_isa());
        assert_eq!(view.symbols().len(), 2);
        assert_eq!(view.fat_slices().len(), 2);

        // Extract and LAP-decode BOTH slices from the verified container view!
        let x86_slice = view
            .fat_slices()
            .iter()
            .find(|s| s.isa_profile() == NpkgCoreIsaProfile::X86_64Baseline)
            .expect("x86_64-baseline slice");
        let a64_slice = view
            .fat_slices()
            .iter()
            .find(|s| s.isa_profile() == NpkgCoreIsaProfile::Aarch64Neon)
            .expect("aarch64-neon slice");

        assert_eq!(x86_slice.payload_slice(), x86_art.text_bytes.as_slice());
        assert_eq!(a64_slice.payload_slice(), a64_art.text_bytes.as_slice());
        assert_eq!(
            decode_stream_regalloc(x86_slice.payload_slice()).expect("re-decode x86 slice"),
            x86_decoded
        );
        assert_eq!(
            decode_stream(a64_slice.payload_slice()).expect("re-decode aarch64 slice"),
            a64_decoded
        );

        // 5. Fail-closed 1-bit tamper controls on both ISA slices
        let mut tampered_exec = container.clone();
        let exec_off = view.exec_text_off() as usize;
        tampered_exec[exec_off + a64_exec_off] ^= 0x01;
        assert_eq!(
            verify_npkg_structural_bytes(&tampered_exec)
                .expect_err("tampered AArch64 exec_text must fail")
                .kind,
            NpkgCoreErrorKind::SectionHashMismatch
        );

        let mut bad_nfat = nfat_payload.clone();
        let last = bad_nfat.len() - 1;
        bad_nfat[last] ^= 0x01;
        let tampered_slice_pkg = build_fat_v2_npkg(
            spec_id,
            &symtab,
            2,
            meta_json.as_bytes(),
            &exec_text,
            &bad_nfat,
        );
        assert_eq!(
            verify_npkg_structural_bytes(&tampered_slice_pkg)
                .expect_err("tampered NFAT slice must fail")
                .kind,
            NpkgCoreErrorKind::SliceHashMismatch
        );
    }
}
