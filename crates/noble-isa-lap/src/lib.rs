#![forbid(unsafe_code)]
//! Pure bidirectional x86-64 / AVX2 / AVX-512 and AArch64 (`ARMv8-A`) Adapted LAP
//! (Lisp Assembly Program) instruction encoder, decoder, and symbolic assembler.
//!
//! This crate contains ONLY the ISA instruction sets, single-specification bidirectional
//! encode/decode tables, and symbolic assemblers:
//! - [`x86_typed`]: x86-64, AVX2, AVX-512BW, StoreWorld, RegAlloc, Superopt, and OS-bridge LAP
//! - [`aarch64_typed`]: AArch64 (`ARMv8-A`) LAP mirroring `Aarch64PureSem.A64Instr`
//!
//! Strictly decoupled from `noble-pcc`, `noble-research`, and OS/PVH/unikernel builders:
//! - `#![forbid(unsafe_code)]`
//! - Zero lint-suppression attributes
//! - Zero `Raw(...)` instruction constructors

pub mod aarch64_typed;
pub mod isa_spec;
pub mod rewrite_opt;
pub mod x86_typed;

#[cfg(test)]
mod tests {
    use crate::aarch64_typed::{
        decode_stream as decode_a64_stream, encode_stream as encode_a64_stream, A64Inst, A64Reg,
    };
    use crate::x86_typed::{
        decode_stream_regalloc, encode_stream as encode_x86_stream, AluOp, Gpr, RegAllocInst,
    };

    #[test]
    fn x86_regalloc_bidirectional_roundtrip_smoke() {
        let program = [
            RegAllocInst::MovRR {
                dst: Gpr::Rax,
                src: Gpr::Rdi,
            },
            RegAllocInst::AluRR {
                op: AluOp::Add,
                dst: Gpr::Rax,
                src: Gpr::Rsi,
            },
            RegAllocInst::Ret,
        ];
        let encoded = encode_x86_stream(&program).expect("encode x86 regalloc stream");
        let decoded = decode_stream_regalloc(&encoded).expect("decode x86 regalloc stream");
        let reencoded = encode_x86_stream(&decoded).expect("re-encode decoded x86 stream");
        assert_eq!(encoded, reencoded);
        assert_eq!(decoded, program);
    }

    #[test]
    fn aarch64_bidirectional_roundtrip_smoke() {
        let program = [
            A64Inst::AddReg {
                rd: A64Reg::X0,
                rn: A64Reg::X0,
                rm: A64Reg::X1,
            },
            A64Inst::Ret { rn: A64Reg::LR },
        ];
        let encoded = encode_a64_stream(&program).expect("encode aarch64 stream");
        let decoded = decode_a64_stream(&encoded).expect("decode aarch64 stream");
        let reencoded = encode_a64_stream(&decoded).expect("re-encode decoded aarch64 stream");
        assert_eq!(encoded, reencoded);
        assert_eq!(decoded, program);
    }

    #[test]
    fn standalone_lap_structural_invariants_zero_raw_and_zero_allow() {
        let forbidden_allow = concat!("#", "[allow(");
        for (name, src) in [
            ("src/lib.rs", include_str!("lib.rs")),
            ("src/x86_typed.rs", include_str!("x86_typed.rs")),
            ("src/aarch64_typed.rs", include_str!("aarch64_typed.rs")),
            ("src/isa_spec.rs", include_str!("isa_spec.rs")),
            ("src/rewrite_opt.rs", include_str!("rewrite_opt.rs")),
        ] {
            for (line_no, line) in src.lines().enumerate() {
                let trimmed = line.trim();
                assert!(
                    !trimmed.starts_with(forbidden_allow),
                    "forbidden lint-suppression attribute at {name}:{}: {trimmed}",
                    line_no + 1
                );
            }
            if name != "src/lib.rs" {
                let code_only: String = src
                    .lines()
                    .map(|l| l.split("//").next().unwrap_or(""))
                    .collect::<Vec<_>>()
                    .join("\n");
                assert!(
                    !code_only.contains("Raw(") && !code_only.contains("Raw {"),
                    "{name} must NEVER define a Raw constructor"
                );
            }
        }
    }

    #[test]
    fn isa_spec_has_zero_catchall_wildcards_in_production_tables() {
        let src = include_str!("isa_spec.rs");
        let prod = src.split("#[cfg(test)]").next().unwrap_or(src);
        for (line_no, line) in prod.lines().enumerate() {
            let code = line.split("//").next().unwrap_or("");
            assert!(
                !code.contains("_ =>"),
                "isa_spec.rs must NEVER use `_ =>` catch-all wildcard (line {}: {})",
                line_no + 1,
                line.trim()
            );
        }
    }
}
