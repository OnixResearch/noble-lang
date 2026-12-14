#![forbid(unsafe_code)]
//! Noble native AVX2 literal search (`literal_find_avx2.rs`).
//!
//! `kernels/search/literal_find.nssa` (`noble_literal_find`) specifies a literal search: the
//! first offset at which a 1..=64-byte needle held in `ctx` occurs in `io[0..len)`, under the
//! StoreWorld 4-arg ABI. `compile-store-world-regalloc` compiles it to scalar SWAR code that
//! tests 8 positions per step. This module emits a fixed AVX2 implementation of the same
//! function that tests 32 positions per step ([`LITERAL_FIND_AVX2_TEXT`]), for programs that
//! are exactly that specification: the same shape as `avx2_emit`'s byte-class template.
//!
//! Recognition is structural. The candidate must parse to the same StoreWorld program as the
//! specification, every serialized field compared except the function name and the source
//! hash. Renaming the function or reformatting is accepted; any change in meaning is refused
//! with `E_LITERAL_FIND_NOT_SPEC`.
//!
//! Like everything in `noble-lower`, the output is untrusted. Every instruction in the
//! template uses an encoding that `X86_64Avx2Sem.decodeAvx2Program` decodes, so the refinement
//! theorem (the template returns what `noble_literal_find` returns, for every input, reading
//! only `ctx[0..72)` and `io[0..len)`) can be stated over the existing semantics.
//!
//! `verification/gpu-lower/proofs/NobleLiteralFindAvx2ByteProof.lean` holds the first rung of
//! that proof: the exact bytes decode into 107 modelled instructions, and on concrete inputs
//! reaching every block of the template the Lean model runs them to the value of an
//! independent specification (`literalFindSpec`) while refusing any access outside
//! `ctx[0..72)` and `io[0..len)`. The theorem over ALL inputs has not been written. Until it
//! is, the template rests on the guarded silicon differential tests in this module.

use std::fs;
use std::path::PathBuf;

use serde::{Deserialize, Serialize};

use crate::nssa_call_emit::package_linked_pic_elf64_so;
use crate::x86_typed::{
    AluOp, Avx2TypedInst, BranchRelaxPolicy, CondCode, DispKind, Gpr, MemWidth, RegAllocInst,
    SubWidth, SuperoptTypedInst, TypedAsmProgram, Xmm, Ymm,
};
use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::{parse_store_world_ssa, StoreWorldSsaProgram};

/// The specification the template implements, as committed.
pub const LITERAL_FIND_SPEC_NSSA: &str = include_str!("../../../kernels/search/literal_find.nssa");

/// Length of the emitted literal-find AVX2 `.text` image.
pub const LITERAL_FIND_AVX2_TEXT_LEN: usize = 412;

/// BLAKE3 of the emitted literal-find AVX2 `.text` image.
pub const LITERAL_FIND_AVX2_TEXT_BLAKE3: &str =
    "9b4f325f81efc1088b9c385e41b51e9e9bdf28584bf36d511d89e9fed41f8886";

/// Emit standalone PIC x86-64 AVX2 machine code for `noble_literal_find` via the raw-free
/// [`TypedAsmProgram<Avx2TypedInst>`] instruction stream and single fail-closed encoder.
///
/// StoreWorld 4-arg ABI: `rdi = ctx`, `rsi = io`, `rdx = op`, `rcx = len`, result in `rax`.
/// Uses caller-saved registers only, zero stack beyond the return address, and zero RIP-relative
/// data. Resolves all symbolic labels before returning bytes.
pub fn emit_literal_find_avx2_text() -> Result<Vec<u8>, CallError> {
    use AluOp as A;
    use Avx2TypedInst as I;
    use CondCode as CC;
    use DispKind as D;
    use Gpr as R;
    use MemWidth as MW;
    use RegAllocInst as RI;
    use SubWidth as SW;
    use SuperoptTypedInst as SI;

    let mut asm: TypedAsmProgram<Avx2TypedInst> = TypedAsmProgram::new();
    let l_vloop = asm.new_label();
    let l_cand = asm.new_label();
    let l_vfy = asm.new_label();
    let l_miss = asm.new_label();
    let l_vfound = asm.new_label();
    let l_next = asm.new_label();
    let l_tail = asm.new_label();
    let l_tcmp = asm.new_label();
    let l_tnext = asm.new_label();
    let l_notfound = asm.new_label();
    let l_done = asm.new_label();
    let l_ret = asm.new_label();

    // Entry checks: op == 1, len <= 65536, ctx[1..8] == 0, ctx[0] in 1..=64
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-44i64) as u64,
    }));
    asm.push(I::base(RI::CmpRI8 {
        lhs: R::Rdx,
        imm8: 1,
    }));
    asm.jcc(CC::Ne, l_ret);

    asm.push(I::base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-1i64) as u64,
    }));
    asm.push(I::base(RI::MovImm32Z {
        dst: R::Rdx,
        imm: 0x10000,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rcx,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Ugt, l_ret);

    for off in 1i8..=7i8 {
        asm.push(I::base(RI::LoadMemDisp {
            width: MW::U8,
            dst: R::Rdx,
            base: R::Rdi,
            disp: D::Disp8(off),
        }));
        asm.push(I::base(RI::TestSelf(R::Rdx)));
        asm.jcc(CC::Ne, l_ret);
    }

    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::R8,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(I::DecReg(R::R8));
    asm.push(I::base(RI::CmpRI8 {
        lhs: R::R8,
        imm8: 0x3f,
    }));
    asm.jcc(CC::Ugt, l_ret);

    // Broadcast needle's first and last bytes into ymm0 / ymm1
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        disp: D::Disp8(8),
    }));
    asm.push(I::VmovdFromGpr32 {
        dst: Xmm::Xmm0,
        src: R::Rdx,
    });
    asm.push(I::VpbroadcastbYmm {
        dst: Ymm::Ymm0,
        src: Xmm::Xmm0,
    });
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        idx: R::R8,
        disp: D::Disp8(8),
    }));
    asm.push(I::VmovdFromGpr32 {
        dst: Xmm::Xmm1,
        src: R::Rdx,
    });
    asm.push(I::VpbroadcastbYmm {
        dst: Ymm::Ymm1,
        src: Xmm::Xmm1,
    });
    asm.push(I::base(RI::XorSelf32 { dst: R::Rax }));

    // .Lvloop: 32-byte AVX2 first/last-byte filter
    asm.bind_label(l_vloop);
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::Rax,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R10,
        src: R::R8,
    }));
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::R10,
        imm8: 0x20,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R10,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ugt, l_tail);

    asm.push(I::Superopt(SI::VmovdquLoadIdx {
        dst: Ymm::Ymm2,
        base: R::Rsi,
        idx: R::Rax,
    }));
    asm.push(I::VpcmpeqbYmm {
        dst: Ymm::Ymm2,
        src1: Ymm::Ymm2,
        src2: Ymm::Ymm0,
    });
    asm.push(I::base(RI::MovRR {
        dst: R::R11,
        src: R::Rax,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R11,
        src: R::R8,
    }));
    asm.push(I::Superopt(SI::VmovdquLoadIdx {
        dst: Ymm::Ymm3,
        base: R::Rsi,
        idx: R::R11,
    }));
    asm.push(I::VpcmpeqbYmm {
        dst: Ymm::Ymm3,
        src1: Ymm::Ymm3,
        src2: Ymm::Ymm1,
    });
    asm.push(I::VpandYmm {
        dst: Ymm::Ymm2,
        src1: Ymm::Ymm2,
        src2: Ymm::Ymm3,
    });
    asm.push(I::VpmovmskbYmm {
        dst: R::R9,
        src: Ymm::Ymm2,
    });

    // .Lcand: verify candidates lowest set bit first via popcnt(!m & (m - 1))
    asm.bind_label(l_cand);
    asm.push(I::base(RI::TestSelf(R::R9)));
    asm.jcc(CC::Eq, l_next);
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::R9,
    }));
    asm.push(I::DecReg(R::R10));
    asm.push(I::base(RI::MovRR {
        dst: R::R11,
        src: R::R9,
    }));
    asm.push(I::Not32(R::R11));
    asm.push(I::Superopt(SI::Alu32RR {
        op: A::Band,
        dst: R::R11,
        src: R::R10,
    }));
    asm.push(I::Popcnt32 {
        dst: R::R11,
        src: R::R11,
    });
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::Rax,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::R10,
        src: R::R11,
    }));
    asm.push(I::base(RI::MovImm32Z {
        dst: R::R11,
        imm: 1,
    }));
    asm.push(I::base(RI::IncReg(R::R10)));

    // .Lvfy: confirm inner needle bytes [1..L-1)
    asm.bind_label(l_vfy);
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(I::DecReg(R::Rdx));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R11,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Uge, l_vfound);
    asm.push(I::base(RI::LoadMemIdxSubCompact {
        width: SW::U8,
        dst: R::Rdx,
        base: R::Rsi,
        idx: R::R10,
    }));
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::R8,
        base: R::Rdi,
        idx: R::R11,
        disp: D::Disp8(8),
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rdx,
        rhs: R::R8,
    }));
    asm.jcc(CC::Ne, l_miss);
    asm.push(I::base(RI::IncReg(R::R10)));
    asm.push(I::base(RI::IncReg(R::R11)));
    asm.jmp(l_vfy);

    // .Lmiss: clear lowest candidate bit and continue
    asm.bind_label(l_miss);
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::R8,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(I::DecReg(R::R8));
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::R9,
    }));
    asm.push(I::DecReg(R::R10));
    asm.push(I::Superopt(SI::Alu32RR {
        op: A::Band,
        dst: R::R9,
        src: R::R10,
    }));
    asm.jmp(l_cand);

    // .Lvfound: recover start offset r10 - r11
    asm.bind_label(l_vfound);
    asm.push(I::base(RI::AluRR {
        op: A::Sub,
        dst: R::R10,
        src: R::R11,
    }));
    asm.push(I::base(RI::MovRR {
        dst: R::Rax,
        src: R::R10,
    }));
    asm.jmp(l_done);

    // .Lnext: advance vector step by 32
    asm.bind_label(l_next);
    asm.push(I::base(RI::AluRI8 {
        op: A::Add,
        dst: R::Rax,
        imm8: 0x20,
    }));
    asm.jmp(l_vloop);

    // .Ltail: scalar confirmation of remaining < 32 positions
    asm.bind_label(l_tail);
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(I::base(RI::AluRR {
        op: A::Add,
        dst: R::Rdx,
        src: R::Rax,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rdx,
        rhs: R::Rcx,
    }));
    asm.jcc(CC::Ugt, l_notfound);
    asm.push(I::base(RI::MovRR {
        dst: R::R10,
        src: R::Rax,
    }));
    asm.push(I::base(RI::XorSelf32 { dst: R::R11 }));

    // .Ltcmp
    asm.bind_label(l_tcmp);
    asm.push(I::base(RI::LoadMemDisp {
        width: MW::U8,
        dst: R::Rdx,
        base: R::Rdi,
        disp: D::Zero,
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::R11,
        rhs: R::Rdx,
    }));
    asm.jcc(CC::Uge, l_done);
    asm.push(I::base(RI::LoadMemIdxSubCompact {
        width: SW::U8,
        dst: R::Rdx,
        base: R::Rsi,
        idx: R::R10,
    }));
    asm.push(I::Superopt(SI::LoadMemIdxDisp {
        width: MW::U8,
        dst: R::R8,
        base: R::Rdi,
        idx: R::R11,
        disp: D::Disp8(8),
    }));
    asm.push(I::base(RI::CmpRR {
        lhs: R::Rdx,
        rhs: R::R8,
    }));
    asm.jcc(CC::Ne, l_tnext);
    asm.push(I::base(RI::IncReg(R::R10)));
    asm.push(I::base(RI::IncReg(R::R11)));
    asm.jmp(l_tcmp);

    // .Ltnext
    asm.bind_label(l_tnext);
    asm.push(I::base(RI::IncReg(R::Rax)));
    asm.jmp(l_tail);

    // .Lnotfound
    asm.bind_label(l_notfound);
    asm.push(I::base(RI::MovImm64 {
        dst: R::Rax,
        imm: (-2i64) as u64,
    }));

    // .Ldone
    asm.bind_label(l_done);
    asm.push(I::Superopt(SI::Vzeroupper));

    // .Lret
    asm.bind_label(l_ret);
    asm.push(I::base(RI::Ret));

    let encoded = asm
        .encode_leaf(BranchRelaxPolicy::RelaxShort)
        .map_err(|e| CallError::new("E_LITERAL_FIND_ENCODE", format!("x86_typed encode failed: {e}")))?;
    debug_assert_eq!(encoded.bytes.len(), LITERAL_FIND_AVX2_TEXT_LEN);
    Ok(encoded.bytes)
}

/// Static stack use beyond the return address.
pub const LITERAL_FIND_AVX2_STACK_BOUND_BYTES: usize = 0;

/// ISA the template needs.
pub const LITERAL_FIND_AVX2_ISA_REQUIRED: &str = "x86_64+avx2+popcnt";

/// Backend label in receipts.
pub const LITERAL_FIND_AVX2_BACKEND: &str = "noble-native-avx2-literal-find/v1";

fn parse(ssa_src: &str) -> Result<StoreWorldSsaProgram, CallError> {
    parse_store_world_ssa(ssa_src, &CalleeRegistry::with_builtin_proved_kernels())
}

/// Every serialized field of a parsed program except its name and source hash.
fn meaning(prog: &StoreWorldSsaProgram) -> Result<serde_json::Value, CallError> {
    let mut value = serde_json::to_value(prog).map_err(|e| {
        CallError::new(
            "E_LITERAL_FIND_SERIALIZE",
            format!("cannot serialize program: {e}"),
        )
    })?;
    let fields = value.as_object_mut().ok_or_else(|| {
        CallError::new(
            "E_LITERAL_FIND_SERIALIZE",
            "program did not serialize to an object",
        )
    })?;
    for cosmetic in ["fn_name", "ssa_blake3"] {
        if fields.remove(cosmetic).is_none() {
            return Err(CallError::new(
                "E_LITERAL_FIND_SERIALIZE",
                format!("program has no `{cosmetic}` field"),
            ));
        }
    }
    Ok(value)
}

/// Parses `ssa_src` and accepts it only if it is the literal-find specification.
pub fn recognize_literal_find_spec(ssa_src: &str) -> Result<StoreWorldSsaProgram, CallError> {
    let candidate = parse(ssa_src)?;
    let spec = parse(LITERAL_FIND_SPEC_NSSA)?;
    if meaning(&candidate)? != meaning(&spec)? {
        return Err(CallError::new(
            "E_LITERAL_FIND_NOT_SPEC",
            format!(
                "`{}` is not kernels/search/literal_find.nssa (only renaming and formatting may differ)",
                candidate.fn_name()
            ),
        ));
    }
    Ok(candidate)
}

/// Template output for one recognized program.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CompiledLiteralFindAvx2 {
    pub fn_name: String,
    pub ssa_blake3: String,
    pub spec_ssa_blake3: String,
    pub text_bytes: Vec<u8>,
    pub text_blake3: String,
    pub elf_bytes: Vec<u8>,
    pub elf_blake3: String,
}

/// Emits the AVX2 template for `ssa_src`, which must be the literal-find specification.
pub fn compile_literal_find_avx2(
    ssa_src: &str,
    fn_name_override: Option<&str>,
) -> Result<CompiledLiteralFindAvx2, CallError> {
    let prog = recognize_literal_find_spec(ssa_src)?;
    let spec = parse(LITERAL_FIND_SPEC_NSSA)?;
    let fn_name = fn_name_override
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .unwrap_or(prog.fn_name())
        .to_string();
    let text_bytes = emit_literal_find_avx2_text()?;
    let elf_bytes = package_linked_pic_elf64_so(&fn_name, &text_bytes, &[])?;
    Ok(CompiledLiteralFindAvx2 {
        fn_name,
        ssa_blake3: prog.ssa_blake3().to_string(),
        spec_ssa_blake3: spec.ssa_blake3().to_string(),
        text_blake3: blake3::hash(&text_bytes).to_hex().to_string(),
        elf_blake3: blake3::hash(&elf_bytes).to_hex().to_string(),
        text_bytes,
        elf_bytes,
    })
}

/// Arguments of `noble-lower emit-literal-find-avx2`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmitLiteralFindAvx2Args {
    pub ssa_path: PathBuf,
    pub fn_name: Option<String>,
    pub out_elf: Option<PathBuf>,
    pub out_bin: Option<PathBuf>,
}

/// Paths written by `emit-literal-find-avx2`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EmitLiteralFindAvx2Outputs {
    pub elf_path: Option<String>,
    pub bin_path: Option<String>,
}

/// Data-only JSON receipt of `emit-literal-find-avx2`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EmitLiteralFindAvx2Receipt {
    pub schema: String,
    pub status: String,
    pub trust_role: String,
    pub backend: String,
    pub fn_name: String,
    pub ssa_blake3: String,
    pub spec_ssa_blake3: String,
    pub text_len: usize,
    pub text_blake3: String,
    pub elf_blake3: String,
    pub isa_required: String,
    pub static_stack_bound_bytes: usize,
    pub refinement_proof: String,
    pub outputs: EmitLiteralFindAvx2Outputs,
}

fn write_output(path: &PathBuf, bytes: &[u8]) -> Result<String, CallError> {
    if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent).map_err(|e| {
            CallError::new(
                "E_LITERAL_FIND_IO",
                format!("cannot create {}: {e}", parent.display()),
            )
        })?;
    }
    fs::write(path, bytes).map_err(|e| {
        CallError::new(
            "E_LITERAL_FIND_IO",
            format!("cannot write {}: {e}", path.display()),
        )
    })?;
    Ok(path.display().to_string())
}

/// CLI entry point for `noble-lower emit-literal-find-avx2`.
pub fn run_emit_literal_find_avx2(
    args: &EmitLiteralFindAvx2Args,
) -> Result<EmitLiteralFindAvx2Receipt, CallError> {
    let ssa_src = fs::read_to_string(&args.ssa_path).map_err(|e| {
        CallError::new(
            "E_LITERAL_FIND_IO",
            format!("cannot read {}: {e}", args.ssa_path.display()),
        )
    })?;
    let compiled = compile_literal_find_avx2(&ssa_src, args.fn_name.as_deref())?;
    let elf_path = args
        .out_elf
        .as_ref()
        .map(|p| write_output(p, &compiled.elf_bytes))
        .transpose()?;
    let bin_path = args
        .out_bin
        .as_ref()
        .map(|p| write_output(p, &compiled.text_bytes))
        .transpose()?;
    Ok(EmitLiteralFindAvx2Receipt {
        schema: "noble-lower-emit-literal-find-avx2/v1".to_string(),
        status: "ok".to_string(),
        trust_role: "untrusted_compiler_zero_lean_emission".to_string(),
        backend: LITERAL_FIND_AVX2_BACKEND.to_string(),
        fn_name: compiled.fn_name,
        ssa_blake3: compiled.ssa_blake3,
        spec_ssa_blake3: compiled.spec_ssa_blake3,
        text_len: compiled.text_bytes.len(),
        text_blake3: compiled.text_blake3,
        elf_blake3: compiled.elf_blake3,
        isa_required: LITERAL_FIND_AVX2_ISA_REQUIRED.to_string(),
        static_stack_bound_bytes: LITERAL_FIND_AVX2_STACK_BOUND_BYTES,
        refinement_proof: "not_written: template = noble_literal_find is backed by guarded silicon differential tests only".to_string(),
        outputs: EmitLiteralFindAvx2Outputs { elf_path, bin_path },
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Replaces the one occurrence of `from` in the specification.
    fn spec_with(from: &str, to: &str) -> String {
        assert_eq!(
            LITERAL_FIND_SPEC_NSSA.matches(from).count(),
            1,
            "anchor `{from}` must be unique"
        );
        LITERAL_FIND_SPEC_NSSA.replace(from, to)
    }

    /// The Lean module states its theorems about `literalFindAvx2Bytes`. They are theorems about
    /// the emitted template only while that list is these exact bytes.
    #[test]
    fn lean_proof_module_is_about_these_exact_bytes() {
        const LEAN_MODULE: &str = include_str!(
            "../../../verification/gpu-lower/proofs/NobleLiteralFindAvx2ByteProof.lean"
        );
        let def_at = LEAN_MODULE
            .find("def literalFindAvx2Bytes : List UInt8 := [")
            .expect("Lean module defines literalFindAvx2Bytes");
        let open = def_at + LEAN_MODULE[def_at..].find('[').expect("list opens");
        let close = open + LEAN_MODULE[open..].find(']').expect("list closes");
        let lean_bytes: Vec<u8> = LEAN_MODULE[open + 1..close]
            .split(',')
            .map(|tok| tok.trim().parse::<u8>().expect("decimal byte literal"))
            .collect();
        let emitted = emit_literal_find_avx2_text().expect("typed emit");
        assert_eq!(lean_bytes.as_slice(), emitted.as_slice());
        assert!(
            LEAN_MODULE.contains(LITERAL_FIND_AVX2_TEXT_BLAKE3),
            "Lean module names the pinned BLAKE3"
        );
    }

    #[test]
    fn template_is_pinned_and_packaged_byte_for_byte() {
        let emitted = emit_literal_find_avx2_text().expect("typed emit");
        assert_eq!(emitted.len(), LITERAL_FIND_AVX2_TEXT_LEN);
        assert_eq!(
            blake3::hash(&emitted).to_hex().as_str(),
            LITERAL_FIND_AVX2_TEXT_BLAKE3
        );
        let out = compile_literal_find_avx2(LITERAL_FIND_SPEC_NSSA, None).expect("spec compiles");
        assert_eq!(out.fn_name, "noble_literal_find");
        assert_eq!(out.text_bytes.as_slice(), emitted.as_slice());
        let loader_view =
            noble_pcc::pcc_elf::extract_elf_symbol_text(&out.elf_bytes, "noble_literal_find")
                .expect("loader-view extraction");
        assert_eq!(loader_view.bytes.as_slice(), emitted.as_slice());
    }

    #[test]
    fn renamed_or_reformatted_spec_is_recognized() {
        let renamed = LITERAL_FIND_SPEC_NSSA
            .replace("%found", "%first_hit")
            .replace("noble_literal_find", "grep_literal");
        let out = compile_literal_find_avx2(&renamed, None).expect("renamed spec");
        assert_eq!(out.fn_name, "grep_literal");
        let reformatted: String = LITERAL_FIND_SPEC_NSSA
            .lines()
            .filter(|l| !l.trim_start().starts_with("//"))
            .map(|l| format!("{}\n", l.trim()))
            .collect();
        compile_literal_find_avx2(&reformatted, Some("custom_symbol")).expect("reformatted spec");
    }

    #[test]
    fn changed_specs_are_refused() {
        for (label, from, to) in [
            (
                "not-found code",
                "let mut %found = -2",
                "let mut %found = -3",
            ),
            ("longest needle", "%c64 = const 64", "%c64 = const 63"),
            (
                "length bound",
                "%len_ok = i64.ule %len, %c65536",
                "%len_ok = i64.ult %len, %c65536",
            ),
            (
                "first-byte filter",
                "%x1 = i64.xor %w1, %bf",
                "%x1 = i64.xor %w1, %bl",
            ),
            ("bad-op code", "let mut %rc = -44", "let mut %rc = -45"),
        ] {
            let err = compile_literal_find_avx2(&spec_with(from, to), None)
                .expect_err(&format!("{label}: a changed spec must be refused"));
            assert_eq!(
                err.code, "E_LITERAL_FIND_NOT_SPEC",
                "{label}: {}",
                err.message
            );
        }
    }

    /// Live x86-64 differential checks: the template, the scalar regalloc build of the same
    /// specification, and the Rust StoreWorld reference evaluator must agree on every case, with
    /// the haystack flush against `PROT_NONE` guard pages, the 72-byte `ctx` ending at a guard
    /// page, both buffers mapped read-only for the duration of the call (the entry precondition
    /// grants no write access), the stack below `rsp` poisoned, and callee-saved registers,
    /// `rsp`, `ctx` and the haystack checked after every call.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    mod silicon {
        use super::*;
        use crate::store_world_regalloc::compile_store_world_ssa_regalloc;
        use noble_ssa::nssa_store_world_ir::eval_store_world_ssa;
        use std::collections::BTreeMap;
        use std::os::unix::process::ExitStatusExt;
        use std::path::Path;
        use std::process::Command;

        const CASES: usize = 6_000;
        /// Byte offset of the not-found immediate's low byte (`movabs rax, -2` at 0x18e).
        const NOT_FOUND_IMM: usize = 0x190;
        /// Byte offset of the `32` in `add r10, 32`, the vector loop's bound.
        const LOOP_BOUND_IMM: usize = 0xbf;

        const TRAMPOLINE: &str = r#"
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
    movq %r8, %rcx
    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison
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
    je 1f
    orq $1, %rcx
1:  movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je 2f
    orq $2, %rcx
2:  movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je 3f
    orq $4, %rcx
3:  movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je 4f
    orq $8, %rcx
4:  movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je 5f
    orq $16, %rcx
5:  movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je 6f
    orq $32, %rcx
6:  cmpq 8(%rsp), %rsp
    je 7f
    orq $64, %rcx
7:  movq 16(%rsp), %r9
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

        const HARNESS: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
uint64_t call_abi_checked(void *fn, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *clobber);
static uint8_t *slurp(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(3); }
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    uint8_t *buf = malloc((size_t)n + 1);
    if (fread(buf, 1, (size_t)n, f) != (size_t)n) { perror(path); exit(3); }
    fclose(f); *len = (size_t)n; return buf;
}
static void *map_code(const char *path) {
    size_t n; uint8_t *bytes = slurp(path, &n);
    void *m = mmap(NULL, 65536, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) { perror("mmap"); exit(3); }
    memcpy(m, bytes, n);
    if (mprotect(m, 65536, PROT_READ | PROT_EXEC) != 0) { perror("mprotect"); exit(3); }
    return m;
}
int main(int argc, char **argv) {
    if (argc != 5) { fprintf(stderr, "usage: harness template.bin scalar.bin cases.bin results.bin\n"); return 2; }
    void *kern[2] = { map_code(argv[1]), map_code(argv[2]) };
    size_t pg = 4096, usable = 65536 + 4096;
    uint8_t *region = mmap(NULL, usable + 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *cpage = mmap(NULL, 2 * pg, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (region == MAP_FAILED || cpage == MAP_FAILED) { perror("mmap"); return 3; }
    if (mprotect(region, pg, PROT_NONE) || mprotect(region + pg + usable, pg, PROT_NONE) || mprotect(cpage + pg, pg, PROT_NONE)) { perror("mprotect"); return 3; }
    uint8_t *lo = region + pg, *hi = region + pg + usable, *ctx = cpage + pg - 72;
    size_t clen; uint8_t *cases = slurp(argv[3], &clen);
    FILE *out = fopen(argv[4], "wb");
    if (!out) { perror(argv[4]); return 3; }
    uint32_t count; memcpy(&count, cases, 4);
    size_t at = 4;
    static uint8_t ctx_copy[128], hay_copy[65536];
    for (uint32_t i = 0; i < count; i++) {
        int64_t op, len; uint32_t hay_len; uint8_t flush_end;
        memcpy(&op, cases + at, 8); memcpy(&len, cases + at + 8, 8); memcpy(&hay_len, cases + at + 16, 4);
        flush_end = cases[at + 20];
        memcpy(ctx_copy, cases + at + 24, 128);
        memcpy(hay_copy, cases + at + 152, hay_len);
        at += 152 + hay_len;
        uint8_t *hay = flush_end ? hi - hay_len : lo;
        int64_t r[2]; uint64_t clobber[2];
        for (int k = 0; k < 2; k++) {
            memcpy(ctx, ctx_copy, 72);
            memcpy(hay, hay_copy, hay_len);
            /* The entry precondition grants read access only: any store faults. */
            if (mprotect(lo, usable, PROT_READ) || mprotect(cpage, pg, PROT_READ)) { perror("mprotect ro"); return 3; }
            r[k] = (int64_t)call_abi_checked(kern[k], (uint64_t)ctx, (uint64_t)hay, (uint64_t)op, (uint64_t)len, &clobber[k]);
            if (mprotect(lo, usable, PROT_READ | PROT_WRITE) || mprotect(cpage, pg, PROT_READ | PROT_WRITE)) { perror("mprotect rw"); return 3; }
            if (memcmp(ctx, ctx_copy, 72) != 0 || memcmp(hay, hay_copy, hay_len) != 0) clobber[k] |= 128;
        }
        fwrite(r, 8, 2, out); fwrite(clobber, 8, 2, out);
    }
    fclose(out);
    return 0;
}
"#;

        struct Case {
            op: i64,
            len: i64,
            ctx: [u8; 128],
            hay: Vec<u8>,
            flush_end: bool,
        }

        struct Rng(u64);

        impl Rng {
            fn next(&mut self) -> u64 {
                self.0 ^= self.0 << 13;
                self.0 ^= self.0 >> 7;
                self.0 ^= self.0 << 17;
                self.0
            }
            fn below(&mut self, n: u64) -> u64 {
                self.next() % n
            }
        }

        fn host_has_avx2_popcnt() -> bool {
            let info = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
            info.lines()
                .find(|l| l.starts_with("flags"))
                .is_some_and(|l| {
                    let flags: Vec<&str> = l.split_whitespace().collect();
                    flags.contains(&"avx2") && flags.contains(&"popcnt")
                })
        }

        /// Deterministic cases: dense small alphabets so candidates abound, long needles, haystacks up
        /// to 64 KiB, planted matches, and every argument the specification refuses.
        fn cases(count: usize) -> Vec<Case> {
            let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
            (0..count)
                .map(|i| {
                    let big = i % 100 == 0;
                    let hay_len = if big {
                        rng.below(65_537)
                    } else {
                        rng.below(600)
                    } as usize;
                    let needle_len = 1 + if i % 5 == 0 {
                        rng.below(64)
                    } else {
                        rng.below(8)
                    } as usize;
                    let alphabet = if big {
                        2 + rng.below(25)
                    } else {
                        1 + rng.below(4)
                    };
                    let letter = |rng: &mut Rng| b'a' + rng.below(alphabet) as u8;
                    let mut hay: Vec<u8> = (0..hay_len).map(|_| letter(&mut rng)).collect();
                    let mut ctx = [0u8; 128];
                    ctx[..8].copy_from_slice(&(needle_len as u64).to_le_bytes());
                    for b in &mut ctx[8..8 + needle_len] {
                        *b = letter(&mut rng);
                    }
                    if hay_len >= needle_len && rng.below(3) == 0 {
                        let at = rng.below((hay_len - needle_len + 1) as u64) as usize;
                        let needle = ctx[8..8 + needle_len].to_vec();
                        hay[at..at + needle_len].copy_from_slice(&needle);
                    }
                    let mut op = 1i64;
                    let mut len = hay_len as i64;
                    match rng.below(50) {
                        0 => op = [0i64, 2, 3, -1][rng.below(4) as usize],
                        1 => ctx[..8].copy_from_slice(&0u64.to_le_bytes()),
                        2 => ctx[..8].copy_from_slice(&(65 + rng.below(1000)).to_le_bytes()),
                        3 => ctx[1 + rng.below(7) as usize] = 1 + rng.below(255) as u8,
                        4 => len = 65_537 + rng.below(1000) as i64,
                        5 => len = -1 - rng.below(1000) as i64,
                        _ => {}
                    }
                    Case {
                        op,
                        len,
                        ctx,
                        hay,
                        flush_end: i % 2 == 0,
                    }
                })
                .collect()
        }

        fn expected(spec: &StoreWorldSsaProgram, case: &Case) -> i64 {
            const CTX_AT: u64 = 0x1000_0000;
            const IO_AT: u64 = 0x2000_0000;
            let mut mem = BTreeMap::new();
            for (i, b) in case.ctx.iter().enumerate() {
                mem.insert(CTX_AT + i as u64, *b);
            }
            for (i, b) in case.hay.iter().enumerate() {
                mem.insert(IO_AT + i as u64, *b);
            }
            let args = [CTX_AT, IO_AT, case.op as u64, case.len as u64];
            eval_store_world_ssa(spec, args, &mut mem).expect("reference evaluation") as i64
        }

        fn encode(cases: &[Case]) -> Vec<u8> {
            let mut out = (cases.len() as u32).to_le_bytes().to_vec();
            for c in cases {
                out.extend_from_slice(&c.op.to_le_bytes());
                out.extend_from_slice(&c.len.to_le_bytes());
                out.extend_from_slice(&(c.hay.len() as u32).to_le_bytes());
                out.extend_from_slice(&[u8::from(c.flush_end), 0, 0, 0]);
                out.extend_from_slice(&c.ctx);
                out.extend_from_slice(&c.hay);
            }
            out
        }

        /// One row per case: template rax, scalar rax, and both clobber masks.
        type Row = (i64, i64, u64, u64);

        /// Builds the harness in a fresh directory and runs `template` against the scalar build.
        fn run(
            tag: &str,
            template: &[u8],
            cases: &[Case],
        ) -> Result<Vec<Row>, std::process::ExitStatus> {
            let dir = std::env::temp_dir().join(format!(
                "noble-literal-find-avx2-{tag}-{}-{}",
                std::process::id(),
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map_or(0, |d| d.as_nanos())
            ));
            std::fs::create_dir_all(&dir).expect("temp dir");
            let scalar = compile_store_world_ssa_regalloc(LITERAL_FIND_SPEC_NSSA, None)
                .expect("scalar build");
            let write = |name: &str, bytes: &[u8]| {
                let path = dir.join(name);
                std::fs::write(&path, bytes).expect("write harness input");
                path
            };
            let template_bin = write("template.bin", template);
            let scalar_bin = write("scalar.bin", &scalar.text_bytes);
            let cases_bin = write("cases.bin", &encode(cases));
            let tramp = write("trampoline.S", TRAMPOLINE.as_bytes());
            let harness_c = write("harness.c", HARNESS.as_bytes());
            let results = dir.join("results.bin");
            let harness = dir.join("harness");
            let cc = std::env::var("CC")
                .ok()
                .filter(|s| !s.trim().is_empty())
                .unwrap_or_else(|| "cc".into());
            let built = Command::new(&cc)
                .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
                .arg(&harness_c)
                .arg(&tramp)
                .arg("-o")
                .arg(&harness)
                .output()
                .expect("spawn C compiler");
            assert!(
                built.status.success(),
                "harness build failed: {}",
                String::from_utf8_lossy(&built.stderr)
            );
            let status = Command::new(&harness)
                .args(
                    [&template_bin, &scalar_bin, &cases_bin, &results]
                        .map(|p: &std::path::PathBuf| p.as_os_str()),
                )
                .status()
                .expect("spawn harness");
            let rows = if status.success() {
                Ok(read_rows(&results))
            } else {
                Err(status)
            };
            let _ = std::fs::remove_dir_all(&dir);
            rows
        }

        fn read_rows(path: &Path) -> Vec<Row> {
            let bytes = std::fs::read(path).expect("results");
            let word = |chunk: &[u8], i: usize| {
                let mut w = [0u8; 8];
                w.copy_from_slice(&chunk[8 * i..8 * i + 8]);
                u64::from_le_bytes(w)
            };
            bytes
                .chunks_exact(32)
                .map(|c| (word(c, 0) as i64, word(c, 1) as i64, word(c, 2), word(c, 3)))
                .collect()
        }

        #[test]
        fn template_matches_spec_and_scalar_build_on_guarded_silicon() {
            if !host_has_avx2_popcnt() {
                eprintln!("SKIP: host CPU lacks AVX2 or POPCNT");
                return;
            }
            let spec = recognize_literal_find_spec(LITERAL_FIND_SPEC_NSSA).expect("spec");
            let emitted = emit_literal_find_avx2_text().expect("typed emit");
            let cases = cases(CASES);
            let rows = run("parity", &emitted, &cases).expect("harness ran to completion");
            assert_eq!(rows.len(), CASES);
            let mut found = 0usize;
            let mut refused = 0usize;
            for (i, (case, &(template, scalar, template_clobber, scalar_clobber))) in
                cases.iter().zip(&rows).enumerate()
            {
                let want = expected(&spec, case);
                assert_eq!(
                    template, want,
                    "case {i}: template disagrees with the StoreWorld evaluator"
                );
                assert_eq!(
                    scalar, want,
                    "case {i}: scalar build disagrees with the StoreWorld evaluator"
                );
                assert_eq!(
                    template_clobber, 0,
                    "case {i}: template clobbered state (mask {template_clobber:#x})"
                );
                assert_eq!(
                    scalar_clobber, 0,
                    "case {i}: scalar build clobbered state (mask {scalar_clobber:#x})"
                );
                found += usize::from(want >= 0);
                refused += usize::from(want == -1 || want == -44);
            }
            assert!(
                found > CASES / 4 && refused > 100,
                "case mix too thin: {found} found, {refused} refused"
            );
            eprintln!("{CASES} guarded calls per kernel: 0 mismatches, 0 clobbers ({found} found, {refused} refused)");
        }

        #[test]
        fn harness_catches_a_wrong_answer() {
            if !host_has_avx2_popcnt() {
                eprintln!("SKIP: host CPU lacks AVX2 or POPCNT");
                return;
            }
            let mut mutant = emit_literal_find_avx2_text().expect("typed emit");
            assert_eq!(mutant[NOT_FOUND_IMM], 0xFE, "not-found immediate moved");
            mutant[NOT_FOUND_IMM] = 0xFD; // returns -3 instead of -2
            let cases = cases(600);
            let rows = run("wrong-answer", &mutant, &cases).expect("harness ran");
            let wrong = rows.iter().filter(|r| r.0 != r.1).count();
            let not_found = rows.iter().filter(|r| r.1 == -2).count();
            assert!(
                wrong > 0 && wrong == not_found,
                "{wrong} mismatches for {not_found} not-found cases"
            );
        }

        #[test]
        fn harness_catches_a_read_past_len() {
            if !host_has_avx2_popcnt() {
                eprintln!("SKIP: host CPU lacks AVX2 or POPCNT");
                return;
            }
            let mut mutant = emit_literal_find_avx2_text().expect("typed emit");
            assert_eq!(mutant[LOOP_BOUND_IMM], 0x20, "vector-loop bound moved");
            mutant[LOOP_BOUND_IMM] = 0x1F; // one more vector step: reads io[len]
            let status =
                run("read-past-len", &mutant, &cases(600)).expect_err("guard page must fault");
            assert_eq!(
                status.signal(),
                Some(11),
                "expected SIGSEGV from the guard page, got {status:?}"
            );
        }
    }
}
