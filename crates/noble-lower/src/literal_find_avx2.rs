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

