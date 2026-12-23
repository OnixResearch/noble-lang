#![forbid(unsafe_code)]
//! Typed Closed-Enum SPIR-V 1.5 Full-Transformer Compute Shader Emitter & Multi-Slice `NFAT` v3
//! Packager targeting Apple M2 Ultra Borealis (`G14D B1`, Vulkan 1.3, subgroup size 32).
//!
//! Strictly out of the TCB (`noble-lower`, `VerificationTier::T3AccelIr` with explicit
//! `ResidualAssumption::VulkanSpirvDriverCompiler`):
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO raw unvalidated SPIR-V word blobs.
//! - Emits all 7 compute shaders required to execute 100% of Qwen3-4B-4bit (`MLX affine Q4`,
//!   `group_size=64`, `BF16` scales/biases/norms, `head_dim=128`, `GQA 32:8`, NeoX RoPE) natively
//!   on physical Borealis Vulkan GPU inside a single `vkQueueSubmit` per token:
//!   - `arch_id = 9`:  `noble_q4_gemv_bf16` (coalesced 32-lane subgroup Q4 GEMV + optional residual)
//!   - `arch_id = 10`: `noble_rmsnorm_bf16` (256-lane subgroup + workgroup RMSNorm with BF16 weights)
//!   - `arch_id = 11`: `noble_qk_norm_rope_kv` (per-head RMSNorm + NeoX half-split RoPE + KV write)
//!   - `arch_id = 12`: `noble_gqa_attn_decode` (FlashAttention online-softmax GQA decode, zero barriers)
//!   - `arch_id = 13`: `noble_swiglu` (`SiLU(gate) * up`)
//!   - `arch_id = 14`: `noble_embed_q4` (Q4 tied embedding row lookup with BF16 scales/biases)
//!   - `arch_id = 15`: `noble_argmax_f32` (on-GPU parallel argmax returning 1 `u32` token ID)
//! - Packs all 10 Borealis shaders (`arch_id = 6..=15`) into a single canonical multi-slice
//!   `NFAT` v3 container (`b"NFAT\x03\x00\x00\x00"`) whose BLAKE3 digest is LMS-authenticated
//!   inside a Lean-4.35-proven `.npkg` v3.

use std::collections::BTreeSet;

use noble_ssa::identity::VerificationTier;
use serde::Serialize;

use crate::spirv_coopmat::{
    emit_spirv15_borealis_coopmat_32x32_fp16_f32_gemm, emit_spirv15_borealis_coopmat_fp16_f32_gemm,
    emit_spirv15_borealis_coopmat_q4_f32_gemm, emit_spirv15_borealis_coopmat_q4_gemm_batch16_f32,
    BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID, BOREALIS_COOPMAT_NFAT_ARCH_ID,
    BOREALIS_COOPMAT_NFAT_V3_MAGIC, BOREALIS_COOPMAT_Q4_GEMM_BATCH16_ARCH_ID,
    BOREALIS_COOPMAT_Q4_NFAT_ARCH_ID,
};
use crate::spirv_qwen3_superopt::{
    emit_spirv15_borealis_q4_fused_gate_up_swiglu_uvec4_bf16,
    emit_spirv15_borealis_q4_gemm_prefill4_uvec4_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_16lane_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_2row_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_4row_bf16,
    emit_spirv15_borealis_rmsnorm_vec4_bf16,
    BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_UVEC4_ARCH_ID,
    BOREALIS_Q4_GEMM_PREFILL4_UVEC4_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_16LANE_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_2ROW_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_4ROW_ARCH_ID,
    BOREALIS_RMSNORM_VEC4_BF16_ARCH_ID,
};
use crate::spirv_qwen3_superopt_v2::{
    emit_spirv15_borealis_argmax_vec4_f32,
    emit_spirv15_borealis_gqa_attn_flash8_vec4,
    emit_spirv15_borealis_q4_fused_gate_up_swiglu_1row_uvec4_bf16,
    emit_spirv15_borealis_q4_fused_gate_up_swiglu_8lane_uvec4_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_32lane_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_8lane_2row_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_8lane_bf16,
    emit_spirv15_borealis_rmsnorm_reg_vec4_bf16,
    BOREALIS_ARGMAX_VEC4_F32_ARCH_ID,
    BOREALIS_GQA_ATTN_FLASH8_VEC4_ARCH_ID,
    BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_1ROW_UVEC4_ARCH_ID,
    BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_UVEC4_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_32LANE_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_8LANE_2ROW_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_8LANE_ARCH_ID,
    BOREALIS_RMSNORM_REG_VEC4_BF16_ARCH_ID,
};
use crate::tensor_spirv_compiler::{
    compile_borealis_gqa_flash8_d64,
    compile_borealis_moe_q4_gemv_uvec4_bf16,
    compile_borealis_moe_topk_router_f32,
    compile_borealis_rmsnorm_reg_vec4_4096_bf16,
    compile_borealis_rope_kv_nonorm_d128,
    BOREALIS_GQA_ATTN_FLASH8_D64_ARCH_ID,
    BOREALIS_MOE_Q4_GEMV_UVEC4_BF16_ARCH_ID,
    BOREALIS_MOE_TOPK_ROUTER_F32_ARCH_ID,
    BOREALIS_RMSNORM_REG_VEC4_4096_ARCH_ID,
    BOREALIS_ROPE_KV_NONORM_D128_ARCH_ID,
};
use crate::tensor_spirv_v6_ext::{
    compile_borealis_gqa_attn_flash8_q4kv_d128,
    compile_borealis_kv_quant_q4_write,
    compile_borealis_q2_gemv_uvec4_bf16,
    compile_borealis_q8_gemv_bf16,
    compile_borealis_spec_verify_argmax_batch4_f32,
    compile_borealis_ternary158_gemv_uvec4_bf16,
    BOREALIS_GQA_ATTN_FLASH8_Q4KV_D128_ARCH_ID,
    BOREALIS_KV_QUANT_Q4_WRITE_ARCH_ID,
    BOREALIS_Q2_GEMV_UVEC4_BF16_ARCH_ID,
    BOREALIS_Q8_GEMV_BF16_ARCH_ID,
    BOREALIS_SPEC_VERIFY_ARGMAX_BATCH4_F32_ARCH_ID,
    BOREALIS_TERNARY158_GEMV_UVEC4_BF16_ARCH_ID,
};
use crate::tensor_spirv_v7_100x::{
    compile_borealis_gqa_attn_flash8_q4kv_batch_d128,
    compile_borealis_moe_fused_down_reduce_q2_uvec4_bf16,
    compile_borealis_moe_fused_down_reduce_q4_uvec4_bf16,
    compile_borealis_moe_fused_gate_up_swiglu_q2_uvec4_bf16,
    compile_borealis_moe_fused_gate_up_swiglu_q4_uvec4_bf16,
    compile_borealis_q4_gemm_batch16_uvec4_bf16,
    compile_borealis_q4_gemm_batch_uvec4_bf16,
    compile_borealis_rmsnorm_batch_vec4_bf16,
    BOREALIS_GQA_ATTN_FLASH8_Q4KV_BATCH_D128_ARCH_ID,
    BOREALIS_MOE_FUSED_DOWN_REDUCE_Q2_ARCH_ID,
    BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_ARCH_ID,
    BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q2_ARCH_ID,
    BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_ARCH_ID,
    BOREALIS_Q4_GEMM_BATCH16_UVEC4_BF16_ARCH_ID,
    BOREALIS_Q4_GEMM_BATCH_UVEC4_BF16_ARCH_ID,
    BOREALIS_RMSNORM_BATCH_VEC4_BF16_ARCH_ID,
};
use crate::tensor_spirv_v8_deepseek::{
    compile_borealis_bf16_gemv_vec4, compile_borealis_mla_attn_flash8_d192_v128,
    compile_borealis_mla_attn_flash8_q4kv_batch_d192_v128,
    compile_borealis_mla_qk_rope_d192_kv_pack, BOREALIS_BF16_GEMV_VEC4_ARCH_ID,
    BOREALIS_MLA_ATTN_FLASH8_D192_V128_ARCH_ID,
    BOREALIS_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128_ARCH_ID,
    BOREALIS_MLA_QK_ROPE_D192_KV_PACK_ARCH_ID,
};
use crate::tensor_kernels::{
    ResidualAssumption, SpirvModuleArtifact, TensorKernelError, SPIRV_MAGIC_NUMBER,
    SPIRV_VERSION_1_5,
};

// NFAT v3 arch IDs for the Qwen3-4B-4bit Borealis compute suite
pub const BOREALIS_Q4_GEMV_BF16_ARCH_ID: u32 = 9;
pub const BOREALIS_RMSNORM_BF16_ARCH_ID: u32 = 10;
pub const BOREALIS_QK_NORM_ROPE_KV_ARCH_ID: u32 = 11;
pub const BOREALIS_GQA_ATTN_DECODE_ARCH_ID: u32 = 12;
pub const BOREALIS_SWIGLU_ARCH_ID: u32 = 13;
pub const BOREALIS_EMBED_Q4_ARCH_ID: u32 = 14;
pub const BOREALIS_ARGMAX_F32_ARCH_ID: u32 = 15;

// SPIR-V 1.5 opcodes
pub(crate) const OP_EXTENSION: u16 = 10;
pub(crate) const OP_EXT_INST_IMPORT: u16 = 11;
pub(crate) const OP_EXT_INST: u16 = 12;
pub(crate) const OP_MEMORY_MODEL: u16 = 14;
pub(crate) const OP_ENTRY_POINT: u16 = 15;
pub(crate) const OP_EXECUTION_MODE: u16 = 16;
pub(crate) const OP_CAPABILITY: u16 = 17;
pub(crate) const OP_TYPE_VOID: u16 = 19;
pub(crate) const OP_TYPE_BOOL: u16 = 20;
pub(crate) const OP_TYPE_INT: u16 = 21;
pub(crate) const OP_TYPE_FLOAT: u16 = 22;
pub(crate) const OP_TYPE_VECTOR: u16 = 23;
pub(crate) const OP_TYPE_ARRAY: u16 = 28;
pub(crate) const OP_TYPE_RUNTIME_ARRAY: u16 = 29;
pub(crate) const OP_TYPE_STRUCT: u16 = 30;
pub(crate) const OP_TYPE_POINTER: u16 = 32;
pub(crate) const OP_TYPE_FUNCTION: u16 = 33;
pub(crate) const OP_CONSTANT: u16 = 43;
pub(crate) const OP_FUNCTION: u16 = 54;
pub(crate) const OP_FUNCTION_END: u16 = 56;
pub(crate) const OP_VARIABLE: u16 = 59;
pub(crate) const OP_LOAD: u16 = 61;
pub(crate) const OP_STORE: u16 = 62;
pub(crate) const OP_ACCESS_CHAIN: u16 = 65;
pub(crate) const OP_DECORATE: u16 = 71;
pub(crate) const OP_MEMBER_DECORATE: u16 = 72;
pub(crate) const OP_COMPOSITE_CONSTRUCT: u16 = 80;
pub(crate) const OP_COMPOSITE_EXTRACT: u16 = 81;
pub(crate) const OP_CONVERT_F_TO_U: u16 = 109;
pub(crate) const OP_CONVERT_U_TO_F: u16 = 112;
pub(crate) const OP_BITCAST: u16 = 124;
pub(crate) const OP_FNEGATE: u16 = 127;
pub(crate) const OP_IADD: u16 = 128;
pub(crate) const OP_FADD: u16 = 129;
pub(crate) const OP_FSUB: u16 = 131;
pub(crate) const OP_IMUL: u16 = 132;
pub(crate) const OP_FMUL: u16 = 133;
pub(crate) const OP_FDIV: u16 = 136;
pub(crate) const OP_SELECT: u16 = 169;
pub(crate) const OP_IEQUAL: u16 = 170;
pub(crate) const OP_INOT_EQUAL: u16 = 171;
pub(crate) const OP_ULESS_THAN: u16 = 176;
pub(crate) const OP_FORD_GREATER_THAN: u16 = 186;
pub(crate) const OP_SHIFT_RIGHT_LOGICAL: u16 = 194;
pub(crate) const OP_SHIFT_LEFT_LOGICAL: u16 = 196;
pub(crate) const OP_BITWISE_OR: u16 = 197;
pub(crate) const OP_BITWISE_XOR: u16 = 198;
pub(crate) const OP_BITWISE_AND: u16 = 199;
pub(crate) const OP_CONTROL_BARRIER: u16 = 224;
pub(crate) const OP_PHI: u16 = 245;
pub(crate) const OP_LOOP_MERGE: u16 = 246;
pub(crate) const OP_SELECTION_MERGE: u16 = 247;
pub(crate) const OP_LABEL: u16 = 248;
pub(crate) const OP_BRANCH: u16 = 249;
pub(crate) const OP_BRANCH_CONDITIONAL: u16 = 250;
pub(crate) const OP_RETURN: u16 = 253;
pub(crate) const OP_GROUP_NON_UNIFORM_SHUFFLE_XOR: u16 = 346;
pub(crate) const OP_GROUP_NON_UNIFORM_FADD: u16 = 350;

// SPIR-V capabilities
pub(crate) const CAP_SHADER: u32 = 1;
pub(crate) const CAP_GROUP_NON_UNIFORM: u32 = 61;
pub(crate) const CAP_GROUP_NON_UNIFORM_ARITHMETIC: u32 = 63;
pub(crate) const CAP_GROUP_NON_UNIFORM_SHUFFLE: u32 = 65;
pub(crate) const CAP_VULKAN_MEMORY_MODEL: u32 = 5345;

// GLSL.std.450 extended instruction opcodes
pub(crate) const GLSL_ROUND: u32 = 1;
pub(crate) const GLSL_SIN: u32 = 13;
pub(crate) const GLSL_COS: u32 = 14;
pub(crate) const GLSL_EXP: u32 = 27;
pub(crate) const GLSL_INVERSE_SQRT: u32 = 32;
pub(crate) const GLSL_FMIN: u32 = 37;
pub(crate) const GLSL_FMAX: u32 = 40;
pub(crate) const GLSL_FCLAMP: u32 = 43;
pub(crate) const GLSL_FMA: u32 = 50;
pub(crate) const GLSL_UNPACK_HALF_2X16: u32 = 62;

// Common SPIR-V constants
pub(crate) const ADDR_LOGICAL: u32 = 0;
pub(crate) const MEM_VULKAN: u32 = 3;
pub(crate) const EXEC_GLCOMPUTE: u32 = 5;
pub(crate) const MODE_LOCAL_SIZE: u32 = 17;
pub(crate) const SC_INPUT: u32 = 1;
pub(crate) const SC_WORKGROUP: u32 = 4;
pub(crate) const SC_PUSH_CONSTANT: u32 = 9;
pub(crate) const SC_STORAGE_BUFFER: u32 = 12;
pub(crate) const DEC_BLOCK: u32 = 2;
pub(crate) const DEC_ARRAY_STRIDE: u32 = 6;
pub(crate) const DEC_BUILTIN: u32 = 11;
pub(crate) const DEC_BINDING: u32 = 33;
pub(crate) const DEC_DESC_SET: u32 = 34;
pub(crate) const DEC_OFFSET: u32 = 35;
pub(crate) const BUILTIN_WORKGROUP_ID: u32 = 26;
pub(crate) const BUILTIN_LOCAL_INVOCATION_ID: u32 = 27;
pub(crate) const BUILTIN_GLOBAL_INVOCATION_ID: u32 = 28;
pub(crate) const BARRIER_WG_ACQREL: u32 = 0x108;

/// Closed typed SPIR-V 1.5 instruction enum for the Noble Qwen3 Borealis compute suite.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Qwen3SpirvInst {
    OpCapability(u32),
    OpExtension(String),
    OpExtInstImport { result_id: u32, name: String },
    OpMemoryModel { addressing: u32, memory: u32 },
    OpEntryPoint {
        exec_model: u32,
        entry_id: u32,
        name: String,
        interface_ids: Vec<u32>,
    },
    OpExecutionMode {
        entry_id: u32,
        mode: u32,
        literals: Vec<u32>,
    },
    OpDecorate {
        target: u32,
        decoration: u32,
        literals: Vec<u32>,
    },
    OpMemberDecorate {
        struct_type: u32,
        member: u32,
        decoration: u32,
        literals: Vec<u32>,
    },
    OpTypeVoid(u32),
    OpTypeBool(u32),
    OpTypeInt { result_id: u32, width: u32, signedness: u32 },
    OpTypeFloat { result_id: u32, width: u32 },
    OpTypeVector { result_id: u32, component: u32, count: u32 },
    OpTypeArray { result_id: u32, element: u32, length_id: u32 },
    OpTypeRuntimeArray { result_id: u32, element: u32 },
    OpTypeStruct { result_id: u32, members: Vec<u32> },
    OpTypePointer { result_id: u32, storage_class: u32, pointee: u32 },
    OpTypeFunction { result_id: u32, ret: u32, params: Vec<u32> },
    OpConstant { result_type: u32, result_id: u32, word: u32 },
    OpVariable { result_type: u32, result_id: u32, storage_class: u32 },
    OpFunction { result_type: u32, result_id: u32, control: u32, fn_type: u32 },
    OpLabel(u32),
    OpBranch(u32),
    OpLoopMerge { merge: u32, cont: u32, control: u32 },
    OpSelectionMerge { merge: u32, control: u32 },
    OpBranchConditional { cond: u32, t: u32, f: u32 },
    OpPhi { result_type: u32, result_id: u32, pairs: Vec<(u32, u32)> },
    OpAccessChain { result_type: u32, result_id: u32, base: u32, indexes: Vec<u32> },
    OpLoad { result_type: u32, result_id: u32, ptr: u32 },
    OpStore { ptr: u32, obj: u32 },
    OpCompositeConstruct { result_type: u32, result_id: u32, constituents: Vec<u32> },
    OpCompositeExtract { result_type: u32, result_id: u32, composite: u32, index: u32 },
    OpConvertFToU { result_type: u32, result_id: u32, val: u32 },
    OpConvertUToF { result_type: u32, result_id: u32, val: u32 },
    OpBitcast { result_type: u32, result_id: u32, val: u32 },
    OpFNegate { result_type: u32, result_id: u32, val: u32 },
    OpBinary { opcode: u16, result_type: u32, result_id: u32, lhs: u32, rhs: u32 },
    OpSelect { result_type: u32, result_id: u32, cond: u32, obj1: u32, obj2: u32 },
    OpExtInst {
        result_type: u32,
        result_id: u32,
        ext_set: u32,
        inst: u32,
        operands: Vec<u32>,
    },
    OpControlBarrier { exec_scope: u32, mem_scope: u32, semantics: u32 },
    OpGroupNonUniformShuffleXor {
        result_type: u32,
        result_id: u32,
        exec_scope: u32,
        val: u32,
        mask: u32,
    },
    OpGroupNonUniformFAdd {
        result_type: u32,
        result_id: u32,
        exec_scope: u32,
        group_op: u32,
        val: u32,
    },
    OpReturn,
    OpFunctionEnd,
}

fn push_words(out: &mut Vec<u32>, opcode: u16, ops: &[u32]) {
    let wc = (1 + ops.len()) as u32;
    out.push((wc << 16) | u32::from(opcode));
    out.extend_from_slice(ops);
}

fn encode_str(s: &str, out: &mut Vec<u32>) {
    let bytes = s.as_bytes();
    let words = (bytes.len() + 1).div_ceil(4);
    for w in 0..words {
        let mut chunk = [0u8; 4];
        for (b, slot) in chunk.iter_mut().enumerate() {
            let p = w * 4 + b;
            if p < bytes.len() {
                *slot = bytes[p];
            }
        }
        out.push(u32::from_le_bytes(chunk));
    }
}

impl Qwen3SpirvInst {
    fn encode(&self, out: &mut Vec<u32>) {
        match self {
            Self::OpCapability(c) => push_words(out, OP_CAPABILITY, &[*c]),
            Self::OpExtension(name) => {
                let mut ops = Vec::new();
                encode_str(name, &mut ops);
                push_words(out, OP_EXTENSION, &ops);
            }
            Self::OpExtInstImport { result_id, name } => {
                let mut ops = vec![*result_id];
                encode_str(name, &mut ops);
                push_words(out, OP_EXT_INST_IMPORT, &ops);
            }
            Self::OpMemoryModel { addressing, memory } => {
                push_words(out, OP_MEMORY_MODEL, &[*addressing, *memory])
            }
            Self::OpEntryPoint {
                exec_model,
                entry_id,
                name,
                interface_ids,
            } => {
                let mut ops = vec![*exec_model, *entry_id];
                encode_str(name, &mut ops);
                ops.extend_from_slice(interface_ids);
                push_words(out, OP_ENTRY_POINT, &ops);
            }
            Self::OpExecutionMode {
                entry_id,
                mode,
                literals,
            } => {
                let mut ops = vec![*entry_id, *mode];
                ops.extend_from_slice(literals);
                push_words(out, OP_EXECUTION_MODE, &ops);
            }
            Self::OpDecorate {
                target,
                decoration,
                literals,
            } => {
                let mut ops = vec![*target, *decoration];
                ops.extend_from_slice(literals);
                push_words(out, OP_DECORATE, &ops);
            }
            Self::OpMemberDecorate {
                struct_type,
                member,
                decoration,
                literals,
            } => {
                let mut ops = vec![*struct_type, *member, *decoration];
                ops.extend_from_slice(literals);
                push_words(out, OP_MEMBER_DECORATE, &ops);
            }
            Self::OpTypeVoid(id) => push_words(out, OP_TYPE_VOID, &[*id]),
            Self::OpTypeBool(id) => push_words(out, OP_TYPE_BOOL, &[*id]),
            Self::OpTypeInt {
                result_id,
                width,
                signedness,
            } => push_words(out, OP_TYPE_INT, &[*result_id, *width, *signedness]),
            Self::OpTypeFloat { result_id, width } => {
                push_words(out, OP_TYPE_FLOAT, &[*result_id, *width])
            }
            Self::OpTypeVector {
                result_id,
                component,
                count,
            } => push_words(out, OP_TYPE_VECTOR, &[*result_id, *component, *count]),
            Self::OpTypeArray {
                result_id,
                element,
                length_id,
            } => push_words(out, OP_TYPE_ARRAY, &[*result_id, *element, *length_id]),
            Self::OpTypeRuntimeArray { result_id, element } => {
                push_words(out, OP_TYPE_RUNTIME_ARRAY, &[*result_id, *element])
            }
            Self::OpTypeStruct { result_id, members } => {
                let mut ops = vec![*result_id];
                ops.extend_from_slice(members);
                push_words(out, OP_TYPE_STRUCT, &ops);
            }
            Self::OpTypePointer {
                result_id,
                storage_class,
                pointee,
            } => push_words(out, OP_TYPE_POINTER, &[*result_id, *storage_class, *pointee]),
            Self::OpTypeFunction {
                result_id,
                ret,
                params,
            } => {
                let mut ops = vec![*result_id, *ret];
                ops.extend_from_slice(params);
                push_words(out, OP_TYPE_FUNCTION, &ops);
            }
            Self::OpConstant {
                result_type,
                result_id,
                word,
            } => push_words(out, OP_CONSTANT, &[*result_type, *result_id, *word]),
            Self::OpVariable {
                result_type,
                result_id,
                storage_class,
            } => push_words(out, OP_VARIABLE, &[*result_type, *result_id, *storage_class]),
            Self::OpFunction {
                result_type,
                result_id,
                control,
                fn_type,
            } => push_words(
                out,
                OP_FUNCTION,
                &[*result_type, *result_id, *control, *fn_type],
            ),
            Self::OpLabel(id) => push_words(out, OP_LABEL, &[*id]),
            Self::OpBranch(t) => push_words(out, OP_BRANCH, &[*t]),
            Self::OpLoopMerge {
                merge,
                cont,
                control,
            } => push_words(out, OP_LOOP_MERGE, &[*merge, *cont, *control]),
            Self::OpSelectionMerge { merge, control } => {
                push_words(out, OP_SELECTION_MERGE, &[*merge, *control])
            }
            Self::OpBranchConditional { cond, t, f } => {
                push_words(out, OP_BRANCH_CONDITIONAL, &[*cond, *t, *f])
            }
            Self::OpPhi {
                result_type,
                result_id,
                pairs,
            } => {
                let mut ops = vec![*result_type, *result_id];
                for &(val, blk) in pairs {
                    ops.push(val);
                    ops.push(blk);
                }
                push_words(out, OP_PHI, &ops);
            }
            Self::OpAccessChain {
                result_type,
                result_id,
                base,
                indexes,
            } => {
                let mut ops = vec![*result_type, *result_id, *base];
                ops.extend_from_slice(indexes);
                push_words(out, OP_ACCESS_CHAIN, &ops);
            }
            Self::OpLoad {
                result_type,
                result_id,
                ptr,
            } => push_words(out, OP_LOAD, &[*result_type, *result_id, *ptr]),
            Self::OpStore { ptr, obj } => push_words(out, OP_STORE, &[*ptr, *obj]),
            Self::OpCompositeConstruct {
                result_type,
                result_id,
                constituents,
            } => {
                let mut ops = vec![*result_type, *result_id];
                ops.extend_from_slice(constituents);
                push_words(out, OP_COMPOSITE_CONSTRUCT, &ops);
            }
            Self::OpCompositeExtract {
                result_type,
                result_id,
                composite,
                index,
            } => push_words(
                out,
                OP_COMPOSITE_EXTRACT,
                &[*result_type, *result_id, *composite, *index],
            ),
            Self::OpConvertFToU {
                result_type,
                result_id,
                val,
            } => push_words(out, OP_CONVERT_F_TO_U, &[*result_type, *result_id, *val]),
            Self::OpConvertUToF {
                result_type,
                result_id,
                val,
            } => push_words(out, OP_CONVERT_U_TO_F, &[*result_type, *result_id, *val]),
            Self::OpBitcast {
                result_type,
                result_id,
                val,
            } => push_words(out, OP_BITCAST, &[*result_type, *result_id, *val]),
            Self::OpFNegate {
                result_type,
                result_id,
                val,
            } => push_words(out, OP_FNEGATE, &[*result_type, *result_id, *val]),
            Self::OpBinary {
                opcode,
                result_type,
                result_id,
                lhs,
                rhs,
            } => push_words(out, *opcode, &[*result_type, *result_id, *lhs, *rhs]),
            Self::OpSelect {
                result_type,
                result_id,
                cond,
                obj1,
                obj2,
            } => push_words(
                out,
                OP_SELECT,
                &[*result_type, *result_id, *cond, *obj1, *obj2],
            ),
            Self::OpExtInst {
                result_type,
                result_id,
                ext_set,
                inst,
                operands,
            } => {
                let mut ops = vec![*result_type, *result_id, *ext_set, *inst];
                ops.extend_from_slice(operands);
                push_words(out, OP_EXT_INST, &ops);
            }
            Self::OpControlBarrier {
                exec_scope,
                mem_scope,
                semantics,
            } => push_words(out, OP_CONTROL_BARRIER, &[*exec_scope, *mem_scope, *semantics]),
            Self::OpGroupNonUniformShuffleXor {
                result_type,
                result_id,
                exec_scope,
                val,
                mask,
            } => push_words(
                out,
                OP_GROUP_NON_UNIFORM_SHUFFLE_XOR,
                &[*result_type, *result_id, *exec_scope, *val, *mask],
            ),
            Self::OpGroupNonUniformFAdd {
                result_type,
                result_id,
                exec_scope,
                group_op,
                val,
            } => push_words(
                out,
                OP_GROUP_NON_UNIFORM_FADD,
                &[*result_type, *result_id, *exec_scope, *group_op, *val],
            ),
            Self::OpReturn => push_words(out, OP_RETURN, &[]),
            Self::OpFunctionEnd => push_words(out, OP_FUNCTION_END, &[]),
        }
    }
}

pub(crate) struct IdGen {
    next: u32,
}

impl IdGen {
    pub(crate) const fn new() -> Self {
        Self { next: 1 }
    }
    pub(crate) fn id(&mut self) -> u32 {
        let v = self.next;
        self.next += 1;
        v
    }
    pub(crate) const fn bound(&self) -> u32 {
        self.next
    }
}

/// Structural fail-closed SPIR-V 1.5 validator for general compute modules.
pub fn validate_general_spirv15_binary(bytes: &[u8]) -> Result<usize, TensorKernelError> {
    if bytes.len() < 20 || !bytes.len().is_multiple_of(4) {
        return Err(TensorKernelError::SpirvValidation(
            "SPIR-V binary shorter than 20B header or misaligned".into(),
        ));
    }
    let word = |idx: usize| -> u32 {
        let o = idx * 4;
        u32::from_le_bytes([bytes[o], bytes[o + 1], bytes[o + 2], bytes[o + 3]])
    };
    let magic = word(0);
    let version = word(1);
    let id_bound = word(3);
    if magic != SPIRV_MAGIC_NUMBER || version != SPIRV_VERSION_1_5 || id_bound < 2 {
        return Err(TensorKernelError::SpirvValidation(
            "invalid SPIR-V 1.5 magic, version, or id_bound".into(),
        ));
    }
    let total_words = bytes.len() / 4;
    let mut pos = 5usize;
    let mut inst_count = 0usize;
    let mut saw_entry = false;
    let mut saw_return = false;
    let mut in_fn = false;
    let mut defined_ids = BTreeSet::new();

    while pos < total_words {
        let hdr = word(pos);
        let wc = (hdr >> 16) as usize;
        let op = (hdr & 0xFFFF) as u16;
        if wc == 0 || pos + wc > total_words {
            return Err(TensorKernelError::SpirvValidation(
                "truncated SPIR-V instruction".into(),
            ));
        }
        inst_count += 1;
        let res_id = match op {
            OP_EXT_INST_IMPORT
            | OP_TYPE_VOID
            | OP_TYPE_BOOL
            | OP_TYPE_INT
            | OP_TYPE_FLOAT
            | OP_TYPE_VECTOR
            | OP_TYPE_ARRAY
            | OP_TYPE_RUNTIME_ARRAY
            | OP_TYPE_STRUCT
            | OP_TYPE_POINTER
            | OP_TYPE_FUNCTION
            | OP_LABEL => Some(word(pos + 1)),
            OP_CONSTANT
            | OP_VARIABLE
            | OP_FUNCTION
            | OP_LOAD
            | OP_ACCESS_CHAIN
            | OP_COMPOSITE_CONSTRUCT
            | OP_COMPOSITE_EXTRACT
            | OP_CONVERT_U_TO_F
            | OP_BITCAST
            | OP_FNEGATE
            | OP_IADD
            | OP_FADD
            | OP_FSUB
            | OP_IMUL
            | OP_FMUL
            | OP_FDIV
            | OP_SELECT
            | OP_IEQUAL
            | OP_INOT_EQUAL
            | OP_ULESS_THAN
            | OP_FORD_GREATER_THAN
            | OP_SHIFT_RIGHT_LOGICAL
            | OP_SHIFT_LEFT_LOGICAL
            | OP_BITWISE_AND
            | OP_BITWISE_XOR
            | OP_PHI
            | OP_EXT_INST
            | OP_GROUP_NON_UNIFORM_SHUFFLE_XOR
            | OP_GROUP_NON_UNIFORM_FADD => Some(word(pos + 2)),
            _ => None,
        };
        if let Some(id) = res_id {
            if id == 0 || id >= id_bound || !defined_ids.insert(id) {
                return Err(TensorKernelError::SpirvValidation(format!(
                    "invalid or duplicate SSA result ID {id}"
                )));
            }
        }
        match op {
            OP_ENTRY_POINT => saw_entry = true,
            OP_FUNCTION => in_fn = true,
            OP_RETURN => saw_return = true,
            OP_FUNCTION_END => in_fn = false,
            _ => {}
        }
        pos += wc;
    }
    if in_fn || !saw_entry || !saw_return {
        return Err(TensorKernelError::SpirvValidation(
            "SPIR-V module missing OpEntryPoint, OpReturn, or unterminated OpFunction".into(),
        ));
    }
    Ok(inst_count)
}

pub(crate) fn finalize_spirv15(
    entry_name: &str,
    id_bound: u32,
    insts: &[Qwen3SpirvInst],
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut words = Vec::with_capacity(5 + insts.len() * 5);
    words.push(SPIRV_MAGIC_NUMBER);
    words.push(SPIRV_VERSION_1_5);
    words.push(0);
    words.push(id_bound);
    words.push(0);
    for inst in insts {
        inst.encode(&mut words);
    }
    let mut binary_bytes = Vec::with_capacity(words.len() * 4);
    for w in &words {
        binary_bytes.extend_from_slice(&w.to_le_bytes());
    }
    let instruction_count = validate_general_spirv15_binary(&binary_bytes)?;
    let spirv_blake3 = blake3::hash(&binary_bytes).to_hex().to_string();
    Ok(SpirvModuleArtifact {
        entry_name: entry_name.to_string(),
        spirv_version_word: SPIRV_VERSION_1_5,
        id_bound,
        word_count: words.len(),
        instruction_count,
        verification_tier: VerificationTier::T3AccelIr,
        residual_assumptions: vec![ResidualAssumption::VulkanSpirvDriverCompiler],
        execution_admitted: false,
        spirv_blake3,
        binary_bytes,
    })
}

#[derive(Clone, Copy)]
pub(crate) struct Bf16LoadCtx {
    pub(crate) id_u32: u32,
    pub(crate) id_f32: u32,
    pub(crate) id_ptr_sb_u32: u32,
    pub(crate) c0: u32,
    pub(crate) c1: u32,
    pub(crate) c4: u32,
    pub(crate) c_hi_mask: u32,
}

/// Emit branchless exact IEEE-754 BF16->FP32 decode from a packed `uint32` array (`2 BF16/u32`).
///
/// For BF16 index `idx`:
/// - `word = buf[idx >> 1]`
/// - `shift = ((idx & 1) ^ 1) << 4` (`16` for even idx, `0` for odd idx)
/// - `bits = (word << shift) & 0xFFFF_0000`
/// - `val = bitcast<f32>(bits)`
pub(crate) fn emit_load_bf16_as_f32(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    ctx: Bf16LoadCtx,
    var_buf: u32,
    idx: u32,
) -> u32 {
    let w_idx = g.id();
    let ptr = g.id();
    let word = g.id();
    let parity = g.id();
    let inv_p = g.id();
    let shift = g.id();
    let shifted = g.id();
    let masked = g.id();
    let fval = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: ctx.id_u32,
            result_id: w_idx,
            lhs: idx,
            rhs: ctx.c1,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: ctx.id_ptr_sb_u32,
            result_id: ptr,
            base: var_buf,
            indexes: vec![ctx.c0, w_idx],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: ctx.id_u32,
            result_id: word,
            ptr,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: ctx.id_u32,
            result_id: parity,
            lhs: idx,
            rhs: ctx.c1,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_XOR,
            result_type: ctx.id_u32,
            result_id: inv_p,
            lhs: parity,
            rhs: ctx.c1,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: ctx.id_u32,
            result_id: shift,
            lhs: inv_p,
            rhs: ctx.c4,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: ctx.id_u32,
            result_id: shifted,
            lhs: word,
            rhs: shift,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: ctx.id_u32,
            result_id: masked,
            lhs: shifted,
            rhs: ctx.c_hi_mask,
        },
        Qwen3SpirvInst::OpBitcast {
            result_type: ctx.id_f32,
            result_id: fval,
            val: masked,
        },
    ]);
    fval
}

fn push_pc4_decorations(insts: &mut Vec<Qwen3SpirvInst>, struct_pc: u32) {
    insts.push(Qwen3SpirvInst::OpDecorate {
        target: struct_pc,
        decoration: DEC_BLOCK,
        literals: vec![],
    });
    for m in 0..4u32 {
        insts.push(Qwen3SpirvInst::OpMemberDecorate {
            struct_type: struct_pc,
            member: m,
            decoration: DEC_OFFSET,
            literals: vec![m * 4],
        });
    }
}

fn load_pc_u32(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    id_u32: u32,
    id_ptr_pc_u32: u32,
    var_pc: u32,
    member_const_id: u32,
) -> u32 {
    let ptr = g.id();
    let val = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: ptr,
            base: var_pc,
            indexes: vec![member_const_id],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: val,
            ptr,
        },
    ]);
    val
}

/// Emit `arch_id = 9`: Coalesced 32-lane subgroup MLX Affine Q4 (`group_size=64`, BF16 scales/biases)
/// GEMV shader with optional fused residual add and destination offset.
///
/// - `LocalSize = (32, 4, 1)` (4 output rows per workgroup, 1 AGX SIMDgroup of 32 lanes per row).
/// - Dispatch `(1, N / 4, 1)` (`N` multiple of 4, `K` multiple of 64).
/// - Descriptor Set 0:
///   - `0`: `X` (`float[K]`)
///   - `1`: `W` (`uint[N * K / 8]`, 8 LSB-first 4-bit nibbles per `u32`)
///   - `2`: `S` (`uint[N * K / 64 / 2]`, packed BF16 pairs)
///   - `3`: `B` (`uint[N * K / 64 / 2]`, packed BF16 pairs)
///   - `4`: `Y` (`float[]`)
/// - PushConstants (`16 B`): `{ n: u32, k: u32, add_residual: u32, dst_offset: u32 }`.
pub fn emit_spirv15_borealis_q4_gemv_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let id_void = g.id();
    let id_fn_ty = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let var_wgid = g.id();
    let var_lid = g.id();

    let c0 = g.id();
    let c1 = g.id();
    let c2 = g.id();
    let c3 = g.id();
    let c4 = g.id();
    let c6 = g.id();
    let c8 = g.id();
    let c12 = g.id();
    let c15 = g.id();
    let c16 = g.id();
    let c20 = g.id();
    let c24 = g.id();
    let c28 = g.id();
    let c32 = g.id();
    let c_hi_mask = g.id();
    let cf0 = g.id();

    let id_arr_f32 = g.id();
    let id_sf32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_arr_u32 = g.id();
    let id_su32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_spc = g.id();
    let id_ptr_pc_s = g.id();
    let id_ptr_pc_u32 = g.id();

    let var_x = g.id();
    let var_w = g.id();
    let var_s = g.id();
    let var_b = g.id();
    let var_y = g.id();
    let var_pc = g.id();

    let mut insts = vec![
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()),
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_q4_gemv_bf16".to_string(),
            interface_ids: vec![var_wgid, var_lid, var_x, var_w, var_s, var_b, var_y, var_pc],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 4, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_wgid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_arr_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sf32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sf32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_arr_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_su32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_su32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
    ];
    push_pc4_decorations(&mut insts, id_spc);
    for (b, var) in [var_x, var_w, var_s, var_b, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        });
        insts.push(Qwen3SpirvInst::OpDecorate {
            target: var,
            decoration: DEC_BINDING,
            literals: vec![b as u32],
        });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn_ty,
            ret: id_void,
            params: vec![],
        },
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt {
            result_id: id_u32,
            width: 32,
            signedness: 0,
        },
        Qwen3SpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_vec3_u32,
            component: id_u32,
            count: 3,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_vec3,
            storage_class: SC_INPUT,
            pointee: id_vec3_u32,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: var_wgid,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_vec3,
            result_id: var_lid,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c1, word: 1 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c2, word: 2 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c3, word: 3 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c4, word: 4 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c6, word: 6 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c12, word: 12 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c15, word: 15 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c16, word: 16 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c20, word: 20 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c24, word: 24 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c28, word: 28 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c32, word: 32 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c_hi_mask, word: 0xFFFF_0000 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0.0_f32.to_bits() },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sf32, members: vec![id_arr_f32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_sf32, storage_class: SC_STORAGE_BUFFER, pointee: id_sf32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_su32, members: vec![id_arr_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_su32, storage_class: SC_STORAGE_BUFFER, pointee: id_su32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_spc, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_s, storage_class: SC_PUSH_CONSTANT, pointee: id_spc },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_s, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_b, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_s, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
    ]);

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_write = g.id();
    let lbl_add = g.id();
    let lbl_store = g.id();
    let lbl_write_end = g.id();
    let lbl_done = g.id();

    insts.push(Qwen3SpirvInst::OpFunction {
        result_type: id_void,
        result_id: id_main,
        control: 0,
        fn_type: id_fn_ty,
    });
    insts.push(Qwen3SpirvInst::OpLabel(lbl_entry));

    let wgid = g.id();
    let lid = g.id();
    let wg_y = g.id();
    let lane = g.id();
    let sub_row = g.id();
    let row_base = g.id();
    let row = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: wgid, ptr: var_wgid },
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: lid, ptr: var_lid },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: wg_y, composite: wgid, index: 1 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: lane, composite: lid, index: 0 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: sub_row, composite: lid, index: 1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: row_base, lhs: wg_y, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: row_base, rhs: sub_row },
    ]);

    let val_k = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c1);
    let val_add_res = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c2);
    let val_dst_off = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c3);

    let k_words = g.id();
    let k_groups = g.id();
    let w_row_base = g.id();
    let g_row_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_words, lhs: val_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: val_k, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_row_base, lhs: row, rhs: k_words },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_row_base, lhs: row, rhs: k_groups },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_kw = g.id();
    let phi_acc = g.id();
    let kw_next = g.id();
    let acc_next = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_kw, pairs: vec![(lane, lbl_entry), (kw_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_acc, pairs: vec![(cf0, lbl_entry), (acc_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_kw, rhs: k_words },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
    ]);

    // Loop body: load 1 packed u32 (8 Q4 nibbles), 1 BF16 scale, 1 BF16 bias, 8 X floats
    insts.push(Qwen3SpirvInst::OpLabel(lbl_body));
    let w_idx = g.id();
    let ptr_w = g.id();
    let w_word = g.id();
    let g_off = g.id();
    let g_idx = g.id();
    let k_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_row_base, rhs: phi_kw },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: ptr_w, base: var_w, indexes: vec![c0, w_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: w_word, ptr: ptr_w },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_kw, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_row_base, rhs: g_off },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: k_base, lhs: phi_kw, rhs: c3 },
    ]);
    let bf16_ctx = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let s_val = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_s, g_idx);
    let b_val = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_b, g_idx);

    // Unroll all 8 nibbles in w_word: dot_nib = sum(x_j * q_j), sum_x = sum(x_j)
    let shifts = [c0, c4, c8, c12, c16, c20, c24, c28];
    let mut dot_nib = cf0;
    let mut sum_x = cf0;
    let mut k_cur = k_base;
    for (j, &sh) in shifts.iter().enumerate() {
        if j > 0 {
            let kn = g.id();
            insts.push(Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: kn,
                lhs: k_cur,
                rhs: c1,
            });
            k_cur = kn;
        }
        let ptr_x = g.id();
        let x_val = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_x, base: var_x, indexes: vec![c0, k_cur] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: x_val, ptr: ptr_x },
        ]);
        let shifted = if j == 0 {
            w_word
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary {
                opcode: OP_SHIFT_RIGHT_LOGICAL,
                result_type: id_u32,
                result_id: id,
                lhs: w_word,
                rhs: sh,
            });
            id
        };
        let nib_u = g.id();
        let nib_f = g.id();
        let prod = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: nib_u, lhs: shifted, rhs: c15 },
            Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: nib_f, val: nib_u },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: prod, lhs: x_val, rhs: nib_f },
        ]);
        if j == 0 {
            dot_nib = prod;
            sum_x = x_val;
        } else {
            let dn = g.id();
            let sx = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: dn, lhs: dot_nib, rhs: prod },
                Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sx, lhs: sum_x, rhs: x_val },
            ]);
            dot_nib = dn;
            sum_x = sx;
        }
    }
    let term_s = g.id();
    let term_b = g.id();
    let term = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: term_s, lhs: dot_nib, rhs: s_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: term_b, lhs: sum_x, rhs: b_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: term, lhs: term_s, rhs: term_b },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: acc_next, lhs: phi_acc, rhs: term },
        Qwen3SpirvInst::OpBranch(lbl_cont),
    ]);

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kw_next, lhs: phi_kw, rhs: c32 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    // Merge: hardware subgroup reduction across all 32 lanes
    let total = g.id();
    let is_lane0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_merge),
        Qwen3SpirvInst::OpGroupNonUniformFAdd {
            result_type: id_f32,
            result_id: total,
            exec_scope: c3, // Subgroup = 3
            group_op: 0,    // Reduce = 0
            val: phi_acc,
        },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_lane0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_lane0, t: lbl_write, f: lbl_done },
    ]);

    let dst_idx = g.id();
    let ptr_y = g.id();
    let do_add = g.id();
    let prev_y = g.id();
    let sum_y = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_write),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: dst_idx, lhs: val_dst_off, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, dst_idx] },
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: do_add, lhs: val_add_res, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_write_end, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: do_add, t: lbl_add, f: lbl_store },
        Qwen3SpirvInst::OpLabel(lbl_add),
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: prev_y, ptr: ptr_y },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: prev_y, rhs: total },
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sum_y },
        Qwen3SpirvInst::OpBranch(lbl_write_end),
        Qwen3SpirvInst::OpLabel(lbl_store),
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: total },
        Qwen3SpirvInst::OpBranch(lbl_write_end),
        Qwen3SpirvInst::OpLabel(lbl_write_end),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_q4_gemv_bf16", g.bound(), &insts)
}

/// Emit `arch_id = 10`: RMSNorm with BF16 weights (`y[i] = x[i] * rsqrt(mean(x^2) + eps) * bf16(w[i])`).
///
/// - `LocalSize = (256, 1, 1)` (8 subgroups of 32 lanes), Dispatch `(1, 1, 1)`.
/// - Bindings: `0: X (f32[])`, `1: W (u32[] bf16-pairs)`, `2: Y (f32[])`.
/// - PushConstants (`16 B`): `{ n: u32, eps_bits: u32, _p2: u32, _p3: u32 }`.
pub fn emit_spirv15_borealis_rmsnorm_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let id_ext = g.id();
    let id_void = g.id();
    let id_fn_ty = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let var_lid = g.id();

    let c0 = g.id();
    let c1 = g.id();
    let c2 = g.id();
    let c3 = g.id();
    let c4 = g.id();
    let c5 = g.id();
    let c8 = g.id();
    let c31 = g.id();
    let c256 = g.id();
    let c_bar = g.id();
    let c_hi_mask = g.id();
    let cf0 = g.id();

    let id_arr_f32 = g.id();
    let id_sf32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_arr_u32 = g.id();
    let id_su32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_spc = g.id();
    let id_ptr_pc_s = g.id();
    let id_ptr_pc_u32 = g.id();

    let id_wg_arr = g.id();
    let id_ptr_wg_arr = g.id();
    let id_ptr_wg_f32 = g.id();
    let var_wg = g.id();

    let var_x = g.id();
    let var_w = g.id();
    let var_y = g.id();
    let var_pc = g.id();

    let mut insts = vec![
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()),
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_ext,
            name: "GLSL.std.450".to_string(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_rmsnorm_bf16".to_string(),
            interface_ids: vec![var_lid, var_wg, var_x, var_w, var_y, var_pc],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![256, 1, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate { target: id_arr_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sf32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sf32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_su32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_su32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
    ];
    push_pc4_decorations(&mut insts, id_spc);
    for (b, var) in [var_x, var_w, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![b as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn_ty, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec3_u32, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_vec3, storage_class: SC_INPUT, pointee: id_vec3_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_vec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c1, word: 1 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c2, word: 2 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c3, word: 3 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c4, word: 4 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c5, word: 5 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c31, word: 31 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c256, word: 256 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c_bar, word: BARRIER_WG_ACQREL },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c_hi_mask, word: 0xFFFF_0000 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0.0_f32.to_bits() },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sf32, members: vec![id_arr_f32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_sf32, storage_class: SC_STORAGE_BUFFER, pointee: id_sf32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_su32, members: vec![id_arr_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_su32, storage_class: SC_STORAGE_BUFFER, pointee: id_su32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_spc, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_s, storage_class: SC_PUSH_CONSTANT, pointee: id_spc },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_wg_arr, element: id_f32, length_id: c8 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_arr, storage_class: SC_WORKGROUP, pointee: id_wg_arr },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f32, storage_class: SC_WORKGROUP, pointee: id_f32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_arr, result_id: var_wg, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_s, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
    ]);

    let lbl_entry = g.id();
    let lbl_s_hdr = g.id();
    let lbl_s_body = g.id();
    let lbl_s_cont = g.id();
    let lbl_s_merge = g.id();
    let lbl_sg_write = g.id();
    let lbl_sg_end = g.id();
    let lbl_t0 = g.id();
    let lbl_t0_hdr = g.id();
    let lbl_t0_body = g.id();
    let lbl_t0_cont = g.id();
    let lbl_t0_merge = g.id();
    let lbl_t0_end = g.id();
    let lbl_w_hdr = g.id();
    let lbl_w_body = g.id();
    let lbl_w_cont = g.id();
    let lbl_w_merge = g.id();

    insts.push(Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn_ty });
    insts.push(Qwen3SpirvInst::OpLabel(lbl_entry));

    let lid = g.id();
    let tid = g.id();
    let lane = g.id();
    let sg_id = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: lid, ptr: var_lid },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: tid, composite: lid, index: 0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: tid, rhs: c31 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: sg_id, lhs: tid, rhs: c5 },
    ]);
    let val_n = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c0);
    let eps_bits = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c1);
    let eps_f = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: eps_f, val: eps_bits },
        Qwen3SpirvInst::OpBranch(lbl_s_hdr),
    ]);

    // Loop 1: sum of squares
    let phi_i = g.id();
    let phi_ss = g.id();
    let i_next = g.id();
    let ss_next = g.id();
    let cmp_i = g.id();
    let ptr_x1 = g.id();
    let x1 = g.id();
    let x1_sq = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_s_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i, pairs: vec![(tid, lbl_entry), (i_next, lbl_s_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_ss, pairs: vec![(cf0, lbl_entry), (ss_next, lbl_s_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_i, lhs: phi_i, rhs: val_n },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_s_merge, cont: lbl_s_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_i, t: lbl_s_body, f: lbl_s_merge },
        Qwen3SpirvInst::OpLabel(lbl_s_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_x1, base: var_x, indexes: vec![c0, phi_i] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: x1, ptr: ptr_x1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: x1_sq, lhs: x1, rhs: x1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: ss_next, lhs: phi_ss, rhs: x1_sq },
        Qwen3SpirvInst::OpBranch(lbl_s_cont),
        Qwen3SpirvInst::OpLabel(lbl_s_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: i_next, lhs: phi_i, rhs: c256 },
        Qwen3SpirvInst::OpBranch(lbl_s_hdr),
    ]);

    // Subgroup reduce -> write s_partial[sg_id] -> barrier -> tid==0 finalizes inv_rms -> barrier
    let sg_sum = g.id();
    let is_lane0 = g.id();
    let ptr_sg = g.id();
    let is_tid0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_s_merge),
        Qwen3SpirvInst::OpGroupNonUniformFAdd {
            result_type: id_f32,
            result_id: sg_sum,
            exec_scope: c3,
            group_op: 0,
            val: phi_ss,
        },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_lane0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_sg_end, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_lane0, t: lbl_sg_write, f: lbl_sg_end },
        Qwen3SpirvInst::OpLabel(lbl_sg_write),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f32, result_id: ptr_sg, base: var_wg, indexes: vec![sg_id] },
        Qwen3SpirvInst::OpStore { ptr: ptr_sg, obj: sg_sum },
        Qwen3SpirvInst::OpBranch(lbl_sg_end),
        Qwen3SpirvInst::OpLabel(lbl_sg_end),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_tid0, lhs: tid, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_t0_end, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_tid0, t: lbl_t0, f: lbl_t0_end },
    ]);

    // tid == 0 sums 8 workgroup partials
    let phi_j = g.id();
    let phi_tot = g.id();
    let j_next = g.id();
    let tot_next = g.id();
    let cmp_j = g.id();
    let ptr_p = g.id();
    let p_val = g.id();
    let n_f = g.id();
    let mean = g.id();
    let mean_eps = g.id();
    let inv_rms0 = g.id();
    let ptr_wg0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_t0),
        Qwen3SpirvInst::OpBranch(lbl_t0_hdr),
        Qwen3SpirvInst::OpLabel(lbl_t0_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_j, pairs: vec![(c0, lbl_t0), (j_next, lbl_t0_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_tot, pairs: vec![(cf0, lbl_t0), (tot_next, lbl_t0_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_j, lhs: phi_j, rhs: c8 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_t0_merge, cont: lbl_t0_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_j, t: lbl_t0_body, f: lbl_t0_merge },
        Qwen3SpirvInst::OpLabel(lbl_t0_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f32, result_id: ptr_p, base: var_wg, indexes: vec![phi_j] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: p_val, ptr: ptr_p },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: tot_next, lhs: phi_tot, rhs: p_val },
        Qwen3SpirvInst::OpBranch(lbl_t0_cont),
        Qwen3SpirvInst::OpLabel(lbl_t0_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: j_next, lhs: phi_j, rhs: c1 },
        Qwen3SpirvInst::OpBranch(lbl_t0_hdr),
        Qwen3SpirvInst::OpLabel(lbl_t0_merge),
        Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: n_f, val: val_n },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: mean, lhs: phi_tot, rhs: n_f },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: mean_eps, lhs: mean, rhs: eps_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: inv_rms0, ext_set: id_ext, inst: GLSL_INVERSE_SQRT, operands: vec![mean_eps] },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f32, result_id: ptr_wg0, base: var_wg, indexes: vec![c0] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wg0, obj: inv_rms0 },
        Qwen3SpirvInst::OpBranch(lbl_t0_end),
    ]);

    // Barrier + Loop 2: scale & write Y
    let ptr_wg0_r = g.id();
    let inv_rms = g.id();
    let phi_k = g.id();
    let k_next = g.id();
    let cmp_k = g.id();
    let ptr_x2 = g.id();
    let x2 = g.id();
    let scaled = g.id();
    let out_v = g.id();
    let ptr_y = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_t0_end),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f32, result_id: ptr_wg0_r, base: var_wg, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: inv_rms, ptr: ptr_wg0_r },
        Qwen3SpirvInst::OpBranch(lbl_w_hdr),
        Qwen3SpirvInst::OpLabel(lbl_w_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(tid, lbl_t0_end), (k_next, lbl_w_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: val_n },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_w_merge, cont: lbl_w_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_w_body, f: lbl_w_merge },
        Qwen3SpirvInst::OpLabel(lbl_w_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_x2, base: var_x, indexes: vec![c0, phi_k] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: x2, ptr: ptr_x2 },
    ]);
    let bf16_ctx = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let w_val = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_w, phi_k);
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: scaled, lhs: x2, rhs: inv_rms },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: out_v, lhs: scaled, rhs: w_val },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, phi_k] },
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: out_v },
        Qwen3SpirvInst::OpBranch(lbl_w_cont),
        Qwen3SpirvInst::OpLabel(lbl_w_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c256 },
        Qwen3SpirvInst::OpBranch(lbl_w_hdr),
        Qwen3SpirvInst::OpLabel(lbl_w_merge),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_rmsnorm_bf16", g.bound(), &insts)
}

/// Emit `arch_id = 11`: Qwen3 per-head RMSNorm (`head_dim = 128`) + NeoX half-split RoPE
/// (`(d, d + 64)`) + direct write into Q or K-cache.
///
/// - `LocalSize = (32, 1, 1)` (1 subgroup per head, 4 elements/lane = 2 NeoX RoPE pairs/lane,
///   ZERO shared memory, ZERO barriers!).
/// - Dispatch `(num_heads, 1, 1)` (`32` for Q, `8` for K).
/// - Bindings: `0: X (f32[])`, `1: NormW (u32[] bf16-pairs, 128 elems)`, `2: Out (f32[])`.
/// - PushConstants (`16 B`): `{ pos: u32, eps_bits: u32, neg_log_theta_div_64_bits: u32, out_offset: u32 }`.
pub fn emit_spirv15_borealis_qk_norm_rope_kv() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let id_ext = g.id();
    let id_void = g.id();
    let id_fn_ty = g.id();
    let id_main = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let var_wgid = g.id();
    let var_lid = g.id();

    let c0 = g.id();
    let c1 = g.id();
    let c2 = g.id();
    let c3 = g.id();
    let c4 = g.id();
    let c32 = g.id();
    let c64 = g.id();
    let c96 = g.id();
    let c128 = g.id();
    let c_hi_mask = g.id();
    let cf_inv128 = g.id();

    let id_arr_f32 = g.id();
    let id_sf32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_arr_u32 = g.id();
    let id_su32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_spc = g.id();
    let id_ptr_pc_s = g.id();
    let id_ptr_pc_u32 = g.id();

    let var_x = g.id();
    let var_w = g.id();
    let var_out = g.id();
    let var_pc = g.id();

    let mut insts = vec![
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_ext, name: "GLSL.std.450".to_string() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_qk_norm_rope_kv".to_string(),
            interface_ids: vec![var_wgid, var_lid, var_x, var_w, var_out, var_pc],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 1, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wgid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sf32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sf32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_su32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_su32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
    ];
    push_pc4_decorations(&mut insts, id_spc);
    for (b, var) in [var_x, var_w, var_out].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![b as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn_ty, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec3_u32, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_vec3, storage_class: SC_INPUT, pointee: id_vec3_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_vec3, result_id: var_wgid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_vec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c1, word: 1 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c2, word: 2 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c3, word: 3 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c4, word: 4 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c32, word: 32 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c64, word: 64 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c96, word: 96 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c128, word: 128 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c_hi_mask, word: 0xFFFF_0000 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_inv128, word: (1.0_f32 / 128.0_f32).to_bits() },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sf32, members: vec![id_arr_f32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_sf32, storage_class: SC_STORAGE_BUFFER, pointee: id_sf32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_su32, members: vec![id_arr_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_su32, storage_class: SC_STORAGE_BUFFER, pointee: id_su32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_spc, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_s, storage_class: SC_PUSH_CONSTANT, pointee: id_spc },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_out, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_s, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
    ]);

    let lbl_entry = g.id();
    insts.push(Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn_ty });
    insts.push(Qwen3SpirvInst::OpLabel(lbl_entry));

    let wgid = g.id();
    let lid = g.id();
    let head = g.id();
    let lane = g.id();
    let h_off = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: wgid, ptr: var_wgid },
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: lid, ptr: var_lid },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: head, composite: wgid, index: 0 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: lane, composite: lid, index: 0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: h_off, lhs: head, rhs: c128 },
    ]);
    let val_pos = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c0);
    let eps_bits = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c1);
    let nlt_bits = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c2);
    let out_off = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c3);
    let eps_f = g.id();
    let nlt_f = g.id();
    let pos_f = g.id();
    let out_h_off = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: eps_f, val: eps_bits },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: nlt_f, val: nlt_bits },
        Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: pos_f, val: val_pos },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: out_h_off, lhs: out_off, rhs: h_off },
    ]);

    // 4 local dims: d0=lane, d1=lane+32, d2=lane+64, d3=lane+96
    let mut d = [lane, 0, 0, 0];
    for (idx, &c_add) in [c32, c64, c96].iter().enumerate() {
        let di = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: di, lhs: lane, rhs: c_add });
        d[idx + 1] = di;
    }
    let mut xv = [0u32; 4];
    for i in 0..4 {
        let xi = g.id();
        let ptr = g.id();
        let v = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: xi, lhs: h_off, rhs: d[i] },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr, base: var_x, indexes: vec![c0, xi] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: v, ptr },
        ]);
        xv[i] = v;
    }
    // Per-head RMSNorm across 32 lanes
    let mut ss = 0u32;
    for (i, &x_elem) in xv.iter().enumerate() {
        let sq = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: sq, lhs: x_elem, rhs: x_elem });
        if i == 0 {
            ss = sq;
        } else {
            let ns = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: ns, lhs: ss, rhs: sq });
            ss = ns;
        }
    }
    let tot_ss = g.id();
    let mean = g.id();
    let mean_eps = g.id();
    let inv_rms = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: tot_ss, exec_scope: c3, group_op: 0, val: ss },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: mean, lhs: tot_ss, rhs: cf_inv128 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: mean_eps, lhs: mean, rhs: eps_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: inv_rms, ext_set: id_ext, inst: GLSL_INVERSE_SQRT, operands: vec![mean_eps] },
    ]);

    let bf16_ctx = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let mut nv = [0u32; 4];
    for i in 0..4 {
        let w = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_w, d[i]);
        let sc = g.id();
        let out_n = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: sc, lhs: xv[i], rhs: inv_rms },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: out_n, lhs: sc, rhs: w },
        ]);
        nv[i] = out_n;
    }

    // NeoX half-split RoPE on pairs (0, 2) = (lane, lane+64) and (1, 3) = (lane+32, lane+96)
    for (p_lo, p_hi) in [(0usize, 2usize), (1usize, 3usize)] {
        let df = g.id();
        let ex = g.id();
        let freq = g.id();
        let ang = g.id();
        let c_val = g.id();
        let s_val = g.id();
        let ac = g.id();
        let bs = g.id();
        let rot_lo = g.id();
        let bc = g.id();
        let as_v = g.id();
        let rot_hi = g.id();
        let o_lo = g.id();
        let o_hi = g.id();
        let ptr_lo = g.id();
        let ptr_hi = g.id();
        insts.extend([
            Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: df, val: d[p_lo] },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: ex, lhs: df, rhs: nlt_f },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: freq, ext_set: id_ext, inst: GLSL_EXP, operands: vec![ex] },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: ang, lhs: pos_f, rhs: freq },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: c_val, ext_set: id_ext, inst: GLSL_COS, operands: vec![ang] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: s_val, ext_set: id_ext, inst: GLSL_SIN, operands: vec![ang] },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: ac, lhs: nv[p_lo], rhs: c_val },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: bs, lhs: nv[p_hi], rhs: s_val },
            Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: rot_lo, lhs: ac, rhs: bs },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: bc, lhs: nv[p_hi], rhs: c_val },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: as_v, lhs: nv[p_lo], rhs: s_val },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: rot_hi, lhs: bc, rhs: as_v },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: o_lo, lhs: out_h_off, rhs: d[p_lo] },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: o_hi, lhs: out_h_off, rhs: d[p_hi] },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_lo, base: var_out, indexes: vec![c0, o_lo] },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_hi, base: var_out, indexes: vec![c0, o_hi] },
            Qwen3SpirvInst::OpStore { ptr: ptr_lo, obj: rot_lo },
            Qwen3SpirvInst::OpStore { ptr: ptr_hi, obj: rot_hi },
        ]);
    }
    insts.extend([Qwen3SpirvInst::OpReturn, Qwen3SpirvInst::OpFunctionEnd]);

    finalize_spirv15("noble_qk_norm_rope_kv", g.bound(), &insts)
}

/// Emit `arch_id = 12`: FlashAttention Online-Softmax GQA Decode (`head_dim = 128`, zero barriers).
///
/// - `LocalSize = (32, 1, 1)` (1 subgroup per Q head, 4 dims/lane), Dispatch `(32, 1, 1)`.
/// - Bindings: `0: Q (f32[])`, `1: K_cache (f32[])`, `2: V_cache (f32[])`, `3: Out (f32[])`.
/// - PushConstants (`16 B`): `{ seq_len: u32, kv_stride: u32, gqa_shift: u32, scale_bits: u32 }`.
pub fn emit_spirv15_borealis_gqa_attn_decode() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let id_ext = g.id();
    let id_void = g.id();
    let id_fn_ty = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let var_wgid = g.id();
    let var_lid = g.id();

    let c0 = g.id();
    let c1 = g.id();
    let c2 = g.id();
    let c3 = g.id();
    let c32 = g.id();
    let c64 = g.id();
    let c96 = g.id();
    let c128 = g.id();
    let cf0 = g.id();
    let cf1 = g.id();
    let cf_neg_inf = g.id();

    let id_arr_f32 = g.id();
    let id_sf32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_spc = g.id();
    let id_ptr_pc_s = g.id();
    let id_ptr_pc_u32 = g.id();

    let var_q = g.id();
    let var_k = g.id();
    let var_v = g.id();
    let var_out = g.id();
    let var_pc = g.id();

    let mut insts = vec![
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_ext, name: "GLSL.std.450".to_string() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_gqa_attn_decode".to_string(),
            interface_ids: vec![var_wgid, var_lid, var_q, var_k, var_v, var_out, var_pc],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 1, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wgid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sf32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sf32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
    ];
    push_pc4_decorations(&mut insts, id_spc);
    for (b, var) in [var_q, var_k, var_v, var_out].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![b as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn_ty, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec3_u32, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_vec3, storage_class: SC_INPUT, pointee: id_vec3_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_vec3, result_id: var_wgid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_vec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c1, word: 1 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c2, word: 2 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c3, word: 3 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c32, word: 32 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c64, word: 64 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c96, word: 96 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c128, word: 128 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0.0_f32.to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf1, word: 1.0_f32.to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg_inf, word: (-1.0e30_f32).to_bits() },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sf32, members: vec![id_arr_f32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_sf32, storage_class: SC_STORAGE_BUFFER, pointee: id_sf32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_spc, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_s, storage_class: SC_PUSH_CONSTANT, pointee: id_spc },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_q, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_k, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_v, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_out, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_s, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
    ]);

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    insts.push(Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn_ty });
    insts.push(Qwen3SpirvInst::OpLabel(lbl_entry));

    let wgid = g.id();
    let lid = g.id();
    let q_head = g.id();
    let lane = g.id();
    let q_off = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: wgid, ptr: var_wgid },
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: lid, ptr: var_lid },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: q_head, composite: wgid, index: 0 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: lane, composite: lid, index: 0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: q_off, lhs: q_head, rhs: c128 },
    ]);
    let seq_len = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c0);
    let kv_stride = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c1);
    let gqa_shift = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c2);
    let scale_bits = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c3);
    let scale_f = g.id();
    let kv_head = g.id();
    let kv_h_off = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: scale_f, val: scale_bits },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: kv_head, lhs: q_head, rhs: gqa_shift },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: kv_h_off, lhs: kv_head, rhs: c128 },
    ]);

    let mut d = [lane, 0, 0, 0];
    for (idx, &c_add) in [c32, c64, c96].iter().enumerate() {
        let di = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: di, lhs: lane, rhs: c_add });
        d[idx + 1] = di;
    }
    let mut qv = [0u32; 4];
    for i in 0..4 {
        let qi = g.id();
        let ptr = g.id();
        let v = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: qi, lhs: q_off, rhs: d[i] },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr, base: var_q, indexes: vec![c0, qi] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: v, ptr },
        ]);
        qv[i] = v;
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    let phi_t = g.id();
    let phi_m = g.id();
    let phi_l = g.id();
    let phi_o = [g.id(), g.id(), g.id(), g.id()];
    let t_next = g.id();
    let m_next = g.id();
    let l_next = g.id();
    let o_next = [g.id(), g.id(), g.id(), g.id()];
    let cmp_t = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_t, pairs: vec![(c0, lbl_entry), (t_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_m, pairs: vec![(cf_neg_inf, lbl_entry), (m_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_l, pairs: vec![(cf0, lbl_entry), (l_next, lbl_cont)] },
    ]);
    for i in 0..4 {
        insts.push(Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_o[i],
            pairs: vec![(cf0, lbl_entry), (o_next[i], lbl_cont)],
        });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_t, lhs: phi_t, rhs: seq_len },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_t, t: lbl_body, f: lbl_merge },
    ]);

    // Body: dot(Q, K[t]) -> online softmax -> acc += p * V[t]
    insts.push(Qwen3SpirvInst::OpLabel(lbl_body));
    let t_off = g.id();
    let kv_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: t_off, lhs: phi_t, rhs: kv_stride },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kv_base, lhs: t_off, rhs: kv_h_off },
    ]);
    let mut kv_idx = [0u32; 4];
    let mut partial = 0u32;
    for i in 0..4 {
        let ki = g.id();
        let ptr_k = g.id();
        let k_val = g.id();
        let prod = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: ki, lhs: kv_base, rhs: d[i] },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_k, base: var_k, indexes: vec![c0, ki] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: k_val, ptr: ptr_k },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: prod, lhs: qv[i], rhs: k_val },
        ]);
        kv_idx[i] = ki;
        if i == 0 {
            partial = prod;
        } else {
            let np = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: np, lhs: partial, rhs: prod });
            partial = np;
        }
    }
    let dot_raw = g.id();
    let score = g.id();
    let dm = g.id();
    let alpha = g.id();
    let ds = g.id();
    let p_val = g.id();
    let la = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: dot_raw, exec_scope: c3, group_op: 0, val: partial },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: score, lhs: dot_raw, rhs: scale_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: m_next, ext_set: id_ext, inst: GLSL_FMAX, operands: vec![phi_m, score] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: dm, lhs: phi_m, rhs: m_next },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: alpha, ext_set: id_ext, inst: GLSL_EXP, operands: vec![dm] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: ds, lhs: score, rhs: m_next },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: p_val, ext_set: id_ext, inst: GLSL_EXP, operands: vec![ds] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: la, lhs: phi_l, rhs: alpha },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: l_next, lhs: la, rhs: p_val },
    ]);
    for i in 0..4 {
        let ptr_v = g.id();
        let v_val = g.id();
        let oa = g.id();
        let pv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_v, base: var_v, indexes: vec![c0, kv_idx[i]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: v_val, ptr: ptr_v },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: oa, lhs: phi_o[i], rhs: alpha },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: pv, lhs: p_val, rhs: v_val },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: o_next[i], lhs: oa, rhs: pv },
        ]);
    }
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: t_next, lhs: phi_t, rhs: c1 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    // Merge: normalize by 1/l and store Out
    let inv_l = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_merge),
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: inv_l, lhs: cf1, rhs: phi_l },
    ]);
    for i in 0..4 {
        let oi = g.id();
        let ov = g.id();
        let ptr_o = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: oi, lhs: q_off, rhs: d[i] },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: ov, lhs: phi_o[i], rhs: inv_l },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_o, base: var_out, indexes: vec![c0, oi] },
            Qwen3SpirvInst::OpStore { ptr: ptr_o, obj: ov },
        ]);
    }
    insts.extend([Qwen3SpirvInst::OpReturn, Qwen3SpirvInst::OpFunctionEnd]);

    finalize_spirv15("noble_gqa_attn_decode", g.bound(), &insts)
}

/// Emit `arch_id = 13`: SwiGLU activation (`out[i] = (gate[i] / (1 + exp(-gate[i]))) * up[i]`).
///
/// - `LocalSize = (256, 1, 1)`, Dispatch `(n.div_ceil(256), 1, 1)`.
/// - Bindings: `0: Gate (f32[])`, `1: Up (f32[])`, `2: Out (f32[])`.
/// - PushConstants (`16 B`): `{ n: u32, _p1, _p2, _p3 }`.
pub fn emit_spirv15_borealis_swiglu() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let id_ext = g.id();
    let id_void = g.id();
    let id_fn_ty = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let var_gid = g.id();
    let c0 = g.id();
    let cf1 = g.id();

    let id_arr_f32 = g.id();
    let id_sf32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_spc = g.id();
    let id_ptr_pc_s = g.id();
    let id_ptr_pc_u32 = g.id();

    let var_gate = g.id();
    let var_up = g.id();
    let var_out = g.id();
    let var_pc = g.id();

    let mut insts = vec![
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_ext, name: "GLSL.std.450".to_string() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_swiglu".to_string(),
            interface_ids: vec![var_gid, var_gate, var_up, var_out, var_pc],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![256, 1, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_gid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_GLOBAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sf32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sf32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
    ];
    push_pc4_decorations(&mut insts, id_spc);
    for (b, var) in [var_gate, var_up, var_out].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![b as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn_ty, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec3_u32, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_vec3, storage_class: SC_INPUT, pointee: id_vec3_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_vec3, result_id: var_gid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf1, word: 1.0_f32.to_bits() },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sf32, members: vec![id_arr_f32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_sf32, storage_class: SC_STORAGE_BUFFER, pointee: id_sf32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_spc, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_s, storage_class: SC_PUSH_CONSTANT, pointee: id_spc },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_gate, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_up, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_out, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_s, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
    ]);

    let lbl_entry = g.id();
    let lbl_body = g.id();
    let lbl_done = g.id();
    insts.push(Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn_ty });
    insts.push(Qwen3SpirvInst::OpLabel(lbl_entry));
    let gid_v = g.id();
    let idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: gid_v, ptr: var_gid },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: idx, composite: gid_v, index: 0 },
    ]);
    let val_n = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c0);
    let cmp = g.id();
    let ptr_g = g.id();
    let ptr_u = g.id();
    let ptr_o = g.id();
    let gv = g.id();
    let uv = g.id();
    let neg_g = g.id();
    let exp_ng = g.id();
    let denom = g.id();
    let silu = g.id();
    let res = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp, lhs: idx, rhs: val_n },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp, t: lbl_body, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_g, base: var_gate, indexes: vec![c0, idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: gv, ptr: ptr_g },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_u, base: var_up, indexes: vec![c0, idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: uv, ptr: ptr_u },
        Qwen3SpirvInst::OpFNegate { result_type: id_f32, result_id: neg_g, val: gv },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: exp_ng, ext_set: id_ext, inst: GLSL_EXP, operands: vec![neg_g] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: denom, lhs: cf1, rhs: exp_ng },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: silu, lhs: gv, rhs: denom },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: res, lhs: silu, rhs: uv },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_o, base: var_out, indexes: vec![c0, idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_o, obj: res },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_swiglu", g.bound(), &insts)
}

/// Emit `arch_id = 14`: Q4 tied embedding row lookup (`embed_tokens[token_id, 0..K]`).
///
/// - `LocalSize = (32, 1, 1)`, Dispatch `((K >> 3) / 32, 1, 1)` (`10` workgroups for `K = 2560`).
/// - Bindings: `0: W (u32[])`, `1: S (u32[] bf16-pairs)`, `2: B (u32[] bf16-pairs)`, `3: Out (f32[])`.
/// - PushConstants (`16 B`): `{ token_id: u32, k: u32, _p2, _p3 }`.
pub fn emit_spirv15_borealis_embed_q4() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let id_void = g.id();
    let id_fn_ty = g.id();
    let id_main = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let var_gid = g.id();

    let c0 = g.id();
    let c1 = g.id();
    let c3 = g.id();
    let c4 = g.id();
    let c6 = g.id();
    let c8 = g.id();
    let c12 = g.id();
    let c15 = g.id();
    let c16 = g.id();
    let c20 = g.id();
    let c24 = g.id();
    let c28 = g.id();
    let c_hi_mask = g.id();

    let id_arr_u32 = g.id();
    let id_su32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_arr_f32 = g.id();
    let id_sf32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_spc = g.id();
    let id_ptr_pc_s = g.id();
    let id_ptr_pc_u32 = g.id();

    let var_w = g.id();
    let var_s = g.id();
    let var_b = g.id();
    let var_out = g.id();
    let var_pc = g.id();

    let mut insts = vec![
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()),
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_embed_q4".to_string(),
            interface_ids: vec![var_gid, var_w, var_s, var_b, var_out, var_pc],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 1, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_gid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_GLOBAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_su32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_su32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sf32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sf32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
    ];
    push_pc4_decorations(&mut insts, id_spc);
    for (b, var) in [var_w, var_s, var_b, var_out].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![b as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn_ty, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec3_u32, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_vec3, storage_class: SC_INPUT, pointee: id_vec3_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_vec3, result_id: var_gid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c1, word: 1 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c3, word: 3 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c4, word: 4 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c6, word: 6 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c12, word: 12 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c15, word: 15 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c16, word: 16 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c20, word: 20 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c24, word: 24 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c28, word: 28 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c_hi_mask, word: 0xFFFF_0000 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_su32, members: vec![id_arr_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_su32, storage_class: SC_STORAGE_BUFFER, pointee: id_su32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sf32, members: vec![id_arr_f32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_sf32, storage_class: SC_STORAGE_BUFFER, pointee: id_sf32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_spc, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_s, storage_class: SC_PUSH_CONSTANT, pointee: id_spc },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_s, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_b, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_out, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_s, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
    ]);

    let lbl_entry = g.id();
    insts.push(Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn_ty });
    insts.push(Qwen3SpirvInst::OpLabel(lbl_entry));

    let gid_v = g.id();
    let k_word = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: gid_v, ptr: var_gid },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: k_word, composite: gid_v, index: 0 },
    ]);
    let tok_id = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c0);
    let val_k = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c1);
    let k_words = g.id();
    let k_groups = g.id();
    let w_row = g.id();
    let g_row = g.id();
    let w_idx = g.id();
    let ptr_w = g.id();
    let w_word = g.id();
    let g_off = g.id();
    let g_idx = g.id();
    let k_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_words, lhs: val_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: val_k, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_row, lhs: tok_id, rhs: k_words },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_row, lhs: tok_id, rhs: k_groups },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_row, rhs: k_word },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: ptr_w, base: var_w, indexes: vec![c0, w_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: w_word, ptr: ptr_w },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: k_word, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_row, rhs: g_off },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: k_base, lhs: k_word, rhs: c3 },
    ]);
    let bf16_ctx = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let s_val = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_s, g_idx);
    let b_val = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_b, g_idx);

    let shifts = [c0, c4, c8, c12, c16, c20, c24, c28];
    let mut k_cur = k_base;
    for (j, &sh) in shifts.iter().enumerate() {
        if j > 0 {
            let kn = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kn, lhs: k_cur, rhs: c1 });
            k_cur = kn;
        }
        let shifted = if j == 0 {
            w_word
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: id, lhs: w_word, rhs: sh });
            id
        };
        let nib_u = g.id();
        let nib_f = g.id();
        let prod = g.id();
        let val = g.id();
        let ptr_o = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: nib_u, lhs: shifted, rhs: c15 },
            Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: nib_f, val: nib_u },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: prod, lhs: nib_f, rhs: s_val },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: val, lhs: prod, rhs: b_val },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_o, base: var_out, indexes: vec![c0, k_cur] },
            Qwen3SpirvInst::OpStore { ptr: ptr_o, obj: val },
        ]);
    }
    insts.extend([Qwen3SpirvInst::OpReturn, Qwen3SpirvInst::OpFunctionEnd]);

    finalize_spirv15("noble_embed_q4", g.bound(), &insts)
}

/// Emit `arch_id = 15`: On-GPU parallel argmax over `logits[n]` writing single `u32` token ID.
///
/// - `LocalSize = (256, 1, 1)`, Dispatch `(1, 1, 1)`.
/// - Bindings: `0: Logits (f32[])`, `1: OutIdx (u32[])`.
/// - PushConstants (`16 B`): `{ n: u32, _p1, _p2, _p3 }`.
pub fn emit_spirv15_borealis_argmax_f32() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let id_void = g.id();
    let id_fn_ty = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec3_u32 = g.id();
    let id_ptr_in_vec3 = g.id();
    let var_lid = g.id();

    let c0 = g.id();
    let c1 = g.id();
    let c2 = g.id();
    let c256 = g.id();
    let c_bar = g.id();
    let cf_neg_inf = g.id();

    let id_arr_f32 = g.id();
    let id_sf32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_arr_u32 = g.id();
    let id_su32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_spc = g.id();
    let id_ptr_pc_s = g.id();
    let id_ptr_pc_u32 = g.id();

    let id_wg_f = g.id();
    let id_ptr_wg_af = g.id();
    let id_ptr_wg_f = g.id();
    let id_wg_u = g.id();
    let id_ptr_wg_au = g.id();
    let id_ptr_wg_u = g.id();
    let var_wg_val = g.id();
    let var_wg_idx = g.id();

    let var_logits = g.id();
    let var_out = g.id();
    let var_pc = g.id();

    let mut insts = vec![
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()),
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_argmax_f32".to_string(),
            interface_ids: vec![var_lid, var_wg_val, var_wg_idx, var_logits, var_out, var_pc],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![256, 1, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sf32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sf32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_arr_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_su32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_su32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
    ];
    push_pc4_decorations(&mut insts, id_spc);
    for (b, var) in [var_logits, var_out].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![b as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn_ty, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec3_u32, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_vec3, storage_class: SC_INPUT, pointee: id_vec3_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_vec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c1, word: 1 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c2, word: 2 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c256, word: 256 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c_bar, word: BARRIER_WG_ACQREL },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg_inf, word: (-1.0e38_f32).to_bits() },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sf32, members: vec![id_arr_f32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_sf32, storage_class: SC_STORAGE_BUFFER, pointee: id_sf32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_arr_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_su32, members: vec![id_arr_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_su32, storage_class: SC_STORAGE_BUFFER, pointee: id_su32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_spc, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_s, storage_class: SC_PUSH_CONSTANT, pointee: id_spc },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_wg_f, element: id_f32, length_id: c256 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_af, storage_class: SC_WORKGROUP, pointee: id_wg_f },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f, storage_class: SC_WORKGROUP, pointee: id_f32 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_wg_u, element: id_u32, length_id: c256 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_au, storage_class: SC_WORKGROUP, pointee: id_wg_u },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_u, storage_class: SC_WORKGROUP, pointee: id_u32 },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_af, result_id: var_wg_val, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_au, result_id: var_wg_idx, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_sf32, result_id: var_logits, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_su32, result_id: var_out, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_s, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
    ]);

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_t0 = g.id();
    let lbl_t0_hdr = g.id();
    let lbl_t0_body = g.id();
    let lbl_t0_cont = g.id();
    let lbl_t0_merge = g.id();
    let lbl_done = g.id();

    insts.push(Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn_ty });
    insts.push(Qwen3SpirvInst::OpLabel(lbl_entry));
    let lid = g.id();
    let tid = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLoad { result_type: id_vec3_u32, result_id: lid, ptr: var_lid },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: tid, composite: lid, index: 0 },
    ]);
    let val_n = load_pc_u32(&mut g, &mut insts, id_u32, id_ptr_pc_u32, var_pc, c0);
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    let phi_i = g.id();
    let phi_bv = g.id();
    let phi_bi = g.id();
    let i_next = g.id();
    let bv_next = g.id();
    let bi_next = g.id();
    let cmp_i = g.id();
    let ptr_l = g.id();
    let lv = g.id();
    let is_gt = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i, pairs: vec![(tid, lbl_entry), (i_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_bv, pairs: vec![(cf_neg_inf, lbl_entry), (bv_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_bi, pairs: vec![(c0, lbl_entry), (bi_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_i, lhs: phi_i, rhs: val_n },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_i, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_l, base: var_logits, indexes: vec![c0, phi_i] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: lv, ptr: ptr_l },
        Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: is_gt, lhs: lv, rhs: phi_bv },
        Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: bv_next, cond: is_gt, obj1: lv, obj2: phi_bv },
        Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: bi_next, cond: is_gt, obj1: phi_i, obj2: phi_bi },
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: i_next, lhs: phi_i, rhs: c256 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let ptr_wv = g.id();
    let ptr_wi = g.id();
    let is_t0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_merge),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: ptr_wv, base: var_wg_val, indexes: vec![tid] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wv, obj: phi_bv },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u, result_id: ptr_wi, base: var_wg_idx, indexes: vec![tid] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wi, obj: phi_bi },
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_t0, lhs: tid, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_t0, t: lbl_t0, f: lbl_done },
    ]);

    let phi_j = g.id();
    let phi_gv = g.id();
    let phi_gi = g.id();
    let j_next = g.id();
    let gv_next = g.id();
    let gi_next = g.id();
    let cmp_j = g.id();
    let ptr_sv = g.id();
    let ptr_si = g.id();
    let sv = g.id();
    let si = g.id();
    let is_gt2 = g.id();
    let ptr_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_t0),
        Qwen3SpirvInst::OpBranch(lbl_t0_hdr),
        Qwen3SpirvInst::OpLabel(lbl_t0_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_j, pairs: vec![(c0, lbl_t0), (j_next, lbl_t0_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_gv, pairs: vec![(cf_neg_inf, lbl_t0), (gv_next, lbl_t0_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_gi, pairs: vec![(c0, lbl_t0), (gi_next, lbl_t0_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_j, lhs: phi_j, rhs: c256 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_t0_merge, cont: lbl_t0_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_j, t: lbl_t0_body, f: lbl_t0_merge },
        Qwen3SpirvInst::OpLabel(lbl_t0_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: ptr_sv, base: var_wg_val, indexes: vec![phi_j] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: sv, ptr: ptr_sv },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u, result_id: ptr_si, base: var_wg_idx, indexes: vec![phi_j] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: si, ptr: ptr_si },
        Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: is_gt2, lhs: sv, rhs: phi_gv },
        Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: gv_next, cond: is_gt2, obj1: sv, obj2: phi_gv },
        Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: gi_next, cond: is_gt2, obj1: si, obj2: phi_gi },
        Qwen3SpirvInst::OpBranch(lbl_t0_cont),
        Qwen3SpirvInst::OpLabel(lbl_t0_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: j_next, lhs: phi_j, rhs: c1 },
        Qwen3SpirvInst::OpBranch(lbl_t0_hdr),
        Qwen3SpirvInst::OpLabel(lbl_t0_merge),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: ptr_out, base: var_out, indexes: vec![c0, c0] },
        Qwen3SpirvInst::OpStore { ptr: ptr_out, obj: phi_gi },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_argmax_f32", g.bound(), &insts)
}

/// Metadata summary for one slice in a multi-slice Borealis `NFAT` v3 bundle.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BorealisNfatSliceMeta {
    pub arch_id: u32,
    pub entry_name: String,
    pub spirv_bytes: usize,
    pub spirv_blake3: String,
}

/// Complete 10-shader Borealis `NFAT` v3 multi-slice bundle (`arch_id = 6..=15`) covering both
/// CoopMat GEMM (`8x8`, `32x32`, `Q4`) and the full Qwen3-4B-4bit GPU transformer suite.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BorealisQwen3NfatV3Bundle {
    pub schema: String,
    pub slice_count: u32,
    pub slices: Vec<BorealisNfatSliceMeta>,
    pub nfat_blake3: String,
    pub nfat_bytes: Vec<u8>,
}

const NFAT_HDR_BYTES: usize = 16;
const NFAT_REC_BYTES: usize = 64;

/// Pack all 10 Borealis SPIR-V 1.5 compute shaders (`arch_id = 6..=15`) into one deterministic
/// multi-slice `NFAT` v3 container (`b"NFAT\x03\x00\x00\x00"`), verifying round-trip extraction.
pub fn pack_borealis_qwen3_full_nfat_v3() -> Result<BorealisQwen3NfatV3Bundle, TensorKernelError> {
    let items: Vec<(u32, SpirvModuleArtifact)> = vec![
        (BOREALIS_COOPMAT_NFAT_ARCH_ID, emit_spirv15_borealis_coopmat_fp16_f32_gemm()?),
        (BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID, emit_spirv15_borealis_coopmat_32x32_fp16_f32_gemm()?),
        (BOREALIS_COOPMAT_Q4_NFAT_ARCH_ID, emit_spirv15_borealis_coopmat_q4_f32_gemm()?),
        (BOREALIS_Q4_GEMV_BF16_ARCH_ID, emit_spirv15_borealis_q4_gemv_bf16()?),
        (BOREALIS_RMSNORM_BF16_ARCH_ID, emit_spirv15_borealis_rmsnorm_bf16()?),
        (BOREALIS_QK_NORM_ROPE_KV_ARCH_ID, emit_spirv15_borealis_qk_norm_rope_kv()?),
        (BOREALIS_GQA_ATTN_DECODE_ARCH_ID, emit_spirv15_borealis_gqa_attn_decode()?),
        (BOREALIS_SWIGLU_ARCH_ID, emit_spirv15_borealis_swiglu()?),
        (BOREALIS_EMBED_Q4_ARCH_ID, emit_spirv15_borealis_embed_q4()?),
        (BOREALIS_ARGMAX_F32_ARCH_ID, emit_spirv15_borealis_argmax_f32()?),
        (BOREALIS_Q4_GEMV_UVEC4_16LANE_ARCH_ID, emit_spirv15_borealis_q4_gemv_uvec4_16lane_bf16()?),
        (BOREALIS_Q4_GEMV_UVEC4_2ROW_ARCH_ID, emit_spirv15_borealis_q4_gemv_uvec4_2row_bf16()?),
        (BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_UVEC4_ARCH_ID, emit_spirv15_borealis_q4_fused_gate_up_swiglu_uvec4_bf16()?),
        (BOREALIS_RMSNORM_VEC4_BF16_ARCH_ID, emit_spirv15_borealis_rmsnorm_vec4_bf16()?),
        (BOREALIS_Q4_GEMV_UVEC4_4ROW_ARCH_ID, emit_spirv15_borealis_q4_gemv_uvec4_4row_bf16()?),
        (BOREALIS_Q4_GEMM_PREFILL4_UVEC4_ARCH_ID, emit_spirv15_borealis_q4_gemm_prefill4_uvec4_bf16()?),
        (BOREALIS_GQA_ATTN_FLASH8_VEC4_ARCH_ID, emit_spirv15_borealis_gqa_attn_flash8_vec4()?),
        (BOREALIS_ARGMAX_VEC4_F32_ARCH_ID, emit_spirv15_borealis_argmax_vec4_f32()?),
        (BOREALIS_Q4_GEMV_UVEC4_32LANE_ARCH_ID, emit_spirv15_borealis_q4_gemv_uvec4_32lane_bf16()?),
        (BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_1ROW_UVEC4_ARCH_ID, emit_spirv15_borealis_q4_fused_gate_up_swiglu_1row_uvec4_bf16()?),
        (BOREALIS_RMSNORM_REG_VEC4_BF16_ARCH_ID, emit_spirv15_borealis_rmsnorm_reg_vec4_bf16()?),
        (BOREALIS_Q4_GEMV_UVEC4_8LANE_ARCH_ID, emit_spirv15_borealis_q4_gemv_uvec4_8lane_bf16()?),
        (BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_UVEC4_ARCH_ID, emit_spirv15_borealis_q4_fused_gate_up_swiglu_8lane_uvec4_bf16()?),
        (BOREALIS_Q4_GEMV_UVEC4_8LANE_2ROW_ARCH_ID, emit_spirv15_borealis_q4_gemv_uvec4_8lane_2row_bf16()?),
        (BOREALIS_MOE_Q4_GEMV_UVEC4_BF16_ARCH_ID, compile_borealis_moe_q4_gemv_uvec4_bf16()?),
        (BOREALIS_MOE_TOPK_ROUTER_F32_ARCH_ID, compile_borealis_moe_topk_router_f32()?),
        (BOREALIS_ROPE_KV_NONORM_D128_ARCH_ID, compile_borealis_rope_kv_nonorm_d128()?),
        (BOREALIS_GQA_ATTN_FLASH8_D64_ARCH_ID, compile_borealis_gqa_flash8_d64()?),
        (BOREALIS_RMSNORM_REG_VEC4_4096_ARCH_ID, compile_borealis_rmsnorm_reg_vec4_4096_bf16()?),
        (BOREALIS_Q2_GEMV_UVEC4_BF16_ARCH_ID, compile_borealis_q2_gemv_uvec4_bf16()?),
        (BOREALIS_TERNARY158_GEMV_UVEC4_BF16_ARCH_ID, compile_borealis_ternary158_gemv_uvec4_bf16()?),
        (BOREALIS_KV_QUANT_Q4_WRITE_ARCH_ID, compile_borealis_kv_quant_q4_write()?),
        (BOREALIS_GQA_ATTN_FLASH8_Q4KV_D128_ARCH_ID, compile_borealis_gqa_attn_flash8_q4kv_d128()?),
        (BOREALIS_SPEC_VERIFY_ARGMAX_BATCH4_F32_ARCH_ID, compile_borealis_spec_verify_argmax_batch4_f32()?),
        (BOREALIS_Q8_GEMV_BF16_ARCH_ID, compile_borealis_q8_gemv_bf16()?),
        (BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_ARCH_ID, compile_borealis_moe_fused_gate_up_swiglu_q4_uvec4_bf16()?),
        (BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_ARCH_ID, compile_borealis_moe_fused_down_reduce_q4_uvec4_bf16()?),
        (BOREALIS_Q4_GEMM_BATCH_UVEC4_BF16_ARCH_ID, compile_borealis_q4_gemm_batch_uvec4_bf16()?),
        (BOREALIS_RMSNORM_BATCH_VEC4_BF16_ARCH_ID, compile_borealis_rmsnorm_batch_vec4_bf16()?),
        (BOREALIS_GQA_ATTN_FLASH8_Q4KV_BATCH_D128_ARCH_ID, compile_borealis_gqa_attn_flash8_q4kv_batch_d128()?),
        (BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q2_ARCH_ID, compile_borealis_moe_fused_gate_up_swiglu_q2_uvec4_bf16()?),
        (BOREALIS_MOE_FUSED_DOWN_REDUCE_Q2_ARCH_ID, compile_borealis_moe_fused_down_reduce_q2_uvec4_bf16()?),
        (BOREALIS_Q4_GEMM_BATCH16_UVEC4_BF16_ARCH_ID, compile_borealis_q4_gemm_batch16_uvec4_bf16()?),
        (BOREALIS_BF16_GEMV_VEC4_ARCH_ID, compile_borealis_bf16_gemv_vec4()?),
        (BOREALIS_MLA_QK_ROPE_D192_KV_PACK_ARCH_ID, compile_borealis_mla_qk_rope_d192_kv_pack()?),
        (BOREALIS_MLA_ATTN_FLASH8_D192_V128_ARCH_ID, compile_borealis_mla_attn_flash8_d192_v128()?),
        (BOREALIS_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128_ARCH_ID, compile_borealis_mla_attn_flash8_q4kv_batch_d192_v128()?),
        (BOREALIS_COOPMAT_Q4_GEMM_BATCH16_ARCH_ID, emit_spirv15_borealis_coopmat_q4_gemm_batch16_f32()?),
    ];

    let count = items.len();
    let dir_end = NFAT_HDR_BYTES + count * NFAT_REC_BYTES;
    let mut cursor = dir_end.div_ceil(16) * 16;
    let mut offsets = Vec::with_capacity(count);
    for (_, art) in &items {
        offsets.push(cursor);
        cursor = (cursor + art.binary_bytes.len()).div_ceil(16) * 16;
    }
    // Trim trailing padding after final slice so final slice ends cleanly at EOF
    let total_len = offsets[count - 1] + items[count - 1].1.binary_bytes.len();
    let mut nfat = vec![0u8; total_len];
    nfat[0..8].copy_from_slice(&BOREALIS_COOPMAT_NFAT_V3_MAGIC);
    nfat[8..12].copy_from_slice(&(count as u32).to_le_bytes());

    let mut metas = Vec::with_capacity(count);
    for (idx, (arch_id, art)) in items.iter().enumerate() {
        let rec = NFAT_HDR_BYTES + idx * NFAT_REC_BYTES;
        let off = offsets[idx];
        let len = art.binary_bytes.len();
        let b3 = *blake3::hash(&art.binary_bytes).as_bytes();
        nfat[rec..rec + 4].copy_from_slice(&arch_id.to_le_bytes());
        nfat[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        nfat[rec + 16..rec + 24].copy_from_slice(&(len as u64).to_le_bytes());
        nfat[rec + 32..rec + 64].copy_from_slice(&b3);
        nfat[off..off + len].copy_from_slice(&art.binary_bytes);

        let extracted = unpack_multi_nfat_v3_slice(&nfat, *arch_id, Some(b3))?;
        if extracted != art.binary_bytes {
            return Err(TensorKernelError::SpirvValidation(
                "multi-slice NFAT v3 round-trip mismatch".into(),
            ));
        }
        metas.push(BorealisNfatSliceMeta {
            arch_id: *arch_id,
            entry_name: art.entry_name.clone(),
            spirv_bytes: len,
            spirv_blake3: blake3::Hash::from_bytes(b3).to_hex().to_string(),
        });
    }

    let nfat_blake3 = blake3::hash(&nfat).to_hex().to_string();
    Ok(BorealisQwen3NfatV3Bundle {
        schema: "noble-borealis-qwen3-nfat/v3".to_string(),
        slice_count: count as u32,
        slices: metas,
        nfat_blake3,
        nfat_bytes: nfat,
    })
}

/// Fail-closed extractor for a specific `arch_id` slice inside a single- or multi-slice `NFAT` v3.
pub fn unpack_multi_nfat_v3_slice(
    nfat_bytes: &[u8],
    target_arch_id: u32,
    expected_spirv_blake3: Option<[u8; 32]>,
) -> Result<Vec<u8>, TensorKernelError> {
    if nfat_bytes.len() < NFAT_HDR_BYTES || nfat_bytes[0..8] != BOREALIS_COOPMAT_NFAT_V3_MAGIC {
        return Err(TensorKernelError::SpirvValidation("NFAT v3 bad magic or truncated header".into()));
    }
    let slice_count = u32::from_le_bytes([nfat_bytes[8], nfat_bytes[9], nfat_bytes[10], nfat_bytes[11]]) as usize;
    if slice_count == 0 || nfat_bytes[12..16] != [0, 0, 0, 0] {
        return Err(TensorKernelError::SpirvValidation("NFAT v3 invalid slice_count".into()));
    }
    let dir_end = NFAT_HDR_BYTES + slice_count * NFAT_REC_BYTES;
    if nfat_bytes.len() < dir_end {
        return Err(TensorKernelError::SpirvValidation("NFAT v3 truncated directory".into()));
    }
    for i in 0..slice_count {
        let rec = NFAT_HDR_BYTES + i * NFAT_REC_BYTES;
        let arch_id = u32::from_le_bytes([nfat_bytes[rec], nfat_bytes[rec + 1], nfat_bytes[rec + 2], nfat_bytes[rec + 3]]);
        if arch_id != target_arch_id {
            continue;
        }
        if nfat_bytes[rec + 4..rec + 8] != [0, 0, 0, 0] || nfat_bytes[rec + 24..rec + 32] != [0u8; 8] {
            return Err(TensorKernelError::SpirvValidation("NFAT v3 non-zero reserved record bytes".into()));
        }
        let off = usize::try_from(u64::from_le_bytes([
            nfat_bytes[rec + 8], nfat_bytes[rec + 9], nfat_bytes[rec + 10], nfat_bytes[rec + 11],
            nfat_bytes[rec + 12], nfat_bytes[rec + 13], nfat_bytes[rec + 14], nfat_bytes[rec + 15],
        ])).map_err(|_| TensorKernelError::SpirvValidation("NFAT v3 offset overflow".into()))?;
        let len = usize::try_from(u64::from_le_bytes([
            nfat_bytes[rec + 16], nfat_bytes[rec + 17], nfat_bytes[rec + 18], nfat_bytes[rec + 19],
            nfat_bytes[rec + 20], nfat_bytes[rec + 21], nfat_bytes[rec + 22], nfat_bytes[rec + 23],
        ])).map_err(|_| TensorKernelError::SpirvValidation("NFAT v3 len overflow".into()))?;
        let end = off.checked_add(len).ok_or_else(|| TensorKernelError::SpirvValidation("NFAT v3 extent overflow".into()))?;
        if off < dir_end || !off.is_multiple_of(16) || end > nfat_bytes.len() {
            return Err(TensorKernelError::SpirvValidation("NFAT v3 slice bounds invalid".into()));
        }
        let payload = &nfat_bytes[off..end];
        let computed = *blake3::hash(payload).as_bytes();
        if computed != nfat_bytes[rec + 32..rec + 64] {
            return Err(TensorKernelError::SpirvValidation("NFAT v3 slice BLAKE3 mismatch".into()));
        }
        if let Some(pin) = expected_spirv_blake3 {
            if computed != pin {
                return Err(TensorKernelError::SpirvValidation("NFAT v3 pin mismatch".into()));
            }
        }
        validate_general_spirv15_binary(payload)?;
        return Ok(payload.to_vec());
    }
    Err(TensorKernelError::SpirvValidation(format!(
        "NFAT v3 arch_id {target_arch_id} not found"
    )))
}
