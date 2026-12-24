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
    emit_spirv15_borealis_coopmat_bf16_gemm_batch16_f32,
    emit_spirv15_borealis_coopmat_q4_f32_gemm,
    emit_spirv15_borealis_coopmat_q4_gemm_b16_64x16_f32,
    emit_spirv15_borealis_coopmat_q4_gemm_batch16_f32, BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID,
    BOREALIS_COOPMAT_NFAT_ARCH_ID, BOREALIS_COOPMAT_NFAT_V3_MAGIC,
    BOREALIS_COOPMAT_Q4_GEMM_B16_64X16_ARCH_ID, BOREALIS_COOPMAT_Q4_GEMM_BATCH16_ARCH_ID,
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
    compile_borealis_bf16_gemv_vec4, compile_borealis_gqa_attn_flash8_q4kv_score_d128,
    compile_borealis_k_norm_rope_q4_write_fused, compile_borealis_kv_q4_promote_slot,
    compile_borealis_mla_attn_flash8_d192_v128,
    compile_borealis_mla_attn_flash8_q4kv_batch_d192_v128,
    compile_borealis_mla_kv_norm_rope_latent_write, compile_borealis_mla_latent_attn_flash8_d576,
    compile_borealis_mla_q_absorb_rope_d576, compile_borealis_mla_qk_rope_d192_kv_pack,
    compile_borealis_mla_v_absorb_2row_bf16, compile_borealis_mla_v_absorb_bf16,
    compile_borealis_moe_batched_down_reduce_q4_uvec4_bf16,
    compile_borealis_moe_batched_gate_up_swiglu_q4_uvec4_bf16,
    compile_borealis_moe_fused_down_reduce_q4_16lane_uvec4_bf16,
    compile_borealis_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16,
    compile_borealis_q4_fused_gate_up_swiglu_8lane_2row_uvec4_bf16,
    compile_borealis_residual_rmsnorm_vec4_bf16, compile_borealis_rmsnorm_reg_vec4_2048_bf16,
    BOREALIS_BF16_GEMV_VEC4_ARCH_ID, BOREALIS_GQA_ATTN_FLASH8_Q4KV_SCORE_D128_ARCH_ID,
    BOREALIS_K_NORM_ROPE_Q4_WRITE_FUSED_ARCH_ID, BOREALIS_KV_Q4_PROMOTE_SLOT_ARCH_ID,
    BOREALIS_MLA_ATTN_FLASH8_D192_V128_ARCH_ID,
    BOREALIS_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128_ARCH_ID,
    BOREALIS_MLA_KV_NORM_ROPE_LATENT_WRITE_ARCH_ID, BOREALIS_MLA_LATENT_ATTN_FLASH8_D576_ARCH_ID,
    BOREALIS_MLA_QK_ROPE_D192_KV_PACK_ARCH_ID, BOREALIS_MLA_Q_ABSORB_ROPE_D576_ARCH_ID,
    BOREALIS_MLA_V_ABSORB_2ROW_BF16_ARCH_ID, BOREALIS_MLA_V_ABSORB_BF16_ARCH_ID,
    BOREALIS_MOE_BATCHED_DOWN_REDUCE_Q4_ARCH_ID, BOREALIS_MOE_BATCHED_GATE_UP_SWIGLU_Q4_ARCH_ID,
    BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_16LANE_ARCH_ID,
    BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_2ROW_ARCH_ID,
    BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_2ROW_UVEC4_ARCH_ID,
    BOREALIS_RESIDUAL_RMSNORM_VEC4_BF16_ARCH_ID, BOREALIS_RMSNORM_REG_VEC4_2048_ARCH_ID,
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
pub(crate) const GLSL_LOG: u32 = 28;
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

/// Emit `arch_id = 9`: Single-source `.nssa.gpu` 32-lane MLX Affine Q4 GEMV (`gs=64`, BF16).
pub fn emit_spirv15_borealis_q4_gemv_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(9)
}

/// Emit `arch_id = 10`: Single-source `.nssa.gpu` scalar BF16 RMSNorm (`LocalSize = (256, 1, 1)`).
pub fn emit_spirv15_borealis_rmsnorm_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(10)
}

/// Emit `arch_id = 11`: Single-source `.nssa.gpu` fused QK-Norm + NeoX RoPE + KV-cache write.
pub fn emit_spirv15_borealis_qk_norm_rope_kv() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(11)
}

/// Emit `arch_id = 12`: Single-source `.nssa.gpu` GQA decode attention (`head_dim = 128`).
pub fn emit_spirv15_borealis_gqa_attn_decode() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(12)
}

/// Emit `arch_id = 13`: Single-source `.nssa.gpu` fused SwiGLU (`silu(gate) * up`).
pub fn emit_spirv15_borealis_swiglu() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(13)
}

/// Emit `arch_id = 14`: Single-source `.nssa.gpu` Q4 token embedding dequantization.
pub fn emit_spirv15_borealis_embed_q4() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(14)
}

/// Emit `arch_id = 15`: Single-source `.nssa.gpu` scalar F32 argmax (`LocalSize = (256, 1, 1)`).
pub fn emit_spirv15_borealis_argmax_f32() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(15)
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
        (BOREALIS_MLA_KV_NORM_ROPE_LATENT_WRITE_ARCH_ID, compile_borealis_mla_kv_norm_rope_latent_write()?),
        (BOREALIS_MLA_Q_ABSORB_ROPE_D576_ARCH_ID, compile_borealis_mla_q_absorb_rope_d576()?),
        (BOREALIS_MLA_LATENT_ATTN_FLASH8_D576_ARCH_ID, compile_borealis_mla_latent_attn_flash8_d576()?),
        (BOREALIS_MLA_V_ABSORB_BF16_ARCH_ID, compile_borealis_mla_v_absorb_bf16()?),
        (BOREALIS_RESIDUAL_RMSNORM_VEC4_BF16_ARCH_ID, compile_borealis_residual_rmsnorm_vec4_bf16()?),
        (BOREALIS_K_NORM_ROPE_Q4_WRITE_FUSED_ARCH_ID, compile_borealis_k_norm_rope_q4_write_fused()?),
        (BOREALIS_KV_Q4_PROMOTE_SLOT_ARCH_ID, compile_borealis_kv_q4_promote_slot()?),
        (BOREALIS_GQA_ATTN_FLASH8_Q4KV_SCORE_D128_ARCH_ID, compile_borealis_gqa_attn_flash8_q4kv_score_d128()?),
        (BOREALIS_MOE_BATCHED_GATE_UP_SWIGLU_Q4_ARCH_ID, compile_borealis_moe_batched_gate_up_swiglu_q4_uvec4_bf16()?),
        (BOREALIS_MOE_BATCHED_DOWN_REDUCE_Q4_ARCH_ID, compile_borealis_moe_batched_down_reduce_q4_uvec4_bf16()?),
        (BOREALIS_RMSNORM_REG_VEC4_2048_ARCH_ID, compile_borealis_rmsnorm_reg_vec4_2048_bf16()?),
        (BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_2ROW_ARCH_ID, compile_borealis_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16()?),
        (BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_16LANE_ARCH_ID, compile_borealis_moe_fused_down_reduce_q4_16lane_uvec4_bf16()?),
        (BOREALIS_MLA_V_ABSORB_2ROW_BF16_ARCH_ID, compile_borealis_mla_v_absorb_2row_bf16()?),
        (BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_2ROW_UVEC4_ARCH_ID, compile_borealis_q4_fused_gate_up_swiglu_8lane_2row_uvec4_bf16()?),
        (BOREALIS_COOPMAT_Q4_GEMM_B16_64X16_ARCH_ID, emit_spirv15_borealis_coopmat_q4_gemm_b16_64x16_f32()?),
        (70u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(70)?),
        (71u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(71)?),
        (72u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(72)?),
        (73u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(73)?),
        (74u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(74)?),
        (75u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(75)?),
        (76u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(76)?),
        (77u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(77)?),
        (78u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(78)?),
        (79u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(79)?),
        (80u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(80)?),
        (81u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(81)?),
        (82u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(82)?),
        (83u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(83)?),
        (84u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(84)?),
        (85u32, crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(85)?),
        (86u32, emit_spirv15_borealis_coopmat_bf16_gemm_batch16_f32()?),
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
