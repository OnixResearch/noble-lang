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
    emit_spirv15_borealis_coopmat_32x32_fp16_f32_gemm,
    emit_spirv15_borealis_coopmat_bf16_gemm_batch16_f32,
    emit_spirv15_borealis_coopmat_fp16_f32_gemm, emit_spirv15_borealis_coopmat_q4_f32_gemm,
    emit_spirv15_borealis_coopmat_q4_gemm_b16_64x16_f32,
    emit_spirv15_borealis_coopmat_q4_gemm_batch16_f32, BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID,
    BOREALIS_COOPMAT_NFAT_ARCH_ID, BOREALIS_COOPMAT_NFAT_V3_MAGIC,
    BOREALIS_COOPMAT_Q4_GEMM_B16_64X16_ARCH_ID, BOREALIS_COOPMAT_Q4_GEMM_BATCH16_ARCH_ID,
    BOREALIS_COOPMAT_Q4_NFAT_ARCH_ID,
};
use crate::spirv_qwen3_superopt::{
    emit_spirv15_borealis_q4_fused_gate_up_swiglu_uvec4_bf16,
    emit_spirv15_borealis_q4_gemm_prefill4_uvec4_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_16lane_bf16, emit_spirv15_borealis_q4_gemv_uvec4_2row_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_4row_bf16, emit_spirv15_borealis_rmsnorm_vec4_bf16,
    BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_UVEC4_ARCH_ID, BOREALIS_Q4_GEMM_PREFILL4_UVEC4_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_16LANE_ARCH_ID, BOREALIS_Q4_GEMV_UVEC4_2ROW_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_4ROW_ARCH_ID, BOREALIS_RMSNORM_VEC4_BF16_ARCH_ID,
};
use crate::spirv_qwen3_superopt_v2::{
    emit_spirv15_borealis_argmax_vec4_f32, emit_spirv15_borealis_gqa_attn_flash8_vec4,
    emit_spirv15_borealis_q4_fused_gate_up_swiglu_1row_uvec4_bf16,
    emit_spirv15_borealis_q4_fused_gate_up_swiglu_8lane_uvec4_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_32lane_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_8lane_2row_bf16,
    emit_spirv15_borealis_q4_gemv_uvec4_8lane_bf16, emit_spirv15_borealis_rmsnorm_reg_vec4_bf16,
    BOREALIS_ARGMAX_VEC4_F32_ARCH_ID, BOREALIS_GQA_ATTN_FLASH8_VEC4_ARCH_ID,
    BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_1ROW_UVEC4_ARCH_ID,
    BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_UVEC4_ARCH_ID, BOREALIS_Q4_GEMV_UVEC4_32LANE_ARCH_ID,
    BOREALIS_Q4_GEMV_UVEC4_8LANE_2ROW_ARCH_ID, BOREALIS_Q4_GEMV_UVEC4_8LANE_ARCH_ID,
    BOREALIS_RMSNORM_REG_VEC4_BF16_ARCH_ID,
};
use crate::tensor_kernels::{
    ResidualAssumption, SpirvModuleArtifact, TensorKernelError, SPIRV_MAGIC_NUMBER,
    SPIRV_VERSION_1_5,
};
use crate::tensor_spirv_compiler::{
    compile_borealis_gqa_flash8_d64, compile_borealis_moe_q4_gemv_uvec4_bf16,
    compile_borealis_moe_topk_router_f32, compile_borealis_rmsnorm_reg_vec4_4096_bf16,
    compile_borealis_rope_kv_nonorm_d128, BOREALIS_GQA_ATTN_FLASH8_D64_ARCH_ID,
    BOREALIS_MOE_Q4_GEMV_UVEC4_BF16_ARCH_ID, BOREALIS_MOE_TOPK_ROUTER_F32_ARCH_ID,
    BOREALIS_RMSNORM_REG_VEC4_4096_ARCH_ID, BOREALIS_ROPE_KV_NONORM_D128_ARCH_ID,
};
use crate::tensor_spirv_v6_ext::{
    compile_borealis_gqa_attn_flash8_q4kv_d128, compile_borealis_kv_quant_q4_write,
    compile_borealis_q2_gemv_uvec4_bf16, compile_borealis_q8_gemv_bf16,
    compile_borealis_spec_verify_argmax_batch4_f32, compile_borealis_ternary158_gemv_uvec4_bf16,
    BOREALIS_GQA_ATTN_FLASH8_Q4KV_D128_ARCH_ID, BOREALIS_KV_QUANT_Q4_WRITE_ARCH_ID,
    BOREALIS_Q2_GEMV_UVEC4_BF16_ARCH_ID, BOREALIS_Q8_GEMV_BF16_ARCH_ID,
    BOREALIS_SPEC_VERIFY_ARGMAX_BATCH4_F32_ARCH_ID, BOREALIS_TERNARY158_GEMV_UVEC4_BF16_ARCH_ID,
};
use crate::tensor_spirv_v7_100x::{
    compile_borealis_gqa_attn_flash8_q4kv_batch_d128,
    compile_borealis_moe_fused_down_reduce_q2_uvec4_bf16,
    compile_borealis_moe_fused_down_reduce_q4_uvec4_bf16,
    compile_borealis_moe_fused_gate_up_swiglu_q2_uvec4_bf16,
    compile_borealis_moe_fused_gate_up_swiglu_q4_uvec4_bf16,
    compile_borealis_q4_gemm_batch16_uvec4_bf16, compile_borealis_q4_gemm_batch_uvec4_bf16,
    compile_borealis_rmsnorm_batch_vec4_bf16, BOREALIS_GQA_ATTN_FLASH8_Q4KV_BATCH_D128_ARCH_ID,
    BOREALIS_MOE_FUSED_DOWN_REDUCE_Q2_ARCH_ID, BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_ARCH_ID,
    BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q2_ARCH_ID, BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_ARCH_ID,
    BOREALIS_Q4_GEMM_BATCH16_UVEC4_BF16_ARCH_ID, BOREALIS_Q4_GEMM_BATCH_UVEC4_BF16_ARCH_ID,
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
    BOREALIS_KV_Q4_PROMOTE_SLOT_ARCH_ID, BOREALIS_K_NORM_ROPE_Q4_WRITE_FUSED_ARCH_ID,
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
pub(crate) const OP_FCONVERT: u16 = 115;
pub(crate) const OP_BITCAST: u16 = 124;
pub(crate) const OP_FNEGATE: u16 = 127;
pub(crate) const OP_IADD: u16 = 128;
pub(crate) const OP_FADD: u16 = 129;
pub(crate) const OP_ISUB: u16 = 130;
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
pub(crate) const OP_BIT_FIELD_UEXTRACT: u16 = 203;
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
pub(crate) const CAP_FLOAT16: u32 = 9;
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
    OpExtInstImport {
        result_id: u32,
        name: String,
    },
    OpMemoryModel {
        addressing: u32,
        memory: u32,
    },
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
    OpTypeInt {
        result_id: u32,
        width: u32,
        signedness: u32,
    },
    OpTypeFloat {
        result_id: u32,
        width: u32,
    },
    OpTypeVector {
        result_id: u32,
        component: u32,
        count: u32,
    },
    OpTypeArray {
        result_id: u32,
        element: u32,
        length_id: u32,
    },
    OpTypeRuntimeArray {
        result_id: u32,
        element: u32,
    },
    OpTypeStruct {
        result_id: u32,
        members: Vec<u32>,
    },
    OpTypePointer {
        result_id: u32,
        storage_class: u32,
        pointee: u32,
    },
    OpTypeFunction {
        result_id: u32,
        ret: u32,
        params: Vec<u32>,
    },
    OpConstant {
        result_type: u32,
        result_id: u32,
        word: u32,
    },
    OpVariable {
        result_type: u32,
        result_id: u32,
        storage_class: u32,
    },
    OpFunction {
        result_type: u32,
        result_id: u32,
        control: u32,
        fn_type: u32,
    },
    OpLabel(u32),
    OpBranch(u32),
    OpLoopMerge {
        merge: u32,
        cont: u32,
        control: u32,
    },
    OpSelectionMerge {
        merge: u32,
        control: u32,
    },
    OpBranchConditional {
        cond: u32,
        t: u32,
        f: u32,
    },
    OpPhi {
        result_type: u32,
        result_id: u32,
        pairs: Vec<(u32, u32)>,
    },
    OpAccessChain {
        result_type: u32,
        result_id: u32,
        base: u32,
        indexes: Vec<u32>,
    },
    OpLoad {
        result_type: u32,
        result_id: u32,
        ptr: u32,
    },
    OpStore {
        ptr: u32,
        obj: u32,
    },
    OpCompositeConstruct {
        result_type: u32,
        result_id: u32,
        constituents: Vec<u32>,
    },
    OpCompositeExtract {
        result_type: u32,
        result_id: u32,
        composite: u32,
        index: u32,
    },
    OpConvertFToU {
        result_type: u32,
        result_id: u32,
        val: u32,
    },
    OpConvertUToF {
        result_type: u32,
        result_id: u32,
        val: u32,
    },
    OpFConvert {
        result_type: u32,
        result_id: u32,
        val: u32,
    },
    OpBitcast {
        result_type: u32,
        result_id: u32,
        val: u32,
    },
    OpBitFieldUExtract {
        result_type: u32,
        result_id: u32,
        base: u32,
        offset: u32,
        count: u32,
    },
    OpFNegate {
        result_type: u32,
        result_id: u32,
        val: u32,
    },
    OpBinary {
        opcode: u16,
        result_type: u32,
        result_id: u32,
        lhs: u32,
        rhs: u32,
    },
    OpSelect {
        result_type: u32,
        result_id: u32,
        cond: u32,
        obj1: u32,
        obj2: u32,
    },
    OpExtInst {
        result_type: u32,
        result_id: u32,
        ext_set: u32,
        inst: u32,
        operands: Vec<u32>,
    },
    OpControlBarrier {
        exec_scope: u32,
        mem_scope: u32,
        semantics: u32,
    },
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
            } => push_words(
                out,
                OP_TYPE_POINTER,
                &[*result_id, *storage_class, *pointee],
            ),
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
            } => push_words(
                out,
                OP_VARIABLE,
                &[*result_type, *result_id, *storage_class],
            ),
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
            Self::OpFConvert {
                result_type,
                result_id,
                val,
            } => push_words(out, OP_FCONVERT, &[*result_type, *result_id, *val]),
            Self::OpBitcast {
                result_type,
                result_id,
                val,
            } => push_words(out, OP_BITCAST, &[*result_type, *result_id, *val]),
            Self::OpBitFieldUExtract {
                result_type,
                result_id,
                base,
                offset,
                count,
            } => push_words(
                out,
                OP_BIT_FIELD_UEXTRACT,
                &[*result_type, *result_id, *base, *offset, *count],
            ),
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
            } => push_words(
                out,
                OP_CONTROL_BARRIER,
                &[*exec_scope, *mem_scope, *semantics],
            ),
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
            | OP_CONVERT_F_TO_U
            | OP_CONVERT_U_TO_F
            | OP_FCONVERT
            | OP_BITCAST
            | OP_BIT_FIELD_UEXTRACT
            | OP_FNEGATE
            | OP_IADD
            | OP_FADD
            | OP_ISUB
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
        (
            BOREALIS_COOPMAT_NFAT_ARCH_ID,
            emit_spirv15_borealis_coopmat_fp16_f32_gemm()?,
        ),
        (
            BOREALIS_COOPMAT_32X32_NFAT_ARCH_ID,
            emit_spirv15_borealis_coopmat_32x32_fp16_f32_gemm()?,
        ),
        (
            BOREALIS_COOPMAT_Q4_NFAT_ARCH_ID,
            emit_spirv15_borealis_coopmat_q4_f32_gemm()?,
        ),
        (
            BOREALIS_Q4_GEMV_BF16_ARCH_ID,
            emit_spirv15_borealis_q4_gemv_bf16()?,
        ),
        (
            BOREALIS_RMSNORM_BF16_ARCH_ID,
            emit_spirv15_borealis_rmsnorm_bf16()?,
        ),
        (
            BOREALIS_QK_NORM_ROPE_KV_ARCH_ID,
            emit_spirv15_borealis_qk_norm_rope_kv()?,
        ),
        (
            BOREALIS_GQA_ATTN_DECODE_ARCH_ID,
            emit_spirv15_borealis_gqa_attn_decode()?,
        ),
        (BOREALIS_SWIGLU_ARCH_ID, emit_spirv15_borealis_swiglu()?),
        (BOREALIS_EMBED_Q4_ARCH_ID, emit_spirv15_borealis_embed_q4()?),
        (
            BOREALIS_ARGMAX_F32_ARCH_ID,
            emit_spirv15_borealis_argmax_f32()?,
        ),
        (
            BOREALIS_Q4_GEMV_UVEC4_16LANE_ARCH_ID,
            emit_spirv15_borealis_q4_gemv_uvec4_16lane_bf16()?,
        ),
        (
            BOREALIS_Q4_GEMV_UVEC4_2ROW_ARCH_ID,
            emit_spirv15_borealis_q4_gemv_uvec4_2row_bf16()?,
        ),
        (
            BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_UVEC4_ARCH_ID,
            emit_spirv15_borealis_q4_fused_gate_up_swiglu_uvec4_bf16()?,
        ),
        (
            BOREALIS_RMSNORM_VEC4_BF16_ARCH_ID,
            emit_spirv15_borealis_rmsnorm_vec4_bf16()?,
        ),
        (
            BOREALIS_Q4_GEMV_UVEC4_4ROW_ARCH_ID,
            emit_spirv15_borealis_q4_gemv_uvec4_4row_bf16()?,
        ),
        (
            BOREALIS_Q4_GEMM_PREFILL4_UVEC4_ARCH_ID,
            emit_spirv15_borealis_q4_gemm_prefill4_uvec4_bf16()?,
        ),
        (
            BOREALIS_GQA_ATTN_FLASH8_VEC4_ARCH_ID,
            emit_spirv15_borealis_gqa_attn_flash8_vec4()?,
        ),
        (
            BOREALIS_ARGMAX_VEC4_F32_ARCH_ID,
            emit_spirv15_borealis_argmax_vec4_f32()?,
        ),
        (
            BOREALIS_Q4_GEMV_UVEC4_32LANE_ARCH_ID,
            emit_spirv15_borealis_q4_gemv_uvec4_32lane_bf16()?,
        ),
        (
            BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_1ROW_UVEC4_ARCH_ID,
            emit_spirv15_borealis_q4_fused_gate_up_swiglu_1row_uvec4_bf16()?,
        ),
        (
            BOREALIS_RMSNORM_REG_VEC4_BF16_ARCH_ID,
            emit_spirv15_borealis_rmsnorm_reg_vec4_bf16()?,
        ),
        (
            BOREALIS_Q4_GEMV_UVEC4_8LANE_ARCH_ID,
            emit_spirv15_borealis_q4_gemv_uvec4_8lane_bf16()?,
        ),
        (
            BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_UVEC4_ARCH_ID,
            emit_spirv15_borealis_q4_fused_gate_up_swiglu_8lane_uvec4_bf16()?,
        ),
        (
            BOREALIS_Q4_GEMV_UVEC4_8LANE_2ROW_ARCH_ID,
            emit_spirv15_borealis_q4_gemv_uvec4_8lane_2row_bf16()?,
        ),
        (
            BOREALIS_MOE_Q4_GEMV_UVEC4_BF16_ARCH_ID,
            compile_borealis_moe_q4_gemv_uvec4_bf16()?,
        ),
        (
            BOREALIS_MOE_TOPK_ROUTER_F32_ARCH_ID,
            compile_borealis_moe_topk_router_f32()?,
        ),
        (
            BOREALIS_ROPE_KV_NONORM_D128_ARCH_ID,
            compile_borealis_rope_kv_nonorm_d128()?,
        ),
        (
            BOREALIS_GQA_ATTN_FLASH8_D64_ARCH_ID,
            compile_borealis_gqa_flash8_d64()?,
        ),
        (
            BOREALIS_RMSNORM_REG_VEC4_4096_ARCH_ID,
            compile_borealis_rmsnorm_reg_vec4_4096_bf16()?,
        ),
        (
            BOREALIS_Q2_GEMV_UVEC4_BF16_ARCH_ID,
            compile_borealis_q2_gemv_uvec4_bf16()?,
        ),
        (
            BOREALIS_TERNARY158_GEMV_UVEC4_BF16_ARCH_ID,
            compile_borealis_ternary158_gemv_uvec4_bf16()?,
        ),
        (
            BOREALIS_KV_QUANT_Q4_WRITE_ARCH_ID,
            compile_borealis_kv_quant_q4_write()?,
        ),
        (
            BOREALIS_GQA_ATTN_FLASH8_Q4KV_D128_ARCH_ID,
            compile_borealis_gqa_attn_flash8_q4kv_d128()?,
        ),
        (
            BOREALIS_SPEC_VERIFY_ARGMAX_BATCH4_F32_ARCH_ID,
            compile_borealis_spec_verify_argmax_batch4_f32()?,
        ),
        (
            BOREALIS_Q8_GEMV_BF16_ARCH_ID,
            compile_borealis_q8_gemv_bf16()?,
        ),
        (
            BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_ARCH_ID,
            compile_borealis_moe_fused_gate_up_swiglu_q4_uvec4_bf16()?,
        ),
        (
            BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_ARCH_ID,
            compile_borealis_moe_fused_down_reduce_q4_uvec4_bf16()?,
        ),
        (
            BOREALIS_Q4_GEMM_BATCH_UVEC4_BF16_ARCH_ID,
            compile_borealis_q4_gemm_batch_uvec4_bf16()?,
        ),
        (
            BOREALIS_RMSNORM_BATCH_VEC4_BF16_ARCH_ID,
            compile_borealis_rmsnorm_batch_vec4_bf16()?,
        ),
        (
            BOREALIS_GQA_ATTN_FLASH8_Q4KV_BATCH_D128_ARCH_ID,
            compile_borealis_gqa_attn_flash8_q4kv_batch_d128()?,
        ),
        (
            BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q2_ARCH_ID,
            compile_borealis_moe_fused_gate_up_swiglu_q2_uvec4_bf16()?,
        ),
        (
            BOREALIS_MOE_FUSED_DOWN_REDUCE_Q2_ARCH_ID,
            compile_borealis_moe_fused_down_reduce_q2_uvec4_bf16()?,
        ),
        (
            BOREALIS_Q4_GEMM_BATCH16_UVEC4_BF16_ARCH_ID,
            compile_borealis_q4_gemm_batch16_uvec4_bf16()?,
        ),
        (
            BOREALIS_BF16_GEMV_VEC4_ARCH_ID,
            compile_borealis_bf16_gemv_vec4()?,
        ),
        (
            BOREALIS_MLA_QK_ROPE_D192_KV_PACK_ARCH_ID,
            compile_borealis_mla_qk_rope_d192_kv_pack()?,
        ),
        (
            BOREALIS_MLA_ATTN_FLASH8_D192_V128_ARCH_ID,
            compile_borealis_mla_attn_flash8_d192_v128()?,
        ),
        (
            BOREALIS_MLA_ATTN_FLASH8_Q4KV_BATCH_D192_V128_ARCH_ID,
            compile_borealis_mla_attn_flash8_q4kv_batch_d192_v128()?,
        ),
        (
            BOREALIS_COOPMAT_Q4_GEMM_BATCH16_ARCH_ID,
            emit_spirv15_borealis_coopmat_q4_gemm_batch16_f32()?,
        ),
        (
            BOREALIS_MLA_KV_NORM_ROPE_LATENT_WRITE_ARCH_ID,
            compile_borealis_mla_kv_norm_rope_latent_write()?,
        ),
        (
            BOREALIS_MLA_Q_ABSORB_ROPE_D576_ARCH_ID,
            compile_borealis_mla_q_absorb_rope_d576()?,
        ),
        (
            BOREALIS_MLA_LATENT_ATTN_FLASH8_D576_ARCH_ID,
            compile_borealis_mla_latent_attn_flash8_d576()?,
        ),
        (
            BOREALIS_MLA_V_ABSORB_BF16_ARCH_ID,
            compile_borealis_mla_v_absorb_bf16()?,
        ),
        (
            BOREALIS_RESIDUAL_RMSNORM_VEC4_BF16_ARCH_ID,
            compile_borealis_residual_rmsnorm_vec4_bf16()?,
        ),
        (
            BOREALIS_K_NORM_ROPE_Q4_WRITE_FUSED_ARCH_ID,
            compile_borealis_k_norm_rope_q4_write_fused()?,
        ),
        (
            BOREALIS_KV_Q4_PROMOTE_SLOT_ARCH_ID,
            compile_borealis_kv_q4_promote_slot()?,
        ),
        (
            BOREALIS_GQA_ATTN_FLASH8_Q4KV_SCORE_D128_ARCH_ID,
            compile_borealis_gqa_attn_flash8_q4kv_score_d128()?,
        ),
        (
            BOREALIS_MOE_BATCHED_GATE_UP_SWIGLU_Q4_ARCH_ID,
            compile_borealis_moe_batched_gate_up_swiglu_q4_uvec4_bf16()?,
        ),
        (
            BOREALIS_MOE_BATCHED_DOWN_REDUCE_Q4_ARCH_ID,
            compile_borealis_moe_batched_down_reduce_q4_uvec4_bf16()?,
        ),
        (
            BOREALIS_RMSNORM_REG_VEC4_2048_ARCH_ID,
            compile_borealis_rmsnorm_reg_vec4_2048_bf16()?,
        ),
        (
            BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_2ROW_ARCH_ID,
            compile_borealis_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16()?,
        ),
        (
            BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_16LANE_ARCH_ID,
            compile_borealis_moe_fused_down_reduce_q4_16lane_uvec4_bf16()?,
        ),
        (
            BOREALIS_MLA_V_ABSORB_2ROW_BF16_ARCH_ID,
            compile_borealis_mla_v_absorb_2row_bf16()?,
        ),
        (
            BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_2ROW_UVEC4_ARCH_ID,
            compile_borealis_q4_fused_gate_up_swiglu_8lane_2row_uvec4_bf16()?,
        ),
        (
            BOREALIS_COOPMAT_Q4_GEMM_B16_64X16_ARCH_ID,
            emit_spirv15_borealis_coopmat_q4_gemm_b16_64x16_f32()?,
        ),
        (
            70u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(70)?,
        ),
        (
            71u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(71)?,
        ),
        (
            72u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(72)?,
        ),
        (
            73u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(73)?,
        ),
        (
            74u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(74)?,
        ),
        (
            75u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(75)?,
        ),
        (
            76u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(76)?,
        ),
        (
            77u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(77)?,
        ),
        (
            78u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(78)?,
        ),
        (
            79u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(79)?,
        ),
        (
            80u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(80)?,
        ),
        (
            81u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(81)?,
        ),
        (
            82u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(82)?,
        ),
        (
            83u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(83)?,
        ),
        (
            84u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(84)?,
        ),
        (
            85u32,
            crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(85)?,
        ),
        (
            86u32,
            emit_spirv15_borealis_coopmat_bf16_gemm_batch16_f32()?,
        ),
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

/// Configuration for fail-closed `NFAT` v3 slice extraction, preserving target-specific
/// diagnostic prefixes and reserved-byte enforcement.
pub(crate) struct NfatV3SliceUnpackOpts<'a> {
    pub(crate) label: &'a str,
    pub(crate) overflow_label: &'a str,
    pub(crate) check_reserved_bytes: bool,
}

/// Fail-closed extractor returning the verified raw slice payload `&'a [u8]` for `target_arch_id`
/// inside a single- or multi-slice `NFAT` v3 container.
pub(crate) fn extract_nfat_v3_slice_payload<'a>(
    nfat_bytes: &'a [u8],
    target_arch_id: u32,
    expected_blake3: Option<[u8; 32]>,
    opts: &NfatV3SliceUnpackOpts<'_>,
) -> Result<&'a [u8], TensorKernelError> {
    let label = opts.label;
    let ovf = opts.overflow_label;
    if nfat_bytes.len() < NFAT_HDR_BYTES || nfat_bytes[0..8] != BOREALIS_COOPMAT_NFAT_V3_MAGIC {
        return Err(TensorKernelError::SpirvValidation(format!(
            "{label} bad magic or truncated header"
        )));
    }
    let slice_count =
        u32::from_le_bytes([nfat_bytes[8], nfat_bytes[9], nfat_bytes[10], nfat_bytes[11]]) as usize;
    if slice_count == 0 || nfat_bytes[12..16] != [0, 0, 0, 0] {
        return Err(TensorKernelError::SpirvValidation(format!(
            "{label} invalid slice_count"
        )));
    }
    let dir_end = NFAT_HDR_BYTES + slice_count * NFAT_REC_BYTES;
    if nfat_bytes.len() < dir_end {
        return Err(TensorKernelError::SpirvValidation(format!(
            "{label} truncated directory"
        )));
    }
    for i in 0..slice_count {
        let rec = NFAT_HDR_BYTES + i * NFAT_REC_BYTES;
        let arch_id = u32::from_le_bytes([
            nfat_bytes[rec],
            nfat_bytes[rec + 1],
            nfat_bytes[rec + 2],
            nfat_bytes[rec + 3],
        ]);
        if arch_id != target_arch_id {
            continue;
        }
        if opts.check_reserved_bytes
            && (nfat_bytes[rec + 4..rec + 8] != [0, 0, 0, 0]
                || nfat_bytes[rec + 24..rec + 32] != [0u8; 8])
        {
            return Err(TensorKernelError::SpirvValidation(format!(
                "{label} non-zero reserved record bytes"
            )));
        }
        let off = usize::try_from(u64::from_le_bytes([
            nfat_bytes[rec + 8],
            nfat_bytes[rec + 9],
            nfat_bytes[rec + 10],
            nfat_bytes[rec + 11],
            nfat_bytes[rec + 12],
            nfat_bytes[rec + 13],
            nfat_bytes[rec + 14],
            nfat_bytes[rec + 15],
        ]))
        .map_err(|_| TensorKernelError::SpirvValidation(format!("{ovf} offset overflow")))?;
        let len = usize::try_from(u64::from_le_bytes([
            nfat_bytes[rec + 16],
            nfat_bytes[rec + 17],
            nfat_bytes[rec + 18],
            nfat_bytes[rec + 19],
            nfat_bytes[rec + 20],
            nfat_bytes[rec + 21],
            nfat_bytes[rec + 22],
            nfat_bytes[rec + 23],
        ]))
        .map_err(|_| TensorKernelError::SpirvValidation(format!("{ovf} len overflow")))?;
        let end = off
            .checked_add(len)
            .ok_or_else(|| TensorKernelError::SpirvValidation(format!("{ovf} extent overflow")))?;
        if off < dir_end || !off.is_multiple_of(16) || end > nfat_bytes.len() {
            return Err(TensorKernelError::SpirvValidation(format!(
                "{label} slice bounds invalid"
            )));
        }
        let payload = &nfat_bytes[off..end];
        let computed = *blake3::hash(payload).as_bytes();
        if computed != nfat_bytes[rec + 32..rec + 64] {
            return Err(TensorKernelError::SpirvValidation(format!(
                "{label} slice BLAKE3 mismatch"
            )));
        }
        if let Some(pin) = expected_blake3 {
            if computed != pin {
                return Err(TensorKernelError::SpirvValidation(format!(
                    "{label} pin mismatch"
                )));
            }
        }
        return Ok(payload);
    }
    Err(TensorKernelError::SpirvValidation(format!(
        "{label} arch_id {target_arch_id} not found"
    )))
}

/// Configuration for fail-closed UTF-8 GPU source (`MSL` / `PTX`) `NFAT` v3 slice extraction.
pub(crate) struct NfatV3Utf8UnpackOpts<'a> {
    pub(crate) base: NfatV3SliceUnpackOpts<'a>,
    pub(crate) min_arch_id: u32,
    pub(crate) arch_prefix: &'a str,
    pub(crate) offset_label: &'a str,
    pub(crate) utf8_label: &'a str,
}

/// Fail-closed extractor for UTF-8 GPU source slices (`MSL` / `PTX`) inside `NFAT` v3.
pub(crate) fn unpack_nfat_v3_utf8_slice(
    nfat_bytes: &[u8],
    target_arch_id: u32,
    expected_blake3: Option<[u8; 32]>,
    opts: &NfatV3Utf8UnpackOpts<'_>,
    validate: impl FnOnce(&[u8]) -> Result<(), TensorKernelError>,
) -> Result<String, TensorKernelError> {
    if target_arch_id < opts.min_arch_id {
        return Err(TensorKernelError::SpirvValidation(format!(
            "{} {target_arch_id} below {} {}",
            opts.arch_prefix, opts.offset_label, opts.min_arch_id
        )));
    }
    let payload =
        extract_nfat_v3_slice_payload(nfat_bytes, target_arch_id, expected_blake3, &opts.base)?;
    validate(payload)?;
    let src = std::str::from_utf8(payload).map_err(|e| {
        TensorKernelError::SpirvValidation(format!("{} utf8: {e}", opts.utf8_label))
    })?;
    Ok(src.to_string())
}

/// Fail-closed extractor for a specific `arch_id` slice inside a single- or multi-slice `NFAT` v3.
pub fn unpack_multi_nfat_v3_slice(
    nfat_bytes: &[u8],
    target_arch_id: u32,
    expected_spirv_blake3: Option<[u8; 32]>,
) -> Result<Vec<u8>, TensorKernelError> {
    let payload = extract_nfat_v3_slice_payload(
        nfat_bytes,
        target_arch_id,
        expected_spirv_blake3,
        &NfatV3SliceUnpackOpts {
            label: "NFAT v3",
            overflow_label: "NFAT v3",
            check_reserved_bytes: true,
        },
    )?;
    validate_general_spirv15_binary(payload)?;
    Ok(payload.to_vec())
}

struct F16BatchEmitCtx {
    id_bool: u32,
    id_u32: u32,
    id_f16: u32,
    id_f32: u32,
    id_v4u32: u32,
    id_v4f16: u32,
    id_v4f32: u32,
    id_ptr_sb_v4f32: u32,
    id_ptr_sb_v4u32: u32,
    id_ptr_sb_u32: u32,
    id_ptr_sb_f32: u32,
    id_ptr_wg_v4f16: u32,
    id_glsl: u32,
    id_var_x: u32,
    id_var_w: u32,
    id_var_s: u32,
    id_var_b: u32,
    id_var_y: u32,
    id_var_sa: u32,
    c: [u32; 9],
    c12: u32,
    c15: u32,
    c16: u32,
    c20: u32,
    c24: u32,
    c28: u32,
    c32: u32,
    c_hi_mask: u32,
    c_barsem: u32,
    c_sa_offs: Vec<u32>,
    cf0: u32,
    lx: u32,
    sg: u32,
    lane: u32,
    st_t4: u32,
    st_kv4_4: u32,
    sa_st_off4: u32,
    sa_st_off8a: u32,
    sa_st_off8b: u32,
    sa_rd_base: u32,
    n_val: u32,
    k_uvec: u32,
    k_vec4: u32,
    k_v4_m1: u32,
    k_u_m1: u32,
    w_rbase: u32,
    g_rbase: u32,
    dr: u32,
    row_ok: u32,
    is_l0: u32,
    has_res: u32,
}

struct F16TileBlockSpec {
    tile_t: usize,
    entry_lbl: u32,
    p_t0: u32,
    p_end: u32,
    lbl_done: u32,
}

fn emit_f16_tile_block(
    insts: &mut Vec<Qwen3SpirvInst>,
    g: &mut IdGen,
    ctx: &F16BatchEmitCtx,
    spec: F16TileBlockSpec,
) {
    let tile_t = spec.tile_t;
    let entry_lbl = spec.entry_lbl;
    let p_t0 = spec.p_t0;
    let p_end = spec.p_end;
    let lbl_done = spec.lbl_done;

    // Precompute output token indices tr[0..tile_t] and validity masks
    let mut tr = [0u32; 8];
    let mut valid = [0u32; 8];
    tr[0] = p_t0;
    for t in 1..tile_t {
        let tr_id = g.id();
        let v_id = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: ctx.id_u32,
                result_id: tr_id,
                lhs: p_t0,
                rhs: ctx.c[t],
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_ULESS_THAN,
                result_type: ctx.id_bool,
                result_id: v_id,
                lhs: tr_id,
                rhs: p_end,
            },
        ]);
        tr[t] = tr_id;
        valid[t] = v_id;
    }

    // Cooperative sA loader base offsets:
    // - tile_t <= 4: 256 threads load 4*64=256 vec4s (1 single load/thread, t = sg >> 1, kv4 = (sg&1)*32 + lx)
    // - tile_t > 4:  256 threads load 8*64=512 vec4s (2 loads/thread, t = sg, kv4 = lx and lx+32)
    let ld_t_off = if tile_t <= 4 { ctx.st_t4 } else { ctx.sg };
    let ld_t0 = g.id();
    let ld_v0 = g.id();
    let ld_ts0 = g.id();
    let ld_xb0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: ctx.id_u32,
            result_id: ld_t0,
            lhs: p_t0,
            rhs: ld_t_off,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: ctx.id_bool,
            result_id: ld_v0,
            lhs: ld_t0,
            rhs: p_end,
        },
        Qwen3SpirvInst::OpSelect {
            result_type: ctx.id_u32,
            result_id: ld_ts0,
            cond: ld_v0,
            obj1: ld_t0,
            obj2: p_t0,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: ctx.id_u32,
            result_id: ld_xb0,
            lhs: ld_ts0,
            rhs: ctx.k_vec4,
        },
    ]);

    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let phi_ku = g.id();
    let ku_next = g.id();
    let mut phi_acc = [0u32; 8];
    let mut acc_next = [0u32; 8];
    for t in 0..tile_t {
        phi_acc[t] = g.id();
        acc_next[t] = g.id();
    }

    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));
    insts.push(Qwen3SpirvInst::OpLabel(lbl_hdr));
    insts.push(Qwen3SpirvInst::OpPhi {
        result_type: ctx.id_u32,
        result_id: phi_ku,
        pairs: vec![(ctx.c[0], entry_lbl), (ku_next, lbl_cont)],
    });
    for t in 0..tile_t {
        insts.push(Qwen3SpirvInst::OpPhi {
            result_type: ctx.id_f32,
            result_id: phi_acc[t],
            pairs: vec![(ctx.cf0, entry_lbl), (acc_next[t], lbl_cont)],
        });
    }
    let cmp_ku = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: ctx.id_bool,
            result_id: cmp_ku,
            lhs: phi_ku,
            rhs: ctx.k_uvec,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_merge,
            cont: lbl_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_ku,
            t: lbl_body,
            f: lbl_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    // Step 1: 256 threads cooperatively load X[0..tile_t, k..k+256] into 4.5 KiB sA (vec4<f16>, stride 72, 0 bank conflicts!)
    let kv4_base = g.id();
    insts.push(Qwen3SpirvInst::OpBinary {
        opcode: OP_SHIFT_LEFT_LOGICAL,
        result_type: ctx.id_u32,
        result_id: kv4_base,
        lhs: phi_ku,
        rhs: ctx.c[3],
    });
    if tile_t <= 4 {
        let kv4_raw = g.id();
        let kv4_ok = g.id();
        let kv4_safe = g.id();
        let xi0 = g.id();
        let px0 = g.id();
        let xf0 = g.id();
        let xh0 = g.id();
        let psa0 = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: ctx.id_u32,
                result_id: kv4_raw,
                lhs: kv4_base,
                rhs: ctx.st_kv4_4,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_ULESS_THAN,
                result_type: ctx.id_bool,
                result_id: kv4_ok,
                lhs: kv4_raw,
                rhs: ctx.k_vec4,
            },
            Qwen3SpirvInst::OpSelect {
                result_type: ctx.id_u32,
                result_id: kv4_safe,
                cond: kv4_ok,
                obj1: kv4_raw,
                obj2: ctx.k_v4_m1,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: ctx.id_u32,
                result_id: xi0,
                lhs: ld_xb0,
                rhs: kv4_safe,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: ctx.id_ptr_sb_v4f32,
                result_id: px0,
                base: ctx.id_var_x,
                indexes: vec![ctx.c[0], xi0],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: ctx.id_v4f32,
                result_id: xf0,
                ptr: px0,
            },
            Qwen3SpirvInst::OpFConvert {
                result_type: ctx.id_v4f16,
                result_id: xh0,
                val: xf0,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: ctx.id_ptr_wg_v4f16,
                result_id: psa0,
                base: ctx.id_var_sa,
                indexes: vec![ctx.sa_st_off4],
            },
            Qwen3SpirvInst::OpStore {
                ptr: psa0,
                obj: xh0,
            },
        ]);
    } else {
        for (half_i, sa_off) in [(0u32, ctx.sa_st_off8a), (1u32, ctx.sa_st_off8b)] {
            let kv4_lo = if half_i == 0 {
                let id = g.id();
                insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_IADD,
                    result_type: ctx.id_u32,
                    result_id: id,
                    lhs: kv4_base,
                    rhs: ctx.lx,
                });
                id
            } else {
                let b32 = g.id();
                let id = g.id();
                insts.extend([
                    Qwen3SpirvInst::OpBinary {
                        opcode: OP_IADD,
                        result_type: ctx.id_u32,
                        result_id: b32,
                        lhs: kv4_base,
                        rhs: ctx.c32,
                    },
                    Qwen3SpirvInst::OpBinary {
                        opcode: OP_IADD,
                        result_type: ctx.id_u32,
                        result_id: id,
                        lhs: b32,
                        rhs: ctx.lx,
                    },
                ]);
                id
            };
            let kv4_ok = g.id();
            let kv4_safe = g.id();
            let xi = g.id();
            let px = g.id();
            let xf = g.id();
            let xh = g.id();
            let psa = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_ULESS_THAN,
                    result_type: ctx.id_bool,
                    result_id: kv4_ok,
                    lhs: kv4_lo,
                    rhs: ctx.k_vec4,
                },
                Qwen3SpirvInst::OpSelect {
                    result_type: ctx.id_u32,
                    result_id: kv4_safe,
                    cond: kv4_ok,
                    obj1: kv4_lo,
                    obj2: ctx.k_v4_m1,
                },
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_IADD,
                    result_type: ctx.id_u32,
                    result_id: xi,
                    lhs: ld_xb0,
                    rhs: kv4_safe,
                },
                Qwen3SpirvInst::OpAccessChain {
                    result_type: ctx.id_ptr_sb_v4f32,
                    result_id: px,
                    base: ctx.id_var_x,
                    indexes: vec![ctx.c[0], xi],
                },
                Qwen3SpirvInst::OpLoad {
                    result_type: ctx.id_v4f32,
                    result_id: xf,
                    ptr: px,
                },
                Qwen3SpirvInst::OpFConvert {
                    result_type: ctx.id_v4f16,
                    result_id: xh,
                    val: xf,
                },
                Qwen3SpirvInst::OpAccessChain {
                    result_type: ctx.id_ptr_wg_v4f16,
                    result_id: psa,
                    base: ctx.id_var_sa,
                    indexes: vec![sa_off],
                },
                Qwen3SpirvInst::OpStore { ptr: psa, obj: xh },
            ]);
        }
    }

    // Barrier 1: sA ready for all 32 rows in this workgroup
    insts.push(Qwen3SpirvInst::OpControlBarrier {
        exec_scope: ctx.c[2],
        mem_scope: ctx.c[2],
        semantics: ctx.c_barsem,
    });

    // Step 2: Direct-register W load + dequant (ZERO sB SRAM!) + 8-way broadcast sA v4half FMAs
    let u_raw = g.id();
    let u_ok = g.id();
    let u_safe = g.id();
    let wi = g.id();
    let pw = g.id();
    let wv = g.id();
    let go = g.id();
    let gi = g.id();
    let g_word = g.id();
    let g_bit = g.id();
    let g_odd = g.id();
    let ps = g.id();
    let su = g.id();
    let slo = g.id();
    let shi = g.id();
    let sbits = g.id();
    let sf = g.id();
    let sh = g.id();
    let pb = g.id();
    let bu = g.id();
    let blo = g.id();
    let bhi = g.id();
    let bbits = g.id();
    let bf = g.id();
    let bh = g.id();
    let scale_v4h = g.id();
    let bias_v4h = g.id();

    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: ctx.id_u32,
            result_id: u_raw,
            lhs: phi_ku,
            rhs: ctx.lane,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: ctx.id_bool,
            result_id: u_ok,
            lhs: u_raw,
            rhs: ctx.k_uvec,
        },
        Qwen3SpirvInst::OpSelect {
            result_type: ctx.id_u32,
            result_id: u_safe,
            cond: u_ok,
            obj1: u_raw,
            obj2: ctx.k_u_m1,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: ctx.id_u32,
            result_id: wi,
            lhs: ctx.w_rbase,
            rhs: u_safe,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: ctx.id_ptr_sb_v4u32,
            result_id: pw,
            base: ctx.id_var_w,
            indexes: vec![ctx.c[0], wi],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: ctx.id_v4u32,
            result_id: wv,
            ptr: pw,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: ctx.id_u32,
            result_id: go,
            lhs: u_safe,
            rhs: ctx.c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: ctx.id_u32,
            result_id: gi,
            lhs: ctx.g_rbase,
            rhs: go,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: ctx.id_u32,
            result_id: g_word,
            lhs: gi,
            rhs: ctx.c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: ctx.id_u32,
            result_id: g_bit,
            lhs: gi,
            rhs: ctx.c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_INOT_EQUAL,
            result_type: ctx.id_bool,
            result_id: g_odd,
            lhs: g_bit,
            rhs: ctx.c[0],
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: ctx.id_ptr_sb_u32,
            result_id: ps,
            base: ctx.id_var_s,
            indexes: vec![ctx.c[0], g_word],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: ctx.id_u32,
            result_id: su,
            ptr: ps,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: ctx.id_u32,
            result_id: slo,
            lhs: su,
            rhs: ctx.c16,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: ctx.id_u32,
            result_id: shi,
            lhs: su,
            rhs: ctx.c_hi_mask,
        },
        Qwen3SpirvInst::OpSelect {
            result_type: ctx.id_u32,
            result_id: sbits,
            cond: g_odd,
            obj1: shi,
            obj2: slo,
        },
        Qwen3SpirvInst::OpBitcast {
            result_type: ctx.id_f32,
            result_id: sf,
            val: sbits,
        },
        Qwen3SpirvInst::OpFConvert {
            result_type: ctx.id_f16,
            result_id: sh,
            val: sf,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: ctx.id_ptr_sb_u32,
            result_id: pb,
            base: ctx.id_var_b,
            indexes: vec![ctx.c[0], g_word],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: ctx.id_u32,
            result_id: bu,
            ptr: pb,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: ctx.id_u32,
            result_id: blo,
            lhs: bu,
            rhs: ctx.c16,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: ctx.id_u32,
            result_id: bhi,
            lhs: bu,
            rhs: ctx.c_hi_mask,
        },
        Qwen3SpirvInst::OpSelect {
            result_type: ctx.id_u32,
            result_id: bbits,
            cond: g_odd,
            obj1: bhi,
            obj2: blo,
        },
        Qwen3SpirvInst::OpBitcast {
            result_type: ctx.id_f32,
            result_id: bf,
            val: bbits,
        },
        Qwen3SpirvInst::OpFConvert {
            result_type: ctx.id_f16,
            result_id: bh,
            val: bf,
        },
        Qwen3SpirvInst::OpCompositeConstruct {
            result_type: ctx.id_v4f16,
            result_id: scale_v4h,
            constituents: vec![sh, sh, sh, sh],
        },
        Qwen3SpirvInst::OpCompositeConstruct {
            result_type: ctx.id_v4f16,
            result_id: bias_v4h,
            constituents: vec![bh, bh, bh, bh],
        },
    ]);

    let nib_offs = [
        ctx.c[0], ctx.c[4], ctx.c[8], ctx.c12, ctx.c16, ctx.c20, ctx.c24, ctx.c28,
    ];
    let mut tmp_h = [0u32; 8];
    for wpart in 0..4usize {
        let w_word = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract {
            result_type: ctx.id_u32,
            result_id: w_word,
            composite: wv,
            index: wpart as u32,
        });
        let mut nibs = [0u32; 8];
        for ni in 0..8usize {
            let nid = g.id();
            match ni {
                0 => insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_BITWISE_AND,
                    result_type: ctx.id_u32,
                    result_id: nid,
                    lhs: w_word,
                    rhs: ctx.c15,
                }),
                7 => insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_SHIFT_RIGHT_LOGICAL,
                    result_type: ctx.id_u32,
                    result_id: nid,
                    lhs: w_word,
                    rhs: nib_offs[7],
                }),
                _ => insts.push(Qwen3SpirvInst::OpBitFieldUExtract {
                    result_type: ctx.id_u32,
                    result_id: nid,
                    base: w_word,
                    offset: nib_offs[ni],
                    count: ctx.c[4],
                }),
            }
            nibs[ni] = nid;
        }
        let nib_lo_v4u = g.id();
        let nib_hi_v4u = g.id();
        let nib_lo_v4h = g.id();
        let nib_hi_v4h = g.id();
        let w_lo_h = g.id();
        let w_hi_h = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeConstruct {
                result_type: ctx.id_v4u32,
                result_id: nib_lo_v4u,
                constituents: vec![nibs[0], nibs[1], nibs[2], nibs[3]],
            },
            Qwen3SpirvInst::OpCompositeConstruct {
                result_type: ctx.id_v4u32,
                result_id: nib_hi_v4u,
                constituents: vec![nibs[4], nibs[5], nibs[6], nibs[7]],
            },
            Qwen3SpirvInst::OpConvertUToF {
                result_type: ctx.id_v4f16,
                result_id: nib_lo_v4h,
                val: nib_lo_v4u,
            },
            Qwen3SpirvInst::OpConvertUToF {
                result_type: ctx.id_v4f16,
                result_id: nib_hi_v4h,
                val: nib_hi_v4u,
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: ctx.id_v4f16,
                result_id: w_lo_h,
                ext_set: ctx.id_glsl,
                inst: GLSL_FMA,
                operands: vec![nib_lo_v4h, scale_v4h, bias_v4h],
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: ctx.id_v4f16,
                result_id: w_hi_h,
                ext_set: ctx.id_glsl,
                inst: GLSL_FMA,
                operands: vec![nib_hi_v4h, scale_v4h, bias_v4h],
            },
        ]);

        let wh0 = wpart * 2;
        let wh1 = wh0 + 1;
        for (t, tmp_slot) in tmp_h.iter_mut().enumerate().take(tile_t) {
            let off0 = ctx.c_sa_offs[t * 8 + wh0];
            let off1 = ctx.c_sa_offs[t * 8 + wh1];
            let sa_i0 = if t == 0 && wh0 == 0 {
                ctx.sa_rd_base
            } else {
                let id = g.id();
                insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_IADD,
                    result_type: ctx.id_u32,
                    result_id: id,
                    lhs: ctx.sa_rd_base,
                    rhs: off0,
                });
                id
            };
            let sa_i1 = g.id();
            let psa_r0 = g.id();
            let psa_r1 = g.id();
            let xh0 = g.id();
            let xh1 = g.id();
            let m0 = g.id();
            let m1 = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_IADD,
                    result_type: ctx.id_u32,
                    result_id: sa_i1,
                    lhs: ctx.sa_rd_base,
                    rhs: off1,
                },
                Qwen3SpirvInst::OpAccessChain {
                    result_type: ctx.id_ptr_wg_v4f16,
                    result_id: psa_r0,
                    base: ctx.id_var_sa,
                    indexes: vec![sa_i0],
                },
                Qwen3SpirvInst::OpAccessChain {
                    result_type: ctx.id_ptr_wg_v4f16,
                    result_id: psa_r1,
                    base: ctx.id_var_sa,
                    indexes: vec![sa_i1],
                },
                Qwen3SpirvInst::OpLoad {
                    result_type: ctx.id_v4f16,
                    result_id: xh0,
                    ptr: psa_r0,
                },
                Qwen3SpirvInst::OpLoad {
                    result_type: ctx.id_v4f16,
                    result_id: xh1,
                    ptr: psa_r1,
                },
            ]);
            if wpart == 0 {
                insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_FMUL,
                    result_type: ctx.id_v4f16,
                    result_id: m0,
                    lhs: xh0,
                    rhs: w_lo_h,
                });
            } else {
                insts.push(Qwen3SpirvInst::OpExtInst {
                    result_type: ctx.id_v4f16,
                    result_id: m0,
                    ext_set: ctx.id_glsl,
                    inst: GLSL_FMA,
                    operands: vec![xh0, w_lo_h, *tmp_slot],
                });
            }
            insts.push(Qwen3SpirvInst::OpExtInst {
                result_type: ctx.id_v4f16,
                result_id: m1,
                ext_set: ctx.id_glsl,
                inst: GLSL_FMA,
                operands: vec![xh1, w_hi_h, m0],
            });
            *tmp_slot = m1;
        }
    }

    for t in 0..tile_t {
        let e0 = g.id();
        let e1 = g.id();
        let e2 = g.id();
        let e3 = g.id();
        let s01 = g.id();
        let s23 = g.id();
        let sh_sum = g.id();
        let sf_sum = g.id();
        let sf_masked = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract {
                result_type: ctx.id_f16,
                result_id: e0,
                composite: tmp_h[t],
                index: 0,
            },
            Qwen3SpirvInst::OpCompositeExtract {
                result_type: ctx.id_f16,
                result_id: e1,
                composite: tmp_h[t],
                index: 1,
            },
            Qwen3SpirvInst::OpCompositeExtract {
                result_type: ctx.id_f16,
                result_id: e2,
                composite: tmp_h[t],
                index: 2,
            },
            Qwen3SpirvInst::OpCompositeExtract {
                result_type: ctx.id_f16,
                result_id: e3,
                composite: tmp_h[t],
                index: 3,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: ctx.id_f16,
                result_id: s01,
                lhs: e0,
                rhs: e1,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: ctx.id_f16,
                result_id: s23,
                lhs: e2,
                rhs: e3,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: ctx.id_f16,
                result_id: sh_sum,
                lhs: s01,
                rhs: s23,
            },
            Qwen3SpirvInst::OpFConvert {
                result_type: ctx.id_f32,
                result_id: sf_sum,
                val: sh_sum,
            },
            Qwen3SpirvInst::OpSelect {
                result_type: ctx.id_f32,
                result_id: sf_masked,
                cond: u_ok,
                obj1: sf_sum,
                obj2: ctx.cf0,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: ctx.id_f32,
                result_id: acc_next[t],
                lhs: phi_acc[t],
                rhs: sf_masked,
            },
        ]);
    }

    // Barrier 2: ensure all threads finished reading sA before next K-tile overwrites sA
    insts.extend([
        Qwen3SpirvInst::OpControlBarrier {
            exec_scope: ctx.c[2],
            mem_scope: ctx.c[2],
            semantics: ctx.c_barsem,
        },
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: ctx.id_u32,
            result_id: ku_next,
            lhs: phi_ku,
            rhs: ctx.c[8],
        },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    // 8-lane subgroup butterfly reduction (3 ShuffleXors: mask=4, 2, 1)
    let mut reduced = [0u32; 8];
    let masks = [ctx.c[4], ctx.c[2], ctx.c[1]];
    for t in 0..tile_t {
        let mut cur = phi_acc[t];
        for &mask in &masks {
            let peer = g.id();
            let sum = g.id();
            insts.extend([
                Qwen3SpirvInst::OpGroupNonUniformShuffleXor {
                    result_type: ctx.id_f32,
                    result_id: peer,
                    exec_scope: ctx.c[3],
                    val: cur,
                    mask,
                },
                Qwen3SpirvInst::OpBinary {
                    opcode: OP_FADD,
                    result_type: ctx.id_f32,
                    result_id: sum,
                    lhs: cur,
                    rhs: peer,
                },
            ]);
            cur = sum;
        }
        reduced[t] = cur;
    }

    let lbl_row_in = g.id();
    let lbl_row_out = g.id();
    let lbl_l0_in = g.id();
    let lbl_l0_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_row_out,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: ctx.row_ok,
            t: lbl_row_in,
            f: lbl_row_out,
        },
        Qwen3SpirvInst::OpLabel(lbl_row_in),
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_l0_out,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: ctx.is_l0,
            t: lbl_l0_in,
            f: lbl_l0_out,
        },
        Qwen3SpirvInst::OpLabel(lbl_l0_in),
    ]);

    for t in 0..tile_t {
        let lbl_t_end = if t > 0 {
            let lbl_t_in = g.id();
            let lbl_t_done = g.id();
            insts.extend([
                Qwen3SpirvInst::OpSelectionMerge {
                    merge: lbl_t_done,
                    control: 0,
                },
                Qwen3SpirvInst::OpBranchConditional {
                    cond: valid[t],
                    t: lbl_t_in,
                    f: lbl_t_done,
                },
                Qwen3SpirvInst::OpLabel(lbl_t_in),
            ]);
            Some(lbl_t_done)
        } else {
            None
        };
        let yo = g.id();
        let yi = g.id();
        let py = g.id();
        let lbl_res_t = g.id();
        let lbl_res_f = g.id();
        let lbl_res_m = g.id();
        let old = g.id();
        let out_val = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IMUL,
                result_type: ctx.id_u32,
                result_id: yo,
                lhs: tr[t],
                rhs: ctx.n_val,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: ctx.id_u32,
                result_id: yi,
                lhs: yo,
                rhs: ctx.dr,
            },
            Qwen3SpirvInst::OpAccessChain {
                result_type: ctx.id_ptr_sb_f32,
                result_id: py,
                base: ctx.id_var_y,
                indexes: vec![ctx.c[0], yi],
            },
            Qwen3SpirvInst::OpSelectionMerge {
                merge: lbl_res_m,
                control: 0,
            },
            Qwen3SpirvInst::OpBranchConditional {
                cond: ctx.has_res,
                t: lbl_res_t,
                f: lbl_res_f,
            },
            Qwen3SpirvInst::OpLabel(lbl_res_t),
            Qwen3SpirvInst::OpLoad {
                result_type: ctx.id_f32,
                result_id: old,
                ptr: py,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: ctx.id_f32,
                result_id: out_val,
                lhs: old,
                rhs: reduced[t],
            },
            Qwen3SpirvInst::OpStore {
                ptr: py,
                obj: out_val,
            },
            Qwen3SpirvInst::OpBranch(lbl_res_m),
            Qwen3SpirvInst::OpLabel(lbl_res_f),
            Qwen3SpirvInst::OpStore {
                ptr: py,
                obj: reduced[t],
            },
            Qwen3SpirvInst::OpBranch(lbl_res_m),
            Qwen3SpirvInst::OpLabel(lbl_res_m),
        ]);
        if let Some(lbl_t_done) = lbl_t_end {
            insts.extend([
                Qwen3SpirvInst::OpBranch(lbl_t_done),
                Qwen3SpirvInst::OpLabel(lbl_t_done),
            ]);
        }
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_l0_out),
        Qwen3SpirvInst::OpLabel(lbl_l0_out),
        Qwen3SpirvInst::OpBranch(lbl_row_out),
        Qwen3SpirvInst::OpLabel(lbl_row_out),
        Qwen3SpirvInst::OpBranch(lbl_done),
    ]);
}

/// Wave 28 v3: `sA`-Only `128 B` Full-Cache-Line (`8` lanes/row × `uvec4` = `128 B/row`, `K_TILE=256`,
/// `4.5 KiB` `vec4<f16>` SRAM, ZERO `sB`, ZERO `sC`, ZERO bank conflicts) + Direct-Register `v4half` Q4 GEMM
/// (`arch_id = 48`, `noble_q4_gemm_batch16_uvec4_bf16`).
///
/// - `LocalSize = (32, 8, 1)` (`256` threads = `8` SIMDgroups = `32` rows/WG, `8` lanes/row).
/// - `Grid = (1, ceil(N/32), ceil(B/16))`.
/// - Eliminates the `64 B` half-cache-line DRAM over-fetch of `4` lanes/row AND halves barriers (`K/256`).
pub fn emit_spirv15_borealis_q4_gemm_batch16_f16_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let id_glsl = g.id();
    let id_void = g.id();
    let id_fn_type = g.id();
    let id_main = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f16 = g.id();
    let id_f32 = g.id();
    let id_v3u32 = g.id();
    let id_v4u32 = g.id();
    let id_v4f16 = g.id();
    let id_v4f32 = g.id();
    let id_ptr_in_v3u32 = g.id();
    let id_var_wgid = g.id();
    let id_var_lid = g.id();

    let mut c = [0u32; 9];
    for slot in &mut c {
        *slot = g.id();
    }
    let c9 = g.id();
    let c12 = g.id();
    let c15 = g.id();
    let c16 = g.id();
    let c20 = g.id();
    let c24 = g.id();
    let c28 = g.id();
    let c32 = g.id();
    let c36 = g.id();
    let c72 = g.id();
    let c576 = g.id();
    let c_hi_mask = g.id();
    let c_barsem = g.id();
    let cf0 = g.id();
    let mut c_sa_offs = Vec::with_capacity(64);
    for _ in 0..64 {
        c_sa_offs.push(g.id());
    }

    let id_arr_v4f32 = g.id();
    let id_struct_v4f32 = g.id();
    let id_ptr_sb_sv4f32 = g.id();
    let id_ptr_sb_v4f32 = g.id();
    let id_arr_v4u32 = g.id();
    let id_struct_v4u32 = g.id();
    let id_ptr_sb_sv4u32 = g.id();
    let id_ptr_sb_v4u32 = g.id();
    let id_arr_u32 = g.id();
    let id_struct_u32 = g.id();
    let id_ptr_sb_su32 = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_arr_f32 = g.id();
    let id_struct_f32 = g.id();
    let id_ptr_sb_sf32 = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_struct_pc = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_wg_sa = g.id();
    let id_ptr_wg_sa = g.id();
    let id_ptr_wg_v4f16 = g.id();

    let id_var_x = g.id();
    let id_var_w = g.id();
    let id_var_s = g.id();
    let id_var_b = g.id();
    let id_var_y = g.id();
    let id_var_pc = g.id();
    let id_var_sa = g.id();

    let mut insts = vec![
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_FLOAT16),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".to_string()),
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".to_string(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_q4_gemm_batch16_uvec4_bf16".to_string(),
            interface_ids: vec![
                id_var_wgid,
                id_var_lid,
                id_var_x,
                id_var_w,
                id_var_s,
                id_var_b,
                id_var_y,
                id_var_pc,
                id_var_sa,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 8, 1],
        },
        // Decorations
        Qwen3SpirvInst::OpDecorate {
            target: id_var_wgid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_arr_v4f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_struct_v4f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_struct_v4f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_arr_v4u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_struct_v4u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_struct_v4u32,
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
            target: id_struct_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_struct_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_arr_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_struct_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_struct_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_struct_pc,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_struct_pc,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_x,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_x,
            decoration: DEC_BINDING,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_w,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_w,
            decoration: DEC_BINDING,
            literals: vec![1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_s,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_s,
            decoration: DEC_BINDING,
            literals: vec![2],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_b,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_b,
            decoration: DEC_BINDING,
            literals: vec![3],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_y,
            decoration: DEC_DESC_SET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_var_y,
            decoration: DEC_BINDING,
            literals: vec![4],
        },
        // Types
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn_type,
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
            result_id: id_f16,
            width: 16,
        },
        Qwen3SpirvInst::OpTypeFloat {
            result_id: id_f32,
            width: 32,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_v3u32,
            component: id_u32,
            count: 3,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_v4u32,
            component: id_u32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_v4f16,
            component: id_f16,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_v4f32,
            component: id_f32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_v3u32,
            storage_class: SC_INPUT,
            pointee: id_v3u32,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_v3u32,
            result_id: id_var_wgid,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_v3u32,
            result_id: id_var_lid,
            storage_class: SC_INPUT,
        },
    ];

    for (val, &cid) in c.iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: cid,
            word: val as u32,
        });
    }
    insts.extend([
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c9,
            word: 9,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c12,
            word: 12,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c15,
            word: 15,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c16,
            word: 16,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c20,
            word: 20,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c24,
            word: 24,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c28,
            word: 28,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c32,
            word: 32,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c36,
            word: 36,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c72,
            word: 72,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c576,
            word: 576,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c_hi_mask,
            word: 0xFFFF_0000,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_u32,
            result_id: c_barsem,
            word: BARRIER_WG_ACQREL,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf0,
            word: 0,
        },
    ]);
    for t in 0..8u32 {
        for wh in 0..8u32 {
            insts.push(Qwen3SpirvInst::OpConstant {
                result_type: id_u32,
                result_id: c_sa_offs[(t * 8 + wh) as usize],
                word: t * 72 + wh,
            });
        }
    }

    insts.extend([
        // Storage buffers + push constants + 2.25 KiB sA[288] vec4<f16>
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_v4f32,
            element: id_v4f32,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_struct_v4f32,
            members: vec![id_arr_v4f32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sv4f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_struct_v4f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_v4f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_v4f32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_v4u32,
            element: id_v4u32,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_struct_v4u32,
            members: vec![id_arr_v4u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sv4u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_struct_v4u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_v4u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_v4u32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_u32,
            element: id_u32,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_struct_u32,
            members: vec![id_arr_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_su32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_struct_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_arr_f32,
            element: id_f32,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_struct_f32,
            members: vec![id_arr_f32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_sf32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_struct_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_f32,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_struct_pc,
            members: vec![id_u32, id_u32, id_u32, id_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_struct_pc,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypeArray {
            result_id: id_wg_sa,
            element: id_v4f16,
            length_id: c576,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_sa,
            storage_class: SC_WORKGROUP,
            pointee: id_wg_sa,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_wg_v4f16,
            storage_class: SC_WORKGROUP,
            pointee: id_v4f16,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_sv4f32,
            result_id: id_var_x,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_sv4u32,
            result_id: id_var_w,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_su32,
            result_id: id_var_s,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_su32,
            result_id: id_var_b,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_sf32,
            result_id: id_var_y,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: id_var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_wg_sa,
            result_id: id_var_sa,
            storage_class: SC_WORKGROUP,
        },
    ]);

    // Function body
    let lbl_entry = g.id();
    let wgid = g.id();
    let lid = g.id();
    let wg_y = g.id();
    let wg_z = g.id();
    let lx = g.id();
    let sg = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_fb = g.id();
    let fb_val = g.id();
    let p_do = g.id();
    let dst_off = g.id();
    let lane = g.id();
    let row_in_sg = g.id();
    let sg4 = g.id();
    let lrow = g.id();
    let wgy32 = g.id();
    let row = g.id();
    let t_base = g.id();
    let batch_n = g.id();
    let add_res = g.id();
    let has_res = g.id();
    let is_l0 = g.id();
    let row_ok = g.id();
    let n_m1 = g.id();
    let row_safe = g.id();
    let k_uvec = g.id();
    let k_groups = g.id();
    let k_vec4 = g.id();
    let k_v4_m1 = g.id();
    let k_u_m1 = g.id();
    let w_rbase = g.id();
    let g_rbase = g.id();
    let dr = g.id();
    let t_lim = g.id();
    let lim_lt_b = g.id();
    let p_end = g.id();
    // Bank-conflict-free sA store/read offsets (stride 72 = 8 lanes * 9 vec4<f16>s):
    // tile_t <= 4: st_t4 = sg >> 1, st_kv4_4 = ((sg & 1) << 5) + lx,
    //              sa_st_off4 = st_t4*72 + (st_kv4_4 >> 3)*9 + (st_kv4_4 & 7)
    // tile_t > 4:  sa_st_off8a = sg*72 + (lx >> 3)*9 + (lx & 7), sa_st_off8b = sa_st_off8a + 36
    // read:        lane*9 + t*72 + wh
    let st_t4 = g.id();
    let st_h4 = g.id();
    let st_h4_32 = g.id();
    let st_kv4_4 = g.id();
    let st_t4_72 = g.id();
    let st_l4 = g.id();
    let st_l4_9 = g.id();
    let st_wh4 = g.id();
    let sa_st4_tmp = g.id();
    let sa_st_off4 = g.id();
    let sg72 = g.id();
    let lx_grp = g.id();
    let lx_grp9 = g.id();
    let lx_wh = g.id();
    let sa_st8_tmp = g.id();
    let sa_st_off8a = g.id();
    let sa_st_off8b = g.id();
    let sa_rd_base = g.id();

    let lbl_pass_hdr = g.id();
    let lbl_pass_body = g.id();
    let lbl_pass_cont = g.id();
    let lbl_pass_merge = g.id();
    let phi_poff = g.id();
    let poff_next = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction {
            result_type: id_void,
            result_id: id_main,
            control: 0,
            fn_type: id_fn_type,
        },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpLoad {
            result_type: id_v3u32,
            result_id: wgid,
            ptr: id_var_wgid,
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_v3u32,
            result_id: lid,
            ptr: id_var_lid,
        },
        Qwen3SpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wg_y,
            composite: wgid,
            index: 1,
        },
        Qwen3SpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: wg_z,
            composite: wgid,
            index: 2,
        },
        Qwen3SpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: lx,
            composite: lid,
            index: 0,
        },
        Qwen3SpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: sg,
            composite: lid,
            index: 1,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_n,
            base: id_var_pc,
            indexes: vec![c[0]],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: n_val,
            ptr: p_n,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_k,
            base: id_var_pc,
            indexes: vec![c[1]],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: k_val,
            ptr: p_k,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_fb,
            base: id_var_pc,
            indexes: vec![c[2]],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: fb_val,
            ptr: p_fb,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_do,
            base: id_var_pc,
            indexes: vec![c[3]],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: dst_off,
            ptr: p_do,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: lane,
            lhs: lx,
            rhs: c[7],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: row_in_sg,
            lhs: lx,
            rhs: c[3],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: sg4,
            lhs: sg,
            rhs: c[2],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: lrow,
            lhs: sg4,
            rhs: row_in_sg,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: wgy32,
            lhs: wg_y,
            rhs: c[5],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: row,
            lhs: wgy32,
            rhs: lrow,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: t_base,
            lhs: wg_z,
            rhs: c[4],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: batch_n,
            lhs: fb_val,
            rhs: c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: add_res,
            lhs: fb_val,
            rhs: c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_INOT_EQUAL,
            result_type: id_bool,
            result_id: has_res,
            lhs: add_res,
            rhs: c[0],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IEQUAL,
            result_type: id_bool,
            result_id: is_l0,
            lhs: lane,
            rhs: c[0],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: row_ok,
            lhs: row,
            rhs: n_val,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ISUB,
            result_type: id_u32,
            result_id: n_m1,
            lhs: n_val,
            rhs: c[1],
        },
        Qwen3SpirvInst::OpSelect {
            result_type: id_u32,
            result_id: row_safe,
            cond: row_ok,
            obj1: row,
            obj2: n_m1,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_uvec,
            lhs: k_val,
            rhs: c[5],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_groups,
            lhs: k_val,
            rhs: c[6],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_vec4,
            lhs: k_val,
            rhs: c[2],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ISUB,
            result_type: id_u32,
            result_id: k_v4_m1,
            lhs: k_vec4,
            rhs: c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ISUB,
            result_type: id_u32,
            result_id: k_u_m1,
            lhs: k_uvec,
            rhs: c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: w_rbase,
            lhs: row_safe,
            rhs: k_uvec,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: g_rbase,
            lhs: row_safe,
            rhs: k_groups,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: dr,
            lhs: dst_off,
            rhs: row,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: t_lim,
            lhs: t_base,
            rhs: c16,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: lim_lt_b,
            lhs: t_lim,
            rhs: batch_n,
        },
        Qwen3SpirvInst::OpSelect {
            result_type: id_u32,
            result_id: p_end,
            cond: lim_lt_b,
            obj1: t_lim,
            obj2: batch_n,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: st_t4,
            lhs: sg,
            rhs: c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: st_h4,
            lhs: sg,
            rhs: c[1],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: st_h4_32,
            lhs: st_h4,
            rhs: c[5],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: st_kv4_4,
            lhs: st_h4_32,
            rhs: lx,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: st_t4_72,
            lhs: st_t4,
            rhs: c72,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: st_l4,
            lhs: st_kv4_4,
            rhs: c[3],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: st_l4_9,
            lhs: st_l4,
            rhs: c9,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: st_wh4,
            lhs: st_kv4_4,
            rhs: c[7],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: sa_st4_tmp,
            lhs: st_t4_72,
            rhs: st_l4_9,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: sa_st_off4,
            lhs: sa_st4_tmp,
            rhs: st_wh4,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: sg72,
            lhs: sg,
            rhs: c72,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: lx_grp,
            lhs: lx,
            rhs: c[3],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: lx_grp9,
            lhs: lx_grp,
            rhs: c9,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: lx_wh,
            lhs: lx,
            rhs: c[7],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: sa_st8_tmp,
            lhs: sg72,
            rhs: lx_grp9,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: sa_st_off8a,
            lhs: sa_st8_tmp,
            rhs: lx_wh,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: sa_st_off8b,
            lhs: sa_st_off8a,
            rhs: c36,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: sa_rd_base,
            lhs: lane,
            rhs: c9,
        },
        Qwen3SpirvInst::OpBranch(lbl_pass_hdr),
        Qwen3SpirvInst::OpLabel(lbl_pass_hdr),
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_poff,
            pairs: vec![(c[0], lbl_entry), (poff_next, lbl_pass_cont)],
        },
    ]);

    let p_t0 = g.id();
    let in_p = g.id();
    let rem = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: p_t0,
            lhs: t_base,
            rhs: phi_poff,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: in_p,
            lhs: p_t0,
            rhs: p_end,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_pass_merge,
            cont: lbl_pass_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: in_p,
            t: lbl_pass_body,
            f: lbl_pass_merge,
        },
        Qwen3SpirvInst::OpLabel(lbl_pass_body),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ISUB,
            result_type: id_u32,
            result_id: rem,
            lhs: p_end,
            rhs: p_t0,
        },
    ]);

    let ctx = F16BatchEmitCtx {
        id_bool,
        id_u32,
        id_f16,
        id_f32,
        id_v4u32,
        id_v4f16,
        id_v4f32,
        id_ptr_sb_v4f32,
        id_ptr_sb_v4u32,
        id_ptr_sb_u32,
        id_ptr_sb_f32,
        id_ptr_wg_v4f16,
        id_glsl,
        id_var_x,
        id_var_w,
        id_var_s,
        id_var_b,
        id_var_y,
        id_var_sa,
        c,
        c12,
        c15,
        c16,
        c20,
        c24,
        c28,
        c32,
        c_hi_mask,
        c_barsem,
        c_sa_offs,
        cf0,
        lx,
        sg,
        lane,
        st_t4,
        st_kv4_4,
        sa_st_off4,
        sa_st_off8a,
        sa_st_off8b,
        sa_rd_base,
        n_val,
        k_uvec,
        k_vec4,
        k_v4_m1,
        k_u_m1,
        w_rbase,
        g_rbase,
        dr,
        row_ok,
        is_l0,
        has_res,
    };

    // Uniform 5-way specialization: rem<=2 -> T=2, rem<=4 -> T=4, rem==5 -> T=5, rem==6 -> T=6, else T=8
    let cmp_le2 = g.id();
    let lbl_t2 = g.id();
    let lbl_gt2 = g.id();
    let lbl_sel_m1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_le2,
            lhs: rem,
            rhs: c[3],
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_sel_m1,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_le2,
            t: lbl_t2,
            f: lbl_gt2,
        },
        Qwen3SpirvInst::OpLabel(lbl_t2),
    ]);
    emit_f16_tile_block(
        &mut insts,
        &mut g,
        &ctx,
        F16TileBlockSpec {
            tile_t: 2,
            entry_lbl: lbl_t2,
            p_t0,
            p_end,
            lbl_done: lbl_sel_m1,
        },
    );

    let cmp_le4 = g.id();
    let lbl_t4 = g.id();
    let lbl_gt4 = g.id();
    let lbl_sel_m2 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_gt2),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_le4,
            lhs: rem,
            rhs: c[5],
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_sel_m2,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_le4,
            t: lbl_t4,
            f: lbl_gt4,
        },
        Qwen3SpirvInst::OpLabel(lbl_t4),
    ]);
    emit_f16_tile_block(
        &mut insts,
        &mut g,
        &ctx,
        F16TileBlockSpec {
            tile_t: 4,
            entry_lbl: lbl_t4,
            p_t0,
            p_end,
            lbl_done: lbl_sel_m2,
        },
    );

    let cmp_eq5 = g.id();
    let lbl_t5 = g.id();
    let lbl_gt5 = g.id();
    let lbl_sel_m2b = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_gt4),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IEQUAL,
            result_type: id_bool,
            result_id: cmp_eq5,
            lhs: rem,
            rhs: c[5],
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_sel_m2b,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_eq5,
            t: lbl_t5,
            f: lbl_gt5,
        },
        Qwen3SpirvInst::OpLabel(lbl_t5),
    ]);
    emit_f16_tile_block(
        &mut insts,
        &mut g,
        &ctx,
        F16TileBlockSpec {
            tile_t: 5,
            entry_lbl: lbl_t5,
            p_t0,
            p_end,
            lbl_done: lbl_sel_m2b,
        },
    );

    let cmp_le6 = g.id();
    let lbl_t6 = g.id();
    let lbl_t8 = g.id();
    let lbl_sel_m3 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_gt5),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_le6,
            lhs: rem,
            rhs: c[7],
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_sel_m3,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_le6,
            t: lbl_t6,
            f: lbl_t8,
        },
        Qwen3SpirvInst::OpLabel(lbl_t6),
    ]);
    emit_f16_tile_block(
        &mut insts,
        &mut g,
        &ctx,
        F16TileBlockSpec {
            tile_t: 6,
            entry_lbl: lbl_t6,
            p_t0,
            p_end,
            lbl_done: lbl_sel_m3,
        },
    );

    insts.push(Qwen3SpirvInst::OpLabel(lbl_t8));
    emit_f16_tile_block(
        &mut insts,
        &mut g,
        &ctx,
        F16TileBlockSpec {
            tile_t: 8,
            entry_lbl: lbl_t8,
            p_t0,
            p_end,
            lbl_done: lbl_sel_m3,
        },
    );

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_sel_m3),
        Qwen3SpirvInst::OpBranch(lbl_sel_m2b),
        Qwen3SpirvInst::OpLabel(lbl_sel_m2b),
        Qwen3SpirvInst::OpBranch(lbl_sel_m2),
        Qwen3SpirvInst::OpLabel(lbl_sel_m2),
        Qwen3SpirvInst::OpBranch(lbl_sel_m1),
        Qwen3SpirvInst::OpLabel(lbl_sel_m1),
        Qwen3SpirvInst::OpBranch(lbl_pass_cont),
        Qwen3SpirvInst::OpLabel(lbl_pass_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: poff_next,
            lhs: phi_poff,
            rhs: c[8],
        },
        Qwen3SpirvInst::OpBranch(lbl_pass_hdr),
        Qwen3SpirvInst::OpLabel(lbl_pass_merge),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_q4_gemm_batch16_uvec4_bf16", g.bound(), &insts)
}
