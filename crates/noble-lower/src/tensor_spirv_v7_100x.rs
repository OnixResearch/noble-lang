#![forbid(unsafe_code)]
//! Wave 7 Noble 100× Acceleration Kernels (`arch_id = 41..=48`):
//!
//! - `arch_id = 41`: `noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16` — 1-dispatch (`grid.z = top_k`)
//!   fused Q4 MoE `gate_proj + up_proj + SwiGLU` reading `X` once for all `top_k` active experts.
//! - `arch_id = 42`: `noble_moe_fused_down_reduce_q4_uvec4_bf16` — 1-dispatch fused Q4 MoE
//!   weighted-sum `down_proj` across all `top_k` experts (eliminates `top_k` serialized barriers/layer).
//! - `arch_id = 43`: `noble_q4_gemm_batch_uvec4_bf16` — Weight-reusing batched Q4 GEMM (`4`-token
//!   register tile × `grid.z = ceil(B/4)`), powering `B=1..4` speculative verification and small batches
//!   with exact `B=1` algebraic equivalence.
//! - `arch_id = 44`: `noble_rmsnorm_batch_vec4_bf16` — Batched `vec4` `RMSNorm` (`grid.z = B`).
//! - `arch_id = 45`: `noble_gqa_attn_flash8_q4kv_batch_d128` — Batched/paged/causal-tree `Q4-KV`
//!   Flash8 GQA attention (`grid = (num_q_heads, 1, B)` with per-slot `(seq_len, kv_base_pos)`).
//! - `arch_id = 46`: `noble_moe_fused_gate_up_swiglu_q2_uvec4_bf16` — Real 2-bit (`0.3125 B/param`)
//!   1-dispatch (`grid.z = top_k`) fused Q2 MoE `gate_proj + up_proj + SwiGLU`.
//! - `arch_id = 47`: `noble_moe_fused_down_reduce_q2_uvec4_bf16` — Real 2-bit (`0.3125 B/param`)
//!   1-dispatch fused Q2 MoE weighted-sum `down_proj` across all `top_k` experts.
//! - `arch_id = 48`: `noble_q4_gemm_batch16_uvec4_bf16` — True 16-token weight-reusing batched Q4 GEMM
//!   (`grid.z = ceil(B/16)`, 4 KB bank-conflict-free threadgroup accumulators `[16][64]`), reading each
//!   weight `uvec4` ONCE across up to 16 concurrent sequences with zero register spill & exact `B=1` parity.

use crate::spirv_qwen3_borealis::{
    emit_load_bf16_as_f32, finalize_spirv15, Bf16LoadCtx, IdGen, Qwen3SpirvInst, ADDR_LOGICAL,
    BARRIER_WG_ACQREL, BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID, CAP_GROUP_NON_UNIFORM,
    CAP_GROUP_NON_UNIFORM_ARITHMETIC, CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_SHADER,
    CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE, DEC_BINDING, DEC_BLOCK, DEC_BUILTIN, DEC_DESC_SET,
    DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_EXP, GLSL_FMA, GLSL_FMAX, GLSL_INVERSE_SQRT, MEM_VULKAN,
    MODE_LOCAL_SIZE, OP_BITWISE_AND, OP_FADD, OP_FDIV, OP_FMUL, OP_FSUB, OP_IADD, OP_IEQUAL,
    OP_IMUL, OP_INOT_EQUAL, OP_SHIFT_LEFT_LOGICAL, OP_SHIFT_RIGHT_LOGICAL, OP_ULESS_THAN,
    SC_INPUT, SC_PUSH_CONSTANT, SC_STORAGE_BUFFER, SC_WORKGROUP,
};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

pub const BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q4_ARCH_ID: u32 = 41;
pub const BOREALIS_MOE_FUSED_DOWN_REDUCE_Q4_ARCH_ID: u32 = 42;
pub const BOREALIS_Q4_GEMM_BATCH_UVEC4_BF16_ARCH_ID: u32 = 43;
pub const BOREALIS_RMSNORM_BATCH_VEC4_BF16_ARCH_ID: u32 = 44;
pub const BOREALIS_GQA_ATTN_FLASH8_Q4KV_BATCH_D128_ARCH_ID: u32 = 45;
pub const BOREALIS_MOE_FUSED_GATE_UP_SWIGLU_Q2_ARCH_ID: u32 = 46;
pub const BOREALIS_MOE_FUSED_DOWN_REDUCE_Q2_ARCH_ID: u32 = 47;
pub const BOREALIS_Q4_GEMM_BATCH16_UVEC4_BF16_ARCH_ID: u32 = 48;

#[derive(Clone, Copy)]
struct QuantDotCtx<'a> {
    bits: u32,
    bf16_ctx: Bf16LoadCtx,
    id_uvec4: u32,
    id_ptr_sb_uvec4: u32,
    id_glsl: u32,
    c0: u32,
    c_mask: u32,
    cf0: u32,
    shifts: &'a [u32],
}

#[derive(Clone, Copy)]
struct QuantDotArgs<'a> {
    var_w: u32,
    var_s: u32,
    var_b: u32,
    w_idx: u32,
    g_idx: u32,
    x_floats: &'a [u32],
    xsum: u32,
    acc_in: u32,
}

/// Emit a quantized `uvec4` dot accumulation (`bits = 4`: 32 weights/uvec4; `bits = 2`: 64 weights/uvec4;
/// both `group_size = 64`, MLX affine BF16 scale + bias) against pre-loaded `x_floats`.
fn emit_uvec4_quant_dot(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    ctx: QuantDotCtx<'_>,
    args: QuantDotArgs<'_>,
) -> u32 {
    let ptr_w = g.id();
    let w_vec = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain {
            result_type: ctx.id_ptr_sb_uvec4,
            result_id: ptr_w,
            base: args.var_w,
            indexes: vec![ctx.c0, args.w_idx],
        },
        Qwen3SpirvInst::OpLoad { result_type: ctx.id_uvec4, result_id: w_vec, ptr: ptr_w },
    ]);
    let scale = emit_load_bf16_as_f32(g, insts, ctx.bf16_ctx, args.var_s, args.g_idx);
    let bias = emit_load_bf16_as_f32(g, insts, ctx.bf16_ctx, args.var_b, args.g_idx);

    let per_word = 32 / ctx.bits;
    let mut dq = ctx.cf0;
    for wi in 0..4usize {
        let word = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract {
            result_type: ctx.bf16_ctx.id_u32,
            result_id: word,
            composite: w_vec,
            index: wi as u32,
        });
        for ni in 0..(per_word as usize) {
            let code = if ni == 0 {
                let m = g.id();
                insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_BITWISE_AND,
                    result_type: ctx.bf16_ctx.id_u32,
                    result_id: m,
                    lhs: word,
                    rhs: ctx.c_mask,
                });
                m
            } else if ni + 1 == (per_word as usize) {
                let s = g.id();
                insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_SHIFT_RIGHT_LOGICAL,
                    result_type: ctx.bf16_ctx.id_u32,
                    result_id: s,
                    lhs: word,
                    rhs: ctx.shifts[ni - 1],
                });
                s
            } else {
                let s = g.id();
                let m = g.id();
                insts.extend([
                    Qwen3SpirvInst::OpBinary {
                        opcode: OP_SHIFT_RIGHT_LOGICAL,
                        result_type: ctx.bf16_ctx.id_u32,
                        result_id: s,
                        lhs: word,
                        rhs: ctx.shifts[ni - 1],
                    },
                    Qwen3SpirvInst::OpBinary {
                        opcode: OP_BITWISE_AND,
                        result_type: ctx.bf16_ctx.id_u32,
                        result_id: m,
                        lhs: s,
                        rhs: ctx.c_mask,
                    },
                ]);
                m
            };
            let qf = g.id();
            let xv = args.x_floats[wi * (per_word as usize) + ni];
            insts.push(Qwen3SpirvInst::OpConvertUToF {
                result_type: ctx.bf16_ctx.id_f32,
                result_id: qf,
                val: code,
            });
            dq = if wi == 0 && ni == 0 {
                let p = g.id();
                insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_FMUL,
                    result_type: ctx.bf16_ctx.id_f32,
                    result_id: p,
                    lhs: qf,
                    rhs: xv,
                });
                p
            } else {
                let f = g.id();
                insts.push(Qwen3SpirvInst::OpExtInst {
                    result_type: ctx.bf16_ctx.id_f32,
                    result_id: f,
                    ext_set: ctx.id_glsl,
                    inst: GLSL_FMA,
                    operands: vec![qf, xv, dq],
                });
                f
            };
        }
    }
    let t1 = g.id();
    let t2 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpExtInst {
            result_type: ctx.bf16_ctx.id_f32,
            result_id: t1,
            ext_set: ctx.id_glsl,
            inst: GLSL_FMA,
            operands: vec![dq, scale, args.acc_in],
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: ctx.bf16_ctx.id_f32,
            result_id: t2,
            ext_set: ctx.id_glsl,
            inst: GLSL_FMA,
            operands: vec![args.xsum, bias, t1],
        },
    ]);
    t2
}

/// Emit quarter-warp (8-lane) subgroup XOR reduction (`xor 4, 2, 1`).
fn emit_qwarp8_reduce(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    id_f32: u32,
    c3: u32,
    c4: u32,
    c2: u32,
    c1: u32,
    val: u32,
) -> u32 {
    let mut cur = val;
    for xor_c in [c4, c2, c1] {
        let sh = g.id();
        let sm = g.id();
        insts.extend([
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor {
                result_type: id_f32,
                result_id: sh,
                exec_scope: c3,
                val: cur,
                mask: xor_c,
            },
            Qwen3SpirvInst::OpBinary {
                opcode: OP_FADD,
                result_type: id_f32,
                result_id: sm,
                lhs: cur,
                rhs: sh,
            },
        ]);
        cur = sm;
    }
    cur
}

/// Shared builder for `arch_id = 41` (`bits = 4`) and `arch_id = 46` (`bits = 2`):
/// 1-dispatch (`grid = (1, N.div_ceil(8), top_k)`) fused MoE `gate_proj + up_proj + SwiGLU`.
///
/// - Bindings (9): `0: X (vec4[])`, `1: Wg (uvec4[])`, `2: Sg (u32[])`, `3: Bg (u32[])`,
///   `4: Wu (uvec4[])`, `5: Su (u32[])`, `6: Bu (u32[])`, `7: Y (f32[])`, `8: EIDS (u32[])`.
/// - Push constants: `[N (moe_inter), K (hidden_size), 0, 0]`.
pub fn compile_moe_fused_gate_up_swiglu_impl(
    entry_name: &str,
    bits: u32,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    if !matches!(bits, 4 | 2) {
        return Err(TensorKernelError::SpirvValidation(format!(
            "unsupported MoE gate+up bits={bits} (expected 4 or 2)"
        )));
    }
    let w_per_uvec4 = 128 / bits; // 32 for Q4, 64 for Q2
    let x_vec4s = (w_per_uvec4 / 4) as usize; // 8 for Q4, 16 for Q2
    let k_uvec_shift = if bits == 4 { 5u32 } else { 6u32 };
    let x_vec_shift = if bits == 4 { 3u32 } else { 4u32 };
    let g_shift = if bits == 4 { 1u32 } else { 0u32 }; // gs=64 -> k_vec>>1 for Q4, k_vec for Q2

    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(1400);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_uvec4 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_u32 = g.id();
    let id_ra_f32 = g.id();
    let id_ra_uvec4 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_f32 = g.id();
    let id_sb_uvec4 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_ptr_sb_uvec4_st = g.id();
    let id_ptr_sb_uvec4 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_wg = g.id();
    let var_sg = g.id();
    let var_bg = g.id();
    let var_wu = g.id();
    let var_su = g.id();
    let var_bu = g.id();
    let var_y = g.id();
    let var_eids = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu,
                var_y, var_eids,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 2, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu, var_y, var_eids]
        .into_iter()
        .enumerate()
    {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec4, component: id_u32, count: 4 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec4, element: id_uvec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec4, members: vec![id_ra_uvec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c6 = mk_u(6);
    let c7 = mk_u(7);
    let c8 = mk_u(8);
    let c_mask = mk_u((1u32 << bits) - 1);
    let c_ku_sh = mk_u(k_uvec_shift);
    let c_xv_sh = mk_u(x_vec_shift);
    let c_g_sh = mk_u(g_shift);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let per_word = 32 / bits;
    let shifts: Vec<u32> = (1..per_word).map(|k| mk_u(k * bits)).collect();
    let x_offs: Vec<u32> = (0..(x_vec4s as u32)).map(&mut mk_u).collect();

    let cf0 = g.id();
    let cf1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf1, word: 1.0_f32.to_bits() },
    ]);

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_x, SC_STORAGE_BUFFER),
        (id_ptr_sb_uvec4_st, var_wg, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_sg, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_bg, SC_STORAGE_BUFFER),
        (id_ptr_sb_uvec4_st, var_wu, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_su, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_bu, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_y, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_eids, SC_STORAGE_BUFFER),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_after_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_wgz = g.id();
    let slot = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let qw = g.id();
    let ly4 = g.id();
    let lg_local = g.id();
    let wgy8 = g.id();
    let row = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let row_ok = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgz, base: var_wg_id, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: slot, ptr: p_wgz },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lx, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lx, ptr: p_lx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c7 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: qw, lhs: lx, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly4, lhs: ly, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: lg_local, lhs: ly4, rhs: qw },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy8, lhs: wg_y, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy8, rhs: lg_local },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_in),
    ]);

    let p_eid = g.id();
    let eid = g.id();
    let e_base = g.id();
    let flat_row = g.id();
    let k_uvec = g.id();
    let k_groups = g.id();
    let w_row_base = g.id();
    let g_row_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: p_eid, base: var_eids, indexes: vec![c0, slot] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: eid, ptr: p_eid },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: e_base, lhs: eid, rhs: n_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: flat_row, lhs: e_base, rhs: row },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec, lhs: k_val, rhs: c_ku_sh },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_row_base, lhs: flat_row, rhs: k_uvec },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_row_base, lhs: flat_row, rhs: k_groups },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_ag = g.id();
    let ag_next = g.id();
    let phi_au = g.id();
    let au_next = g.id();
    let cmp_k = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_ag, pairs: vec![(cf0, lbl_in), (ag_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_au, pairs: vec![(cf0, lbl_in), (au_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let x_base = g.id();
    insts.push(Qwen3SpirvInst::OpBinary {
        opcode: OP_SHIFT_LEFT_LOGICAL,
        result_type: id_u32,
        result_id: x_base,
        lhs: phi_k,
        rhs: c_xv_sh,
    });
    let mut x_floats = Vec::with_capacity(x_vec4s * 4);
    let mut xsum = cf0;
    for vi in 0..x_vec4s {
        let xi = if vi == 0 {
            x_base
        } else {
            let idx = g.id();
            insts.push(Qwen3SpirvInst::OpBinary {
                opcode: OP_IADD,
                result_type: id_u32,
                result_id: idx,
                lhs: x_base,
                rhs: x_offs[vi],
            });
            idx
        };
        let px = g.id();
        let xv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: px, base: var_x, indexes: vec![c0, xi] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: px },
        ]);
        for c in 0..4u32 {
            let xc = g.id();
            insts.push(Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv, index: c });
            x_floats.push(xc);
            xsum = if vi == 0 && c == 0 {
                xc
            } else {
                let s = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: s, lhs: xsum, rhs: xc });
                s
            };
        }
    }

    let w_idx = g.id();
    let g_off = if g_shift == 0 {
        phi_k
    } else {
        let s = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: phi_k, rhs: c_g_sh });
        s
    };
    let g_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_row_base, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_row_base, rhs: g_off },
    ]);

    let bf16_ctx = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let qctx = QuantDotCtx {
        bits, bf16_ctx, id_uvec4, id_ptr_sb_uvec4, id_glsl, c0, c_mask, cf0, shifts: &shifts,
    };
    let new_ag = emit_uvec4_quant_dot(
        &mut g, &mut insts, qctx,
        QuantDotArgs { var_w: var_wg, var_s: var_sg, var_b: var_bg, w_idx, g_idx, x_floats: &x_floats, xsum, acc_in: phi_ag },
    );
    let new_au = emit_uvec4_quant_dot(
        &mut g, &mut insts, qctx,
        QuantDotArgs { var_w: var_wu, var_s: var_su, var_b: var_bu, w_idx, g_idx, x_floats: &x_floats, xsum, acc_in: phi_au },
    );

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: ag_next, lhs: new_ag, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: au_next, lhs: new_au, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    let tot_g = emit_qwarp8_reduce(&mut g, &mut insts, id_f32, c3, c4, c2, c1, phi_ag);
    let tot_u = emit_qwarp8_reduce(&mut g, &mut insts, id_f32, c3, c4, c2, c1, phi_au);

    let is_l0 = g.id();
    let neg_g = g.id();
    let exp_ng = g.id();
    let denom = g.id();
    let silu_g = g.id();
    let out_val = g.id();
    let slot_off = g.id();
    let y_idx = g.id();
    let py = g.id();

    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpFNegate { result_type: id_f32, result_id: neg_g, val: tot_g },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: exp_ng, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![neg_g] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: denom, lhs: cf1, rhs: exp_ng },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: silu_g, lhs: tot_g, rhs: denom },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: out_val, lhs: silu_g, rhs: tot_u },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: slot_off, lhs: slot, rhs: n_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: slot_off, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: py, base: var_y, indexes: vec![c0, y_idx] },
        Qwen3SpirvInst::OpStore { ptr: py, obj: out_val },
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15(entry_name, g.bound(), &insts)
}

/// Shared builder for `arch_id = 42` (`bits = 4`) and `arch_id = 47` (`bits = 2`):
/// 1-dispatch (`grid = (1, N.div_ceil(8), 1)`) fused MoE weighted-sum `down_proj` across all `top_k` experts.
///
/// - Bindings (7): `0: X (vec4[], top_k * K)`, `1: W (uvec4[])`, `2: S (u32[])`, `3: B (u32[])`,
///   `4: Y (f32[], N)`, `5: EIDS (u32[])`, `6: EWTS (f32[])`.
/// - Push constants: `[N (hidden_size), K (moe_inter), top_k, add_res]`.
pub fn compile_moe_fused_down_reduce_impl(
    entry_name: &str,
    bits: u32,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    if !matches!(bits, 4 | 2) {
        return Err(TensorKernelError::SpirvValidation(format!(
            "unsupported MoE down bits={bits} (expected 4 or 2)"
        )));
    }
    let w_per_uvec4 = 128 / bits;
    let x_vec4s = (w_per_uvec4 / 4) as usize;
    let k_uvec_shift = if bits == 4 { 5u32 } else { 6u32 };
    let x_vec_shift = if bits == 4 { 3u32 } else { 4u32 };
    let g_shift = if bits == 4 { 1u32 } else { 0u32 };

    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(1100);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_uvec4 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_u32 = g.id();
    let id_ra_f32 = g.id();
    let id_ra_uvec4 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_f32 = g.id();
    let id_sb_uvec4 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_ptr_sb_uvec4_st = g.id();
    let id_ptr_sb_uvec4 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_w = g.id();
    let var_s = g.id();
    let var_b = g.id();
    let var_y = g.id();
    let var_eids = g.id();
    let var_ewts = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y, var_eids, var_ewts],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 2, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_w, var_s, var_b, var_y, var_eids, var_ewts].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec4, component: id_u32, count: 4 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec4, element: id_uvec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec4, members: vec![id_ra_uvec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c6 = mk_u(6);
    let c7 = mk_u(7);
    let c8 = mk_u(8);
    let c_mask = mk_u((1u32 << bits) - 1);
    let c_ku_sh = mk_u(k_uvec_shift);
    let c_xv_sh = mk_u(x_vec_shift);
    let c_g_sh = mk_u(g_shift);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let per_word = 32 / bits;
    let shifts: Vec<u32> = (1..per_word).map(|k| mk_u(k * bits)).collect();
    let x_offs: Vec<u32> = (0..(x_vec4s as u32)).map(&mut mk_u).collect();

    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_x, SC_STORAGE_BUFFER),
        (id_ptr_sb_uvec4_st, var_w, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_s, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_b, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_y, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_eids, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_ewts, SC_STORAGE_BUFFER),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_shdr = g.id();
    let lbl_sbody = g.id();
    let lbl_khdr = g.id();
    let lbl_kbody = g.id();
    let lbl_kcont = g.id();
    let lbl_kmerge = g.id();
    let lbl_scont = g.id();
    let lbl_smerge = g.id();
    let lbl_l0 = g.id();
    let lbl_res = g.id();
    let lbl_ow = g.id();
    let lbl_rmerge = g.id();
    let lbl_after_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let qw = g.id();
    let ly4 = g.id();
    let lg_local = g.id();
    let wgy8 = g.id();
    let row = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_tk = g.id();
    let top_k = g.id();
    let p_add = g.id();
    let add_res = g.id();
    let row_ok = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lx, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lx, ptr: p_lx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c7 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: qw, lhs: lx, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly4, lhs: ly, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: lg_local, lhs: ly4, rhs: qw },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy8, lhs: wg_y, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy8, rhs: lg_local },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_tk, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: top_k, ptr: p_tk },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_add, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: add_res, ptr: p_add },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_in),
    ]);

    let k_uvec = g.id();
    let k_groups = g.id();
    let k_vec4 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec, lhs: k_val, rhs: c_ku_sh },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_vec4, lhs: k_val, rhs: c2 },
        Qwen3SpirvInst::OpBranch(lbl_shdr),
    ]);

    // Outer loop: slot = 0..top_k
    let phi_slot = g.id();
    let slot_next = g.id();
    let phi_tot = g.id();
    let tot_next = g.id();
    let cmp_slot = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_shdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_slot, pairs: vec![(c0, lbl_in), (slot_next, lbl_scont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_tot, pairs: vec![(cf0, lbl_in), (tot_next, lbl_scont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_slot, lhs: phi_slot, rhs: top_k },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_smerge, cont: lbl_scont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_slot, t: lbl_sbody, f: lbl_smerge },
        Qwen3SpirvInst::OpLabel(lbl_sbody),
    ]);

    let p_eid = g.id();
    let eid = g.id();
    let p_ewt = g.id();
    let ewt = g.id();
    let e_base = g.id();
    let flat_row = g.id();
    let w_row_base = g.id();
    let g_row_base = g.id();
    let x_slot_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: p_eid, base: var_eids, indexes: vec![c0, phi_slot] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: eid, ptr: p_eid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: p_ewt, base: var_ewts, indexes: vec![c0, phi_slot] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: ewt, ptr: p_ewt },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: e_base, lhs: eid, rhs: n_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: flat_row, lhs: e_base, rhs: row },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_row_base, lhs: flat_row, rhs: k_uvec },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_row_base, lhs: flat_row, rhs: k_groups },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: x_slot_base, lhs: phi_slot, rhs: k_vec4 },
        Qwen3SpirvInst::OpBranch(lbl_khdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_acc = g.id();
    let acc_next = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_khdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_sbody), (k_next, lbl_kcont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_acc, pairs: vec![(cf0, lbl_sbody), (acc_next, lbl_kcont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_kmerge, cont: lbl_kcont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_kbody, f: lbl_kmerge },
        Qwen3SpirvInst::OpLabel(lbl_kbody),
    ]);

    let x_koff = g.id();
    let x_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_koff, lhs: phi_k, rhs: c_xv_sh },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: x_base, lhs: x_slot_base, rhs: x_koff },
    ]);
    let mut x_floats = Vec::with_capacity(x_vec4s * 4);
    let mut xsum = cf0;
    for vi in 0..x_vec4s {
        let xi = if vi == 0 {
            x_base
        } else {
            let idx = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: idx, lhs: x_base, rhs: x_offs[vi] });
            idx
        };
        let px = g.id();
        let xv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: px, base: var_x, indexes: vec![c0, xi] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: px },
        ]);
        for c in 0..4u32 {
            let xc = g.id();
            insts.push(Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv, index: c });
            x_floats.push(xc);
            xsum = if vi == 0 && c == 0 {
                xc
            } else {
                let s = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: s, lhs: xsum, rhs: xc });
                s
            };
        }
    }

    let w_idx = g.id();
    let g_off = if g_shift == 0 {
        phi_k
    } else {
        let s = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: phi_k, rhs: c_g_sh });
        s
    };
    let g_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_row_base, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_row_base, rhs: g_off },
    ]);

    let bf16_ctx = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let qctx = QuantDotCtx {
        bits, bf16_ctx, id_uvec4, id_ptr_sb_uvec4, id_glsl, c0, c_mask, cf0, shifts: &shifts,
    };
    let new_acc = emit_uvec4_quant_dot(
        &mut g, &mut insts, qctx,
        QuantDotArgs { var_w, var_s, var_b, w_idx, g_idx, x_floats: &x_floats, xsum, acc_in: phi_acc },
    );

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_kcont),
        Qwen3SpirvInst::OpLabel(lbl_kcont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: acc_next, lhs: new_acc, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_khdr),
        Qwen3SpirvInst::OpLabel(lbl_kmerge),
        // Accumulate weighted expert partial into phi_tot
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: tot_next,
            ext_set: id_glsl,
            inst: GLSL_FMA,
            operands: vec![ewt, phi_acc, phi_tot],
        },
        Qwen3SpirvInst::OpBranch(lbl_scont),
        Qwen3SpirvInst::OpLabel(lbl_scont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: slot_next, lhs: phi_slot, rhs: c1 },
        Qwen3SpirvInst::OpBranch(lbl_shdr),
        Qwen3SpirvInst::OpLabel(lbl_smerge),
    ]);

    let reduced = emit_qwarp8_reduce(&mut g, &mut insts, id_f32, c3, c4, c2, c1, phi_tot);

    let is_l0 = g.id();
    let is_res = g.id();
    let py = g.id();
    let old_y = g.id();
    let sum_y = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: py, base: var_y, indexes: vec![c0, row] },
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: is_res, lhs: add_res, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_res, t: lbl_res, f: lbl_ow },
        Qwen3SpirvInst::OpLabel(lbl_res),
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: py },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: reduced },
        Qwen3SpirvInst::OpStore { ptr: py, obj: sum_y },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_ow),
        Qwen3SpirvInst::OpStore { ptr: py, obj: reduced },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_rmerge),
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15(entry_name, g.bound(), &insts)
}

/// `arch_id = 41`: 1-dispatch (`grid.z = top_k`) fused Q4 MoE `gate+up+SwiGLU`.
pub fn compile_borealis_moe_fused_gate_up_swiglu_q4_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_moe_fused_gate_up_swiglu_impl("noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16", 4)
}

/// `arch_id = 42`: 1-dispatch fused Q4 MoE weighted-sum `down_proj` across all `top_k` experts.
pub fn compile_borealis_moe_fused_down_reduce_q4_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_moe_fused_down_reduce_impl("noble_moe_fused_down_reduce_q4_uvec4_bf16", 4)
}

/// `arch_id = 46`: Wave 3 real 2-bit (`0.3125 B/param`) 1-dispatch fused Q2 MoE `gate+up+SwiGLU`.
pub fn compile_borealis_moe_fused_gate_up_swiglu_q2_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_moe_fused_gate_up_swiglu_impl("noble_moe_fused_gate_up_swiglu_q2_uvec4_bf16", 2)
}

/// `arch_id = 47`: Wave 3 real 2-bit (`0.3125 B/param`) 1-dispatch fused Q2 MoE weighted-sum `down_proj`.
pub fn compile_borealis_moe_fused_down_reduce_q2_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_moe_fused_down_reduce_impl("noble_moe_fused_down_reduce_q2_uvec4_bf16", 2)
}

/// `arch_id = 43`: Weight-reusing Batched Q4 GEMM (`4`-token register tile × `grid.z = ceil(B/4)`).
///
/// - Handles ANY `B ∈ 1..=256` (continuous batching AND 1–8 token speculative verification)
///   reading each `uvec4` weight word ONCE per 4-token tile.
/// - Bindings (5): `0: X (vec4[], B*K)`, `1: W (uvec4[])`, `2: S (u32[])`, `3: B (u32[])`, `4: Y (f32[], B*N)`.
/// - Push constants: `[N, K, (B << 1) | add_res, dst_off]`.
/// - `LocalSize = (32, 2, 1)`, 16 lanes/row (`4` rows/WG), Grid: `(1, N.div_ceil(4), B.div_ceil(4))`.
pub fn compile_borealis_q4_gemm_batch_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(1400);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_uvec4 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_u32 = g.id();
    let id_ra_f32 = g.id();
    let id_ra_uvec4 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_f32 = g.id();
    let id_sb_uvec4 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_ptr_sb_uvec4_st = g.id();
    let id_ptr_sb_uvec4 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_w = g.id();
    let var_s = g.id();
    let var_b = g.id();
    let var_y = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_q4_gemm_batch_uvec4_bf16".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 2, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_w, var_s, var_b, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec4, component: id_u32, count: 4 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec4, element: id_uvec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec4, members: vec![id_ra_uvec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c5 = mk_u(5);
    let c6 = mk_u(6);
    let c7 = mk_u(7);
    let c8 = mk_u(8);
    let c12 = mk_u(12);
    let c15 = mk_u(15);
    let c16 = mk_u(16);
    let c20 = mk_u(20);
    let c24 = mk_u(24);
    let c28 = mk_u(28);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });
    let shifts = [c4, c8, c12, c16, c20, c24, c28];
    let x_offs = [c0, c1, c2, c3, c4, c5, c6, c7];

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_x, SC_STORAGE_BUFFER),
        (id_ptr_sb_uvec4_st, var_w, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_s, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_b, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_y, SC_STORAGE_BUFFER),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_after_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_wgz = g.id();
    let wg_z = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let hw = g.id();
    let ly2 = g.id();
    let local_row = g.id();
    let wgy4 = g.id();
    let row = g.id();
    let t_base = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_fb = g.id();
    let fb_val = g.id();
    let batch_n = g.id();
    let add_res = g.id();
    let p_doff = g.id();
    let dst_off = g.id();
    let row_ok = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgz, base: var_wg_id, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_z, ptr: p_wgz },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lx, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lx, ptr: p_lx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: hw, lhs: lx, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly2, lhs: ly, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: local_row, lhs: ly2, rhs: hw },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy4, lhs: wg_y, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy4, rhs: local_row },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: t_base, lhs: wg_z, rhs: c2 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_fb, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: fb_val, ptr: p_fb },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: batch_n, lhs: fb_val, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: add_res, lhs: fb_val, rhs: c1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_in),
    ]);

    let k_uvec = g.id();
    let k_groups = g.id();
    let k_vec4 = g.id();
    let w_row_base = g.id();
    let g_row_base = g.id();
    // Safe clamped token indices for t_base + {0,1,2,3} (clamp to t_base when out of batch_n so X reads never OOB)
    let mut t_idx = [0u32; 4];
    let mut t_valid = [0u32; 4];
    let mut x_tok_base = [0u32; 4];
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_vec4, lhs: k_val, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_row_base, lhs: row, rhs: k_uvec },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_row_base, lhs: row, rhs: k_groups },
    ]);
    let t_offs = [c0, c1, c2, c3];
    for t in 0..4usize {
        let cand = if t == 0 {
            t_base
        } else {
            let s = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: s, lhs: t_base, rhs: t_offs[t] });
            s
        };
        let ok = g.id();
        let clamped = g.id();
        let xb = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: ok, lhs: cand, rhs: batch_n },
            Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: clamped, cond: ok, obj1: cand, obj2: t_base },
            Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: xb, lhs: clamped, rhs: k_vec4 },
        ]);
        t_idx[t] = cand;
        t_valid[t] = ok;
        x_tok_base[t] = xb;
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    let phi_k = g.id();
    let k_next = g.id();
    let phi_acc = [g.id(), g.id(), g.id(), g.id()];
    let acc_next = [g.id(), g.id(), g.id(), g.id()];
    let cmp_k = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] },
    ]);
    for t in 0..4 {
        insts.push(Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_acc[t], pairs: vec![(cf0, lbl_in), (acc_next[t], lbl_cont)] });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    // Load 1 weight uvec4 + scale + bias ONCE and unpack all 32 nibbles as f32 ONCE!
    let w_idx = g.id();
    let g_off = g.id();
    let g_idx = g.id();
    let ptr_w = g.id();
    let w_vec = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_row_base, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_row_base, rhs: g_off },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_uvec4, result_id: ptr_w, base: var_w, indexes: vec![c0, w_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_uvec4, result_id: w_vec, ptr: ptr_w },
    ]);
    let bf16_ctx = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let scale = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_s, g_idx);
    let bias = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_b, g_idx);

    let mut qf_arr = [0u32; 32];
    for wi in 0..4usize {
        let word = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: word, composite: w_vec, index: wi as u32 });
        for ni in 0..8usize {
            let nib = match ni {
                0 => {
                    let m = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: word, rhs: c15 });
                    m
                }
                7 => {
                    let s = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: shifts[6] });
                    s
                }
                _ => {
                    let s = g.id();
                    let m = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: shifts[ni - 1] },
                        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: s, rhs: c15 },
                    ]);
                    m
                }
            };
            let qf = g.id();
            insts.push(Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: qf, val: nib });
            qf_arr[wi * 8 + ni] = qf;
        }
    }

    let x_koff = g.id();
    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_koff, lhs: phi_k, rhs: c3 });

    let mut new_acc = [0u32; 4];
    for t in 0..4usize {
        let xb = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: xb, lhs: x_tok_base[t], rhs: x_koff });
        let mut dq = cf0;
        let mut xsum = cf0;
        for vi in 0..8usize {
            let xi = if vi == 0 {
                xb
            } else {
                let s = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: s, lhs: xb, rhs: x_offs[vi] });
                s
            };
            let px = g.id();
            let xv = g.id();
            insts.extend([
                Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: px, base: var_x, indexes: vec![c0, xi] },
                Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: px },
            ]);
            for c in 0..4usize {
                let xc = g.id();
                insts.push(Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv, index: c as u32 });
                xsum = if vi == 0 && c == 0 {
                    xc
                } else {
                    let s = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: s, lhs: xsum, rhs: xc });
                    s
                };
                let qf = qf_arr[vi * 4 + c];
                dq = if vi == 0 && c == 0 {
                    let p = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: p, lhs: qf, rhs: xc });
                    p
                } else {
                    let f = g.id();
                    insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: f, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![qf, xc, dq] });
                    f
                };
            }
        }
        let t1 = g.id();
        let t2 = g.id();
        insts.extend([
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: t1, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![dq, scale, phi_acc[t]] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: t2, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xsum, bias, t1] },
        ]);
        new_acc[t] = t2;
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
    ]);
    for t in 0..4 {
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: acc_next[t], lhs: new_acc[t], rhs: cf0 });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c16 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    // 16-lane half-warp XOR reduce (xor 8, 4, 2, 1) for each of the 4 batch slots
    let mut reduced = [0u32; 4];
    for t in 0..4 {
        let mut cur = phi_acc[t];
        for xor_c in [c8, c4, c2, c1] {
            let sh = g.id();
            let sm = g.id();
            insts.extend([
                Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_f32, result_id: sh, exec_scope: c3, val: cur, mask: xor_c },
                Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sm, lhs: cur, rhs: sh },
            ]);
            cur = sm;
        }
        reduced[t] = cur;
    }

    let is_l0 = g.id();
    let is_res = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: is_res, lhs: add_res, rhs: c0 },
    ]);

    for t in 0..4usize {
        let lbl_wt = g.id();
        let lbl_res = g.id();
        let lbl_ow = g.id();
        let lbl_rm = g.id();
        let lbl_next = g.id();
        let tn = g.id();
        let y0 = g.id();
        let yi = g.id();
        let py = g.id();
        let old_y = g.id();
        let sum_y = g.id();
        insts.extend([
            Qwen3SpirvInst::OpSelectionMerge { merge: lbl_next, control: 0 },
            Qwen3SpirvInst::OpBranchConditional { cond: t_valid[t], t: lbl_wt, f: lbl_next },
            Qwen3SpirvInst::OpLabel(lbl_wt),
            Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: tn, lhs: t_idx[t], rhs: n_val },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y0, lhs: dst_off, rhs: tn },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: yi, lhs: y0, rhs: row },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: py, base: var_y, indexes: vec![c0, yi] },
            Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rm, control: 0 },
            Qwen3SpirvInst::OpBranchConditional { cond: is_res, t: lbl_res, f: lbl_ow },
            Qwen3SpirvInst::OpLabel(lbl_res),
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: py },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: reduced[t] },
            Qwen3SpirvInst::OpStore { ptr: py, obj: sum_y },
            Qwen3SpirvInst::OpBranch(lbl_rm),
            Qwen3SpirvInst::OpLabel(lbl_ow),
            Qwen3SpirvInst::OpStore { ptr: py, obj: reduced[t] },
            Qwen3SpirvInst::OpBranch(lbl_rm),
            Qwen3SpirvInst::OpLabel(lbl_rm),
            Qwen3SpirvInst::OpBranch(lbl_next),
            Qwen3SpirvInst::OpLabel(lbl_next),
        ]);
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_q4_gemm_batch_uvec4_bf16", g.bound(), &insts)
}

/// `arch_id = 44`: Batched `vec4` `RMSNorm` (`grid = (1, 1, B)`), normalizing all `B` tokens in 1 dispatch.
///
/// - Bindings (3): `0: X (vec4[], B*N)`, `1: W (uvec2[], N/2 BF16 pairs)`, `2: Y (vec4[], B*N)`.
/// - Push constants: `[N, eps_bits, 0, 0]`. `LocalSize = (256, 1, 1)`.
pub fn compile_borealis_rmsnorm_batch_vec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(340);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec2 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_vec4 = g.id();
    let id_ra_uvec2 = g.id();
    let id_sb_vec4 = g.id();
    let id_sb_uvec2 = g.id();
    let id_pc_st = g.id();

    let c8 = g.id();
    let id_arr_f8 = g.id();
    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_sb_uvec2_st = g.id();
    let id_ptr_sb_uvec2 = g.id();
    let id_ptr_wg_arr = g.id();
    let id_ptr_wg_f = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_w = g.id();
    let var_y = g.id();
    let var_wg = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_rmsnorm_batch_vec4_bf16".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_y, var_wg],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![256, 1, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec2, decoration: DEC_ARRAY_STRIDE, literals: vec![8] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec2, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec2, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_w, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec2, component: id_u32, count: 2 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f8, element: id_f32, length_id: c8 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec2, element: id_uvec2 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec2, members: vec![id_ra_uvec2] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec2_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec2, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_arr, storage_class: SC_WORKGROUP, pointee: id_arr_f8 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f, storage_class: SC_WORKGROUP, pointee: id_f32 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c5 = mk_u(5);
    let c6 = mk_u(6);
    let c7 = mk_u(7);
    let c16 = mk_u(16);
    let c31 = mk_u(31);
    let c256 = mk_u(256);
    let c_bar = mk_u(BARRIER_WG_ACQREL);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });
    let c_slots = [c0, c1, c2, c3, c4, c5, c6, c7];

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_x, SC_STORAGE_BUFFER),
        (id_ptr_sb_uvec2_st, var_w, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec4_st, var_y, SC_STORAGE_BUFFER),
        (id_ptr_wg_arr, var_wg, SC_WORKGROUP),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_h1 = g.id();
    let lbl_b1 = g.id();
    let lbl_c1 = g.id();
    let lbl_m1 = g.id();
    let lbl_store_sg = g.id();
    let lbl_after_sg = g.id();
    let lbl_h2 = g.id();
    let lbl_b2 = g.id();
    let lbl_c2 = g.id();
    let lbl_m2 = g.id();

    let p_wgz = g.id();
    let b_idx = g.id();
    let p_tid = g.id();
    let tid = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let n_v4 = g.id();
    let tok_v4_base = g.id();
    let p_eps = g.id();
    let eps_u = g.id();
    let eps_f = g.id();
    let lane = g.id();
    let sg_id = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgz, base: var_wg_id, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: b_idx, ptr: p_wgz },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_tid, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: tid, ptr: p_tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: n_v4, lhs: n_val, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: tok_v4_base, lhs: b_idx, rhs: n_v4 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_eps, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: eps_u, ptr: p_eps },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: eps_f, val: eps_u },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: tid, rhs: c31 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: sg_id, lhs: tid, rhs: c5 },
        Qwen3SpirvInst::OpBranch(lbl_h1),
    ]);

    let phi_i1 = g.id();
    let phi_ss = g.id();
    let i1_next = g.id();
    let ss_next = g.id();
    let cmp1 = g.id();
    let x1_idx = g.id();
    let px1 = g.id();
    let xv1 = g.id();
    let mut ss_cur = phi_ss;
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_h1),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i1, pairs: vec![(tid, lbl_entry), (i1_next, lbl_c1)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_ss, pairs: vec![(cf0, lbl_entry), (ss_next, lbl_c1)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp1, lhs: phi_i1, rhs: n_v4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_m1, cont: lbl_c1, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp1, t: lbl_b1, f: lbl_m1 },
        Qwen3SpirvInst::OpLabel(lbl_b1),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: x1_idx, lhs: tok_v4_base, rhs: phi_i1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: px1, base: var_x, indexes: vec![c0, x1_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv1, ptr: px1 },
    ]);
    for c in 0..4u32 {
        let xc = g.id();
        let next_s = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv1, index: c },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: next_s, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xc, xc, ss_cur] },
        ]);
        ss_cur = next_s;
    }
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_c1),
        Qwen3SpirvInst::OpLabel(lbl_c1),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: ss_next, lhs: ss_cur, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: i1_next, lhs: phi_i1, rhs: c256 },
        Qwen3SpirvInst::OpBranch(lbl_h1),
        Qwen3SpirvInst::OpLabel(lbl_m1),
    ]);

    let sg_sum = g.id();
    let is_l0 = g.id();
    let p_wg = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: sg_sum, exec_scope: c3, group_op: 0, val: phi_ss },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_sg, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_store_sg, f: lbl_after_sg },
        Qwen3SpirvInst::OpLabel(lbl_store_sg),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_wg, base: var_wg, indexes: vec![sg_id] },
        Qwen3SpirvInst::OpStore { ptr: p_wg, obj: sg_sum },
        Qwen3SpirvInst::OpBranch(lbl_after_sg),
        Qwen3SpirvInst::OpLabel(lbl_after_sg),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
    ]);

    let mut tot_ss = cf0;
    for s in 0..8usize {
        let p = g.id();
        let v = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p, base: var_wg, indexes: vec![c_slots[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: v, ptr: p },
        ]);
        tot_ss = if s == 0 {
            v
        } else {
            let sm = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sm, lhs: tot_ss, rhs: v });
            sm
        };
    }
    let nf = g.id();
    let mean = g.id();
    let mean_eps = g.id();
    let inv_rms = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: nf, val: n_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: mean, lhs: tot_ss, rhs: nf },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: mean_eps, lhs: mean, rhs: eps_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: inv_rms, ext_set: id_glsl, inst: GLSL_INVERSE_SQRT, operands: vec![mean_eps] },
        Qwen3SpirvInst::OpBranch(lbl_h2),
    ]);

    let phi_i2 = g.id();
    let i2_next = g.id();
    let cmp2 = g.id();
    let x2_idx = g.id();
    let px2 = g.id();
    let xv2 = g.id();
    let pw2 = g.id();
    let wv2 = g.id();
    let w01 = g.id();
    let w23 = g.id();
    let w0_sh = g.id();
    let w0_f = g.id();
    let w1_m = g.id();
    let w1_f = g.id();
    let w2_sh = g.id();
    let w2_f = g.id();
    let w3_m = g.id();
    let w3_f = g.id();
    let py2 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_h2),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i2, pairs: vec![(tid, lbl_after_sg), (i2_next, lbl_c2)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp2, lhs: phi_i2, rhs: n_v4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_m2, cont: lbl_c2, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp2, t: lbl_b2, f: lbl_m2 },
        Qwen3SpirvInst::OpLabel(lbl_b2),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: x2_idx, lhs: tok_v4_base, rhs: phi_i2 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: px2, base: var_x, indexes: vec![c0, x2_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv2, ptr: px2 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_uvec2, result_id: pw2, base: var_w, indexes: vec![c0, phi_i2] },
        Qwen3SpirvInst::OpLoad { result_type: id_uvec2, result_id: wv2, ptr: pw2 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: w01, composite: wv2, index: 0 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: w23, composite: wv2, index: 1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: w0_sh, lhs: w01, rhs: c16 },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: w0_f, val: w0_sh },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: w1_m, lhs: w01, rhs: c_hi_mask },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: w1_f, val: w1_m },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: w2_sh, lhs: w23, rhs: c16 },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: w2_f, val: w2_sh },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: w3_m, lhs: w23, rhs: c_hi_mask },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: w3_f, val: w3_m },
    ]);
    let wfs = [w0_f, w1_f, w2_f, w3_f];
    let mut ycs = [0u32; 4];
    for c in 0..4usize {
        let xc = g.id();
        let xs = g.id();
        let yc = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv2, index: c as u32 },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: xs, lhs: xc, rhs: inv_rms },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: yc, lhs: xs, rhs: wfs[c] },
        ]);
        ycs[c] = yc;
    }
    let yv = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: yv, constituents: ycs.to_vec() },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: py2, base: var_y, indexes: vec![c0, x2_idx] },
        Qwen3SpirvInst::OpStore { ptr: py2, obj: yv },
        Qwen3SpirvInst::OpBranch(lbl_c2),
        Qwen3SpirvInst::OpLabel(lbl_c2),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: i2_next, lhs: phi_i2, rhs: c256 },
        Qwen3SpirvInst::OpBranch(lbl_h2),
        Qwen3SpirvInst::OpLabel(lbl_m2),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_rmsnorm_batch_vec4_bf16", g.bound(), &insts)
}

/// `arch_id = 45`: Batched / Paged / Causal-Tree `Q4-KV` Flash8 GQA Attention (`head_dim = 128`).
///
/// - `Grid = (num_q_heads, 1, B)`, `LocalSize = (32, 8, 1)`.
/// - Bindings (7): `0: Q (vec4[])`, `1: KQ (u32[])`, `2: KM (vec2[])`, `3: VQ (u32[])`,
///   `4: VM (vec2[])`, `5: OUT (vec4[])`, `6: SLOT_META (u32[], [seq_len_b, kv_base_pos_b])`.
/// - Push constants: `[num_q_heads, num_kv_heads, gqa_shift, scale_bits]`.
pub fn compile_borealis_gqa_attn_flash8_q4kv_batch_d128() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(700);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec2 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_arr_f8 = g.id();
    let id_arr_v256 = g.id();
    let id_ra_u32 = g.id();
    let id_ra_vec2 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_vec2 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_vec2_st = g.id();
    let id_ptr_sb_vec2 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_wg_f8 = g.id();
    let id_ptr_wg_f = g.id();
    let id_ptr_wg_v256 = g.id();
    let id_ptr_wg_v4 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_q = g.id();
    let var_kq = g.id();
    let var_km = g.id();
    let var_vq = g.id();
    let var_vm = g.id();
    let var_out = g.id();
    let var_meta = g.id();
    let var_sm = g.id();
    let var_sl = g.id();
    let var_so = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_gqa_attn_flash8_q4kv_batch_d128".into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_q, var_kq, var_km, var_vq, var_vm, var_out,
                var_meta, var_sm, var_sl, var_so,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 8, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec2, decoration: DEC_ARRAY_STRIDE, literals: vec![8] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec2, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec2, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_q, var_kq, var_km, var_vq, var_vm, var_out, var_meta].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    let c8 = g.id();
    let c256 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec2, component: id_f32, count: 2 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c256, word: 256 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f8, element: id_f32, length_id: c8 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_v256, element: id_vec4, length_id: c256 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec2, element: id_vec2 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec2, members: vec![id_ra_vec2] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec2_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec2, storage_class: SC_STORAGE_BUFFER, pointee: id_vec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f8, storage_class: SC_WORKGROUP, pointee: id_arr_f8 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f, storage_class: SC_WORKGROUP, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_v256, storage_class: SC_WORKGROUP, pointee: id_arr_v256 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_v4, storage_class: SC_WORKGROUP, pointee: id_vec4 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c5 = mk_u(5);
    let c12 = mk_u(12);
    let c15 = mk_u(15);
    let c_slots8: [u32; 8] = [c0, c1, c2, c3, c4, c5, mk_u(6), mk_u(7)];
    let c_sg_base8: [u32; 8] = [c0, mk_u(32), mk_u(64), mk_u(96), mk_u(128), mk_u(160), mk_u(192), mk_u(224)];
    let c_bar = mk_u(BARRIER_WG_ACQREL);

    let cf0 = g.id();
    let cf_neg_inf = g.id();
    let cf_eps = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg_inf, word: (-1.0e30_f32).to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_eps, word: 1.0e-30_f32.to_bits() },
    ]);

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_q, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_kq, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec2_st, var_km, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_vq, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec2_st, var_vm, SC_STORAGE_BUFFER),
        (id_ptr_sb_vec4_st, var_out, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_meta, SC_STORAGE_BUFFER),
        (id_ptr_wg_f8, var_sm, SC_WORKGROUP),
        (id_ptr_wg_f8, var_sl, SC_WORKGROUP),
        (id_ptr_wg_v256, var_so, SC_WORKGROUP),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_store_ml = g.id();
    let lbl_after_ml = g.id();
    let lbl_sg0 = g.id();
    let lbl_done = g.id();

    let p_qh = g.id();
    let qh = g.id();
    let p_wgz = g.id();
    let b_idx = g.id();
    let p_lane = g.id();
    let lane = g.id();
    let p_sg = g.id();
    let sg = g.id();
    let p_nqh = g.id();
    let num_q_heads = g.id();
    let p_nkv = g.id();
    let num_kv_heads = g.id();
    let p_gqa = g.id();
    let gqa_shift = g.id();
    let p_sc = g.id();
    let sc_u = g.id();
    let sc_f = g.id();
    let meta_off = g.id();
    let meta_off1 = g.id();
    let p_seq = g.id();
    let seq_len = g.id();
    let p_kvb = g.id();
    let kv_base_pos = g.id();
    let kvh = g.id();
    let b_qh = g.id();
    let qh_flat = g.id();
    let q_base = g.id();
    let q_idx = g.id();
    let ptr_q = g.id();
    let q_vec = g.id();
    let q0 = g.id();
    let q1 = g.id();
    let q2 = g.id();
    let q3 = g.id();
    let lane_blk = g.id();
    let lane_sw_s = g.id();
    let lane_sw = g.id();
    let lane_hi = g.id();
    let hi_shift = g.id();
    let blks_per_tok = g.id();
    let kvh_blks = g.id();
    let kvh_blk_lane = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_qh, base: var_wg_id, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: qh, ptr: p_qh },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgz, base: var_wg_id, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: b_idx, ptr: p_wgz },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lane, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lane, ptr: p_lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_sg, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sg, ptr: p_sg },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_nqh, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: num_q_heads, ptr: p_nqh },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_nkv, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: num_kv_heads, ptr: p_nkv },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_gqa, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: gqa_shift, ptr: p_gqa },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_sc, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sc_u, ptr: p_sc },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: sc_f, val: sc_u },
        // Per-batch-slot metadata: [seq_len, kv_base_pos]
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: meta_off, lhs: b_idx, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: meta_off1, lhs: meta_off, rhs: c1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: p_seq, base: var_meta, indexes: vec![c0, meta_off] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: seq_len, ptr: p_seq },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: p_kvb, base: var_meta, indexes: vec![c0, meta_off1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: kv_base_pos, ptr: p_kvb },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: kvh, lhs: qh, rhs: gqa_shift },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: b_qh, lhs: b_idx, rhs: num_q_heads },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: qh_flat, lhs: b_qh, rhs: qh },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: q_base, lhs: qh_flat, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_idx, lhs: q_base, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_q, base: var_q, indexes: vec![c0, q_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: q_vec, ptr: ptr_q },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: q0, composite: q_vec, index: 0 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: q1, composite: q_vec, index: 1 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: q2, composite: q_vec, index: 2 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: q3, composite: q_vec, index: 3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: lane_blk, lhs: lane, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: lane_sw_s, lhs: lane, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane_sw, lhs: lane_sw_s, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane_hi, lhs: lane, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: hi_shift, lhs: lane_hi, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: blks_per_tok, lhs: num_kv_heads, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: kvh_blks, lhs: kvh, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kvh_blk_lane, lhs: kvh_blks, rhs: lane_blk },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_t = g.id();
    let t_next = g.id();
    let phi_m = g.id();
    let m_next = g.id();
    let phi_l = g.id();
    let l_next = g.id();
    let phi_o = [g.id(), g.id(), g.id(), g.id()];
    let o_next = [g.id(), g.id(), g.id(), g.id()];
    let cmp_t = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_t, pairs: vec![(sg, lbl_entry), (t_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_m, pairs: vec![(cf_neg_inf, lbl_entry), (m_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_l, pairs: vec![(cf0, lbl_entry), (l_next, lbl_cont)] },
    ]);
    for c in 0..4 {
        insts.push(Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_o[c], pairs: vec![(cf0, lbl_entry), (o_next[c], lbl_cont)] });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_t, lhs: phi_t, rhs: seq_len },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_t, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let pos_abs = g.id();
    let t_blks = g.id();
    let blk_idx = g.id();
    let q_word_base = g.id();
    let q_word_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: pos_abs, lhs: kv_base_pos, rhs: phi_t },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: t_blks, lhs: pos_abs, rhs: blks_per_tok },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: blk_idx, lhs: t_blks, rhs: kvh_blk_lane },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: q_word_base, lhs: blk_idx, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_word_idx, lhs: q_word_base, rhs: lane_sw },
    ]);

    let mut load_dequant4 = |var_qbuf: u32, var_mbuf: u32| -> [u32; 4] {
        let pq = g.id();
        let w = g.id();
        let w_shifted = g.id();
        let pm = g.id();
        let mv = g.id();
        let sc = g.id();
        let mn = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: pq, base: var_qbuf, indexes: vec![c0, q_word_idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: w, ptr: pq },
            Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: w_shifted, lhs: w, rhs: hi_shift },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec2, result_id: pm, base: var_mbuf, indexes: vec![c0, blk_idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec2, result_id: mv, ptr: pm },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: sc, composite: mv, index: 0 },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: mn, composite: mv, index: 1 },
        ]);
        let mut out = [0u32; 4];
        let shs = [c0, c4, c8, c12];
        for c in 0..4usize {
            let shifted = if c == 0 {
                w_shifted
            } else {
                let s = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: w_shifted, rhs: shs[c] });
                s
            };
            let nib = g.id();
            let qf = g.id();
            let val = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: nib, lhs: shifted, rhs: c15 },
                Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: qf, val: nib },
                Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: val, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![qf, sc, mn] },
            ]);
            out[c] = val;
        }
        out
    };

    let kv = load_dequant4(var_kq, var_km);
    let vv = load_dequant4(var_vq, var_vm);

    let d0 = g.id();
    let d1 = g.id();
    let d2 = g.id();
    let d3 = g.id();
    let dot_tot = g.id();
    let score = g.id();
    let new_m = g.id();
    let dm = g.id();
    let alpha = g.id();
    let ds = g.id();
    let p_val = g.id();
    let l_scaled = g.id();
    let new_l = g.id();

    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: d0, lhs: q0, rhs: kv[0] },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: d1, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![q1, kv[1], d0] },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: d2, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![q2, kv[2], d1] },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: d3, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![q3, kv[3], d2] },
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: dot_tot, exec_scope: c3, group_op: 0, val: d3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: score, lhs: dot_tot, rhs: sc_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: new_m, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![phi_m, score] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: dm, lhs: phi_m, rhs: new_m },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: alpha, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![dm] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: ds, lhs: score, rhs: new_m },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: p_val, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![ds] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: l_scaled, lhs: phi_l, rhs: alpha },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: new_l, lhs: l_scaled, rhs: p_val },
    ]);

    let mut new_o = [0u32; 4];
    for c in 0..4 {
        let os = g.id();
        let on = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: os, lhs: phi_o[c], rhs: alpha },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: on, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![p_val, vv[c], os] },
        ]);
        new_o[c] = on;
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: m_next, lhs: new_m, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: l_next, lhs: new_l, rhs: cf0 },
    ]);
    for c in 0..4 {
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: o_next[c], lhs: new_o[c], rhs: cf0 });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: t_next, lhs: phi_t, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    let o_vec = g.id();
    let sg_sh = g.id();
    let so_idx = g.id();
    let p_so = g.id();
    let is_l0 = g.id();
    let p_sm = g.id();
    let p_sl = g.id();
    let is_sg0 = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: o_vec, constituents: phi_o.to_vec() },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: sg_sh, lhs: sg, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: so_idx, lhs: sg_sh, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: p_so, base: var_so, indexes: vec![so_idx] },
        Qwen3SpirvInst::OpStore { ptr: p_so, obj: o_vec },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_ml, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_store_ml, f: lbl_after_ml },
        Qwen3SpirvInst::OpLabel(lbl_store_ml),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sm, base: var_sm, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: p_sm, obj: phi_m },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sl, base: var_sl, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: p_sl, obj: phi_l },
        Qwen3SpirvInst::OpBranch(lbl_after_ml),
        Qwen3SpirvInst::OpLabel(lbl_after_ml),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_sg0, lhs: sg, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_sg0, t: lbl_sg0, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_sg0),
    ]);

    let mut ms = [0u32; 8];
    let mut ls = [0u32; 8];
    let mut gmax = cf_neg_inf;
    for s in 0..8usize {
        let pm = g.id();
        let mv = g.id();
        let pl = g.id();
        let lv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pm, base: var_sm, indexes: vec![c_slots8[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: mv, ptr: pm },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pl, base: var_sl, indexes: vec![c_slots8[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: lv, ptr: pl },
        ]);
        ms[s] = mv;
        ls[s] = lv;
        gmax = if s == 0 {
            mv
        } else {
            let mx = g.id();
            insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: mx, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![gmax, mv] });
            mx
        };
    }

    let mut l_tot = cf_eps;
    let mut o_tot = [cf0; 4];
    for s in 0..8usize {
        let dm = g.id();
        let w = g.id();
        let lw = g.id();
        let idx = g.id();
        let p = g.id();
        let ov = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: dm, lhs: ms[s], rhs: gmax },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: w, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![dm] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: lw, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![w, ls[s], l_tot] },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: idx, lhs: c_sg_base8[s], rhs: lane },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: p, base: var_so, indexes: vec![idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: ov, ptr: p },
        ]);
        l_tot = lw;
        for c in 0..4usize {
            let oc = g.id();
            let on = g.id();
            insts.extend([
                Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: oc, composite: ov, index: c as u32 },
                Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: on, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![w, oc, o_tot[c]] },
            ]);
            o_tot[c] = on;
        }
    }

    let mut out_c = [0u32; 4];
    for c in 0..4usize {
        let d = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: d, lhs: o_tot[c], rhs: l_tot });
        out_c[c] = d;
    }
    let out_v = g.id();
    let ptr_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: out_v, constituents: out_c.to_vec() },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_out, base: var_out, indexes: vec![c0, q_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_out, obj: out_v },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_gqa_attn_flash8_q4kv_batch_d128", g.bound(), &insts)
}

/// `arch_id = 48`: True 16-token weight-reusing Batched Q4 GEMM (`grid.z = ceil(B/16)`).
///
/// - Breaks the `4`-token tile ceiling of `arch_id = 43` by storing per-thread batch accumulators in
///   a 4 KB bank-conflict-free threadgroup array `shared_acc[t * 64 + tid]` (`t < 16`, `tid < 64`).
///   Every thread owns its own private slice, requiring ZERO workgroup barriers and ZERO register spill,
///   while reading each weight `uvec4` + `(scale, bias)` and unpacking its 32 nibbles ONCE per 16 tokens!
/// - Bindings (5): `0: X (vec4[], B*K)`, `1: W (uvec4[])`, `2: S (u32[])`, `3: B (u32[])`, `4: Y (f32[], B*N)`.
/// - Push constants: `[N, K, (B << 1) | add_res, dst_off]`.
/// - `LocalSize = (32, 2, 1)`, 16 lanes/row (`4` rows/WG), Grid: `(1, N.div_ceil(4), B.div_ceil(16))`.
pub fn compile_borealis_q4_gemm_batch16_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(1400);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_uvec4 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let c1024 = g.id();
    let id_arr_sacc = g.id();
    let id_ra_u32 = g.id();
    let id_ra_f32 = g.id();
    let id_ra_uvec4 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_f32 = g.id();
    let id_sb_uvec4 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_ptr_sb_uvec4_st = g.id();
    let id_ptr_sb_uvec4 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_wg_arr = g.id();
    let id_ptr_wg_f = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_x = g.id();
    let var_w = g.id();
    let var_s = g.id();
    let var_b = g.id();
    let var_y = g.id();
    let var_sacc = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_q4_gemm_batch16_uvec4_bf16".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y, var_sacc],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 2, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_uvec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_uvec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_uvec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_x, var_w, var_s, var_b, var_y].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec4, component: id_u32, count: 4 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c1024, word: 1024 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_sacc, element: id_f32, length_id: c1024 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_uvec4, element: id_uvec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_uvec4, members: vec![id_ra_uvec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_uvec4, storage_class: SC_STORAGE_BUFFER, pointee: id_uvec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_arr, storage_class: SC_WORKGROUP, pointee: id_arr_sacc },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f, storage_class: SC_WORKGROUP, pointee: id_f32 },
    ]);

    let mut mk_u = |w: u32| -> u32 {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: id, word: w });
        id
    };
    let c0 = mk_u(0);
    let c1 = mk_u(1);
    let c2 = mk_u(2);
    let c3 = mk_u(3);
    let c4 = mk_u(4);
    let c5 = mk_u(5);
    let c6 = mk_u(6);
    let c7 = mk_u(7);
    let c8 = mk_u(8);
    let c12 = mk_u(12);
    let c15 = mk_u(15);
    let c16 = mk_u(16);
    let c20 = mk_u(20);
    let c24 = mk_u(24);
    let c28 = mk_u(28);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });
    let shifts = [c4, c8, c12, c16, c20, c24, c28];
    let x_offs = [c0, c1, c2, c3, c4, c5, c6, c7];

    for (pt, var, sc) in [
        (id_ptr_in_uvec3, var_wg_id, SC_INPUT),
        (id_ptr_in_uvec3, var_lid, SC_INPUT),
        (id_ptr_pc_st, var_pc, SC_PUSH_CONSTANT),
        (id_ptr_sb_vec4_st, var_x, SC_STORAGE_BUFFER),
        (id_ptr_sb_uvec4_st, var_w, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_s, SC_STORAGE_BUFFER),
        (id_ptr_sb_u32_st, var_b, SC_STORAGE_BUFFER),
        (id_ptr_sb_f32_st, var_y, SC_STORAGE_BUFFER),
        (id_ptr_wg_arr, var_sacc, SC_WORKGROUP),
    ] {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: pt, result_id: var, storage_class: sc });
    }

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_zhdr = g.id();
    let lbl_zbody = g.id();
    let lbl_zcont = g.id();
    let lbl_zmerge = g.id();
    let lbl_khdr = g.id();
    let lbl_kbody = g.id();
    let lbl_thdr = g.id();
    let lbl_tbody = g.id();
    let lbl_tcont = g.id();
    let lbl_tmerge = g.id();
    let lbl_kcont = g.id();
    let lbl_kmerge = g.id();
    let lbl_rhdr = g.id();
    let lbl_rbody = g.id();
    let lbl_l0 = g.id();
    let lbl_res = g.id();
    let lbl_ow = g.id();
    let lbl_rmerge = g.id();
    let lbl_after_l0 = g.id();
    let lbl_rcont = g.id();
    let lbl_rmerge_loop = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_wgz = g.id();
    let wg_z = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let hw = g.id();
    let ly2 = g.id();
    let local_row = g.id();
    let ly32 = g.id();
    let tid = g.id();
    let wgy4 = g.id();
    let row = g.id();
    let t_base = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_fb = g.id();
    let fb_val = g.id();
    let batch_n = g.id();
    let add_res = g.id();
    let p_doff = g.id();
    let dst_off = g.id();
    let row_ok = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgz, base: var_wg_id, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_z, ptr: p_wgz },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lx, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lx, ptr: p_lx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: hw, lhs: lx, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly2, lhs: ly, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: local_row, lhs: ly2, rhs: hw },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly32, lhs: ly, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: tid, lhs: ly32, rhs: lx },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy4, lhs: wg_y, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy4, rhs: local_row },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: t_base, lhs: wg_z, rhs: c4 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_fb, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: fb_val, ptr: p_fb },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: batch_n, lhs: fb_val, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: add_res, lhs: fb_val, rhs: c1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_in),
    ]);

    let k_uvec = g.id();
    let k_groups = g.id();
    let k_vec4 = g.id();
    let w_row_base = g.id();
    let g_row_base = g.id();
    let t_end_cand = g.id();
    let cand_lt_b = g.id();
    let t_end = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_vec4, lhs: k_val, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_row_base, lhs: row, rhs: k_uvec },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_row_base, lhs: row, rhs: k_groups },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: t_end_cand, lhs: t_base, rhs: c16 },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cand_lt_b, lhs: t_end_cand, rhs: batch_n },
        Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: t_end, cond: cand_lt_b, obj1: t_end_cand, obj2: batch_n },
        Qwen3SpirvInst::OpBranch(lbl_zhdr),
    ]);

    // Phase 1: Zero private shared_acc[t * 64 + tid] for t_base + t < t_end
    let phi_zt = g.id();
    let zt_next = g.id();
    let z_tok = g.id();
    let cmp_z = g.id();
    let z_t64 = g.id();
    let z_sidx = g.id();
    let p_zs = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_zhdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_zt, pairs: vec![(c0, lbl_in), (zt_next, lbl_zcont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: z_tok, lhs: t_base, rhs: phi_zt },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_z, lhs: z_tok, rhs: t_end },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_zmerge, cont: lbl_zcont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_z, t: lbl_zbody, f: lbl_zmerge },
        Qwen3SpirvInst::OpLabel(lbl_zbody),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: z_t64, lhs: phi_zt, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: z_sidx, lhs: z_t64, rhs: tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_zs, base: var_sacc, indexes: vec![z_sidx] },
        Qwen3SpirvInst::OpStore { ptr: p_zs, obj: cf0 },
        Qwen3SpirvInst::OpBranch(lbl_zcont),
        Qwen3SpirvInst::OpLabel(lbl_zcont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: zt_next, lhs: phi_zt, rhs: c1 },
        Qwen3SpirvInst::OpBranch(lbl_zhdr),
        Qwen3SpirvInst::OpLabel(lbl_zmerge),
        Qwen3SpirvInst::OpBranch(lbl_khdr),
    ]);

    // Phase 2: Outer K-loop (load W uvec4 + scale + bias + unpack 32 nibbles ONCE per 16 tokens!)
    let phi_k = g.id();
    let k_next = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_khdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_zmerge), (k_next, lbl_kcont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_kmerge, cont: lbl_kcont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_kbody, f: lbl_kmerge },
        Qwen3SpirvInst::OpLabel(lbl_kbody),
    ]);

    let w_idx = g.id();
    let g_off = g.id();
    let g_idx = g.id();
    let ptr_w = g.id();
    let w_vec = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_row_base, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_row_base, rhs: g_off },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_uvec4, result_id: ptr_w, base: var_w, indexes: vec![c0, w_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_uvec4, result_id: w_vec, ptr: ptr_w },
    ]);
    let bf16_ctx = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let scale = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_s, g_idx);
    let bias = emit_load_bf16_as_f32(&mut g, &mut insts, bf16_ctx, var_b, g_idx);

    let mut qf_arr = [0u32; 32];
    for wi in 0..4usize {
        let word = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: word, composite: w_vec, index: wi as u32 });
        for ni in 0..8usize {
            let nib = match ni {
                0 => {
                    let m = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: word, rhs: c15 });
                    m
                }
                7 => {
                    let s = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: shifts[6] });
                    s
                }
                _ => {
                    let s = g.id();
                    let m = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: shifts[ni - 1] },
                        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: s, rhs: c15 },
                    ]);
                    m
                }
            };
            let qf = g.id();
            insts.push(Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: qf, val: nib });
            qf_arr[wi * 8 + ni] = qf;
        }
    }

    let x_koff = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_koff, lhs: phi_k, rhs: c3 },
        Qwen3SpirvInst::OpBranch(lbl_thdr),
    ]);

    // Inner T-loop: t_base + phi_t < t_end (up to 16 tokens reusing the same 32 unpacked nibbles!)
    let phi_t = g.id();
    let t_next = g.id();
    let tok = g.id();
    let cmp_t = g.id();
    let x_tbase = g.id();
    let xb = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_thdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_t, pairs: vec![(c0, lbl_kbody), (t_next, lbl_tcont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: tok, lhs: t_base, rhs: phi_t },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_t, lhs: tok, rhs: t_end },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_tmerge, cont: lbl_tcont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_t, t: lbl_tbody, f: lbl_tmerge },
        Qwen3SpirvInst::OpLabel(lbl_tbody),
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: x_tbase, lhs: tok, rhs: k_vec4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: xb, lhs: x_tbase, rhs: x_koff },
    ]);

    let mut dq = cf0;
    let mut xsum = cf0;
    for vi in 0..8usize {
        let xi = if vi == 0 {
            xb
        } else {
            let s = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: s, lhs: xb, rhs: x_offs[vi] });
            s
        };
        let px = g.id();
        let xv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: px, base: var_x, indexes: vec![c0, xi] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: px },
        ]);
        for c in 0..4usize {
            let xc = g.id();
            insts.push(Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv, index: c as u32 });
            xsum = if vi == 0 && c == 0 {
                xc
            } else {
                let s = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: s, lhs: xsum, rhs: xc });
                s
            };
            let qf = qf_arr[vi * 4 + c];
            dq = if vi == 0 && c == 0 {
                let p = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: p, lhs: qf, rhs: xc });
                p
            } else {
                let f = g.id();
                insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: f, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![qf, xc, dq] });
                f
            };
        }
    }

    let t_s64 = g.id();
    let t_sidx = g.id();
    let p_ts = g.id();
    let old_acc = g.id();
    let acc1 = g.id();
    let acc2 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: t_s64, lhs: phi_t, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: t_sidx, lhs: t_s64, rhs: tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_ts, base: var_sacc, indexes: vec![t_sidx] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_acc, ptr: p_ts },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: acc1, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![dq, scale, old_acc] },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: acc2, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xsum, bias, acc1] },
        Qwen3SpirvInst::OpStore { ptr: p_ts, obj: acc2 },
        Qwen3SpirvInst::OpBranch(lbl_tcont),
        Qwen3SpirvInst::OpLabel(lbl_tcont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: t_next, lhs: phi_t, rhs: c1 },
        Qwen3SpirvInst::OpBranch(lbl_thdr),
        Qwen3SpirvInst::OpLabel(lbl_tmerge),
        Qwen3SpirvInst::OpBranch(lbl_kcont),
        Qwen3SpirvInst::OpLabel(lbl_kcont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c16 },
        Qwen3SpirvInst::OpBranch(lbl_khdr),
        Qwen3SpirvInst::OpLabel(lbl_kmerge),
        Qwen3SpirvInst::OpBranch(lbl_rhdr),
    ]);

    // Phase 3: Uniform 16-lane half-warp XOR reduce + lane-0 store for each valid token
    let phi_rt = g.id();
    let rt_next = g.id();
    let r_tok = g.id();
    let cmp_r = g.id();
    let r_t64 = g.id();
    let r_sidx = g.id();
    let p_rs = g.id();
    let r_acc = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_rhdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_rt, pairs: vec![(c0, lbl_kmerge), (rt_next, lbl_rcont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: r_tok, lhs: t_base, rhs: phi_rt },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_r, lhs: r_tok, rhs: t_end },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_rmerge_loop, cont: lbl_rcont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_r, t: lbl_rbody, f: lbl_rmerge_loop },
        Qwen3SpirvInst::OpLabel(lbl_rbody),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: r_t64, lhs: phi_rt, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: r_sidx, lhs: r_t64, rhs: tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_rs, base: var_sacc, indexes: vec![r_sidx] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: r_acc, ptr: p_rs },
    ]);

    let mut cur = r_acc;
    for xor_c in [c8, c4, c2, c1] {
        let sh = g.id();
        let sm = g.id();
        insts.extend([
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_f32, result_id: sh, exec_scope: c3, val: cur, mask: xor_c },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sm, lhs: cur, rhs: sh },
        ]);
        cur = sm;
    }

    let is_l0 = g.id();
    let is_res = g.id();
    let y_tok_off = g.id();
    let y_base = g.id();
    let y_idx = g.id();
    let py = g.id();
    let old_y = g.id();
    let sum_y = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: y_tok_off, lhs: r_tok, rhs: n_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_base, lhs: dst_off, rhs: y_tok_off },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: y_base, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: py, base: var_y, indexes: vec![c0, y_idx] },
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: is_res, lhs: add_res, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_res, t: lbl_res, f: lbl_ow },
        Qwen3SpirvInst::OpLabel(lbl_res),
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: py },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: cur },
        Qwen3SpirvInst::OpStore { ptr: py, obj: sum_y },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_ow),
        Qwen3SpirvInst::OpStore { ptr: py, obj: cur },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_rmerge),
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_rcont),
        Qwen3SpirvInst::OpLabel(lbl_rcont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: rt_next, lhs: phi_rt, rhs: c1 },
        Qwen3SpirvInst::OpBranch(lbl_rhdr),
        Qwen3SpirvInst::OpLabel(lbl_rmerge_loop),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_q4_gemm_batch16_uvec4_bf16", g.bound(), &insts)
}
