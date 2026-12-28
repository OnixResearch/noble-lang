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
    BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID, CAP_GROUP_NON_UNIFORM,
    CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_SHADER, CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE,
    DEC_BLOCK, DEC_BUILTIN, DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_EXP, GLSL_FMA, MEM_VULKAN,
    MODE_LOCAL_SIZE, OP_BITWISE_AND, OP_FADD, OP_FDIV, OP_FMUL, OP_IADD, OP_IEQUAL, OP_IMUL,
    OP_INOT_EQUAL, OP_SHIFT_LEFT_LOGICAL, OP_SHIFT_RIGHT_LOGICAL, OP_ULESS_THAN, SC_INPUT,
    SC_PUSH_CONSTANT, SC_STORAGE_BUFFER,
};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};
use crate::tensor_spirv_compiler::{
    emit_descriptor_set0_bindings, emit_spirv_binary, emit_spirv_binary_if_nz,
    emit_spirv_extract_packed_field, emit_spirv_shuffle_xor_reduce, emit_spirv_u32_const,
    ensure_spirv_param,
};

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
        Qwen3SpirvInst::OpLoad {
            result_type: ctx.id_uvec4,
            result_id: w_vec,
            ptr: ptr_w,
        },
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
            let code = emit_spirv_extract_packed_field(
                g,
                insts,
                ctx.bf16_ctx.id_u32,
                word,
                ni,
                (per_word as usize) - 1,
                ctx.shifts,
                ctx.c_mask,
            );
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
    emit_spirv_shuffle_xor_reduce(g, insts, id_f32, c3, &[c4, c2, c1], val)
}

#[derive(Clone, Copy)]
struct XTileLoadCtx<'a> {
    id_u32: u32,
    id_f32: u32,
    id_vec4: u32,
    id_ptr_sb_vec4: u32,
    var_x: u32,
    c0: u32,
    cf0: u32,
    x_offs: &'a [u32],
}

fn emit_load_x_vec4_tile(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    ctx: XTileLoadCtx<'_>,
    x_base: u32,
    x_vec4s: usize,
) -> (Vec<u32>, u32) {
    let mut x_floats = Vec::with_capacity(x_vec4s * 4);
    let mut xsum = ctx.cf0;
    for vi in 0..x_vec4s {
        let xi = emit_spirv_binary_if_nz(
            g,
            insts,
            vi != 0,
            OP_IADD,
            ctx.id_u32,
            x_base,
            ctx.x_offs[vi],
        );
        let px = g.id();
        let xv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain {
                result_type: ctx.id_ptr_sb_vec4,
                result_id: px,
                base: ctx.var_x,
                indexes: vec![ctx.c0, xi],
            },
            Qwen3SpirvInst::OpLoad {
                result_type: ctx.id_vec4,
                result_id: xv,
                ptr: px,
            },
        ]);
        for c in 0..4u32 {
            let xc = g.id();
            insts.push(Qwen3SpirvInst::OpCompositeExtract {
                result_type: ctx.id_f32,
                result_id: xc,
                composite: xv,
                index: c,
            });
            x_floats.push(xc);
            xsum = if vi == 0 && c == 0 {
                xc
            } else {
                emit_spirv_binary(g, insts, OP_FADD, ctx.id_f32, xsum, xc)
            };
        }
    }
    (x_floats, xsum)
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
    ensure_spirv_param(matches!(bits, 4 | 2), || {
        format!("unsupported MoE gate+up bits={bits} (expected 4 or 2)")
    })?;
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
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".into(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu,
                var_y, var_eids,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_wg_id,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_uvec4,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_vec4,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_uvec4,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_uvec4,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_vec4,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_vec4,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_pc_st,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ]);
    emit_descriptor_set0_bindings(
        &mut insts,
        &[
            var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu, var_y, var_eids,
        ],
    );

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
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
            result_id: id_uvec3,
            component: id_u32,
            count: 3,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_uvec4,
            component: id_u32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_vec4,
            component: id_f32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn,
            ret: id_void,
            params: vec![],
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_u32,
            element: id_u32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_f32,
            element: id_f32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_uvec4,
            element: id_uvec4,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_vec4,
            element: id_vec4,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_u32,
            members: vec![id_ra_u32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_f32,
            members: vec![id_ra_f32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_uvec4,
            members: vec![id_ra_uvec4],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_vec4,
            members: vec![id_ra_vec4],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_pc_st,
            members: vec![id_u32, id_u32, id_u32, id_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_uvec3,
            storage_class: SC_INPUT,
            pointee: id_uvec3,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_u32,
            storage_class: SC_INPUT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_pc_st,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_uvec4_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_uvec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_uvec4,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_uvec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec4_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_vec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec4,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_vec4,
        },
    ]);

    let mut mk_u = |w: u32| -> u32 { emit_spirv_u32_const(&mut g, &mut insts, id_u32, w) };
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
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf0,
            word: 0,
        },
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf1,
            word: 1.0_f32.to_bits(),
        },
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
        insts.push(Qwen3SpirvInst::OpVariable {
            result_type: pt,
            result_id: var,
            storage_class: sc,
        });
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
        Qwen3SpirvInst::OpFunction {
            result_type: id_void,
            result_id: id_main,
            control: 0,
            fn_type: id_fn,
        },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_wgy,
            base: var_wg_id,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: wg_y,
            ptr: p_wgy,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_wgz,
            base: var_wg_id,
            indexes: vec![c2],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: slot,
            ptr: p_wgz,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_lx,
            base: var_lid,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: lx,
            ptr: p_lx,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_ly,
            base: var_lid,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: ly,
            ptr: p_ly,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: lane,
            lhs: lx,
            rhs: c7,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: qw,
            lhs: lx,
            rhs: c3,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: ly4,
            lhs: ly,
            rhs: c2,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: lg_local,
            lhs: ly4,
            rhs: qw,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: wgy8,
            lhs: wg_y,
            rhs: c3,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: row,
            lhs: wgy8,
            rhs: lg_local,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_n,
            base: var_pc,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: n_val,
            ptr: p_n,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_k,
            base: var_pc,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: k_val,
            ptr: p_k,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: row_ok,
            lhs: row,
            rhs: n_val,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_done,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: row_ok,
            t: lbl_in,
            f: lbl_done,
        },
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
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: p_eid,
            base: var_eids,
            indexes: vec![c0, slot],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: eid,
            ptr: p_eid,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: e_base,
            lhs: eid,
            rhs: n_val,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: flat_row,
            lhs: e_base,
            rhs: row,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_uvec,
            lhs: k_val,
            rhs: c_ku_sh,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_groups,
            lhs: k_val,
            rhs: c6,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: w_row_base,
            lhs: flat_row,
            rhs: k_uvec,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: g_row_base,
            lhs: flat_row,
            rhs: k_groups,
        },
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
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_k,
            pairs: vec![(lane, lbl_in), (k_next, lbl_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_ag,
            pairs: vec![(cf0, lbl_in), (ag_next, lbl_cont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_au,
            pairs: vec![(cf0, lbl_in), (au_next, lbl_cont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_k,
            lhs: phi_k,
            rhs: k_uvec,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_merge,
            cont: lbl_cont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_k,
            t: lbl_body,
            f: lbl_merge,
        },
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
    let (x_floats, xsum) = emit_load_x_vec4_tile(
        &mut g,
        &mut insts,
        XTileLoadCtx {
            id_u32,
            id_f32,
            id_vec4,
            id_ptr_sb_vec4,
            var_x,
            c0,
            cf0,
            x_offs: &x_offs,
        },
        x_base,
        x_vec4s,
    );

    let w_idx = g.id();
    let g_off = emit_spirv_binary_if_nz(
        &mut g,
        &mut insts,
        g_shift != 0,
        OP_SHIFT_RIGHT_LOGICAL,
        id_u32,
        phi_k,
        c_g_sh,
    );
    let g_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: w_idx,
            lhs: w_row_base,
            rhs: phi_k,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: g_idx,
            lhs: g_row_base,
            rhs: g_off,
        },
    ]);

    let bf16_ctx = Bf16LoadCtx {
        id_u32,
        id_f32,
        id_ptr_sb_u32,
        c0,
        c1,
        c4,
        c_hi_mask,
    };
    let qctx = QuantDotCtx {
        bits,
        bf16_ctx,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        c0,
        c_mask,
        cf0,
        shifts: &shifts,
    };
    let new_ag = emit_uvec4_quant_dot(
        &mut g,
        &mut insts,
        qctx,
        QuantDotArgs {
            var_w: var_wg,
            var_s: var_sg,
            var_b: var_bg,
            w_idx,
            g_idx,
            x_floats: &x_floats,
            xsum,
            acc_in: phi_ag,
        },
    );
    let new_au = emit_uvec4_quant_dot(
        &mut g,
        &mut insts,
        qctx,
        QuantDotArgs {
            var_w: var_wu,
            var_s: var_su,
            var_b: var_bu,
            w_idx,
            g_idx,
            x_floats: &x_floats,
            xsum,
            acc_in: phi_au,
        },
    );

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: ag_next,
            lhs: new_ag,
            rhs: cf0,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: au_next,
            lhs: new_au,
            rhs: cf0,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: k_next,
            lhs: phi_k,
            rhs: c8,
        },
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
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IEQUAL,
            result_type: id_bool,
            result_id: is_l0,
            lhs: lane,
            rhs: c0,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_after_l0,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: is_l0,
            t: lbl_l0,
            f: lbl_after_l0,
        },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpFNegate {
            result_type: id_f32,
            result_id: neg_g,
            val: tot_g,
        },
        Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: exp_ng,
            ext_set: id_glsl,
            inst: GLSL_EXP,
            operands: vec![neg_g],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: denom,
            lhs: cf1,
            rhs: exp_ng,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FDIV,
            result_type: id_f32,
            result_id: silu_g,
            lhs: tot_g,
            rhs: denom,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FMUL,
            result_type: id_f32,
            result_id: out_val,
            lhs: silu_g,
            rhs: tot_u,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: slot_off,
            lhs: slot,
            rhs: n_val,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: y_idx,
            lhs: slot_off,
            rhs: row,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: py,
            base: var_y,
            indexes: vec![c0, y_idx],
        },
        Qwen3SpirvInst::OpStore {
            ptr: py,
            obj: out_val,
        },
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
    ensure_spirv_param(matches!(bits, 4 | 2), || {
        format!("unsupported MoE down bits={bits} (expected 4 or 2)")
    })?;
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
        Qwen3SpirvInst::OpExtInstImport {
            result_id: id_glsl,
            name: "GLSL.std.450".into(),
        },
        Qwen3SpirvInst::OpMemoryModel {
            addressing: ADDR_LOGICAL,
            memory: MEM_VULKAN,
        },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y, var_eids, var_ewts,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_wg_id,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_WORKGROUP_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: var_lid,
            decoration: DEC_BUILTIN,
            literals: vec![BUILTIN_LOCAL_INVOCATION_ID],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_u32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_f32,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_uvec4,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_ra_vec4,
            decoration: DEC_ARRAY_STRIDE,
            literals: vec![16],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_u32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_u32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_f32,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_f32,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_uvec4,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_uvec4,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_sb_vec4,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_sb_vec4,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpDecorate {
            target: id_pc_st,
            decoration: DEC_BLOCK,
            literals: vec![],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 0,
            decoration: DEC_OFFSET,
            literals: vec![0],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 1,
            decoration: DEC_OFFSET,
            literals: vec![4],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 2,
            decoration: DEC_OFFSET,
            literals: vec![8],
        },
        Qwen3SpirvInst::OpMemberDecorate {
            struct_type: id_pc_st,
            member: 3,
            decoration: DEC_OFFSET,
            literals: vec![12],
        },
    ]);
    emit_descriptor_set0_bindings(
        &mut insts,
        &[var_x, var_w, var_s, var_b, var_y, var_eids, var_ewts],
    );

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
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
            result_id: id_uvec3,
            component: id_u32,
            count: 3,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_uvec4,
            component: id_u32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeVector {
            result_id: id_vec4,
            component: id_f32,
            count: 4,
        },
        Qwen3SpirvInst::OpTypeFunction {
            result_id: id_fn,
            ret: id_void,
            params: vec![],
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_u32,
            element: id_u32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_f32,
            element: id_f32,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_uvec4,
            element: id_uvec4,
        },
        Qwen3SpirvInst::OpTypeRuntimeArray {
            result_id: id_ra_vec4,
            element: id_vec4,
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_u32,
            members: vec![id_ra_u32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_f32,
            members: vec![id_ra_f32],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_uvec4,
            members: vec![id_ra_uvec4],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_sb_vec4,
            members: vec![id_ra_vec4],
        },
        Qwen3SpirvInst::OpTypeStruct {
            result_id: id_pc_st,
            members: vec![id_u32, id_u32, id_u32, id_u32],
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_uvec3,
            storage_class: SC_INPUT,
            pointee: id_uvec3,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_in_u32,
            storage_class: SC_INPUT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_st,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_pc_st,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_pc_u32,
            storage_class: SC_PUSH_CONSTANT,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_u32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_u32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_f32,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_f32,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_uvec4_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_uvec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_uvec4,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_uvec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec4_st,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_sb_vec4,
        },
        Qwen3SpirvInst::OpTypePointer {
            result_id: id_ptr_sb_vec4,
            storage_class: SC_STORAGE_BUFFER,
            pointee: id_vec4,
        },
    ]);

    let mut mk_u = |w: u32| -> u32 { emit_spirv_u32_const(&mut g, &mut insts, id_u32, w) };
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
    insts.push(Qwen3SpirvInst::OpConstant {
        result_type: id_f32,
        result_id: cf0,
        word: 0,
    });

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
        insts.push(Qwen3SpirvInst::OpVariable {
            result_type: pt,
            result_id: var,
            storage_class: sc,
        });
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
        Qwen3SpirvInst::OpFunction {
            result_type: id_void,
            result_id: id_main,
            control: 0,
            fn_type: id_fn,
        },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_wgy,
            base: var_wg_id,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: wg_y,
            ptr: p_wgy,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_lx,
            base: var_lid,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: lx,
            ptr: p_lx,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_in_u32,
            result_id: p_ly,
            base: var_lid,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: ly,
            ptr: p_ly,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_BITWISE_AND,
            result_type: id_u32,
            result_id: lane,
            lhs: lx,
            rhs: c7,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: qw,
            lhs: lx,
            rhs: c3,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: ly4,
            lhs: ly,
            rhs: c2,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: lg_local,
            lhs: ly4,
            rhs: qw,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: wgy8,
            lhs: wg_y,
            rhs: c3,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: row,
            lhs: wgy8,
            rhs: lg_local,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_n,
            base: var_pc,
            indexes: vec![c0],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: n_val,
            ptr: p_n,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_k,
            base: var_pc,
            indexes: vec![c1],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: k_val,
            ptr: p_k,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_tk,
            base: var_pc,
            indexes: vec![c2],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: top_k,
            ptr: p_tk,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_add,
            base: var_pc,
            indexes: vec![c3],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: add_res,
            ptr: p_add,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: row_ok,
            lhs: row,
            rhs: n_val,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_done,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: row_ok,
            t: lbl_in,
            f: lbl_done,
        },
        Qwen3SpirvInst::OpLabel(lbl_in),
    ]);

    let k_uvec = g.id();
    let k_groups = g.id();
    let k_vec4 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_uvec,
            lhs: k_val,
            rhs: c_ku_sh,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_groups,
            lhs: k_val,
            rhs: c6,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_vec4,
            lhs: k_val,
            rhs: c2,
        },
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
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_slot,
            pairs: vec![(c0, lbl_in), (slot_next, lbl_scont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_tot,
            pairs: vec![(cf0, lbl_in), (tot_next, lbl_scont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_slot,
            lhs: phi_slot,
            rhs: top_k,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_smerge,
            cont: lbl_scont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_slot,
            t: lbl_sbody,
            f: lbl_smerge,
        },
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
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_u32,
            result_id: p_eid,
            base: var_eids,
            indexes: vec![c0, phi_slot],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: eid,
            ptr: p_eid,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: p_ewt,
            base: var_ewts,
            indexes: vec![c0, phi_slot],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_f32,
            result_id: ewt,
            ptr: p_ewt,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: e_base,
            lhs: eid,
            rhs: n_val,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: flat_row,
            lhs: e_base,
            rhs: row,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: w_row_base,
            lhs: flat_row,
            rhs: k_uvec,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: g_row_base,
            lhs: flat_row,
            rhs: k_groups,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: x_slot_base,
            lhs: phi_slot,
            rhs: k_vec4,
        },
        Qwen3SpirvInst::OpBranch(lbl_khdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_acc = g.id();
    let acc_next = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_khdr),
        Qwen3SpirvInst::OpPhi {
            result_type: id_u32,
            result_id: phi_k,
            pairs: vec![(lane, lbl_sbody), (k_next, lbl_kcont)],
        },
        Qwen3SpirvInst::OpPhi {
            result_type: id_f32,
            result_id: phi_acc,
            pairs: vec![(cf0, lbl_sbody), (acc_next, lbl_kcont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_k,
            lhs: phi_k,
            rhs: k_uvec,
        },
        Qwen3SpirvInst::OpLoopMerge {
            merge: lbl_kmerge,
            cont: lbl_kcont,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: cmp_k,
            t: lbl_kbody,
            f: lbl_kmerge,
        },
        Qwen3SpirvInst::OpLabel(lbl_kbody),
    ]);

    let x_koff = g.id();
    let x_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: x_koff,
            lhs: phi_k,
            rhs: c_xv_sh,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: x_base,
            lhs: x_slot_base,
            rhs: x_koff,
        },
    ]);
    let (x_floats, xsum) = emit_load_x_vec4_tile(
        &mut g,
        &mut insts,
        XTileLoadCtx {
            id_u32,
            id_f32,
            id_vec4,
            id_ptr_sb_vec4,
            var_x,
            c0,
            cf0,
            x_offs: &x_offs,
        },
        x_base,
        x_vec4s,
    );

    let w_idx = g.id();
    let g_off = emit_spirv_binary_if_nz(
        &mut g,
        &mut insts,
        g_shift != 0,
        OP_SHIFT_RIGHT_LOGICAL,
        id_u32,
        phi_k,
        c_g_sh,
    );
    let g_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: w_idx,
            lhs: w_row_base,
            rhs: phi_k,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: g_idx,
            lhs: g_row_base,
            rhs: g_off,
        },
    ]);

    let bf16_ctx = Bf16LoadCtx {
        id_u32,
        id_f32,
        id_ptr_sb_u32,
        c0,
        c1,
        c4,
        c_hi_mask,
    };
    let qctx = QuantDotCtx {
        bits,
        bf16_ctx,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        c0,
        c_mask,
        cf0,
        shifts: &shifts,
    };
    let new_acc = emit_uvec4_quant_dot(
        &mut g,
        &mut insts,
        qctx,
        QuantDotArgs {
            var_w,
            var_s,
            var_b,
            w_idx,
            g_idx,
            x_floats: &x_floats,
            xsum,
            acc_in: phi_acc,
        },
    );

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_kcont),
        Qwen3SpirvInst::OpLabel(lbl_kcont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: acc_next,
            lhs: new_acc,
            rhs: cf0,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: k_next,
            lhs: phi_k,
            rhs: c8,
        },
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
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: slot_next,
            lhs: phi_slot,
            rhs: c1,
        },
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
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IEQUAL,
            result_type: id_bool,
            result_id: is_l0,
            lhs: lane,
            rhs: c0,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_after_l0,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: is_l0,
            t: lbl_l0,
            f: lbl_after_l0,
        },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: py,
            base: var_y,
            indexes: vec![c0, row],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_INOT_EQUAL,
            result_type: id_bool,
            result_id: is_res,
            lhs: add_res,
            rhs: c0,
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_rmerge,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: is_res,
            t: lbl_res,
            f: lbl_ow,
        },
        Qwen3SpirvInst::OpLabel(lbl_res),
        Qwen3SpirvInst::OpLoad {
            result_type: id_f32,
            result_id: old_y,
            ptr: py,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: sum_y,
            lhs: old_y,
            rhs: reduced,
        },
        Qwen3SpirvInst::OpStore {
            ptr: py,
            obj: sum_y,
        },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_ow),
        Qwen3SpirvInst::OpStore {
            ptr: py,
            obj: reduced,
        },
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
pub fn compile_borealis_moe_fused_gate_up_swiglu_q4_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16.nssa.gpu"
    ))
}

/// `arch_id = 42`: 1-dispatch fused Q4 MoE weighted-sum `down_proj` across all `top_k` experts.
pub fn compile_borealis_moe_fused_down_reduce_q4_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_moe_fused_down_reduce_q4_uvec4_bf16.nssa.gpu"
    ))
}

/// `arch_id = 46`: Single-source `.nssa.gpu` 2-bit (`0.3125 B/param`) 1-dispatch fused Q2 MoE `gate+up+SwiGLU`.
pub fn compile_borealis_moe_fused_gate_up_swiglu_q2_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(46)
}

/// `arch_id = 47`: Single-source `.nssa.gpu` 2-bit (`0.3125 B/param`) 1-dispatch fused Q2 MoE weighted-sum `down_proj`.
pub fn compile_borealis_moe_fused_down_reduce_q2_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(47)
}

/// `arch_id = 43`: Weight-reusing Batched Q4 GEMM (`4`-token register tile × `grid.z = ceil(B/4)`).
///
/// - Handles ANY `B ∈ 1..=256` (continuous batching AND 1–8 token speculative verification)
///   reading each `uvec4` weight word ONCE per 4-token tile.
/// - Bindings (5): `0: X (vec4[], B*K)`, `1: W (uvec4[])`, `2: S (u32[])`, `3: B (u32[])`, `4: Y (f32[], B*N)`.
/// - Push constants: `[N, K, (B << 1) | add_res, dst_off]`.
/// - `LocalSize = (32, 2, 1)`, 16 lanes/row (`4` rows/WG), Grid: `(1, N.div_ceil(4), B.div_ceil(4))`.
pub fn compile_borealis_q4_gemm_batch_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError>
{
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_q4_gemm_batch_uvec4_bf16.nssa.gpu"
    ))
}

/// `arch_id = 44`: Batched `vec4` `RMSNorm` (`grid = (1, 1, B)`), normalizing all `B` tokens in 1 dispatch.
///
/// - Bindings (3): `0: X (vec4[], B*N)`, `1: W (uvec2[], N/2 BF16 pairs)`, `2: Y (vec4[], B*N)`.
/// - Push constants: `[N, eps_bits, 0, 0]`. `LocalSize = (256, 1, 1)`.
pub fn compile_borealis_rmsnorm_batch_vec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError>
{
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_rmsnorm_batch_vec4_bf16.nssa.gpu"
    ))
}

/// `arch_id = 45`: Batched / Paged / Causal-Tree `Q4-KV` Flash8 GQA Attention (`head_dim = 128`).
///
/// - `Grid = (num_q_heads, 1, B)`, `LocalSize = (32, 8, 1)`.
/// - Bindings (7): `0: Q (vec4[])`, `1: KQ (u32[])`, `2: KM (vec2[])`, `3: VQ (u32[])`,
///   `4: VM (vec2[])`, `5: OUT (vec4[])`, `6: SLOT_META (u32[], [seq_len_b, kv_base_pos_b])`.
/// - Push constants: `[num_q_heads, num_kv_heads, gqa_shift, scale_bits]`.
pub fn compile_borealis_gqa_attn_flash8_q4kv_batch_d128(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_batch_d128.nssa.gpu"
    ))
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
pub fn compile_borealis_q4_gemm_batch16_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::spirv_qwen3_borealis::emit_spirv15_borealis_q4_gemm_batch16_f16_uvec4_bf16()
}
