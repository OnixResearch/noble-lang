#![forbid(unsafe_code)]
//! Wave 6 Noble Tensor-Schedule Compiler Extensions (`arch_id = 35..=39`):
//!
//! - `arch_id = 35`: `noble_q2_gemv_uvec4_bf16` — Sub-4-bit MLX affine **2-bit** GEMV
//!   (`64 weights/uvec4`, `2x` less memory traffic than Q4, exact single-group invariance for `gs ∈ {64, 128}`).
//! - `arch_id = 36`: `noble_ternary158_gemv_uvec4_bf16` — BitNet **1.58-bit ternary** (`{-1, 0, +1}`)
//!   GEMV (`64 weights/uvec4`, branchless `OpSelect` accumulation + per-group BF16 scale).
//! - `arch_id = 37`: `noble_kv_quant_q4_write` — On-the-fly per-32-block **Q4 KV-cache compressor**
//!   (`512 B/head -> 96 B/head = 5.33x` KV RAM & bandwidth compression with exact FP32 `(scale, min)`).
//! - `arch_id = 38`: `noble_gqa_attn_flash8_q4kv_d128` — **FlashDecoding 8-SIMDgroup `Q4-KV`** GQA
//!   attention for `head_dim = 128` reading compressed Q4 KV blocks directly in registers.
//! - `arch_id = 39`: `noble_spec_verify_argmax_batch4_f32` — **4-token Batched Speculative Decode
//!   Exact Verifier** computing `[batch_n <= 4]` argmax target tokens in one single GPU dispatch.

use crate::spirv_qwen3_borealis::{
    emit_load_bf16_as_f32, finalize_spirv15, Bf16LoadCtx, IdGen, Qwen3SpirvInst, ADDR_LOGICAL,
    BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID, CAP_GROUP_NON_UNIFORM,
    CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_SHADER, CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE,
    DEC_BLOCK, DEC_BUILTIN, DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_FMA, MEM_VULKAN, MODE_LOCAL_SIZE,
    OP_BITWISE_AND, OP_FADD, OP_IADD, OP_IEQUAL, OP_IMUL, OP_INOT_EQUAL, OP_SHIFT_LEFT_LOGICAL,
    OP_SHIFT_RIGHT_LOGICAL, OP_ULESS_THAN, SC_INPUT, SC_PUSH_CONSTANT, SC_STORAGE_BUFFER,
};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};
use crate::tensor_spirv_compiler::{
    emit_descriptor_set0_bindings, emit_spirv_binary_if_nz, emit_spirv_extract_packed_field,
    emit_spirv_shuffle_xor_reduce, emit_spirv_u32_const,
};

pub const BOREALIS_Q2_GEMV_UVEC4_BF16_ARCH_ID: u32 = 35;
pub const BOREALIS_TERNARY158_GEMV_UVEC4_BF16_ARCH_ID: u32 = 36;
pub const BOREALIS_KV_QUANT_Q4_WRITE_ARCH_ID: u32 = 37;
pub const BOREALIS_GQA_ATTN_FLASH8_Q4KV_D128_ARCH_ID: u32 = 38;
pub const BOREALIS_SPEC_VERIFY_ARGMAX_BATCH4_F32_ARCH_ID: u32 = 39;
pub const BOREALIS_Q8_GEMV_BF16_ARCH_ID: u32 = 40;

/// Compile MLX-format 2-bit affine GEMV (`arch_id = 35`) or BitNet 1.58-bit ternary GEMV (`arch_id = 36`).
///
/// - `group_size ∈ {64, 128}` (`64 weights/uvec4`, exact single-group invariance).
/// - `LocalSize = (32, 2, 1)`, 8 lanes/row (4 quarter-warps/SIMDgroup = 8 output rows/WG).
/// - Grid: `(1, N.div_ceil(8), 1)`. Push constants: `[N, K, add_res, dst_off]`.
pub fn compile_sub4bit_gemv_impl(
    entry_name: &str,
    group_size: u32,
    ternary_158: bool,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let g_log2 = match group_size {
        64 => 6u32,
        128 => 7u32,
        other => {
            return Err(TensorKernelError::SpirvValidation(format!(
                "unsupported sub-4-bit group_size={other} (expected 64 or 128)"
            )))
        }
    };
    let g_shift = g_log2 - 6; // 64 weights per uvec4 (`2^6`)

    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(900);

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
    let var_b = if ternary_158 { None } else { Some(g.id()) };
    let var_y = g.id();

    let mut iface = vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s];
    if let Some(vb) = var_b {
        iface.push(vb);
    }
    iface.push(var_y);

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
            interface_ids: iface,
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

    let mut sb_vars = vec![var_x, var_w, var_s];
    if let Some(vb) = var_b {
        sb_vars.push(vb);
    }
    sb_vars.push(var_y);
    emit_descriptor_set0_bindings(&mut insts, &sb_vars);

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
    let c_g_log2 = mk_u(g_log2);
    let c_g_shift = mk_u(g_shift);
    let c_hi_mask = mk_u(0xFFFF_0000);
    // 2-bit shift constants: 2, 4, 6, ..., 30
    let shifts: Vec<u32> = (1..16u32).map(|k| mk_u(k * 2)).collect();
    let x_offs: Vec<u32> = (0..16u32).map(&mut mk_u).collect();

    let cf0 = g.id();
    let cf1 = g.id();
    let cf_neg1 = g.id();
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
        Qwen3SpirvInst::OpConstant {
            result_type: id_f32,
            result_id: cf_neg1,
            word: (-1.0_f32).to_bits(),
        },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_wg_id,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_in_uvec3,
            result_id: var_lid,
            storage_class: SC_INPUT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_pc_st,
            result_id: var_pc,
            storage_class: SC_PUSH_CONSTANT,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_vec4_st,
            result_id: var_x,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_uvec4_st,
            result_id: var_w,
            storage_class: SC_STORAGE_BUFFER,
        },
        Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_u32_st,
            result_id: var_s,
            storage_class: SC_STORAGE_BUFFER,
        },
    ]);
    if let Some(vb) = var_b {
        insts.push(Qwen3SpirvInst::OpVariable {
            result_type: id_ptr_sb_u32_st,
            result_id: vb,
            storage_class: SC_STORAGE_BUFFER,
        });
    }
    insts.push(Qwen3SpirvInst::OpVariable {
        result_type: id_ptr_sb_f32_st,
        result_id: var_y,
        storage_class: SC_STORAGE_BUFFER,
    });

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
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
    let ly_mul = g.id();
    let lg_local = g.id();
    let wgy_mul = g.id();
    let row = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_add = g.id();
    let add_val = g.id();
    let p_doff = g.id();
    let dst_off = g.id();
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
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: ly_mul,
            lhs: ly,
            rhs: c4,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: lg_local,
            lhs: ly_mul,
            rhs: qw,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: wgy_mul,
            lhs: wg_y,
            rhs: c8,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: row,
            lhs: wgy_mul,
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
            result_id: p_add,
            base: var_pc,
            indexes: vec![c2],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: add_val,
            ptr: p_add,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_pc_u32,
            result_id: p_doff,
            base: var_pc,
            indexes: vec![c3],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_u32,
            result_id: dst_off,
            ptr: p_doff,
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
    ]);

    let k_uvec4 = g.id();
    let k_groups = g.id();
    let w_base = g.id();
    let g_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_uvec4,
            lhs: k_val,
            rhs: c6,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_RIGHT_LOGICAL,
            result_type: id_u32,
            result_id: k_groups,
            lhs: k_val,
            rhs: c_g_log2,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: w_base,
            lhs: row,
            rhs: k_uvec4,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IMUL,
            result_type: id_u32,
            result_id: g_base,
            lhs: row,
            rhs: k_groups,
        },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_acc = g.id();
    let acc_next = g.id();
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
            result_id: phi_acc,
            pairs: vec![(cf0, lbl_in), (acc_next, lbl_cont)],
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_ULESS_THAN,
            result_type: id_bool,
            result_id: cmp_k,
            lhs: phi_k,
            rhs: k_uvec4,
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

    // Load 1 uvec4 = 64 2-bit weights + 1 BF16 scale (+ optional BF16 bias)
    let w_idx = g.id();
    let ptr_w = g.id();
    let w_vec = g.id();
    let g_off = emit_spirv_binary_if_nz(
        &mut g,
        &mut insts,
        g_shift != 0,
        OP_SHIFT_RIGHT_LOGICAL,
        id_u32,
        phi_k,
        c_g_shift,
    );
    let g_idx = g.id();
    let x_v4_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: w_idx,
            lhs: w_base,
            rhs: phi_k,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_uvec4,
            result_id: ptr_w,
            base: var_w,
            indexes: vec![c0, w_idx],
        },
        Qwen3SpirvInst::OpLoad {
            result_type: id_uvec4,
            result_id: w_vec,
            ptr: ptr_w,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: g_idx,
            lhs: g_base,
            rhs: g_off,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: x_v4_base,
            lhs: phi_k,
            rhs: c4,
        },
    ]);

    let bf16 = Bf16LoadCtx {
        id_u32,
        id_f32,
        id_ptr_sb_u32,
        c0,
        c1,
        c4,
        c_hi_mask,
    };
    let scale = emit_load_bf16_as_f32(&mut g, &mut insts, bf16, var_s, g_idx);
    let bias = var_b.map(|vb| emit_load_bf16_as_f32(&mut g, &mut insts, bf16, vb, g_idx));

    let mut dq = cf0;
    let mut xsum = cf0;
    for wi in 0..4usize {
        let word = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract {
            result_type: id_u32,
            result_id: word,
            composite: w_vec,
            index: wi as u32,
        });
        // Process 4 vec4s of X (= 16 elements) corresponding to the 16 2-bit codes in `word`
        for v in 0..4usize {
            let x_idx = emit_spirv_binary_if_nz(
                &mut g,
                &mut insts,
                !(wi == 0 && v == 0),
                OP_IADD,
                id_u32,
                x_v4_base,
                x_offs[wi * 4 + v],
            );
            let ptr_x = g.id();
            let xv = g.id();
            insts.extend([
                Qwen3SpirvInst::OpAccessChain {
                    result_type: id_ptr_sb_vec4,
                    result_id: ptr_x,
                    base: var_x,
                    indexes: vec![c0, x_idx],
                },
                Qwen3SpirvInst::OpLoad {
                    result_type: id_vec4,
                    result_id: xv,
                    ptr: ptr_x,
                },
            ]);
            for c in 0..4usize {
                let xc = g.id();
                insts.push(Qwen3SpirvInst::OpCompositeExtract {
                    result_type: id_f32,
                    result_id: xc,
                    composite: xv,
                    index: c as u32,
                });
                if !ternary_158 {
                    let xs_n = g.id();
                    insts.push(Qwen3SpirvInst::OpBinary {
                        opcode: OP_FADD,
                        result_type: id_f32,
                        result_id: xs_n,
                        lhs: xsum,
                        rhs: xc,
                    });
                    xsum = xs_n;
                }
                let bit_slot = v * 4 + c;
                let code = emit_spirv_extract_packed_field(
                    &mut g, &mut insts, id_u32, word, bit_slot, 15, &shifts, c3,
                );
                if ternary_158 {
                    // 00 -> 0.0, 01 -> +1.0, 10 -> -1.0, 11 -> 0.0
                    let is_pos = g.id();
                    let is_neg = g.id();
                    let neg_or_z = g.id();
                    let w_f = g.id();
                    let dq_n = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpBinary {
                            opcode: OP_IEQUAL,
                            result_type: id_bool,
                            result_id: is_pos,
                            lhs: code,
                            rhs: c1,
                        },
                        Qwen3SpirvInst::OpBinary {
                            opcode: OP_IEQUAL,
                            result_type: id_bool,
                            result_id: is_neg,
                            lhs: code,
                            rhs: c2,
                        },
                        Qwen3SpirvInst::OpSelect {
                            result_type: id_f32,
                            result_id: neg_or_z,
                            cond: is_neg,
                            obj1: cf_neg1,
                            obj2: cf0,
                        },
                        Qwen3SpirvInst::OpSelect {
                            result_type: id_f32,
                            result_id: w_f,
                            cond: is_pos,
                            obj1: cf1,
                            obj2: neg_or_z,
                        },
                        Qwen3SpirvInst::OpExtInst {
                            result_type: id_f32,
                            result_id: dq_n,
                            ext_set: id_glsl,
                            inst: GLSL_FMA,
                            operands: vec![xc, w_f, dq],
                        },
                    ]);
                    dq = dq_n;
                } else {
                    let qf = g.id();
                    let dq_n = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpConvertUToF {
                            result_type: id_f32,
                            result_id: qf,
                            val: code,
                        },
                        Qwen3SpirvInst::OpExtInst {
                            result_type: id_f32,
                            result_id: dq_n,
                            ext_set: id_glsl,
                            inst: GLSL_FMA,
                            operands: vec![xc, qf, dq],
                        },
                    ]);
                    dq = dq_n;
                }
            }
        }
    }

    let acc_step = if let Some(b_val) = bias {
        let ab = g.id();
        let a_s = g.id();
        insts.extend([
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: ab,
                ext_set: id_glsl,
                inst: GLSL_FMA,
                operands: vec![b_val, xsum, phi_acc],
            },
            Qwen3SpirvInst::OpExtInst {
                result_type: id_f32,
                result_id: a_s,
                ext_set: id_glsl,
                inst: GLSL_FMA,
                operands: vec![scale, dq, ab],
            },
        ]);
        a_s
    } else {
        let a_s = g.id();
        insts.push(Qwen3SpirvInst::OpExtInst {
            result_type: id_f32,
            result_id: a_s,
            ext_set: id_glsl,
            inst: GLSL_FMA,
            operands: vec![scale, dq, phi_acc],
        });
        a_s
    };

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: acc_next,
            lhs: acc_step,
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

    // 8-lane quarter-warp ShuffleXor(4, 2, 1) reduction
    let cur = emit_spirv_shuffle_xor_reduce(&mut g, &mut insts, id_f32, c3, &[c4, c2, c1], phi_acc);

    let is_l0 = g.id();
    let has_res = g.id();
    let y_idx = g.id();
    let ptr_y = g.id();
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
        Qwen3SpirvInst::OpBinary {
            opcode: OP_INOT_EQUAL,
            result_type: id_bool,
            result_id: has_res,
            lhs: add_val,
            rhs: c0,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_IADD,
            result_type: id_u32,
            result_id: y_idx,
            lhs: dst_off,
            rhs: row,
        },
        Qwen3SpirvInst::OpAccessChain {
            result_type: id_ptr_sb_f32,
            result_id: ptr_y,
            base: var_y,
            indexes: vec![c0, y_idx],
        },
        Qwen3SpirvInst::OpSelectionMerge {
            merge: lbl_rmerge,
            control: 0,
        },
        Qwen3SpirvInst::OpBranchConditional {
            cond: has_res,
            t: lbl_res,
            f: lbl_ow,
        },
        Qwen3SpirvInst::OpLabel(lbl_res),
        Qwen3SpirvInst::OpLoad {
            result_type: id_f32,
            result_id: old_y,
            ptr: ptr_y,
        },
        Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: sum_y,
            lhs: old_y,
            rhs: cur,
        },
        Qwen3SpirvInst::OpStore {
            ptr: ptr_y,
            obj: sum_y,
        },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_ow),
        Qwen3SpirvInst::OpStore {
            ptr: ptr_y,
            obj: cur,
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

/// `arch_id = 35`: Single-source `.nssa.gpu` MLX 2-bit affine `uvec4` GEMV (`gs=64`, `BF16` scales/biases).
pub fn compile_borealis_q2_gemv_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(35)
}

/// `arch_id = 36`: Single-source `.nssa.gpu` BitNet 1.58-bit ternary `uvec4` GEMV (`gs=64`, `BF16` scales).
pub fn compile_borealis_ternary158_gemv_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_templates::compile_nssa_gpu_arch_to_spirv15(36)
}

/// `arch_id = 37`: On-the-fly Q4 KV-cache compressor (`LocalSize = (32, 1, 1)`, 1 SIMDgroup per 32-elem block).
///
/// Compiled from genuine Noble SSA GPU source `kernels/gpu/noble_kv_quant_q4_write.nssa.gpu`.
pub fn compile_borealis_kv_quant_q4_write() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_kv_quant_q4_write.nssa.gpu"
    ))
}

/// `arch_id = 38`: FlashDecoding 8-SIMDgroup `Q4-KV` GQA Attention (`head_dim = 128`).
///
/// - Bindings (6): `0: Q (vec4[])`, `1: K_q (u32[])`, `2: K_meta (vec2[])`, `3: V_q (u32[])`, `4: V_meta (vec2[])`, `5: Out (vec4[])`.
/// - Push constants: `[seq_len, num_kv_heads, gqa_shift, scale_bits]`.
/// - `LocalSize = (32, 8, 1)`, Grid: `(num_q_heads, 1, 1)`. Reads `5.33x` less KV bytes than FP32!
pub fn compile_borealis_gqa_attn_flash8_q4kv_d128() -> Result<SpirvModuleArtifact, TensorKernelError>
{
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_d128.nssa.gpu"
    ))
}

/// `arch_id = 39`: 4-Token Batched Speculative Decode Exact Verifier (`LocalSize = (32, 16, 1)`).
///
/// - Grid: `(1, batch_n, 1)` (`batch_n ∈ 1..=4`, `b = WorkgroupId.y`).
/// - Reads `Logits[b * (vocab / 4) .. (b + 1) * (vocab / 4)]` (`vec4[]`), writes `OutToks[b] = argmax`.
/// - Push constants: `[vocab_size, batch_n, 0, 0]`.
pub fn compile_borealis_spec_verify_argmax_batch4_f32(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_spec_verify_argmax_batch4_f32.nssa.gpu"
    ))
}

/// `arch_id = 40`: MLX 8-bit affine `u32` GEMV (`group_size = 64`, `BF16` scales/biases)
/// for native GPU execution of 8-bit MoE routers (`Qwen3-Coder-30B-A3B`, `DeepSeek-V4.1`).
///
/// - Bindings (5): `0: X (vec4[])`, `1: W (u32[])`, `2: S (u32[] BF16)`, `3: B (u32[] BF16)`, `4: Y (f32[])`.
/// - `LocalSize = (32, 2, 1)`, 32 lanes/row (`2` rows/WG), Grid: `(1, N.div_ceil(2), 1)`.
/// - Push constants: `[N, K, add_res, dst_off]`.
pub fn compile_borealis_q8_gemv_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    crate::nssa_gpu_spirv::compile_nssa_gpu_source_to_spirv15(include_str!(
        "../../../kernels/gpu/noble_q8_gemv_bf16.nssa.gpu"
    ))
}
