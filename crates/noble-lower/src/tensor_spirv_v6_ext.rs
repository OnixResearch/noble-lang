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
    BARRIER_WG_ACQREL, BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID, CAP_GROUP_NON_UNIFORM,
    CAP_GROUP_NON_UNIFORM_ARITHMETIC, CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_SHADER,
    CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE, DEC_BINDING, DEC_BLOCK, DEC_BUILTIN, DEC_DESC_SET,
    DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_EXP, GLSL_FCLAMP, GLSL_FMA, GLSL_FMAX, GLSL_FMIN, GLSL_ROUND,
    MEM_VULKAN, MODE_LOCAL_SIZE, OP_BITWISE_AND, OP_BITWISE_OR, OP_FADD, OP_FDIV, OP_FMUL,
    OP_FORD_GREATER_THAN, OP_FSUB, OP_IADD, OP_IEQUAL, OP_IMUL, OP_INOT_EQUAL,
    OP_SHIFT_LEFT_LOGICAL, OP_SHIFT_RIGHT_LOGICAL, OP_ULESS_THAN, SC_INPUT, SC_PUSH_CONSTANT,
    SC_STORAGE_BUFFER, SC_WORKGROUP,
};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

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
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: entry_name.into(),
            interface_ids: iface,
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

    let mut sb_vars = vec![var_x, var_w, var_s];
    if let Some(vb) = var_b {
        sb_vars.push(vb);
    }
    sb_vars.push(var_y);
    for (bind, var) in sb_vars.into_iter().enumerate() {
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
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf1, word: 1.0_f32.to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg1, word: (-1.0_f32).to_bits() },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_s, storage_class: SC_STORAGE_BUFFER },
    ]);
    if let Some(vb) = var_b {
        insts.push(Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: vb, storage_class: SC_STORAGE_BUFFER });
    }
    insts.push(Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_f32_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER });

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
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: ly_mul, lhs: ly, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: lg_local, lhs: ly_mul, rhs: qw },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: wgy_mul, lhs: wg_y, rhs: c8 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy_mul, rhs: lg_local },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_add, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: add_val, ptr: p_add },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
    ]);

    let k_uvec4 = g.id();
    let k_groups = g.id();
    let w_base = g.id();
    let g_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec4, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c_g_log2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_base, lhs: row, rhs: k_uvec4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_base, lhs: row, rhs: k_groups },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_acc = g.id();
    let acc_next = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_acc, pairs: vec![(cf0, lbl_in), (acc_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    // Load 1 uvec4 = 64 2-bit weights + 1 BF16 scale (+ optional BF16 bias)
    let w_idx = g.id();
    let ptr_w = g.id();
    let w_vec = g.id();
    let g_off = if g_shift == 0 {
        phi_k
    } else {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: id, lhs: phi_k, rhs: c_g_shift });
        id
    };
    let g_idx = g.id();
    let x_v4_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_base, rhs: phi_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_uvec4, result_id: ptr_w, base: var_w, indexes: vec![c0, w_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_uvec4, result_id: w_vec, ptr: ptr_w },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_base, rhs: g_off },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_v4_base, lhs: phi_k, rhs: c4 },
    ]);

    let bf16 = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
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
            let x_idx = if wi == 0 && v == 0 {
                x_v4_base
            } else {
                let id = g.id();
                insts.push(Qwen3SpirvInst::OpBinary {
                    opcode: OP_IADD,
                    result_type: id_u32,
                    result_id: id,
                    lhs: x_v4_base,
                    rhs: x_offs[wi * 4 + v],
                });
                id
            };
            let ptr_x = g.id();
            let xv = g.id();
            insts.extend([
                Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_x, base: var_x, indexes: vec![c0, x_idx] },
                Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: ptr_x },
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
                    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: xs_n, lhs: xsum, rhs: xc });
                    xsum = xs_n;
                }
                let bit_slot = v * 4 + c;
                let code = match bit_slot {
                    0 => {
                        let m = g.id();
                        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: word, rhs: c3 });
                        m
                    }
                    15 => {
                        let s = g.id();
                        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: shifts[14] });
                        s
                    }
                    _ => {
                        let s = g.id();
                        let m = g.id();
                        insts.extend([
                            Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: shifts[bit_slot - 1] },
                            Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: s, rhs: c3 },
                        ]);
                        m
                    }
                };
                if ternary_158 {
                    // 00 -> 0.0, 01 -> +1.0, 10 -> -1.0, 11 -> 0.0
                    let is_pos = g.id();
                    let is_neg = g.id();
                    let neg_or_z = g.id();
                    let w_f = g.id();
                    let dq_n = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_pos, lhs: code, rhs: c1 },
                        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_neg, lhs: code, rhs: c2 },
                        Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: neg_or_z, cond: is_neg, obj1: cf_neg1, obj2: cf0 },
                        Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: w_f, cond: is_pos, obj1: cf1, obj2: neg_or_z },
                        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: dq_n, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xc, w_f, dq] },
                    ]);
                    dq = dq_n;
                } else {
                    let qf = g.id();
                    let dq_n = g.id();
                    insts.extend([
                        Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: qf, val: code },
                        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: dq_n, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xc, qf, dq] },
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
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: ab, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![b_val, xsum, phi_acc] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: a_s, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![scale, dq, ab] },
        ]);
        a_s
    } else {
        let a_s = g.id();
        insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: a_s, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![scale, dq, phi_acc] });
        a_s
    };

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: acc_next, lhs: acc_step, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    // 8-lane quarter-warp ShuffleXor(4, 2, 1) reduction
    let mut cur = phi_acc;
    for mask in [c4, c2, c1] {
        let shuf = g.id();
        let sum = g.id();
        insts.extend([
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_f32, result_id: shuf, exec_scope: c3, val: cur, mask },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum, lhs: cur, rhs: shuf },
        ]);
        cur = sum;
    }

    let is_l0 = g.id();
    let has_res = g.id();
    let y_idx = g.id();
    let ptr_y = g.id();
    let old_y = g.id();
    let sum_y = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: has_res, lhs: add_val, rhs: c0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: has_res, t: lbl_res, f: lbl_ow },
        Qwen3SpirvInst::OpLabel(lbl_res),
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: ptr_y },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: cur },
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sum_y },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_ow),
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: cur },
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

/// `arch_id = 35`: Compiler-emitted MLX 2-bit affine `uvec4` GEMV (`gs=64`, `BF16` scales/biases).
pub fn compile_borealis_q2_gemv_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_sub4bit_gemv_impl("noble_q2_gemv_uvec4_bf16", 64, false)
}

/// `arch_id = 36`: Compiler-emitted BitNet 1.58-bit ternary `uvec4` GEMV (`gs=64`, `BF16` scales).
pub fn compile_borealis_ternary158_gemv_uvec4_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    compile_sub4bit_gemv_impl("noble_ternary158_gemv_uvec4_bf16", 64, true)
}

/// `arch_id = 37`: On-the-fly Q4 KV-cache compressor (`LocalSize = (32, 1, 1)`, 1 SIMDgroup per 32-elem block).
///
/// - Bindings: `0: In (f32[])`, `1: OutQ (u32[])`, `2: OutMeta (vec2[])`.
/// - Push constants: `[in_off, block_base_out, 0, 0]`.
/// - Grid: `(num_kv_heads * 4, 1, 1)` for `head_dim = 128` (`512 B -> 96 B = 5.33x` KV compression).
pub fn compile_borealis_kv_quant_q4_write() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(300);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_vec2 = g.id();
    let id_uvec3 = g.id();
    let id_fn = g.id();
    let id_arr_u32 = g.id();
    let id_ra_f32 = g.id();
    let id_ra_u32 = g.id();
    let id_ra_vec2 = g.id();
    let id_sb_f32 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_vec2 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_f32_st = g.id();
    let id_ptr_sb_f32 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_sb_vec2_st = g.id();
    let id_ptr_sb_vec2 = g.id();
    let id_ptr_wg_arr = g.id();
    let id_ptr_wg_u32 = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_in = g.id();
    let var_out_q = g.id();
    let var_out_m = g.id();
    let var_wg_q = g.id();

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
            name: "noble_kv_quant_q4_write".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_in, var_out_q, var_out_m, var_wg_q],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 1, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec2, decoration: DEC_ARRAY_STRIDE, literals: vec![8] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec2, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec2, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_in, var_out_q, var_out_m].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    let c32 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec2, component: id_f32, count: 2 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c32, word: 32 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_u32, element: id_u32, length_id: c32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec2, element: id_vec2 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec2, members: vec![id_ra_vec2] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_f32, storage_class: SC_STORAGE_BUFFER, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec2_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec2, storage_class: SC_STORAGE_BUFFER, pointee: id_vec2 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_arr, storage_class: SC_WORKGROUP, pointee: id_arr_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_u32, storage_class: SC_WORKGROUP, pointee: id_u32 },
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
    let c16 = mk_u(16);
    let c20 = mk_u(20);
    let c24 = mk_u(24);
    let c28 = mk_u(28);
    let c_bar = mk_u(BARRIER_WG_ACQREL);

    let cf0 = g.id();
    let cf15 = g.id();
    let cf_inv15 = g.id();
    let cf_eps = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf15, word: 15.0_f32.to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_inv15, word: (1.0_f32 / 15.0_f32).to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_eps, word: 1e-12_f32.to_bits() },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_f32_st, result_id: var_in, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_out_q, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec2_st, result_id: var_out_m, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_arr, result_id: var_wg_q, storage_class: SC_WORKGROUP },
    ]);

    let lbl_entry = g.id();
    let lbl_pack = g.id();
    let lbl_after_pack = g.id();
    let lbl_meta = g.id();
    let lbl_done = g.id();

    let p_blk = g.id();
    let blk = g.id();
    let p_lane = g.id();
    let lane = g.id();
    let p_ioff = g.id();
    let in_off = g.id();
    let p_boff = g.id();
    let blk_base_out = g.id();
    let blk_mul32 = g.id();
    let in_blk = g.id();
    let in_idx = g.id();
    let ptr_in = g.id();
    let x_val = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_blk, base: var_wg_id, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: blk, ptr: p_blk },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lane, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lane, ptr: p_lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_ioff, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: in_off, ptr: p_ioff },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_boff, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: blk_base_out, ptr: p_boff },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: blk_mul32, lhs: blk, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: in_blk, lhs: in_off, rhs: blk_mul32 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: in_idx, lhs: in_blk, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_in, base: var_in, indexes: vec![c0, in_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: x_val, ptr: ptr_in },
    ]);

    // Full 32-lane min & max via ShuffleXor(16, 8, 4, 2, 1)
    let mut cur_min = x_val;
    let mut cur_max = x_val;
    for mask in [c16, c8, c4, c2, c1] {
        let s_min = g.id();
        let n_min = g.id();
        let s_max = g.id();
        let n_max = g.id();
        insts.extend([
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_f32, result_id: s_min, exec_scope: c3, val: cur_min, mask },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: n_min, ext_set: id_glsl, inst: GLSL_FMIN, operands: vec![cur_min, s_min] },
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_f32, result_id: s_max, exec_scope: c3, val: cur_max, mask },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: n_max, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![cur_max, s_max] },
        ]);
        cur_min = n_min;
        cur_max = n_max;
    }

    let range = g.id();
    let scale = g.id();
    let has_rng = g.id();
    let raw_inv = g.id();
    let inv_scale = g.id();
    let shifted = g.id();
    let scaled = g.id();
    let rounded = g.id();
    let clamped = g.id();
    let q_u32 = g.id();
    let ptr_wg = g.id();
    let out_blk = g.id();
    let is_p4 = g.id();

    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: range, lhs: cur_max, rhs: cur_min },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: scale, lhs: range, rhs: cf_inv15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: has_rng, lhs: range, rhs: cf_eps },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: raw_inv, lhs: cf15, rhs: range },
        Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: inv_scale, cond: has_rng, obj1: raw_inv, obj2: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: shifted, lhs: x_val, rhs: cur_min },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: scaled, lhs: shifted, rhs: inv_scale },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: rounded, ext_set: id_glsl, inst: GLSL_ROUND, operands: vec![scaled] },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: clamped, ext_set: id_glsl, inst: GLSL_FCLAMP, operands: vec![rounded, cf0, cf15] },
        Qwen3SpirvInst::OpConvertFToU { result_type: id_u32, result_id: q_u32, val: clamped },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u32, result_id: ptr_wg, base: var_wg_q, indexes: vec![lane] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wg, obj: q_u32 },
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: out_blk, lhs: blk_base_out, rhs: blk },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: is_p4, lhs: lane, rhs: c4 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_pack, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_p4, t: lbl_pack, f: lbl_after_pack },
        Qwen3SpirvInst::OpLabel(lbl_pack),
    ]);

    // Lanes 0..3 each pack 8 nibbles into 1 u32 and store to OutQ[out_blk * 4 + lane]
    let base_nib = g.id();
    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: base_nib, lhs: lane, rhs: c3 });
    let nib_offs = [c0, c1, c2, c3, c4, c5, c6, c7];
    let nib_shifts = [c0, c4, c8, c12, c16, c20, c24, c28];
    let mut packed = c0;
    for j in 0..8usize {
        let idx = if j == 0 {
            base_nib
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: id, lhs: base_nib, rhs: nib_offs[j] });
            id
        };
        let p = g.id();
        let qv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u32, result_id: p, base: var_wg_q, indexes: vec![idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: qv, ptr: p },
        ]);
        if j == 0 {
            packed = qv;
        } else {
            let sh = g.id();
            let or_v = g.id();
            insts.extend([
                Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: sh, lhs: qv, rhs: nib_shifts[j] },
                Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_OR, result_type: id_u32, result_id: or_v, lhs: packed, rhs: sh },
            ]);
            packed = or_v;
        }
    }
    let out_q_base = g.id();
    let out_q_idx = g.id();
    let ptr_oq = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: out_q_base, lhs: out_blk, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: out_q_idx, lhs: out_q_base, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: ptr_oq, base: var_out_q, indexes: vec![c0, out_q_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_oq, obj: packed },
        Qwen3SpirvInst::OpBranch(lbl_after_pack),
        Qwen3SpirvInst::OpLabel(lbl_after_pack),
    ]);

    // Lane 0 writes OutMeta[out_blk] = vec2(scale, min)
    let is_l0 = g.id();
    let meta_v = g.id();
    let ptr_om = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_meta, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_meta),
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec2, result_id: meta_v, constituents: vec![scale, cur_min] },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec2, result_id: ptr_om, base: var_out_m, indexes: vec![c0, out_blk] },
        Qwen3SpirvInst::OpStore { ptr: ptr_om, obj: meta_v },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_kv_quant_q4_write", g.bound(), &insts)
}

/// `arch_id = 38`: FlashDecoding 8-SIMDgroup `Q4-KV` GQA Attention (`head_dim = 128`).
///
/// - Bindings (6): `0: Q (vec4[])`, `1: K_q (u32[])`, `2: K_meta (vec2[])`, `3: V_q (u32[])`, `4: V_meta (vec2[])`, `5: Out (vec4[])`.
/// - Push constants: `[seq_len, num_kv_heads, gqa_shift, scale_bits]`.
/// - `LocalSize = (32, 8, 1)`, Grid: `(num_q_heads, 1, 1)`. Reads `5.33x` less KV bytes than FP32!
pub fn compile_borealis_gqa_attn_flash8_q4kv_d128() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(650);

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
            name: "noble_gqa_attn_flash8_q4kv_d128".into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_q, var_kq, var_km, var_vq, var_vm, var_out,
                var_sm, var_sl, var_so,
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
    for (bind, var) in [var_q, var_kq, var_km, var_vq, var_vm, var_out].into_iter().enumerate() {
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

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_q, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_kq, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec2_st, result_id: var_km, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_vq, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec2_st, result_id: var_vm, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_out, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_f8, result_id: var_sm, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_f8, result_id: var_sl, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_v256, result_id: var_so, storage_class: SC_WORKGROUP },
    ]);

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
    let p_lane = g.id();
    let lane = g.id();
    let p_sg = g.id();
    let sg = g.id();
    let p_seq = g.id();
    let seq_len = g.id();
    let p_nkv = g.id();
    let num_kv_heads = g.id();
    let p_gqa = g.id();
    let gqa_shift = g.id();
    let p_sc = g.id();
    let sc_u = g.id();
    let sc_f = g.id();
    let kvh = g.id();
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
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lane, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lane, ptr: p_lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_sg, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sg, ptr: p_sg },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_seq, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: seq_len, ptr: p_seq },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_nkv, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: num_kv_heads, ptr: p_nkv },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_gqa, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: gqa_shift, ptr: p_gqa },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_sc, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sc_u, ptr: p_sc },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: sc_f, val: sc_u },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: kvh, lhs: qh, rhs: gqa_shift },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: q_base, lhs: qh, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_idx, lhs: q_base, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_q, base: var_q, indexes: vec![c0, q_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: q_vec, ptr: ptr_q },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: q0, composite: q_vec, index: 0 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: q1, composite: q_vec, index: 1 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: q2, composite: q_vec, index: 2 },
        Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: q3, composite: q_vec, index: 3 },
        // For lane ∈ 0..32: lane_blk = lane >> 3 (0..4), lane_sw = (lane >> 1) & 3, hi_shift = (lane & 1) << 4 (0 or 16)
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

    let t_blks = g.id();
    let blk_idx = g.id();
    let q_word_base = g.id();
    let q_word_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: t_blks, lhs: phi_t, rhs: blks_per_tok },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: blk_idx, lhs: t_blks, rhs: kvh_blk_lane },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: q_word_base, lhs: blk_idx, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_word_idx, lhs: q_word_base, rhs: lane_sw },
    ]);

    // Helper closure to load & unpack 4 Q4 values from `(var_qbuf, var_mbuf)`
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

    // Store partial (m, l, o) per subgroup into shared memory + barrier + merge in sg == 0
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
    let mut g_max = cf_neg_inf;
    for s in 0..8 {
        let pm = g.id();
        let vm = g.id();
        let pl = g.id();
        let vl = g.id();
        let nm = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pm, base: var_sm, indexes: vec![c_slots8[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: vm, ptr: pm },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pl, base: var_sl, indexes: vec![c_slots8[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: vl, ptr: pl },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: nm, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![g_max, vm] },
        ]);
        ms[s] = vm;
        ls[s] = vl;
        g_max = nm;
    }

    let mut l_tot = cf0;
    let mut o_acc = [cf0; 4];
    for s in 0..8 {
        let diff = g.id();
        let w_s = g.id();
        let l_nxt = g.id();
        let idx_s = g.id();
        let p_os = g.id();
        let ov_s = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: diff, lhs: ms[s], rhs: g_max },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: w_s, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![diff] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: l_nxt, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![ls[s], w_s, l_tot] },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: idx_s, lhs: c_sg_base8[s], rhs: lane },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: p_os, base: var_so, indexes: vec![idx_s] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: ov_s, ptr: p_os },
        ]);
        l_tot = l_nxt;
        for c in 0..4 {
            let oc = g.id();
            let oa = g.id();
            insts.extend([
                Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: oc, composite: ov_s, index: c as u32 },
                Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: oa, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![oc, w_s, o_acc[c]] },
            ]);
            o_acc[c] = oa;
        }
    }

    let l_safe = g.id();
    let mut final_c = Vec::with_capacity(4);
    insts.push(Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: l_safe, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![l_tot, cf_eps] });
    for oc in o_acc {
        let qf = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: qf, lhs: oc, rhs: l_safe });
        final_c.push(qf);
    }
    let out_v = g.id();
    let ptr_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: out_v, constituents: final_c },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_out, base: var_out, indexes: vec![c0, q_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_out, obj: out_v },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_gqa_attn_flash8_q4kv_d128", g.bound(), &insts)
}

/// `arch_id = 39`: 4-Token Batched Speculative Decode Exact Verifier (`LocalSize = (32, 16, 1)`).
///
/// - Grid: `(1, batch_n, 1)` (`batch_n ∈ 1..=4`, `b = WorkgroupId.y`).
/// - Reads `Logits[b * (vocab / 4) .. (b + 1) * (vocab / 4)]` (`vec4[]`), writes `OutToks[b] = argmax`.
/// - Push constants: `[vocab_size, batch_n, 0, 0]`.
pub fn compile_borealis_spec_verify_argmax_batch4_f32() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(380);

    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_arr_f16 = g.id();
    let id_arr_u16 = g.id();
    let id_ra_vec4 = g.id();
    let id_ra_u32 = g.id();
    let id_sb_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_pc_st = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_wg_f16 = g.id();
    let id_ptr_wg_u16 = g.id();
    let id_ptr_wg_f = g.id();
    let id_ptr_wg_u = g.id();

    let var_wg_id = g.id();
    let var_lid = g.id();
    let var_pc = g.id();
    let var_logits = g.id();
    let var_out = g.id();
    let var_wg_v = g.id();
    let var_wg_i = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM),
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_SHUFFLE),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_spec_verify_argmax_batch4_f32".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_logits, var_out, var_wg_v, var_wg_i],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 16, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_logits, var_out].into_iter().enumerate() {
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_DESC_SET, literals: vec![0] });
        insts.push(Qwen3SpirvInst::OpDecorate { target: var, decoration: DEC_BINDING, literals: vec![bind as u32] });
    }

    let c16 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c16, word: 16 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f16, element: id_f32, length_id: c16 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_u16, element: id_u32, length_id: c16 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_vec4, storage_class: SC_STORAGE_BUFFER, pointee: id_vec4 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32_st, storage_class: SC_STORAGE_BUFFER, pointee: id_sb_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_sb_u32, storage_class: SC_STORAGE_BUFFER, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f16, storage_class: SC_WORKGROUP, pointee: id_arr_f16 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_u16, storage_class: SC_WORKGROUP, pointee: id_arr_u16 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f, storage_class: SC_WORKGROUP, pointee: id_f32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_u, storage_class: SC_WORKGROUP, pointee: id_u32 },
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
    let c8 = mk_u(8);
    let c512 = mk_u(512);
    let c_bar = mk_u(BARRIER_WG_ACQREL);
    let cf_neg_inf = g.id();
    let cf0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg_inf, word: (-1.0e38_f32).to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_logits, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_out, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_f16, result_id: var_wg_v, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_u16, result_id: var_wg_i, storage_class: SC_WORKGROUP },
    ]);

    let lbl_entry = g.id();
    let lbl_in = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_wsg = g.id();
    let lbl_after_wsg = g.id();
    let lbl_sg0 = g.id();
    let lbl_wout = g.id();
    let lbl_after_wout = g.id();
    let lbl_after_sg0 = g.id();
    let lbl_done = g.id();

    let p_b = g.id();
    let batch_idx = g.id();
    let p_lane = g.id();
    let lane = g.id();
    let p_sg = g.id();
    let sg = g.id();
    let p_v = g.id();
    let vocab = g.id();
    let p_bn = g.id();
    let batch_n = g.id();
    let b_ok = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_b, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: batch_idx, ptr: p_b },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lane, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lane, ptr: p_lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_sg, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sg, ptr: p_sg },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_v, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: vocab, ptr: p_v },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_bn, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: batch_n, ptr: p_bn },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: b_ok, lhs: batch_idx, rhs: batch_n },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: b_ok, t: lbl_in, f: lbl_done },
    ]);

    let vocab_v4 = g.id();
    let batch_v4_base = g.id();
    let sg_sh = g.id();
    let tid = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: vocab_v4, lhs: vocab, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: batch_v4_base, lhs: batch_idx, rhs: vocab_v4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: sg_sh, lhs: sg, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: tid, lhs: sg_sh, rhs: lane },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_i = g.id();
    let i_next = g.id();
    let phi_bv = g.id();
    let bv_next = g.id();
    let phi_bi = g.id();
    let bi_next = g.id();
    let cmp_i = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i, pairs: vec![(tid, lbl_in), (i_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_bv, pairs: vec![(cf_neg_inf, lbl_in), (bv_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_bi, pairs: vec![(c0, lbl_in), (bi_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_i, lhs: phi_i, rhs: vocab_v4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_i, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let g_idx = g.id();
    let ptr_l = g.id();
    let lv = g.id();
    let base_tok = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: batch_v4_base, rhs: phi_i },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_l, base: var_logits, indexes: vec![c0, g_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: lv, ptr: ptr_l },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: base_tok, lhs: phi_i, rhs: c2 },
    ]);

    let mut cur_v = phi_bv;
    let mut cur_i = phi_bi;
    let c_offs = [c0, c1, c2, c3];
    for (c, &off) in c_offs.iter().enumerate() {
        let vc = g.id();
        let tok_c = if c == 0 {
            base_tok
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: id, lhs: base_tok, rhs: off });
            id
        };
        let gt = g.id();
        let nv = g.id();
        let ni = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: vc, composite: lv, index: c as u32 },
            Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: gt, lhs: vc, rhs: cur_v },
            Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: nv, cond: gt, obj1: vc, obj2: cur_v },
            Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: ni, cond: gt, obj1: tok_c, obj2: cur_i },
        ]);
        cur_v = nv;
        cur_i = ni;
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: bv_next, lhs: cur_v, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: bi_next, lhs: cur_i, rhs: c0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: i_next, lhs: phi_i, rhs: c512 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
    ]);

    // 32-lane argmax reduction via ShuffleXor(16, 8, 4, 2, 1)
    let mut rv = phi_bv;
    let mut ri = phi_bi;
    for mask in [c16, c8, c4, c2, c1] {
        let sv = g.id();
        let si = g.id();
        let gt = g.id();
        let nv = g.id();
        let ni = g.id();
        insts.extend([
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_f32, result_id: sv, exec_scope: c3, val: rv, mask },
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_u32, result_id: si, exec_scope: c3, val: ri, mask },
            Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: gt, lhs: sv, rhs: rv },
            Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: nv, cond: gt, obj1: sv, obj2: rv },
            Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: ni, cond: gt, obj1: si, obj2: ri },
        ]);
        rv = nv;
        ri = ni;
    }

    let is_l0 = g.id();
    let p_wv = g.id();
    let p_wi = g.id();
    let is_sg0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_wsg, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_wsg, f: lbl_after_wsg },
        Qwen3SpirvInst::OpLabel(lbl_wsg),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_wv, base: var_wg_v, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: p_wv, obj: rv },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u, result_id: p_wi, base: var_wg_i, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: p_wi, obj: ri },
        Qwen3SpirvInst::OpBranch(lbl_after_wsg),
        Qwen3SpirvInst::OpLabel(lbl_after_wsg),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_sg0, lhs: sg, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_sg0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_sg0, t: lbl_sg0, f: lbl_after_sg0 },
        Qwen3SpirvInst::OpLabel(lbl_sg0),
    ]);

    // Subgroup 0 lanes 0..15 reduce the 16 subgroup winners via 16-lane ShuffleXor(8, 4, 2, 1)
    let lane_ok = g.id();
    let safe_idx = g.id();
    let p_sv = g.id();
    let p_si = g.id();
    let l_sv = g.id();
    let l_si = g.id();
    let mut fv = g.id();
    let mut fi = l_si;
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: lane_ok, lhs: lane, rhs: c16 },
        Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: safe_idx, cond: lane_ok, obj1: lane, obj2: c0 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sv, base: var_wg_v, indexes: vec![safe_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: l_sv, ptr: p_sv },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u, result_id: p_si, base: var_wg_i, indexes: vec![safe_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: l_si, ptr: p_si },
        Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: fv, cond: lane_ok, obj1: l_sv, obj2: cf_neg_inf },
    ]);
    for mask in [c8, c4, c2, c1] {
        let sv = g.id();
        let si = g.id();
        let gt = g.id();
        let nv = g.id();
        let ni = g.id();
        insts.extend([
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_f32, result_id: sv, exec_scope: c3, val: fv, mask },
            Qwen3SpirvInst::OpGroupNonUniformShuffleXor { result_type: id_u32, result_id: si, exec_scope: c3, val: fi, mask },
            Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: gt, lhs: sv, rhs: fv },
            Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: nv, cond: gt, obj1: sv, obj2: fv },
            Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: ni, cond: gt, obj1: si, obj2: fi },
        ]);
        fv = nv;
        fi = ni;
    }

    let p_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_wout, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_wout, f: lbl_after_wout },
        Qwen3SpirvInst::OpLabel(lbl_wout),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: p_out, base: var_out, indexes: vec![c0, batch_idx] },
        Qwen3SpirvInst::OpStore { ptr: p_out, obj: fi },
        Qwen3SpirvInst::OpBranch(lbl_after_wout),
        Qwen3SpirvInst::OpLabel(lbl_after_wout),
        Qwen3SpirvInst::OpBranch(lbl_after_sg0),
        Qwen3SpirvInst::OpLabel(lbl_after_sg0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_spec_verify_argmax_batch4_f32", g.bound(), &insts)
}

/// `arch_id = 40`: MLX 8-bit affine `u32` GEMV (`group_size = 64`, `BF16` scales/biases)
/// for native GPU execution of 8-bit MoE routers (`Qwen3-Coder-30B-A3B`, `DeepSeek-V4.1`).
///
/// - Bindings (5): `0: X (vec4[])`, `1: W (u32[])`, `2: S (u32[] BF16)`, `3: B (u32[] BF16)`, `4: Y (f32[])`.
/// - `LocalSize = (32, 2, 1)`, 32 lanes/row (`2` rows/WG), Grid: `(1, N.div_ceil(2), 1)`.
/// - Push constants: `[N, K, add_res, dst_off]`.
pub fn compile_borealis_q8_gemv_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(320);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_u32 = g.id();
    let id_ra_f32 = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_sb_f32 = g.id();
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
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_q8_gemv_bf16".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y],
        },
        Qwen3SpirvInst::OpExecutionMode { entry_id: id_main, mode: MODE_LOCAL_SIZE, literals: vec![32, 2, 1] },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_u32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_f32, decoration: DEC_ARRAY_STRIDE, literals: vec![4] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_u32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_u32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_f32, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_f32, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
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
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_u32, element: id_u32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_f32, element: id_f32 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_u32, members: vec![id_ra_u32] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_f32, members: vec![id_ra_f32] },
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
    let c8 = mk_u(8);
    let c16 = mk_u(16);
    let c24 = mk_u(24);
    let c32 = mk_u(32);
    let c255 = mk_u(255);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_s, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_b, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_f32_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
    ]);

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
    let p_lane = g.id();
    let lane = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let row_b = g.id();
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
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lane, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lane, ptr: p_lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: row_b, lhs: wg_y, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: row_b, rhs: ly },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_add, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: add_val, ptr: p_add },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
    ]);

    let k_words = g.id();
    let k_groups = g.id();
    let w_base = g.id();
    let g_base = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_words, lhs: k_val, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_base, lhs: row, rhs: k_words },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_base, lhs: row, rhs: k_groups },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_acc = g.id();
    let acc_next = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_acc, pairs: vec![(cf0, lbl_in), (acc_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_words },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let w_idx = g.id();
    let ptr_w = g.id();
    let word = g.id();
    let ptr_x = g.id();
    let xv = g.id();
    let g_off = g.id();
    let g_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_base, rhs: phi_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_u32, result_id: ptr_w, base: var_w, indexes: vec![c0, w_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: word, ptr: ptr_w },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_x, base: var_x, indexes: vec![c0, phi_k] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: ptr_x },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_base, rhs: g_off },
    ]);
    let bf16 = Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask };
    let scale = emit_load_bf16_as_f32(&mut g, &mut insts, bf16, var_s, g_idx);
    let bias = emit_load_bf16_as_f32(&mut g, &mut insts, bf16, var_b, g_idx);

    let mut dq = cf0;
    let mut xsum = cf0;
    let bshifts = [c0, c8, c16, c24];
    for c in 0..4usize {
        let xc = g.id();
        let xs_n = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv, index: c as u32 },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: xs_n, lhs: xsum, rhs: xc },
        ]);
        xsum = xs_n;
        let bval = match c {
            0 => {
                let m = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: word, rhs: c255 });
                m
            }
            3 => {
                let s = g.id();
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: bshifts[3] });
                s
            }
            _ => {
                let s = g.id();
                let m = g.id();
                insts.extend([
                    Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: s, lhs: word, rhs: bshifts[c] },
                    Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: m, lhs: s, rhs: c255 },
                ]);
                m
            }
        };
        let qf = g.id();
        let dq_n = g.id();
        insts.extend([
            Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: qf, val: bval },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: dq_n, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xc, qf, dq] },
        ]);
        dq = dq_n;
    }

    let ab = g.id();
    let a_s = g.id();
    let red = g.id();
    let is_l0 = g.id();
    let has_res = g.id();
    let y_idx = g.id();
    let ptr_y = g.id();
    let old_y = g.id();
    let sum_y = g.id();

    insts.extend([
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: ab, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![bias, xsum, phi_acc] },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: a_s, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![scale, dq, ab] },
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: acc_next, lhs: a_s, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c32 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
        Qwen3SpirvInst::OpLabel(lbl_merge),
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: red, exec_scope: c3, group_op: 0, val: phi_acc },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: has_res, lhs: add_val, rhs: c0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: has_res, t: lbl_res, f: lbl_ow },
        Qwen3SpirvInst::OpLabel(lbl_res),
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: ptr_y },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: red },
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sum_y },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_ow),
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: red },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_rmerge),
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_q8_gemv_bf16", g.bound(), &insts)
}
