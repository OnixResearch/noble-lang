#![forbid(unsafe_code)]
//! Wave 2 Profile-Guided Superoptimized Borealis SPIR-V 1.5 Qwen3-4B-4bit Kernels (`arch_id = 22..=26`).
//!
//! Driven directly by physical Apple M2 Ultra (`G14D B1`) per-kernel micro-profiling:
//! - `arch_id = 22`: `noble_gqa_attn_flash8_vec4` — 8-SIMDgroup workgroup-parallel FlashDecoding
//!   (`LocalSize = (32, 8, 1)`, 256 SIMDgroups across 76 cores, 128-bit `vec4` Q/K/V/Out loads &
//!   stores, 8x fewer sequential KV iterations + exact shared-memory online-softmax merge).
//! - `arch_id = 23`: `noble_argmax_vec4_f32` — 512-thread `vec4` vectorized argmax (`74` `vec4`
//!   loads/thread vs `594` scalar loads/thread + 2-stage parallel shared-memory reduction).
//! - `arch_id = 24`: `noble_q4_gemv_uvec4_32lane_bf16` — full 32-lane SIMDgroup `uvec4` Q4 GEMV
//!   (`LocalSize = (32, 2, 1)`, 2 rows/WG, 512-byte coalesced bursts, 2x higher GPU occupancy on
//!   `N = 2560` `o_proj` & `down_proj`, single `OpGroupNonUniformFAdd` reduction).
//! - `arch_id = 25`: `noble_q4_fused_gate_up_swiglu_1row_uvec4_bf16` — low-register 1-row/half-warp
//!   fused `SiLU(gate(x)) * up(x)` (`4` MLP rows/WG = `2,432` WGs, half the register pressure of
//!   `arch_id = 18`).
//! - `arch_id = 26`: `noble_rmsnorm_reg_vec4_bf16` — single-pass register-cached `vec4` RMSNorm
//!   (`LocalSize = (128, 1, 1)`, each thread holds `5` `vec4`s = `20` floats in registers for exact
//!   `N = 2560`, zero second-pass `X` reads and 4-subgroup shared reduction).

use crate::spirv_qwen3_borealis::{
    finalize_spirv15, Bf16LoadCtx, IdGen, Qwen3SpirvInst, ADDR_LOGICAL, BARRIER_WG_ACQREL,
    BUILTIN_LOCAL_INVOCATION_ID, BUILTIN_WORKGROUP_ID, CAP_GROUP_NON_UNIFORM,
    CAP_GROUP_NON_UNIFORM_ARITHMETIC, CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_SHADER,
    CAP_VULKAN_MEMORY_MODEL, DEC_ARRAY_STRIDE, DEC_BINDING, DEC_BLOCK, DEC_BUILTIN, DEC_DESC_SET,
    DEC_OFFSET, EXEC_GLCOMPUTE, GLSL_EXP, GLSL_FMA, GLSL_FMAX, GLSL_INVERSE_SQRT, MEM_VULKAN,
    MODE_LOCAL_SIZE, OP_BITWISE_AND, OP_FADD, OP_FDIV, OP_FMUL, OP_FORD_GREATER_THAN, OP_FSUB,
    OP_IADD, OP_IEQUAL, OP_IMUL, OP_INOT_EQUAL, OP_SHIFT_LEFT_LOGICAL, OP_SHIFT_RIGHT_LOGICAL,
    OP_ULESS_THAN, SC_INPUT, SC_PUSH_CONSTANT, SC_STORAGE_BUFFER, SC_WORKGROUP,
};
use crate::spirv_qwen3_superopt::{
    emit_halfwarp_shuffle_xor_reduce, emit_load_8x_vec4_x_and_sum, emit_uvec4_q4_dot_with_x,
    DotRowStep, ShuffleCtx, Uvec4DotCtx, WeightBufs, XLoadCtx,
};
use crate::tensor_kernels::{SpirvModuleArtifact, TensorKernelError};

pub const BOREALIS_GQA_ATTN_FLASH8_VEC4_ARCH_ID: u32 = 22;
pub const BOREALIS_ARGMAX_VEC4_F32_ARCH_ID: u32 = 23;
pub const BOREALIS_Q4_GEMV_UVEC4_32LANE_ARCH_ID: u32 = 24;
pub const BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_1ROW_UVEC4_ARCH_ID: u32 = 25;
pub const BOREALIS_RMSNORM_REG_VEC4_BF16_ARCH_ID: u32 = 26;
pub const BOREALIS_Q4_GEMV_UVEC4_8LANE_ARCH_ID: u32 = 27;
pub const BOREALIS_Q4_FUSED_GATE_UP_SWIGLU_8LANE_UVEC4_ARCH_ID: u32 = 28;
pub const BOREALIS_Q4_GEMV_UVEC4_8LANE_2ROW_ARCH_ID: u32 = 29;

/// Emit `arch_id = 22`: 8-SIMDgroup workgroup-parallel `vec4` FlashDecoding GQA attention.
///
/// Layout & Dispatch (`LocalSize = (32, 8, 1)` = 8 SIMDgroups/head, dispatch `(32, 1, 1)`):
/// - Bindings: `0: Q (vec4[])`, `1: K_cache (vec4[])`, `2: V_cache (vec4[])`, `3: Out (vec4[])`
/// - Push constants: `[seq_len, kv_stride_f32, gqa_shift, scale_bits]` (identical to `arch_id = 12`).
pub fn emit_spirv15_borealis_gqa_attn_flash8_vec4() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(520);

    let id_glsl = g.id();
    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_vec4 = g.id();
    let id_sb_vec4 = g.id();
    let id_pc_st = g.id();

    let c8 = g.id();
    let c256 = g.id();
    let id_arr_f8 = g.id();
    let id_arr_v256 = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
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
    let var_k = g.id();
    let var_v = g.id();
    let var_o = g.id();
    let var_wg_m = g.id();
    let var_wg_l = g.id();
    let var_wg_o = g.id();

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
            name: "noble_gqa_attn_flash8_vec4".into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_q, var_k, var_v, var_o, var_wg_m, var_wg_l,
                var_wg_o,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 8, 1],
        },
        Qwen3SpirvInst::OpDecorate { target: var_wg_id, decoration: DEC_BUILTIN, literals: vec![BUILTIN_WORKGROUP_ID] },
        Qwen3SpirvInst::OpDecorate { target: var_lid, decoration: DEC_BUILTIN, literals: vec![BUILTIN_LOCAL_INVOCATION_ID] },
        Qwen3SpirvInst::OpDecorate { target: id_ra_vec4, decoration: DEC_ARRAY_STRIDE, literals: vec![16] },
        Qwen3SpirvInst::OpDecorate { target: id_sb_vec4, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_sb_vec4, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: id_pc_st, decoration: DEC_BLOCK, literals: vec![] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 0, decoration: DEC_OFFSET, literals: vec![0] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 1, decoration: DEC_OFFSET, literals: vec![4] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 2, decoration: DEC_OFFSET, literals: vec![8] },
        Qwen3SpirvInst::OpMemberDecorate { struct_type: id_pc_st, member: 3, decoration: DEC_OFFSET, literals: vec![12] },
    ]);
    for (bind, var) in [var_q, var_k, var_v, var_o].into_iter().enumerate() {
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
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c8, word: 8 },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c256, word: 256 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f8, element: id_f32, length_id: c8 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_v256, element: id_vec4, length_id: c256 },
        Qwen3SpirvInst::OpTypeRuntimeArray { result_id: id_ra_vec4, element: id_vec4 },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_sb_vec4, members: vec![id_ra_vec4] },
        Qwen3SpirvInst::OpTypeStruct { result_id: id_pc_st, members: vec![id_u32, id_u32, id_u32, id_u32] },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_uvec3, storage_class: SC_INPUT, pointee: id_uvec3 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_in_u32, storage_class: SC_INPUT, pointee: id_u32 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_st, storage_class: SC_PUSH_CONSTANT, pointee: id_pc_st },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_pc_u32, storage_class: SC_PUSH_CONSTANT, pointee: id_u32 },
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
    let c6 = mk_u(6);
    let c7 = mk_u(7);
    let c_bar = mk_u(BARRIER_WG_ACQREL);
    let c_slots = [c0, c1, c2, c3, c4, c5, c6, c7];
    let c_sg_offs = [c0, mk_u(32), mk_u(64), mk_u(96), mk_u(128), mk_u(160), mk_u(192), mk_u(224)];
    let cf0 = g.id();
    let cf1 = g.id();
    let cf_neg_big = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf1, word: 1.0_f32.to_bits() },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg_big, word: (-1.0e30_f32).to_bits() },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_q, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_k, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_v, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_o, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_f8, result_id: var_wg_m, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_f8, result_id: var_wg_l, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_v256, result_id: var_wg_o, storage_class: SC_WORKGROUP },
    ]);

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_l0 = g.id();
    let lbl_after_l0 = g.id();
    let lbl_sg0 = g.id();
    let lbl_done = g.id();

    let p_head = g.id();
    let head = g.id();
    let p_lane = g.id();
    let lane = g.id();
    let p_sg = g.id();
    let sg = g.id();
    let p_seq = g.id();
    let seq_len = g.id();
    let p_kvs = g.id();
    let kv_stride = g.id();
    let p_gqa = g.id();
    let gqa_shift = g.id();
    let p_sc = g.id();
    let scale_u = g.id();
    let scale_f = g.id();
    let kv_stride_v4 = g.id();
    let kv_head = g.id();
    let q_h_off = g.id();
    let q_idx = g.id();
    let kv_h_off = g.id();
    let kv_h_v4 = g.id();
    let ptr_q = g.id();
    let qv = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_head, base: var_wg_id, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: head, ptr: p_head },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lane, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lane, ptr: p_lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_sg, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: sg, ptr: p_sg },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_seq, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: seq_len, ptr: p_seq },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_kvs, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: kv_stride, ptr: p_kvs },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_gqa, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: gqa_shift, ptr: p_gqa },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_sc, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: scale_u, ptr: p_sc },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: scale_f, val: scale_u },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: kv_stride_v4, lhs: kv_stride, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: kv_head, lhs: head, rhs: gqa_shift },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: q_h_off, lhs: head, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: q_idx, lhs: q_h_off, rhs: lane },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: kv_h_off, lhs: kv_head, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kv_h_v4, lhs: kv_h_off, rhs: lane },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_q, base: var_q, indexes: vec![c0, q_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: qv, ptr: ptr_q },
    ]);
    let mut qc = [0u32; 4];
    for (c, slot) in qc.iter_mut().enumerate() {
        let id = g.id();
        insts.push(Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: id, composite: qv, index: c as u32 });
        *slot = id;
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    // Strided FlashDecoding loop: t = sg; t < seq_len; t += 8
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
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_m, pairs: vec![(cf_neg_big, lbl_entry), (m_next, lbl_cont)] },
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

    let t_off = g.id();
    let kv_idx = g.id();
    let ptr_k = g.id();
    let kv = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: t_off, lhs: phi_t, rhs: kv_stride_v4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: kv_idx, lhs: t_off, rhs: kv_h_v4 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_k, base: var_k, indexes: vec![c0, kv_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: kv, ptr: ptr_k },
    ]);
    let mut partial = cf0;
    for (c, &q_elem) in qc.iter().enumerate() {
        let kc = g.id();
        let nxt = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: kc, composite: kv, index: c as u32 },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: nxt, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![q_elem, kc, partial] },
        ]);
        partial = nxt;
    }

    let dot_raw = g.id();
    let score = g.id();
    let dm = g.id();
    let alpha = g.id();
    let ds = g.id();
    let p_val = g.id();
    let ptr_v = g.id();
    let vv = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: dot_raw, exec_scope: c3, group_op: 0, val: partial },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: score, lhs: dot_raw, rhs: scale_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: m_next, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![phi_m, score] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: dm, lhs: phi_m, rhs: m_next },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: alpha, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![dm] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: ds, lhs: score, rhs: m_next },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: p_val, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![ds] },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: l_next, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![phi_l, alpha, p_val] },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_v, base: var_v, indexes: vec![c0, kv_idx] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: vv, ptr: ptr_v },
    ]);
    for c in 0..4 {
        let vc = g.id();
        let oa = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: vc, composite: vv, index: c as u32 },
            Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: oa, lhs: phi_o[c], rhs: alpha },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: o_next[c], ext_set: id_glsl, inst: GLSL_FMA, operands: vec![p_val, vc, oa] },
        ]);
    }
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: t_next, lhs: phi_t, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    // Store per-SG online softmax state into workgroup shared memory
    let sg_sh5 = g.id();
    let wg_o_idx = g.id();
    let ov_pack = g.id();
    let ptr_wgo = g.id();
    let is_l0 = g.id();
    let ptr_wgm = g.id();
    let ptr_wgl = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_merge),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: sg_sh5, lhs: sg, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: wg_o_idx, lhs: sg_sh5, rhs: lane },
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: ov_pack, constituents: phi_o.to_vec() },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: ptr_wgo, base: var_wg_o, indexes: vec![wg_o_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wgo, obj: ov_pack },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: ptr_wgm, base: var_wg_m, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wgm, obj: phi_m },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: ptr_wgl, base: var_wg_l, indexes: vec![sg] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wgl, obj: phi_l },
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
    ]);

    // SG 0 merges all 8 partial FlashDecoding states exactly and stores 128-bit vec4 Out
    let is_sg0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_sg0, lhs: sg, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_sg0, t: lbl_sg0, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_sg0),
    ]);

    let mut m_vals = [0u32; 8];
    let mut l_vals = [0u32; 8];
    let mut m_max = cf_neg_big;
    for s in 0..8 {
        let pm = g.id();
        let vm = g.id();
        let pl = g.id();
        let vl = g.id();
        let nm = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pm, base: var_wg_m, indexes: vec![c_slots[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: vm, ptr: pm },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: pl, base: var_wg_l, indexes: vec![c_slots[s]] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: vl, ptr: pl },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: nm, ext_set: id_glsl, inst: GLSL_FMAX, operands: vec![m_max, vm] },
        ]);
        m_vals[s] = vm;
        l_vals[s] = vl;
        m_max = nm;
    }

    let mut l_tot = cf0;
    let mut o_tot = [cf0; 4];
    for s in 0..8 {
        let diff = g.id();
        let w = g.id();
        let lt_n = g.id();
        let o_idx = if s == 0 {
            lane
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: id, lhs: c_sg_offs[s], rhs: lane });
            id
        };
        let po = g.id();
        let vo = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_FSUB, result_type: id_f32, result_id: diff, lhs: m_vals[s], rhs: m_max },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: w, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![diff] },
            Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: lt_n, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![l_vals[s], w, l_tot] },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_v4, result_id: po, base: var_wg_o, indexes: vec![o_idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: vo, ptr: po },
        ]);
        l_tot = lt_n;
        for (c, o_slot) in o_tot.iter_mut().enumerate() {
            let oc = g.id();
            let on = g.id();
            insts.extend([
                Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: oc, composite: vo, index: c as u32 },
                Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: on, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![oc, w, *o_slot] },
            ]);
            *o_slot = on;
        }
    }

    let inv_l = g.id();
    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: inv_l, lhs: cf1, rhs: l_tot });
    let mut final_comps = Vec::with_capacity(4);
    for &ot in &o_tot {
        let scaled = g.id();
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: scaled, lhs: ot, rhs: inv_l });
        final_comps.push(scaled);
    }
    let out_v = g.id();
    let ptr_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: out_v, constituents: final_comps },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_out, base: var_o, indexes: vec![c0, q_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_out, obj: out_v },
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_gqa_attn_flash8_vec4", g.bound(), &insts)
}

/// Emit `arch_id = 23`: 512-thread `vec4` vectorized argmax (`LocalSize = (512, 1, 1)`).
///
/// Scans `N = 151,936` logits via 128-bit `vec4` loads (`74` loads/thread vs `594` scalar),
/// then runs a 2-stage parallel reduction (`32` threads reduce `16` slots each, thread `0`
/// reduces the final `32` winners).
pub fn emit_spirv15_borealis_argmax_vec4_f32() -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(320);

    let id_main = g.id();
    let id_void = g.id();
    let id_bool = g.id();
    let id_u32 = g.id();
    let id_f32 = g.id();
    let id_uvec3 = g.id();
    let id_vec4 = g.id();
    let id_fn = g.id();
    let id_ra_vec4 = g.id();
    let id_ra_u32 = g.id();
    let id_sb_vec4 = g.id();
    let id_sb_u32 = g.id();
    let id_pc_st = g.id();

    let c512 = g.id();
    let id_arr_f512 = g.id();
    let id_arr_u512 = g.id();

    let id_ptr_in_uvec3 = g.id();
    let id_ptr_in_u32 = g.id();
    let id_ptr_pc_st = g.id();
    let id_ptr_pc_u32 = g.id();
    let id_ptr_sb_vec4_st = g.id();
    let id_ptr_sb_vec4 = g.id();
    let id_ptr_sb_u32_st = g.id();
    let id_ptr_sb_u32 = g.id();
    let id_ptr_wg_f512 = g.id();
    let id_ptr_wg_u512 = g.id();
    let id_ptr_wg_f = g.id();
    let id_ptr_wg_u = g.id();

    let var_lid = g.id();
    let var_pc = g.id();
    let var_in = g.id();
    let var_out = g.id();
    let var_wg_val = g.id();
    let var_wg_idx = g.id();

    insts.extend([
        Qwen3SpirvInst::OpCapability(CAP_SHADER),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_argmax_vec4_f32".into(),
            interface_ids: vec![var_lid, var_pc, var_in, var_out, var_wg_val, var_wg_idx],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![512, 1, 1],
        },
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
        Qwen3SpirvInst::OpDecorate { target: var_in, decoration: DEC_DESC_SET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: var_in, decoration: DEC_BINDING, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: var_out, decoration: DEC_DESC_SET, literals: vec![0] },
        Qwen3SpirvInst::OpDecorate { target: var_out, decoration: DEC_BINDING, literals: vec![1] },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpTypeVoid(id_void),
        Qwen3SpirvInst::OpTypeBool(id_bool),
        Qwen3SpirvInst::OpTypeInt { result_id: id_u32, width: 32, signedness: 0 },
        Qwen3SpirvInst::OpTypeFloat { result_id: id_f32, width: 32 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_uvec3, component: id_u32, count: 3 },
        Qwen3SpirvInst::OpTypeVector { result_id: id_vec4, component: id_f32, count: 4 },
        Qwen3SpirvInst::OpTypeFunction { result_id: id_fn, ret: id_void, params: vec![] },
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c512, word: 512 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f512, element: id_f32, length_id: c512 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_u512, element: id_u32, length_id: c512 },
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
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_f512, storage_class: SC_WORKGROUP, pointee: id_arr_f512 },
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_u512, storage_class: SC_WORKGROUP, pointee: id_arr_u512 },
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
    let c32 = mk_u(32);
    let c_bar = mk_u(BARRIER_WG_ACQREL);
    let cf_neg_inf = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf_neg_inf, word: f32::NEG_INFINITY.to_bits() });

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_in, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_out, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_f512, result_id: var_wg_val, storage_class: SC_WORKGROUP },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_u512, result_id: var_wg_idx, storage_class: SC_WORKGROUP },
    ]);

    let lbl_entry = g.id();
    let lbl_hdr = g.id();
    let lbl_body = g.id();
    let lbl_cont = g.id();
    let lbl_merge = g.id();
    let lbl_r1 = g.id();
    let lbl_r1_hdr = g.id();
    let lbl_r1_body = g.id();
    let lbl_r1_cont = g.id();
    let lbl_r1_merge = g.id();
    let lbl_after_r1 = g.id();
    let lbl_t0 = g.id();
    let lbl_t0_hdr = g.id();
    let lbl_t0_body = g.id();
    let lbl_t0_cont = g.id();
    let lbl_t0_merge = g.id();
    let lbl_done = g.id();

    let p_tid = g.id();
    let tid = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let n_v4 = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_tid, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: tid, ptr: p_tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: n_v4, lhs: n_val, rhs: c2 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    // Vectorized vec4 scan across 512 threads
    let phi_i = g.id();
    let phi_bv = g.id();
    let phi_bi = g.id();
    let i_next = g.id();
    let bv_next = g.id();
    let bi_next = g.id();
    let cmp_i = g.id();

    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i, pairs: vec![(tid, lbl_entry), (i_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_bv, pairs: vec![(cf_neg_inf, lbl_entry), (bv_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_bi, pairs: vec![(c0, lbl_entry), (bi_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_i, lhs: phi_i, rhs: n_v4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_i, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let ptr_v = g.id();
    let v4 = g.id();
    let base_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_v, base: var_in, indexes: vec![c0, phi_i] },
        Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: v4, ptr: ptr_v },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: base_idx, lhs: phi_i, rhs: c2 },
    ]);

    let mut cur_v = phi_bv;
    let mut cur_i = phi_bi;
    let c_offs = [c0, c1, c2, c3];
    for (c, &off_c) in c_offs.iter().enumerate() {
        let vc = g.id();
        let idx_c = if c == 0 {
            base_idx
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: id, lhs: base_idx, rhs: off_c });
            id
        };
        let gt = g.id();
        let nv = if c == 3 { bv_next } else { g.id() };
        let ni = if c == 3 { bi_next } else { g.id() };
        insts.extend([
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: vc, composite: v4, index: c as u32 },
            Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: gt, lhs: vc, rhs: cur_v },
            Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: nv, cond: gt, obj1: vc, obj2: cur_v },
            Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: ni, cond: gt, obj1: idx_c, obj2: cur_i },
        ]);
        cur_v = nv;
        cur_i = ni;
    }

    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: i_next, lhs: phi_i, rhs: c512 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    // Store 512 winners -> barrier -> Stage 1: tid < 32 reduces 16 slots strided by 32
    let ptr_wv = g.id();
    let ptr_wi = g.id();
    let is_lt32 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_merge),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: ptr_wv, base: var_wg_val, indexes: vec![tid] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wv, obj: phi_bv },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u, result_id: ptr_wi, base: var_wg_idx, indexes: vec![tid] },
        Qwen3SpirvInst::OpStore { ptr: ptr_wi, obj: phi_bi },
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: is_lt32, lhs: tid, rhs: c32 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_r1, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_lt32, t: lbl_r1, f: lbl_after_r1 },
    ]);

    let phi_k1 = g.id();
    let phi_v1 = g.id();
    let phi_i1 = g.id();
    let k1_next = g.id();
    let v1_next = g.id();
    let i1_next = g.id();
    let cmp_k1 = g.id();
    let p_sv1 = g.id();
    let p_si1 = g.id();
    let sv1 = g.id();
    let si1 = g.id();
    let gt1 = g.id();
    let p_wv1 = g.id();
    let p_wi1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_r1),
        Qwen3SpirvInst::OpBranch(lbl_r1_hdr),
        Qwen3SpirvInst::OpLabel(lbl_r1_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k1, pairs: vec![(tid, lbl_r1), (k1_next, lbl_r1_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_v1, pairs: vec![(cf_neg_inf, lbl_r1), (v1_next, lbl_r1_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_i1, pairs: vec![(c0, lbl_r1), (i1_next, lbl_r1_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k1, lhs: phi_k1, rhs: c512 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_r1_merge, cont: lbl_r1_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k1, t: lbl_r1_body, f: lbl_r1_merge },
        Qwen3SpirvInst::OpLabel(lbl_r1_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sv1, base: var_wg_val, indexes: vec![phi_k1] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: sv1, ptr: p_sv1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u, result_id: p_si1, base: var_wg_idx, indexes: vec![phi_k1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: si1, ptr: p_si1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: gt1, lhs: sv1, rhs: phi_v1 },
        Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: v1_next, cond: gt1, obj1: sv1, obj2: phi_v1 },
        Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: i1_next, cond: gt1, obj1: si1, obj2: phi_i1 },
        Qwen3SpirvInst::OpBranch(lbl_r1_cont),
        Qwen3SpirvInst::OpLabel(lbl_r1_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k1_next, lhs: phi_k1, rhs: c32 },
        Qwen3SpirvInst::OpBranch(lbl_r1_hdr),
        Qwen3SpirvInst::OpLabel(lbl_r1_merge),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_wv1, base: var_wg_val, indexes: vec![tid] },
        Qwen3SpirvInst::OpStore { ptr: p_wv1, obj: phi_v1 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u, result_id: p_wi1, base: var_wg_idx, indexes: vec![tid] },
        Qwen3SpirvInst::OpStore { ptr: p_wi1, obj: phi_i1 },
        Qwen3SpirvInst::OpBranch(lbl_after_r1),
        Qwen3SpirvInst::OpLabel(lbl_after_r1),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
    ]);

    // Stage 2: tid == 0 reduces 32 winners and writes Out[0]
    let is_t0 = g.id();
    let phi_j = g.id();
    let phi_gv = g.id();
    let phi_gi = g.id();
    let j_next = g.id();
    let gv_next = g.id();
    let gi_next = g.id();
    let cmp_j = g.id();
    let p_sv2 = g.id();
    let p_si2 = g.id();
    let sv2 = g.id();
    let si2 = g.id();
    let gt2 = g.id();
    let ptr_out = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_t0, lhs: tid, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_t0, t: lbl_t0, f: lbl_done },
        Qwen3SpirvInst::OpLabel(lbl_t0),
        Qwen3SpirvInst::OpBranch(lbl_t0_hdr),
        Qwen3SpirvInst::OpLabel(lbl_t0_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_j, pairs: vec![(c0, lbl_t0), (j_next, lbl_t0_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_gv, pairs: vec![(cf_neg_inf, lbl_t0), (gv_next, lbl_t0_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_gi, pairs: vec![(c0, lbl_t0), (gi_next, lbl_t0_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_j, lhs: phi_j, rhs: c32 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_t0_merge, cont: lbl_t0_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_j, t: lbl_t0_body, f: lbl_t0_merge },
        Qwen3SpirvInst::OpLabel(lbl_t0_body),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_sv2, base: var_wg_val, indexes: vec![phi_j] },
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: sv2, ptr: p_sv2 },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_u, result_id: p_si2, base: var_wg_idx, indexes: vec![phi_j] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: si2, ptr: p_si2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FORD_GREATER_THAN, result_type: id_bool, result_id: gt2, lhs: sv2, rhs: phi_gv },
        Qwen3SpirvInst::OpSelect { result_type: id_f32, result_id: gv_next, cond: gt2, obj1: sv2, obj2: phi_gv },
        Qwen3SpirvInst::OpSelect { result_type: id_u32, result_id: gi_next, cond: gt2, obj1: si2, obj2: phi_gi },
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

    finalize_spirv15("noble_argmax_vec4_f32", g.bound(), &insts)
}

/// Emit `arch_id = 24`: Full 32-lane SIMDgroup `uvec4` Q4 GEMV (`LocalSize = (32, 2, 1)`, 2 rows/WG).
///
/// Doubles GPU SIMDgroup occupancy on `N = 2560` projections (`o_proj`, `down_proj`: 1,280 WGs =
/// 2,560 SIMDgroups across 76 cores) with 512-byte coalesced `uvec4` bursts and single-instruction
/// `OpGroupNonUniformFAdd`. Dispatch: `(1, N / 2, 1)`.
pub fn emit_spirv15_borealis_q4_gemv_uvec4_32lane_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(640);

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
        Qwen3SpirvInst::OpCapability(CAP_GROUP_NON_UNIFORM_ARITHMETIC),
        Qwen3SpirvInst::OpCapability(CAP_VULKAN_MEMORY_MODEL),
        Qwen3SpirvInst::OpExtension("SPV_KHR_vulkan_memory_model".into()),
        Qwen3SpirvInst::OpExtInstImport { result_id: id_glsl, name: "GLSL.std.450".into() },
        Qwen3SpirvInst::OpMemoryModel { addressing: ADDR_LOGICAL, memory: MEM_VULKAN },
        Qwen3SpirvInst::OpEntryPoint {
            exec_model: EXEC_GLCOMPUTE,
            entry_id: id_main,
            name: "noble_q4_gemv_uvec4_32lane_bf16".into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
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
    let c32 = mk_u(32);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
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
    let wgy_sh = g.id();
    let row = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_res = g.id();
    let add_res = g.id();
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
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy_sh, lhs: wg_y, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy_sh, rhs: ly },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_res, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: add_res, ptr: p_res },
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
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec4, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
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

    let x_v4_base = g.id();
    let g_off = g.id();
    let w_idx = g.id();
    let g_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_v4_base, lhs: phi_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_base, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_base, rhs: g_off },
    ]);
    let x_ctx = XLoadCtx {
        id_u32,
        id_f32,
        id_vec4,
        id_ptr_sb_vec4,
        var_x,
        c0,
        offs_1_to_7: [c1, c2, c3, c4, c5, c6, c7],
    };
    let (x_floats, xsum) = emit_load_8x_vec4_x_and_sum(&mut g, &mut insts, x_ctx, x_v4_base);
    let dot_ctx = Uvec4DotCtx {
        id_u32,
        id_f32,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        bf16: Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask },
        c0,
        c15,
        cf0,
        shifts: [c4, c8, c12, c16, c20, c24, c28],
    };
    let res = emit_uvec4_q4_dot_with_x(
        &mut g,
        &mut insts,
        dot_ctx,
        DotRowStep {
            bufs: WeightBufs { var_w, var_s, var_b },
            w_idx,
            g_idx,
            xsum,
            acc: phi_acc,
        },
        &x_floats,
    );
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: acc_next, lhs: res, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c32 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let sg_sum = g.id();
    let is_l0 = g.id();
    let has_res = g.id();
    let y_idx = g.id();
    let ptr_y = g.id();
    let old_y = g.id();
    let sum_y = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_merge),
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: sg_sum, exec_scope: c3, group_op: 0, val: phi_acc },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: has_res, lhs: add_res, rhs: c0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: has_res, t: lbl_res, f: lbl_ow },
        Qwen3SpirvInst::OpLabel(lbl_res),
        Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: ptr_y },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: sg_sum },
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sum_y },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_ow),
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sg_sum },
        Qwen3SpirvInst::OpBranch(lbl_rmerge),
        Qwen3SpirvInst::OpLabel(lbl_rmerge),
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_q4_gemv_uvec4_32lane_bf16", g.bound(), &insts)
}

/// Emit `arch_id = 25`: Low-register 1-row/half-warp fused `gate_proj + up_proj + SwiGLU`.
///
/// `LocalSize = (32, 2, 1)` = 4 MLP rows/WG (`2,432` WGs for `N = 9728`), 2 weight streams
/// (`gate`, `up`) sharing ONE `8x vec4` activation load + `xsum` at half the register pressure
/// of `arch_id = 18`. Dispatch: `(1, N / 4, 1)`.
pub fn emit_spirv15_borealis_q4_fused_gate_up_swiglu_1row_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(720);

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
            name: "noble_q4_fused_gate_up_swiglu_1row_uvec4_bf16".into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu,
                var_y,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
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
    for (bind, var) in [var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu, var_y]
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
    let cf1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf1, word: 1.0_f32.to_bits() },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_wg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_sg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_bg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_wu, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_su, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_bu, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_f32_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
    ]);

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
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let hw_hi = g.id();
    let ly_sh = g.id();
    let hw_local = g.id();
    let wgy_sh = g.id();
    let row = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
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
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c15 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: hw_hi, lhs: lx, rhs: c4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly_sh, lhs: ly, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: hw_local, lhs: ly_sh, rhs: hw_hi },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy_sh, lhs: wg_y, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy_sh, rhs: hw_local },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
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
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec4, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_base, lhs: row, rhs: k_uvec4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_base, lhs: row, rhs: k_groups },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_g = g.id();
    let phi_u = g.id();
    let g_next = g.id();
    let u_next = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_g, pairs: vec![(cf0, lbl_in), (g_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_u, pairs: vec![(cf0, lbl_in), (u_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let x_v4_base = g.id();
    let g_off = g.id();
    let w_idx = g.id();
    let g_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_v4_base, lhs: phi_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_base, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_base, rhs: g_off },
    ]);
    let x_ctx = XLoadCtx {
        id_u32,
        id_f32,
        id_vec4,
        id_ptr_sb_vec4,
        var_x,
        c0,
        offs_1_to_7: [c1, c2, c3, c4, c5, c6, c7],
    };
    let (x_floats, xsum) = emit_load_8x_vec4_x_and_sum(&mut g, &mut insts, x_ctx, x_v4_base);
    let dot_ctx = Uvec4DotCtx {
        id_u32,
        id_f32,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        bf16: Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask },
        c0,
        c15,
        cf0,
        shifts: [c4, c8, c12, c16, c20, c24, c28],
    };
    let bg = emit_uvec4_q4_dot_with_x(
        &mut g,
        &mut insts,
        dot_ctx,
        DotRowStep { bufs: WeightBufs { var_w: var_wg, var_s: var_sg, var_b: var_bg }, w_idx, g_idx, xsum, acc: phi_g },
        &x_floats,
    );
    let bu = emit_uvec4_q4_dot_with_x(
        &mut g,
        &mut insts,
        dot_ctx,
        DotRowStep { bufs: WeightBufs { var_w: var_wu, var_s: var_su, var_b: var_bu }, w_idx, g_idx, xsum, acc: phi_u },
        &x_floats,
    );
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: g_next, lhs: bg, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: u_next, lhs: bu, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c16 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
    let sc = ShuffleCtx { id_f32, c_scope_sg: c3, c8, c4, c2, c1 };
    let rg = emit_halfwarp_shuffle_xor_reduce(&mut g, &mut insts, sc, phi_g);
    let ru = emit_halfwarp_shuffle_xor_reduce(&mut g, &mut insts, sc, phi_u);

    let is_l0 = g.id();
    let neg_g = g.id();
    let exp_ng = g.id();
    let denom = g.id();
    let silu = g.id();
    let prod = g.id();
    let y_idx = g.id();
    let ptr_y = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpFNegate { result_type: id_f32, result_id: neg_g, val: rg },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: exp_ng, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![neg_g] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: denom, lhs: cf1, rhs: exp_ng },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: silu, lhs: rg, rhs: denom },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: prod, lhs: silu, rhs: ru },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: prod },
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_q4_fused_gate_up_swiglu_1row_uvec4_bf16", g.bound(), &insts)
}

/// Emit `arch_id = 26`: Single-pass register-cached `vec4` RMSNorm (`LocalSize = (128, 1, 1)`).
///
/// Specialized for `N = 2560` (`640 vec4s = 128 threads * 5 vec4s/thread`, exact zero-loop):
/// loads all `5` `vec4`s into registers ONCE, sums squares, reduces across `4` subgroups (`wg[4]`),
/// loads `5` `uvec2` BF16 weights, scales from registers, and writes `5` `vec4`s to `Y`.
pub fn emit_spirv15_borealis_rmsnorm_reg_vec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(320);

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

    let c4 = g.id();
    let id_arr_f4 = g.id();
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
            name: "noble_rmsnorm_reg_vec4_bf16".into(),
            interface_ids: vec![var_lid, var_pc, var_x, var_w, var_y, var_wg],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![128, 1, 1],
        },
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
        Qwen3SpirvInst::OpConstant { result_type: id_u32, result_id: c4, word: 4 },
        Qwen3SpirvInst::OpTypeArray { result_id: id_arr_f4, element: id_f32, length_id: c4 },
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
        Qwen3SpirvInst::OpTypePointer { result_id: id_ptr_wg_arr, storage_class: SC_WORKGROUP, pointee: id_arr_f4 },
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
    let c5 = mk_u(5);
    let c16 = mk_u(16);
    let c31 = mk_u(31);
    let c_strides = [c0, mk_u(128), mk_u(256), mk_u(384), mk_u(512)];
    let c_slots4 = [c0, c1, c2, c3];
    let c_bar = mk_u(BARRIER_WG_ACQREL);
    let c_hi_mask = mk_u(0xFFFF_0000);
    let cf0 = g.id();
    insts.push(Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 });

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec2_st, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_wg_arr, result_id: var_wg, storage_class: SC_WORKGROUP },
    ]);

    let lbl_entry = g.id();
    let lbl_store_sg = g.id();
    let lbl_after_sg = g.id();

    let p_tid = g.id();
    let tid = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_eps = g.id();
    let eps_u = g.id();
    let eps_f = g.id();
    let lane = g.id();
    let sg_id = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_tid, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: tid, ptr: p_tid },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_eps, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: eps_u, ptr: p_eps },
        Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: eps_f, val: eps_u },
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: tid, rhs: c31 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: sg_id, lhs: tid, rhs: c5 },
    ]);

    // Single-pass load of 5 vec4s into registers + sum of squares
    let mut idxs = [0u32; 5];
    let mut x_regs = [[0u32; 4]; 5];
    let mut ss = cf0;
    for (k, &stride_c) in c_strides.iter().enumerate() {
        let idx = if k == 0 {
            tid
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: id, lhs: tid, rhs: stride_c });
            id
        };
        let ptr_x = g.id();
        let xv = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_x, base: var_x, indexes: vec![c0, idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_vec4, result_id: xv, ptr: ptr_x },
        ]);
        idxs[k] = idx;
        for (c, x_slot) in x_regs[k].iter_mut().enumerate() {
            let xc = g.id();
            let ss_n = g.id();
            insts.extend([
                Qwen3SpirvInst::OpCompositeExtract { result_type: id_f32, result_id: xc, composite: xv, index: c as u32 },
                Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: ss_n, ext_set: id_glsl, inst: GLSL_FMA, operands: vec![xc, xc, ss] },
            ]);
            *x_slot = xc;
            ss = ss_n;
        }
    }

    // 4-subgroup reduction via wg[4]
    let sg_sum = g.id();
    let is_l0 = g.id();
    let p_wg_s = g.id();
    insts.extend([
        Qwen3SpirvInst::OpGroupNonUniformFAdd { result_type: id_f32, result_id: sg_sum, exec_scope: c3, group_op: 0, val: ss },
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_sg, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_store_sg, f: lbl_after_sg },
        Qwen3SpirvInst::OpLabel(lbl_store_sg),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_wg_s, base: var_wg, indexes: vec![sg_id] },
        Qwen3SpirvInst::OpStore { ptr: p_wg_s, obj: sg_sum },
        Qwen3SpirvInst::OpBranch(lbl_after_sg),
        Qwen3SpirvInst::OpLabel(lbl_after_sg),
        Qwen3SpirvInst::OpControlBarrier { exec_scope: c2, mem_scope: c2, semantics: c_bar },
    ]);

    let mut tot = cf0;
    for cslot in c_slots4 {
        let p_w = g.id();
        let v_w = g.id();
        let nxt = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_wg_f, result_id: p_w, base: var_wg, indexes: vec![cslot] },
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: v_w, ptr: p_w },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: nxt, lhs: tot, rhs: v_w },
        ]);
        tot = nxt;
    }
    let nf = g.id();
    let mean = g.id();
    let mean_eps = g.id();
    let inv_rms = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConvertUToF { result_type: id_f32, result_id: nf, val: n_val },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: mean, lhs: tot, rhs: nf },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: mean_eps, lhs: mean, rhs: eps_f },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: inv_rms, ext_set: id_glsl, inst: GLSL_INVERSE_SQRT, operands: vec![mean_eps] },
    ]);

    // Scale cached registers directly against 5 uvec2 BF16 weights and store 5 vec4s (ZERO X reload!)
    for (k, &idx) in idxs.iter().enumerate() {
        let ptr_w = g.id();
        let wv = g.id();
        let w01 = g.id();
        let w23 = g.id();
        insts.extend([
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_uvec2, result_id: ptr_w, base: var_w, indexes: vec![c0, idx] },
            Qwen3SpirvInst::OpLoad { result_type: id_uvec2, result_id: wv, ptr: ptr_w },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: w01, composite: wv, index: 0 },
            Qwen3SpirvInst::OpCompositeExtract { result_type: id_u32, result_id: w23, composite: wv, index: 1 },
        ]);
        let mut y_comps = Vec::with_capacity(4);
        for (c, (w_src, is_hi)) in [(w01, false), (w01, true), (w23, false), (w23, true)].into_iter().enumerate() {
            let bits = g.id();
            let wf = g.id();
            let xs = g.id();
            let yc = g.id();
            if is_hi {
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: bits, lhs: w_src, rhs: c_hi_mask });
            } else {
                insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: bits, lhs: w_src, rhs: c16 });
            }
            insts.extend([
                Qwen3SpirvInst::OpBitcast { result_type: id_f32, result_id: wf, val: bits },
                Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: xs, lhs: x_regs[k][c], rhs: inv_rms },
                Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: yc, lhs: xs, rhs: wf },
            ]);
            y_comps.push(yc);
        }
        let yv = g.id();
        let ptr_y = g.id();
        insts.extend([
            Qwen3SpirvInst::OpCompositeConstruct { result_type: id_vec4, result_id: yv, constituents: y_comps },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_vec4, result_id: ptr_y, base: var_y, indexes: vec![c0, idx] },
            Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: yv },
        ]);
    }

    insts.extend([Qwen3SpirvInst::OpReturn, Qwen3SpirvInst::OpFunctionEnd]);
    finalize_spirv15("noble_rmsnorm_reg_vec4_bf16", g.bound(), &insts)
}

/// Emit 3-cycle 8-lane quarter-warp sum reduction using `OpGroupNonUniformShuffleXor(4, 2, 1)`.
/// Never crosses bit 3, so all 4 quarter-warps `[0..7], [8..15], [16..23], [24..31]` reduce
/// 4 independent rows in parallel inside one 32-lane Apple M2 Ultra SIMDgroup.
fn emit_quarterwarp_shuffle_xor_reduce(
    g: &mut IdGen,
    insts: &mut Vec<Qwen3SpirvInst>,
    id_f32: u32,
    c_scope_sg: u32,
    masks: [u32; 3],
    val: u32,
) -> u32 {
    let mut cur = val;
    for mask in masks {
        let shuf = g.id();
        let sum = g.id();
        insts.push(Qwen3SpirvInst::OpGroupNonUniformShuffleXor {
            result_type: id_f32,
            result_id: shuf,
            exec_scope: c_scope_sg,
            val: cur,
            mask,
        });
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_FADD,
            result_type: id_f32,
            result_id: sum,
            lhs: cur,
            rhs: shuf,
        });
        cur = sum;
    }
    cur
}

/// Emit 8-lane quarter-warp `uvec4` Q4 GEMV (`8 lanes * 16 B = 128 B` exact Apple M2 Ultra
/// cache line per load, 4 lockstep quarter-warps/SIMDgroup broadcasting `X` in L1).
/// `LocalSize = (32, 2, 1)` = 8 quarter-warps/WG:
/// - `rows_per_qw = 1`: 8 rows/WG, dispatch `(1, N / 8, 1)`
/// - `rows_per_qw = 2`: 16 rows/WG, dispatch `(1, N / 16, 1)`
fn emit_q4_gemv_uvec4_8lane_multirow(
    entry_name: &str,
    rows_per_qw: usize,
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(720);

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
            name: entry_name.into(),
            interface_ids: vec![var_wg_id, var_lid, var_pc, var_x, var_w, var_s, var_b, var_y],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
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

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_w, storage_class: SC_STORAGE_BUFFER },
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
    let lbl_after_l0 = g.id();
    let lbl_done = g.id();

    let p_wgy = g.id();
    let wg_y = g.id();
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let qw_in_sg = g.id();
    let ly_sh = g.id();
    let qw_local = g.id();
    let wgy_sh = g.id();
    let qw_global = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
    let p_res = g.id();
    let add_res = g.id();
    let p_doff = g.id();
    let dst_off = g.id();

    insts.extend([
        Qwen3SpirvInst::OpFunction { result_type: id_void, result_id: id_main, control: 0, fn_type: id_fn },
        Qwen3SpirvInst::OpLabel(lbl_entry),
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_wgy, base: var_wg_id, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: wg_y, ptr: p_wgy },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_lx, base: var_lid, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: lx, ptr: p_lx },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_in_u32, result_id: p_ly, base: var_lid, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: ly, ptr: p_ly },
        // lane = lx & 7; qw_local = (ly << 2) + (lx >> 3); qw_global = (wg_y << 3) + qw_local
        Qwen3SpirvInst::OpBinary { opcode: OP_BITWISE_AND, result_type: id_u32, result_id: lane, lhs: lx, rhs: c7 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: qw_in_sg, lhs: lx, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly_sh, lhs: ly, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: qw_local, lhs: ly_sh, rhs: qw_in_sg },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy_sh, lhs: wg_y, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: qw_global, lhs: wgy_sh, rhs: qw_local },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_res, base: var_pc, indexes: vec![c2] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: add_res, ptr: p_res },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_doff, base: var_pc, indexes: vec![c3] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: dst_off, ptr: p_doff },
    ]);

    let row_base = if rows_per_qw == 1 {
        qw_global
    } else {
        let r = g.id();
        insts.push(Qwen3SpirvInst::OpBinary {
            opcode: OP_SHIFT_LEFT_LOGICAL,
            result_type: id_u32,
            result_id: r,
            lhs: qw_global,
            rhs: c1,
        });
        r
    };
    let row_ok = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: row_ok, lhs: row_base, rhs: n_val },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_done, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: row_ok, t: lbl_in, f: lbl_done },
    ]);

    let k_uvec4 = g.id();
    let k_groups = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_in),
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec4, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
    ]);

    let mut row_ids = Vec::with_capacity(rows_per_qw);
    let mut w_bases = Vec::with_capacity(rows_per_qw);
    let mut g_bases = Vec::with_capacity(rows_per_qw);
    let row_offs = [c0, c1];
    for (r, &off) in row_offs.iter().enumerate().take(rows_per_qw) {
        let rid = if r == 0 {
            row_base
        } else {
            let id = g.id();
            insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: id, lhs: row_base, rhs: off });
            id
        };
        let wb = g.id();
        let gb = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: wb, lhs: rid, rhs: k_uvec4 },
            Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: gb, lhs: rid, rhs: k_groups },
        ]);
        row_ids.push(rid);
        w_bases.push(wb);
        g_bases.push(gb);
    }
    insts.push(Qwen3SpirvInst::OpBranch(lbl_hdr));

    let phi_k = g.id();
    let k_next = g.id();
    let phi_accs: Vec<u32> = (0..rows_per_qw).map(|_| g.id()).collect();
    let acc_nexts: Vec<u32> = (0..rows_per_qw).map(|_| g.id()).collect();
    let cmp_k = g.id();

    insts.push(Qwen3SpirvInst::OpLabel(lbl_hdr));
    insts.push(Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] });
    for r in 0..rows_per_qw {
        insts.push(Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_accs[r], pairs: vec![(cf0, lbl_in), (acc_nexts[r], lbl_cont)] });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let x_v4_base = g.id();
    let g_off = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_v4_base, lhs: phi_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
    ]);
    let x_ctx = XLoadCtx {
        id_u32,
        id_f32,
        id_vec4,
        id_ptr_sb_vec4,
        var_x,
        c0,
        offs_1_to_7: [c1, c2, c3, c4, c5, c6, c7],
    };
    let (x_floats, xsum) = emit_load_8x_vec4_x_and_sum(&mut g, &mut insts, x_ctx, x_v4_base);
    let dot_ctx = Uvec4DotCtx {
        id_u32,
        id_f32,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        bf16: Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask },
        c0,
        c15,
        cf0,
        shifts: [c4, c8, c12, c16, c20, c24, c28],
    };
    let wbufs = WeightBufs { var_w, var_s, var_b };

    let mut body_results = Vec::with_capacity(rows_per_qw);
    for r in 0..rows_per_qw {
        let w_idx = g.id();
        let g_idx = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_bases[r], rhs: phi_k },
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_bases[r], rhs: g_off },
        ]);
        body_results.push(emit_uvec4_q4_dot_with_x(
            &mut g,
            &mut insts,
            dot_ctx,
            DotRowStep { bufs: wbufs, w_idx, g_idx, xsum, acc: phi_accs[r] },
            &x_floats,
        ));
    }
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
    ]);
    for r in 0..rows_per_qw {
        insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: acc_nexts[r], lhs: body_results[r], rhs: cf0 });
    }
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
    let mut reduced = Vec::with_capacity(rows_per_qw);
    for &acc in &phi_accs {
        reduced.push(emit_quarterwarp_shuffle_xor_reduce(&mut g, &mut insts, id_f32, c3, [c4, c2, c1], acc));
    }
    let is_l0 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
    ]);
    let has_res = g.id();
    insts.push(Qwen3SpirvInst::OpBinary { opcode: OP_INOT_EQUAL, result_type: id_bool, result_id: has_res, lhs: add_res, rhs: c0 });
    for r in 0..rows_per_qw {
        let y_idx = g.id();
        let ptr_y = g.id();
        let lbl_res = g.id();
        let lbl_ow = g.id();
        let lbl_rmerge = g.id();
        let old_y = g.id();
        let sum_y = g.id();
        insts.extend([
            Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row_ids[r] },
            Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
            Qwen3SpirvInst::OpSelectionMerge { merge: lbl_rmerge, control: 0 },
            Qwen3SpirvInst::OpBranchConditional { cond: has_res, t: lbl_res, f: lbl_ow },
            Qwen3SpirvInst::OpLabel(lbl_res),
            Qwen3SpirvInst::OpLoad { result_type: id_f32, result_id: old_y, ptr: ptr_y },
            Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: sum_y, lhs: old_y, rhs: reduced[r] },
            Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: sum_y },
            Qwen3SpirvInst::OpBranch(lbl_rmerge),
            Qwen3SpirvInst::OpLabel(lbl_ow),
            Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: reduced[r] },
            Qwen3SpirvInst::OpBranch(lbl_rmerge),
            Qwen3SpirvInst::OpLabel(lbl_rmerge),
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

    finalize_spirv15(entry_name, g.bound(), &insts)
}

/// Emit `arch_id = 27`: 8-lane quarter-warp `uvec4` Q4 GEMV (`128B` exact cache line/load, 8 rows/WG).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_8lane_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    emit_q4_gemv_uvec4_8lane_multirow("noble_q4_gemv_uvec4_8lane_bf16", 1)
}

/// Emit `arch_id = 29`: 8-lane quarter-warp 2-row `uvec4` Q4 GEMV (`16` rows/WG, 8-row L1+reg X reuse).
pub fn emit_spirv15_borealis_q4_gemv_uvec4_8lane_2row_bf16() -> Result<SpirvModuleArtifact, TensorKernelError> {
    emit_q4_gemv_uvec4_8lane_multirow("noble_q4_gemv_uvec4_8lane_2row_bf16", 2)
}

/// Emit `arch_id = 28`: 8-lane quarter-warp fused `gate_proj + up_proj + SwiGLU` (`LocalSize=(32,2,1)`,
/// 8 MLP rows/WG = `1,216` WGs, `128B` exact cache-line bursts, 4x lockstep L1 X broadcast).
pub fn emit_spirv15_borealis_q4_fused_gate_up_swiglu_8lane_uvec4_bf16(
) -> Result<SpirvModuleArtifact, TensorKernelError> {
    let mut g = IdGen::new();
    let mut insts = Vec::with_capacity(720);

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
            name: "noble_q4_fused_gate_up_swiglu_8lane_uvec4_bf16".into(),
            interface_ids: vec![
                var_wg_id, var_lid, var_pc, var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu,
                var_y,
            ],
        },
        Qwen3SpirvInst::OpExecutionMode {
            entry_id: id_main,
            mode: MODE_LOCAL_SIZE,
            literals: vec![32, 2, 1],
        },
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
    for (bind, var) in [var_x, var_wg, var_sg, var_bg, var_wu, var_su, var_bu, var_y]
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
    let cf1 = g.id();
    insts.extend([
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf0, word: 0 },
        Qwen3SpirvInst::OpConstant { result_type: id_f32, result_id: cf1, word: 1.0_f32.to_bits() },
    ]);

    insts.extend([
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_wg_id, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_in_uvec3, result_id: var_lid, storage_class: SC_INPUT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_pc_st, result_id: var_pc, storage_class: SC_PUSH_CONSTANT },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_vec4_st, result_id: var_x, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_wg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_sg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_bg, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_uvec4_st, result_id: var_wu, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_su, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_u32_st, result_id: var_bu, storage_class: SC_STORAGE_BUFFER },
        Qwen3SpirvInst::OpVariable { result_type: id_ptr_sb_f32_st, result_id: var_y, storage_class: SC_STORAGE_BUFFER },
    ]);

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
    let p_lx = g.id();
    let lx = g.id();
    let p_ly = g.id();
    let ly = g.id();
    let lane = g.id();
    let qw_in_sg = g.id();
    let ly_sh = g.id();
    let qw_local = g.id();
    let wgy_sh = g.id();
    let row = g.id();
    let p_n = g.id();
    let n_val = g.id();
    let p_k = g.id();
    let k_val = g.id();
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
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: qw_in_sg, lhs: lx, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: ly_sh, lhs: ly, rhs: c2 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: qw_local, lhs: ly_sh, rhs: qw_in_sg },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: wgy_sh, lhs: wg_y, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: row, lhs: wgy_sh, rhs: qw_local },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_n, base: var_pc, indexes: vec![c0] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: n_val, ptr: p_n },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_pc_u32, result_id: p_k, base: var_pc, indexes: vec![c1] },
        Qwen3SpirvInst::OpLoad { result_type: id_u32, result_id: k_val, ptr: p_k },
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
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_uvec4, lhs: k_val, rhs: c5 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: k_groups, lhs: k_val, rhs: c6 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: w_base, lhs: row, rhs: k_uvec4 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IMUL, result_type: id_u32, result_id: g_base, lhs: row, rhs: k_groups },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    let phi_k = g.id();
    let k_next = g.id();
    let phi_g = g.id();
    let phi_u = g.id();
    let g_next = g.id();
    let u_next = g.id();
    let cmp_k = g.id();
    insts.extend([
        Qwen3SpirvInst::OpLabel(lbl_hdr),
        Qwen3SpirvInst::OpPhi { result_type: id_u32, result_id: phi_k, pairs: vec![(lane, lbl_in), (k_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_g, pairs: vec![(cf0, lbl_in), (g_next, lbl_cont)] },
        Qwen3SpirvInst::OpPhi { result_type: id_f32, result_id: phi_u, pairs: vec![(cf0, lbl_in), (u_next, lbl_cont)] },
        Qwen3SpirvInst::OpBinary { opcode: OP_ULESS_THAN, result_type: id_bool, result_id: cmp_k, lhs: phi_k, rhs: k_uvec4 },
        Qwen3SpirvInst::OpLoopMerge { merge: lbl_merge, cont: lbl_cont, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: cmp_k, t: lbl_body, f: lbl_merge },
        Qwen3SpirvInst::OpLabel(lbl_body),
    ]);

    let x_v4_base = g.id();
    let g_off = g.id();
    let w_idx = g.id();
    let g_idx = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_LEFT_LOGICAL, result_type: id_u32, result_id: x_v4_base, lhs: phi_k, rhs: c3 },
        Qwen3SpirvInst::OpBinary { opcode: OP_SHIFT_RIGHT_LOGICAL, result_type: id_u32, result_id: g_off, lhs: phi_k, rhs: c1 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: w_idx, lhs: w_base, rhs: phi_k },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: g_idx, lhs: g_base, rhs: g_off },
    ]);
    let x_ctx = XLoadCtx {
        id_u32,
        id_f32,
        id_vec4,
        id_ptr_sb_vec4,
        var_x,
        c0,
        offs_1_to_7: [c1, c2, c3, c4, c5, c6, c7],
    };
    let (x_floats, xsum) = emit_load_8x_vec4_x_and_sum(&mut g, &mut insts, x_ctx, x_v4_base);
    let dot_ctx = Uvec4DotCtx {
        id_u32,
        id_f32,
        id_uvec4,
        id_ptr_sb_uvec4,
        id_glsl,
        bf16: Bf16LoadCtx { id_u32, id_f32, id_ptr_sb_u32, c0, c1, c4, c_hi_mask },
        c0,
        c15,
        cf0,
        shifts: [c4, c8, c12, c16, c20, c24, c28],
    };
    let bg = emit_uvec4_q4_dot_with_x(
        &mut g,
        &mut insts,
        dot_ctx,
        DotRowStep { bufs: WeightBufs { var_w: var_wg, var_s: var_sg, var_b: var_bg }, w_idx, g_idx, xsum, acc: phi_g },
        &x_floats,
    );
    let bu = emit_uvec4_q4_dot_with_x(
        &mut g,
        &mut insts,
        dot_ctx,
        DotRowStep { bufs: WeightBufs { var_w: var_wu, var_s: var_su, var_b: var_bu }, w_idx, g_idx, xsum, acc: phi_u },
        &x_floats,
    );
    insts.extend([
        Qwen3SpirvInst::OpBranch(lbl_cont),
        Qwen3SpirvInst::OpLabel(lbl_cont),
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: g_next, lhs: bg, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: u_next, lhs: bu, rhs: cf0 },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: k_next, lhs: phi_k, rhs: c8 },
        Qwen3SpirvInst::OpBranch(lbl_hdr),
    ]);

    insts.push(Qwen3SpirvInst::OpLabel(lbl_merge));
    let rg = emit_quarterwarp_shuffle_xor_reduce(&mut g, &mut insts, id_f32, c3, [c4, c2, c1], phi_g);
    let ru = emit_quarterwarp_shuffle_xor_reduce(&mut g, &mut insts, id_f32, c3, [c4, c2, c1], phi_u);

    let is_l0 = g.id();
    let neg_g = g.id();
    let exp_ng = g.id();
    let denom = g.id();
    let silu = g.id();
    let prod = g.id();
    let y_idx = g.id();
    let ptr_y = g.id();
    insts.extend([
        Qwen3SpirvInst::OpBinary { opcode: OP_IEQUAL, result_type: id_bool, result_id: is_l0, lhs: lane, rhs: c0 },
        Qwen3SpirvInst::OpSelectionMerge { merge: lbl_after_l0, control: 0 },
        Qwen3SpirvInst::OpBranchConditional { cond: is_l0, t: lbl_l0, f: lbl_after_l0 },
        Qwen3SpirvInst::OpLabel(lbl_l0),
        Qwen3SpirvInst::OpFNegate { result_type: id_f32, result_id: neg_g, val: rg },
        Qwen3SpirvInst::OpExtInst { result_type: id_f32, result_id: exp_ng, ext_set: id_glsl, inst: GLSL_EXP, operands: vec![neg_g] },
        Qwen3SpirvInst::OpBinary { opcode: OP_FADD, result_type: id_f32, result_id: denom, lhs: cf1, rhs: exp_ng },
        Qwen3SpirvInst::OpBinary { opcode: OP_FDIV, result_type: id_f32, result_id: silu, lhs: rg, rhs: denom },
        Qwen3SpirvInst::OpBinary { opcode: OP_FMUL, result_type: id_f32, result_id: prod, lhs: silu, rhs: ru },
        Qwen3SpirvInst::OpBinary { opcode: OP_IADD, result_type: id_u32, result_id: y_idx, lhs: dst_off, rhs: row },
        Qwen3SpirvInst::OpAccessChain { result_type: id_ptr_sb_f32, result_id: ptr_y, base: var_y, indexes: vec![c0, y_idx] },
        Qwen3SpirvInst::OpStore { ptr: ptr_y, obj: prod },
        Qwen3SpirvInst::OpBranch(lbl_after_l0),
        Qwen3SpirvInst::OpLabel(lbl_after_l0),
        Qwen3SpirvInst::OpBranch(lbl_done),
        Qwen3SpirvInst::OpLabel(lbl_done),
        Qwen3SpirvInst::OpReturn,
        Qwen3SpirvInst::OpFunctionEnd,
    ]);

    finalize_spirv15("noble_q4_fused_gate_up_swiglu_8lane_uvec4_bf16", g.bound(), &insts)
}
