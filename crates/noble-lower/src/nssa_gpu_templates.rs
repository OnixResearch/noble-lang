#![forbid(unsafe_code)]
//! Parameterized `.nssa.gpu` Source Generators covering ALL 49 non-CoopMat compute kernels in
//! the 53-slice Universal Transformer Bundle (`arch_id = 9..=58` excluding hardware matrix-tile
//! kernels `arch_id = 6, 7, 8, 53`).
//!
//! Combined with the 4 hardware matrix-tile emitters (`SPV_KHR_cooperative_matrix`, Apple Metal 3.1
//! `simdgroup_matrix`, NVIDIA Blackwell `mma.sync`), **100% (53/53)** of all universal transformer
//! kernels compile cleanly to **SPIR-V 1.5 + Apple Metal 3.1 MSL + Blackwell PTX 8.8 `sm_121a`**.

use std::fmt::Write as _;

/// All 33 static `.nssa.gpu` source files on disk under `kernels/gpu/`.
pub const STATIC_33_NSSA_GPU_SOURCES: &[(u32, &str)] = &[
    (
        11,
        include_str!("../../../kernels/gpu/noble_qk_norm_rope_kv.nssa.gpu"),
    ),
    (
        13,
        include_str!("../../../kernels/gpu/noble_swiglu.nssa.gpu"),
    ),
    (
        14,
        include_str!("../../../kernels/gpu/noble_embed_q4.nssa.gpu"),
    ),
    (
        16,
        include_str!("../../../kernels/gpu/noble_q4_gemv_uvec4_16lane_bf16.nssa.gpu"),
    ),
    (
        19,
        include_str!("../../../kernels/gpu/noble_rmsnorm_vec4_bf16.nssa.gpu"),
    ),
    (
        22,
        include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_vec4.nssa.gpu"),
    ),
    (
        23,
        include_str!("../../../kernels/gpu/noble_argmax_vec4_f32.nssa.gpu"),
    ),
    (
        25,
        include_str!("../../../kernels/gpu/noble_q4_fused_gate_up_swiglu_1row_uvec4_bf16.nssa.gpu"),
    ),
    (
        31,
        include_str!("../../../kernels/gpu/noble_moe_topk_router_f32.nssa.gpu"),
    ),
    (
        32,
        include_str!("../../../kernels/gpu/noble_rope_kv_nonorm_d128.nssa.gpu"),
    ),
    (
        35,
        include_str!("../../../kernels/gpu/noble_q2_gemv_uvec4_bf16.nssa.gpu"),
    ),
    (
        36,
        include_str!("../../../kernels/gpu/noble_ternary158_gemv_uvec4_bf16.nssa.gpu"),
    ),
    (
        37,
        include_str!("../../../kernels/gpu/noble_kv_quant_q4_write.nssa.gpu"),
    ),
    (
        38,
        include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_d128.nssa.gpu"),
    ),
    (
        39,
        include_str!("../../../kernels/gpu/noble_spec_verify_argmax_batch4_f32.nssa.gpu"),
    ),
    (
        40,
        include_str!("../../../kernels/gpu/noble_q8_gemv_bf16.nssa.gpu"),
    ),
    (
        41,
        include_str!("../../../kernels/gpu/noble_moe_fused_gate_up_swiglu_q4_uvec4_bf16.nssa.gpu"),
    ),
    (
        42,
        include_str!("../../../kernels/gpu/noble_moe_fused_down_reduce_q4_uvec4_bf16.nssa.gpu"),
    ),
    (
        43,
        include_str!("../../../kernels/gpu/noble_q4_gemm_batch_uvec4_bf16.nssa.gpu"),
    ),
    (
        44,
        include_str!("../../../kernels/gpu/noble_rmsnorm_batch_vec4_bf16.nssa.gpu"),
    ),
    (
        45,
        include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_batch_d128.nssa.gpu"),
    ),
    (
        46,
        include_str!("../../../kernels/gpu/noble_moe_fused_gate_up_swiglu_q2_uvec4_bf16.nssa.gpu"),
    ),
    (
        47,
        include_str!("../../../kernels/gpu/noble_moe_fused_down_reduce_q2_uvec4_bf16.nssa.gpu"),
    ),
    (
        48,
        include_str!("../../../kernels/gpu/noble_q4_gemm_batch16_uvec4_bf16.nssa.gpu"),
    ),
    (
        49,
        include_str!("../../../kernels/gpu/noble_bf16_gemv_vec4.nssa.gpu"),
    ),
    (
        50,
        include_str!("../../../kernels/gpu/noble_mla_qk_rope_d192_kv_pack.nssa.gpu"),
    ),
    (
        51,
        include_str!("../../../kernels/gpu/noble_mla_attn_flash8_d192_v128.nssa.gpu"),
    ),
    (
        52,
        include_str!("../../../kernels/gpu/noble_mla_attn_flash8_q4kv_batch_d192_v128.nssa.gpu"),
    ),
    (
        54,
        include_str!("../../../kernels/gpu/noble_mla_kv_norm_rope_latent_write.nssa.gpu"),
    ),
    (
        55,
        include_str!("../../../kernels/gpu/noble_mla_q_absorb_rope_d576.nssa.gpu"),
    ),
    (
        56,
        include_str!("../../../kernels/gpu/noble_mla_latent_attn_flash8_d576.nssa.gpu"),
    ),
    (
        57,
        include_str!("../../../kernels/gpu/noble_mla_v_absorb_bf16.nssa.gpu"),
    ),
    (
        58,
        include_str!("../../../kernels/gpu/noble_residual_rmsnorm_vec4_bf16.nssa.gpu"),
    ),
    (
        59,
        include_str!("../../../kernels/gpu/noble_k_norm_rope_q4_write_fused.nssa.gpu"),
    ),
    (
        60,
        include_str!("../../../kernels/gpu/noble_kv_q4_promote_slot.nssa.gpu"),
    ),
    (
        61,
        include_str!("../../../kernels/gpu/noble_gqa_attn_flash8_q4kv_score_d128.nssa.gpu"),
    ),
    (
        62,
        include_str!(
            "../../../kernels/gpu/noble_moe_batched_gate_up_swiglu_q4_uvec4_bf16.nssa.gpu"
        ),
    ),
    (
        63,
        include_str!("../../../kernels/gpu/noble_moe_batched_down_reduce_q4_uvec4_bf16.nssa.gpu"),
    ),
    (
        65,
        include_str!(
            "../../../kernels/gpu/noble_moe_fused_gate_up_swiglu_q4_2row_uvec4_bf16.nssa.gpu"
        ),
    ),
    (
        66,
        include_str!(
            "../../../kernels/gpu/noble_moe_fused_down_reduce_q4_16lane_uvec4_bf16.nssa.gpu"
        ),
    ),
    (
        67,
        include_str!("../../../kernels/gpu/noble_mla_v_absorb_2row_bf16.nssa.gpu"),
    ),
    (
        70,
        include_str!("../../../kernels/gpu/noble_gqa_attn_4h_q4kv_batch_d128.nssa.gpu"),
    ),
    (
        71,
        include_str!("../../../kernels/gpu/noble_flash2_gqa_4h_8t_q4kv_prefill_d128.nssa.gpu"),
    ),
    (
        72,
        include_str!("../../../kernels/gpu/noble_bf16_gemm_batch_vec4.nssa.gpu"),
    ),
    (
        73,
        include_str!("../../../kernels/gpu/noble_q8_gemm_batch_bf16.nssa.gpu"),
    ),
    (
        74,
        include_str!("../../../kernels/gpu/noble_batch_qk_norm_rope_meta_d128.nssa.gpu"),
    ),
    (
        75,
        include_str!("../../../kernels/gpu/noble_batch_k_norm_rope_q4_write_meta_d128.nssa.gpu"),
    ),
    (
        76,
        include_str!("../../../kernels/gpu/noble_batch_v_quant_q4_write_meta.nssa.gpu"),
    ),
    (
        77,
        include_str!("../../../kernels/gpu/noble_relu2_f32.nssa.gpu"),
    ),
    (
        78,
        include_str!("../../../kernels/gpu/noble_layernorm_batch_vec4_bf16.nssa.gpu"),
    ),
    (
        79,
        include_str!("../../../kernels/gpu/noble_mamba2_conv1d_silu_batch.nssa.gpu"),
    ),
    (
        80,
        include_str!("../../../kernels/gpu/noble_mamba2_ssd_gated_rmsnorm_batch.nssa.gpu"),
    ),
    (
        81,
        include_str!("../../../kernels/gpu/noble_moe_sigmoid_bias_topk_router_f32.nssa.gpu"),
    ),
    (
        82,
        include_str!("../../../kernels/gpu/noble_moe_batched_relu2_fc1_q4_uvec4_bf16.nssa.gpu"),
    ),
    (
        83,
        include_str!("../../../kernels/gpu/noble_rwkv7_token_shift_lerp_batch.nssa.gpu"),
    ),
    (
        84,
        include_str!("../../../kernels/gpu/noble_rwkv7_wkv7_delta_gnorm_batch.nssa.gpu"),
    ),
    (
        85,
        include_str!("../../../kernels/gpu/noble_rwkv7_layernorm_token_shift_batch.nssa.gpu"),
    ),
    (
        86,
        include_str!("../../../kernels/gpu/noble_bf16_gemm_batch16_vec4.nssa.gpu"),
    ),
];

fn emit_q4_row_bounds(s: &mut String, rows_per_group: u32, eq_pad: &str) {
    for r in 0..rows_per_group {
        let _ = write!(
            s,
            "    %cr_{r}  {eq_pad}= const.u32 {r}
    %rr_{r}  {eq_pad}= u32.add %row0, %cr_{r}
    %ok_{r}  {eq_pad}= u32.ult %rr_{r}, %n_val
    %row_{r} {eq_pad}= select %ok_{r}, %rr_{r}, %n_m1
    %wb_{r}  {eq_pad}= u32.mul %row_{r}, %k_uvec
    %gb_{r}  {eq_pad}= u32.mul %row_{r}, %k_groups\n",
        );
    }
}

/// Generate parameterized multi-row Q4 `uvec4` GEMV `.nssa.gpu` source sharing activation loads
/// across `rows_per_group` output rows (`lanes_per_row ∈ {8, 16, 32}`, `rows_per_group ∈ {1, 2, 4}`).
pub fn render_q4_gemv_uvec4_nssa(entry: &str, lanes_per_row: u32, rows_per_group: u32) -> String {
    let lane_mask = lanes_per_row - 1;
    let lane_shift = lanes_per_row.trailing_zeros();
    let lgs_per_sg = 32 / lanes_per_row;
    let lgs_per_wg = lgs_per_sg * 2;
    let rows_per_wg = lgs_per_wg * rows_per_group;
    let rows_wg_shift = rows_per_wg.trailing_zeros();

    let mut s = String::with_capacity(6000);
    let _ = writeln!(s, "// Auto-instantiated .nssa.gpu Q4 uvec4 GEMV: {entry} ({lanes_per_row}L/{rows_per_group}R)");
    let _ = writeln!(s, "gpu_kernel @{entry} local_size(32, 2, 1) {{");
    let _ = writeln!(s, "    @buf(0) %x : buf<vec4>");
    let _ = writeln!(s, "    @buf(1) %w : buf<uvec4>");
    let _ = writeln!(s, "    @buf(2) %s : buf<u32>");
    let _ = writeln!(s, "    @buf(3) %b : buf<u32>");
    let _ = writeln!(s, "    @buf(4) %y : buf<f32>");
    let _ = writeln!(s, "    %wg_y    = gpu.wg_id.y");
    let _ = writeln!(s, "    %lx      = gpu.lid.x");
    let _ = writeln!(s, "    %ly      = gpu.lid.y");
    let _ = writeln!(s, "    %n_val   = pc.u32 0");
    let _ = writeln!(s, "    %k_val   = pc.u32 1");
    let _ = writeln!(s, "    %add_res = pc.u32 2");
    let _ = writeln!(s, "    %dst_off = pc.u32 3");
    let _ = writeln!(s, "    %c0   = const.u32 0");
    let _ = writeln!(s, "    %c1   = const.u32 1");
    let _ = writeln!(s, "    %c2   = const.u32 2");
    let _ = writeln!(s, "    %c3   = const.u32 3");
    let _ = writeln!(s, "    %c4   = const.u32 4");
    let _ = writeln!(s, "    %c5   = const.u32 5");
    let _ = writeln!(s, "    %c6   = const.u32 6");
    let _ = writeln!(s, "    %c8   = const.u32 8");
    let _ = writeln!(s, "    %c12  = const.u32 12");
    let _ = writeln!(s, "    %c15  = const.u32 15");
    let _ = writeln!(s, "    %c16  = const.u32 16");
    let _ = writeln!(s, "    %c20  = const.u32 20");
    let _ = writeln!(s, "    %c24  = const.u32 24");
    let _ = writeln!(s, "    %c28  = const.u32 28");
    let _ = writeln!(s, "    %c_lm = const.u32 {lane_mask}");
    let _ = writeln!(s, "    %c_ls = const.u32 {lane_shift}");
    let _ = writeln!(s, "    %c_lr = const.u32 {lanes_per_row}");
    let _ = writeln!(s, "    %c_lg = const.u32 {lgs_per_sg}");
    let _ = writeln!(s, "    %c_rg = const.u32 {rows_per_group}");
    let _ = writeln!(s, "    %c_ws = const.u32 {rows_wg_shift}");
    let _ = writeln!(s, "    %c_hi = const.u32 0xFFFF0000");
    let _ = writeln!(s, "    %cf0  = const.f32 0.0");
    let _ = writeln!(s, "    %lane     = u32.and %lx, %c_lm");
    let _ = writeln!(s, "    %lg_in_sg = u32.shr %lx, %c_ls");
    let _ = writeln!(s, "    %ly_lg    = u32.mul %ly, %c_lg");
    let _ = writeln!(s, "    %lg_id    = u32.add %ly_lg, %lg_in_sg");
    let _ = writeln!(s, "    %wg_base  = u32.shl %wg_y, %c_ws");
    let _ = writeln!(s, "    %lg_off   = u32.mul %lg_id, %c_rg");
    let _ = writeln!(s, "    %row0     = u32.add %wg_base, %lg_off");
    let _ = writeln!(s, "    %k_uvec   = u32.shr %k_val, %c5");
    let _ = writeln!(s, "    %k_groups = u32.shr %k_val, %c6");
    let _ = writeln!(s, "    %n_m1     = u32.sub %n_val, %c1");
    emit_q4_row_bounds(&mut s, rows_per_group, " ");

    // Outer K loop sharing X across all rows_per_group
    let mut phi_hdr = String::from("%u: u32 = %lane");
    for r in 0..rows_per_group {
        let _ = write!(phi_hdr, ", %acc_{r}: f32 = %cf0");
    }
    let _ = writeln!(s, "    for ({phi_hdr}) bounded u32.ult %u, %k_uvec {{");
    let _ = writeln!(s, "        %g_off = u32.shr %u, %c1");
    for r in 0..rows_per_group {
        let _ = write!(
            s,
            "        %wi_{r} = u32.add %wb_{r}, %u
        %wv_{r} = buf.load %w[%wi_{r}]
        %w0_{r} = vec.extract %wv_{r}, 0
        %w1_{r} = vec.extract %wv_{r}, 1
        %w2_{r} = vec.extract %wv_{r}, 2
        %w3_{r} = vec.extract %wv_{r}, 3
        %gi_{r} = u32.add %gb_{r}, %g_off
        %sw_{r} = u32.shr %gi_{r}, %c1
        %pa_{r} = u32.and %gi_{r}, %c1
        %ip_{r} = u32.xor %pa_{r}, %c1
        %bs_{r} = u32.shl %ip_{r}, %c4
        %sp_{r} = buf.load %s[%sw_{r}]
        %bp_{r} = buf.load %b[%sw_{r}]
        %ss_{r} = u32.shl %sp_{r}, %bs_{r}
        %sb_{r} = u32.and %ss_{r}, %c_hi
        %sc_{r} = u32.bitcast_f32 %sb_{r}
        %ts_{r} = u32.shl %bp_{r}, %bs_{r}
        %tb_{r} = u32.and %ts_{r}, %c_hi
        %bi_{r} = u32.bitcast_f32 %tb_{r}\n",
        );
    }
    let _ = writeln!(s, "        %xb = u32.shl %u, %c3");
    // Wave 25: Fully unroll wi = 0..4 (zero inner loop, zero 12x select/iter, parallel X+W issue, 0-ULP bit-exact!)
    let mut xs_prev = String::from("%cf0");
    let mut dq_prev: Vec<String> = (0..rows_per_group).map(|_| String::from("%cf0")).collect();
    for wi in 0..4usize {
        let w_off0 = wi * 2;
        let w_off1 = wi * 2 + 1;
        if w_off0 == 0 {
            let _ = writeln!(s, "        %xi0_{wi} = u32.add %xb, %c0");
        } else {
            let _ = writeln!(s, "        %co0_{wi} = const.u32 {w_off0}");
            let _ = writeln!(s, "        %xi0_{wi} = u32.add %xb, %co0_{wi}");
        }
        let _ = writeln!(s, "        %co1_{wi} = const.u32 {w_off1}");
        let _ = writeln!(s, "        %xi1_{wi} = u32.add %xb, %co1_{wi}");
        let _ = writeln!(s, "        %xv0_{wi} = buf.load %x[%xi0_{wi}]");
        let _ = writeln!(s, "        %xv1_{wi} = buf.load %x[%xi1_{wi}]");
        let _ = writeln!(s, "        %x0_{wi}  = vec.extract %xv0_{wi}, 0");
        let _ = writeln!(s, "        %x1_{wi}  = vec.extract %xv0_{wi}, 1");
        let _ = writeln!(s, "        %x2_{wi}  = vec.extract %xv0_{wi}, 2");
        let _ = writeln!(s, "        %x3_{wi}  = vec.extract %xv0_{wi}, 3");
        let _ = writeln!(s, "        %x4_{wi}  = vec.extract %xv1_{wi}, 0");
        let _ = writeln!(s, "        %x5_{wi}  = vec.extract %xv1_{wi}, 1");
        let _ = writeln!(s, "        %x6_{wi}  = vec.extract %xv1_{wi}, 2");
        let _ = writeln!(s, "        %x7_{wi}  = vec.extract %xv1_{wi}, 3");
        let _ = writeln!(s, "        %m0_{wi}  = f32.add %x0_{wi}, %x1_{wi}");
        let _ = writeln!(s, "        %m1_{wi}  = f32.add %x2_{wi}, %x3_{wi}");
        let _ = writeln!(s, "        %m2_{wi}  = f32.add %x4_{wi}, %x5_{wi}");
        let _ = writeln!(s, "        %m3_{wi}  = f32.add %x6_{wi}, %x7_{wi}");
        let _ = writeln!(s, "        %ma_{wi}  = f32.add %m0_{wi}, %m1_{wi}");
        let _ = writeln!(s, "        %mb_{wi}  = f32.add %m2_{wi}, %m3_{wi}");
        let _ = writeln!(s, "        %mc_{wi}  = f32.add %ma_{wi}, %mb_{wi}");
        let xs_next = if wi == 0 {
            format!("%mc_{wi}")
        } else {
            let _ = writeln!(s, "        %xs_{wi}  = f32.add {xs_prev}, %mc_{wi}");
            format!("%xs_{wi}")
        };
        xs_prev = xs_next;
        for r in 0..rows_per_group {
            let wd = format!("%w{wi}_{r}");
            let _ = writeln!(s, "        %n0u_{wi}_{r} = u32.and {wd}, %c15");
            let _ = writeln!(s, "        %n0f_{wi}_{r} = u32.to_f32 %n0u_{wi}_{r}");
            let _ = writeln!(s, "        %n1s_{wi}_{r} = u32.shr {wd}, %c4");
            let _ = writeln!(s, "        %n1u_{wi}_{r} = u32.and %n1s_{wi}_{r}, %c15");
            let _ = writeln!(s, "        %n1f_{wi}_{r} = u32.to_f32 %n1u_{wi}_{r}");
            let _ = writeln!(s, "        %n2s_{wi}_{r} = u32.shr {wd}, %c8");
            let _ = writeln!(s, "        %n2u_{wi}_{r} = u32.and %n2s_{wi}_{r}, %c15");
            let _ = writeln!(s, "        %n2f_{wi}_{r} = u32.to_f32 %n2u_{wi}_{r}");
            let _ = writeln!(s, "        %n3s_{wi}_{r} = u32.shr {wd}, %c12");
            let _ = writeln!(s, "        %n3u_{wi}_{r} = u32.and %n3s_{wi}_{r}, %c15");
            let _ = writeln!(s, "        %n3f_{wi}_{r} = u32.to_f32 %n3u_{wi}_{r}");
            let _ = writeln!(s, "        %n4s_{wi}_{r} = u32.shr {wd}, %c16");
            let _ = writeln!(s, "        %n4u_{wi}_{r} = u32.and %n4s_{wi}_{r}, %c15");
            let _ = writeln!(s, "        %n4f_{wi}_{r} = u32.to_f32 %n4u_{wi}_{r}");
            let _ = writeln!(s, "        %n5s_{wi}_{r} = u32.shr {wd}, %c20");
            let _ = writeln!(s, "        %n5u_{wi}_{r} = u32.and %n5s_{wi}_{r}, %c15");
            let _ = writeln!(s, "        %n5f_{wi}_{r} = u32.to_f32 %n5u_{wi}_{r}");
            let _ = writeln!(s, "        %n6s_{wi}_{r} = u32.shr {wd}, %c24");
            let _ = writeln!(s, "        %n6u_{wi}_{r} = u32.and %n6s_{wi}_{r}, %c15");
            let _ = writeln!(s, "        %n6f_{wi}_{r} = u32.to_f32 %n6u_{wi}_{r}");
            let _ = writeln!(s, "        %n7u_{wi}_{r} = u32.shr {wd}, %c28");
            let _ = writeln!(s, "        %n7f_{wi}_{r} = u32.to_f32 %n7u_{wi}_{r}");
            // 2-way ILP FMA chains (halves Apple G14D 4-cycle FMA dependency latency!)
            let _ = writeln!(
                s,
                "        %d0_{wi}_{r} = f32.fma %n0f_{wi}_{r}, %x0_{wi}, {}",
                dq_prev[r as usize]
            );
            let _ = writeln!(s, "        %d1_{wi}_{r} = f32.mul %n1f_{wi}_{r}, %x1_{wi}");
            let _ = writeln!(
                s,
                "        %d2_{wi}_{r} = f32.fma %n2f_{wi}_{r}, %x2_{wi}, %d0_{wi}_{r}"
            );
            let _ = writeln!(
                s,
                "        %d3_{wi}_{r} = f32.fma %n3f_{wi}_{r}, %x3_{wi}, %d1_{wi}_{r}"
            );
            let _ = writeln!(
                s,
                "        %d4_{wi}_{r} = f32.fma %n4f_{wi}_{r}, %x4_{wi}, %d2_{wi}_{r}"
            );
            let _ = writeln!(
                s,
                "        %d5_{wi}_{r} = f32.fma %n5f_{wi}_{r}, %x5_{wi}, %d3_{wi}_{r}"
            );
            let _ = writeln!(
                s,
                "        %d6_{wi}_{r} = f32.fma %n6f_{wi}_{r}, %x6_{wi}, %d4_{wi}_{r}"
            );
            let _ = writeln!(
                s,
                "        %d7_{wi}_{r} = f32.fma %n7f_{wi}_{r}, %x7_{wi}, %d5_{wi}_{r}"
            );
            let _ = writeln!(
                s,
                "        %dq_{wi}_{r} = f32.add %d6_{wi}_{r}, %d7_{wi}_{r}"
            );
            dq_prev[r as usize] = format!("%dq_{wi}_{r}");
        }
    }
    for (r, dq) in dq_prev.iter().enumerate() {
        let _ = write!(
            s,
            "        %ab_{r}   = f32.fma {dq}, %sc_{r}, %acc_{r}
        %accn_{r} = f32.fma {xs_prev}, %bi_{r}, %ab_{r}\n",
        );
    }
    let _ = writeln!(s, "        %u_n = u32.add %u, %c_lr");
    let mut out_next = String::from("%u_n");
    for r in 0..rows_per_group {
        let _ = write!(out_next, ", %accn_{r}");
    }
    let _ = writeln!(s, "        next ({out_next})");
    let _ = writeln!(s, "    }}");

    let _ = writeln!(s, "    %is_l0 = u32.eq %lane, %c0");
    let _ = writeln!(s, "    %has_r = u32.eq %add_res, %c1");
    let _ = writeln!(s, "    %is_r2 = u32.eq %add_res, %c2");
    let xor_steps: &[&str] = match lanes_per_row {
        32 => &["%c16", "%c8", "%c4", "%c2", "%c1"],
        16 => &["%c8", "%c4", "%c2", "%c1"],
        8 => &["%c4", "%c2", "%c1"],
        _ => &["%c8", "%c4", "%c2", "%c1"],
    };
    for r in 0..rows_per_group {
        let mut cur = format!("%acc_{r}");
        for (si, xmask) in xor_steps.iter().enumerate() {
            let _ = writeln!(
                s,
                "    %sh_{r}_{si} = subgroup.shuffle_xor.f32 {cur}, {xmask}"
            );
            let _ = writeln!(s, "    %rd_{r}_{si} = f32.add {cur}, %sh_{r}_{si}");
            cur = format!("%rd_{r}_{si}");
        }
        let _ = writeln!(s, "    %wr_{r} = u32.eq %lane, %c0");
        let _ = writeln!(s, "    if %wr_{r} {{");
        let _ = writeln!(s, "        if %ok_{r} {{");
        let _ = writeln!(s, "            %yi_{r} = u32.add %dst_off, %rr_{r}");
        let _ = writeln!(s, "            if %is_r2 {{");
        let _ = writeln!(s, "                %pr_{r} = f32.max {cur}, %cf0");
        let _ = writeln!(s, "                %sq_{r} = f32.mul %pr_{r}, %pr_{r}");
        let _ = writeln!(s, "                buf.store %y[%yi_{r}], %sq_{r}");
        let _ = writeln!(s, "            }} else {{");
        let _ = writeln!(s, "                if %has_r {{");
        let _ = writeln!(s, "                    %oy_{r} = buf.load %y[%yi_{r}]");
        let _ = writeln!(s, "                    %sy_{r} = f32.add %oy_{r}, {cur}");
        let _ = writeln!(s, "                    buf.store %y[%yi_{r}], %sy_{r}");
        let _ = writeln!(s, "                }} else {{");
        let _ = writeln!(s, "                    buf.store %y[%yi_{r}], {cur}");
        let _ = writeln!(s, "                }}");
        let _ = writeln!(s, "            }}");
        let _ = writeln!(s, "        }}");
        let _ = writeln!(s, "    }}");
    }
    // Reference %is_l0 cleanly (or avoid emitting unused) — already handled via %wr_r, so omit %is_l0
    let s = s.replace("    %is_l0 = u32.eq %lane, %c0\n", "");
    format!("{s}}}\n")
}

/// Generate parameterized fused Q4 `gate_proj + up_proj + SwiGLU` `.nssa.gpu` source
/// (`arch_id = 18`: `16L/2R`; `arch_id = 28`: `8L/1R`).
pub fn render_q4_fused_gate_up_swiglu_nssa(
    entry: &str,
    lanes_per_row: u32,
    rows_per_group: u32,
) -> String {
    let lane_mask = lanes_per_row - 1;
    let lane_shift = lanes_per_row.trailing_zeros();
    let lgs_per_sg = 32 / lanes_per_row;
    let lgs_per_wg = lgs_per_sg * 2;
    let rows_per_wg = lgs_per_wg * rows_per_group;
    let rows_wg_shift = rows_per_wg.trailing_zeros();

    let mut s = String::with_capacity(8000);
    let _ = writeln!(s, "// Auto-instantiated .nssa.gpu Fused Q4 gate+up+SwiGLU: {entry} ({lanes_per_row}L/{rows_per_group}R)");
    let _ = writeln!(s, "gpu_kernel @{entry} local_size(32, 2, 1) {{");
    let _ = writeln!(s, "    @buf(0) %x  : buf<vec4>");
    let _ = writeln!(s, "    @buf(1) %wg : buf<uvec4>");
    let _ = writeln!(s, "    @buf(2) %sg : buf<u32>");
    let _ = writeln!(s, "    @buf(3) %bg : buf<u32>");
    let _ = writeln!(s, "    @buf(4) %wu : buf<uvec4>");
    let _ = writeln!(s, "    @buf(5) %su : buf<u32>");
    let _ = writeln!(s, "    @buf(6) %bu : buf<u32>");
    let _ = writeln!(s, "    @buf(7) %y  : buf<f32>");
    let _ = writeln!(s, "    %wg_y  = gpu.wg_id.y");
    let _ = writeln!(s, "    %lx    = gpu.lid.x");
    let _ = writeln!(s, "    %ly    = gpu.lid.y");
    let _ = writeln!(s, "    %n_val = pc.u32 0");
    let _ = writeln!(s, "    %k_val = pc.u32 1");
    let _ = writeln!(s, "    %c0   = const.u32 0");
    let _ = writeln!(s, "    %c1   = const.u32 1");
    let _ = writeln!(s, "    %c2   = const.u32 2");
    let _ = writeln!(s, "    %c3   = const.u32 3");
    let _ = writeln!(s, "    %c4   = const.u32 4");
    let _ = writeln!(s, "    %c5   = const.u32 5");
    let _ = writeln!(s, "    %c6   = const.u32 6");
    let _ = writeln!(s, "    %c8   = const.u32 8");
    let _ = writeln!(s, "    %c12  = const.u32 12");
    let _ = writeln!(s, "    %c15  = const.u32 15");
    let _ = writeln!(s, "    %c16  = const.u32 16");
    let _ = writeln!(s, "    %c20  = const.u32 20");
    let _ = writeln!(s, "    %c24  = const.u32 24");
    let _ = writeln!(s, "    %c28  = const.u32 28");
    let _ = writeln!(s, "    %c_lm = const.u32 {lane_mask}");
    let _ = writeln!(s, "    %c_ls = const.u32 {lane_shift}");
    let _ = writeln!(s, "    %c_lr = const.u32 {lanes_per_row}");
    let _ = writeln!(s, "    %c_lg = const.u32 {lgs_per_sg}");
    let _ = writeln!(s, "    %c_rg = const.u32 {rows_per_group}");
    let _ = writeln!(s, "    %c_ws = const.u32 {rows_wg_shift}");
    let _ = writeln!(s, "    %c_hi = const.u32 0xFFFF0000");
    let _ = writeln!(s, "    %cf0  = const.f32 0.0");
    let _ = writeln!(s, "    %cf1  = const.f32 1.0");
    let _ = writeln!(s, "    %lane     = u32.and %lx, %c_lm");
    let _ = writeln!(s, "    %lg_in_sg = u32.shr %lx, %c_ls");
    let _ = writeln!(s, "    %ly_lg    = u32.mul %ly, %c_lg");
    let _ = writeln!(s, "    %lg_id    = u32.add %ly_lg, %lg_in_sg");
    let _ = writeln!(s, "    %wg_base  = u32.shl %wg_y, %c_ws");
    let _ = writeln!(s, "    %lg_off   = u32.mul %lg_id, %c_rg");
    let _ = writeln!(s, "    %row0     = u32.add %wg_base, %lg_off");
    let _ = writeln!(s, "    %k_uvec   = u32.shr %k_val, %c5");
    let _ = writeln!(s, "    %k_groups = u32.shr %k_val, %c6");
    let _ = writeln!(s, "    %n_m1     = u32.sub %n_val, %c1");
    emit_q4_row_bounds(&mut s, rows_per_group, "");

    let mut phi_hdr = String::from("%u: u32 = %lane");
    for r in 0..rows_per_group {
        let _ = write!(phi_hdr, ", %ag_{r}: f32 = %cf0, %au_{r}: f32 = %cf0");
    }
    let _ = writeln!(s, "    for ({phi_hdr}) bounded u32.ult %u, %k_uvec {{");
    let _ = writeln!(s, "        %g_off = u32.shr %u, %c1");
    for r in 0..rows_per_group {
        let _ = writeln!(s, "        %wi_{r} = u32.add %wb_{r}, %u");
        let _ = writeln!(s, "        %wvg_{r} = buf.load %wg[%wi_{r}]");
        let _ = writeln!(s, "        %wvu_{r} = buf.load %wu[%wi_{r}]");
        for wj in 0..4 {
            let _ = writeln!(s, "        %wg{wj}_{r} = vec.extract %wvg_{r}, {wj}");
            let _ = writeln!(s, "        %wu{wj}_{r} = vec.extract %wvu_{r}, {wj}");
        }
        let _ = writeln!(s, "        %gi_{r} = u32.add %gb_{r}, %g_off");
        let _ = writeln!(s, "        %sw_{r} = u32.shr %gi_{r}, %c1");
        let _ = writeln!(s, "        %pa_{r} = u32.and %gi_{r}, %c1");
        let _ = writeln!(s, "        %ip_{r} = u32.xor %pa_{r}, %c1");
        let _ = writeln!(s, "        %bs_{r} = u32.shl %ip_{r}, %c4");
        let _ = writeln!(s, "        %sgp_{r} = buf.load %sg[%sw_{r}]");
        let _ = writeln!(s, "        %bgp_{r} = buf.load %bg[%sw_{r}]");
        let _ = writeln!(s, "        %sgs_{r} = u32.shl %sgp_{r}, %bs_{r}");
        let _ = writeln!(s, "        %sgb_{r} = u32.and %sgs_{r}, %c_hi");
        let _ = writeln!(s, "        %sgf_{r} = u32.bitcast_f32 %sgb_{r}");
        let _ = writeln!(s, "        %bgs_{r} = u32.shl %bgp_{r}, %bs_{r}");
        let _ = writeln!(s, "        %bgb_{r} = u32.and %bgs_{r}, %c_hi");
        let _ = writeln!(s, "        %bgf_{r} = u32.bitcast_f32 %bgb_{r}");
        let _ = writeln!(s, "        %sup_{r} = buf.load %su[%sw_{r}]");
        let _ = writeln!(s, "        %bup_{r} = buf.load %bu[%sw_{r}]");
        let _ = writeln!(s, "        %sus_{r} = u32.shl %sup_{r}, %bs_{r}");
        let _ = writeln!(s, "        %sub_{r} = u32.and %sus_{r}, %c_hi");
        let _ = writeln!(s, "        %suf_{r} = u32.bitcast_f32 %sub_{r}");
        let _ = writeln!(s, "        %bus_{r} = u32.shl %bup_{r}, %bs_{r}");
        let _ = writeln!(s, "        %bub_{r} = u32.and %bus_{r}, %c_hi");
        let _ = writeln!(s, "        %buf_{r} = u32.bitcast_f32 %bub_{r}");
    }
    let _ = writeln!(s, "        %xb = u32.shl %u, %c3");
    // Wave 25: fully unrolled wi = 0..4 (eliminates runtime loop + 6*rows_per_group runtime selects/iter)
    // + 2-way ILP FMA chains (halves Apple AGX 4-cycle FMA dependency latency across arch 18/28/68!)
    let mut xs_prev = String::new();
    let mut dqg_prev: Vec<String> = Vec::with_capacity(rows_per_group as usize);
    let mut dqu_prev: Vec<String> = Vec::with_capacity(rows_per_group as usize);
    for wi in 0..4u32 {
        let xi0 = if wi == 0 {
            "%xb".to_string()
        } else {
            let off_c = match wi {
                1 => "%c2",
                2 => "%c4",
                _ => "%c6",
            };
            let _ = writeln!(s, "        %xi0_{wi} = u32.add %xb, {off_c}");
            format!("%xi0_{wi}")
        };
        let _ = writeln!(s, "        %xi1_{wi} = u32.add {xi0}, %c1");
        let _ = writeln!(s, "        %xv0_{wi} = buf.load %x[{xi0}]");
        let _ = writeln!(s, "        %xv1_{wi} = buf.load %x[%xi1_{wi}]");
        let _ = writeln!(s, "        %x0_{wi} = vec.extract %xv0_{wi}, 0");
        let _ = writeln!(s, "        %x1_{wi} = vec.extract %xv0_{wi}, 1");
        let _ = writeln!(s, "        %x2_{wi} = vec.extract %xv0_{wi}, 2");
        let _ = writeln!(s, "        %x3_{wi} = vec.extract %xv0_{wi}, 3");
        let _ = writeln!(s, "        %x4_{wi} = vec.extract %xv1_{wi}, 0");
        let _ = writeln!(s, "        %x5_{wi} = vec.extract %xv1_{wi}, 1");
        let _ = writeln!(s, "        %x6_{wi} = vec.extract %xv1_{wi}, 2");
        let _ = writeln!(s, "        %x7_{wi} = vec.extract %xv1_{wi}, 3");
        let _ = writeln!(s, "        %m0_{wi} = f32.add %x0_{wi}, %x1_{wi}");
        let _ = writeln!(s, "        %m1_{wi} = f32.add %x2_{wi}, %x3_{wi}");
        let _ = writeln!(s, "        %m2_{wi} = f32.add %x4_{wi}, %x5_{wi}");
        let _ = writeln!(s, "        %m3_{wi} = f32.add %x6_{wi}, %x7_{wi}");
        let _ = writeln!(s, "        %ma_{wi} = f32.add %m0_{wi}, %m1_{wi}");
        let _ = writeln!(s, "        %mb_{wi} = f32.add %m2_{wi}, %m3_{wi}");
        let _ = writeln!(s, "        %mc_{wi} = f32.add %ma_{wi}, %mb_{wi}");
        if wi == 0 {
            xs_prev = format!("%mc_{wi}");
        } else {
            let _ = writeln!(s, "        %xs_{wi} = f32.add {xs_prev}, %mc_{wi}");
            xs_prev = format!("%xs_{wi}");
        }
        for r in 0..rows_per_group {
            for (tag, wpre, is_u) in [("g", "wg", false), ("u", "wu", true)] {
                let wd = format!("%{wpre}{wi}_{r}");
                let _ = writeln!(s, "        %n0u{tag}_{wi}_{r} = u32.and {wd}, %c15");
                let _ = writeln!(
                    s,
                    "        %n0f{tag}_{wi}_{r} = u32.to_f32 %n0u{tag}_{wi}_{r}"
                );
                let _ = writeln!(s, "        %n1s{tag}_{wi}_{r} = u32.shr {wd}, %c4");
                let _ = writeln!(
                    s,
                    "        %n1u{tag}_{wi}_{r} = u32.and %n1s{tag}_{wi}_{r}, %c15"
                );
                let _ = writeln!(
                    s,
                    "        %n1f{tag}_{wi}_{r} = u32.to_f32 %n1u{tag}_{wi}_{r}"
                );
                let _ = writeln!(s, "        %n2s{tag}_{wi}_{r} = u32.shr {wd}, %c8");
                let _ = writeln!(
                    s,
                    "        %n2u{tag}_{wi}_{r} = u32.and %n2s{tag}_{wi}_{r}, %c15"
                );
                let _ = writeln!(
                    s,
                    "        %n2f{tag}_{wi}_{r} = u32.to_f32 %n2u{tag}_{wi}_{r}"
                );
                let _ = writeln!(s, "        %n3s{tag}_{wi}_{r} = u32.shr {wd}, %c12");
                let _ = writeln!(
                    s,
                    "        %n3u{tag}_{wi}_{r} = u32.and %n3s{tag}_{wi}_{r}, %c15"
                );
                let _ = writeln!(
                    s,
                    "        %n3f{tag}_{wi}_{r} = u32.to_f32 %n3u{tag}_{wi}_{r}"
                );
                let _ = writeln!(s, "        %n4s{tag}_{wi}_{r} = u32.shr {wd}, %c16");
                let _ = writeln!(
                    s,
                    "        %n4u{tag}_{wi}_{r} = u32.and %n4s{tag}_{wi}_{r}, %c15"
                );
                let _ = writeln!(
                    s,
                    "        %n4f{tag}_{wi}_{r} = u32.to_f32 %n4u{tag}_{wi}_{r}"
                );
                let _ = writeln!(s, "        %n5s{tag}_{wi}_{r} = u32.shr {wd}, %c20");
                let _ = writeln!(
                    s,
                    "        %n5u{tag}_{wi}_{r} = u32.and %n5s{tag}_{wi}_{r}, %c15"
                );
                let _ = writeln!(
                    s,
                    "        %n5f{tag}_{wi}_{r} = u32.to_f32 %n5u{tag}_{wi}_{r}"
                );
                let _ = writeln!(s, "        %n6s{tag}_{wi}_{r} = u32.shr {wd}, %c24");
                let _ = writeln!(
                    s,
                    "        %n6u{tag}_{wi}_{r} = u32.and %n6s{tag}_{wi}_{r}, %c15"
                );
                let _ = writeln!(
                    s,
                    "        %n6f{tag}_{wi}_{r} = u32.to_f32 %n6u{tag}_{wi}_{r}"
                );
                let _ = writeln!(s, "        %n7u{tag}_{wi}_{r} = u32.shr {wd}, %c28");
                let _ = writeln!(
                    s,
                    "        %n7f{tag}_{wi}_{r} = u32.to_f32 %n7u{tag}_{wi}_{r}"
                );
                let prev_vec = if is_u { &mut dqu_prev } else { &mut dqg_prev };
                if wi == 0 {
                    let _ = writeln!(
                        s,
                        "        %d0{tag}_{wi}_{r} = f32.mul %n0f{tag}_{wi}_{r}, %x0_{wi}"
                    );
                    let _ = writeln!(
                        s,
                        "        %d1{tag}_{wi}_{r} = f32.mul %n1f{tag}_{wi}_{r}, %x1_{wi}"
                    );
                } else {
                    let prev = &prev_vec[r as usize];
                    let _ = writeln!(
                        s,
                        "        %d0{tag}_{wi}_{r} = f32.fma %n0f{tag}_{wi}_{r}, %x0_{wi}, {prev}"
                    );
                    let _ = writeln!(
                        s,
                        "        %d1{tag}_{wi}_{r} = f32.mul %n1f{tag}_{wi}_{r}, %x1_{wi}"
                    );
                }
                let _ = writeln!(s, "        %d2{tag}_{wi}_{r} = f32.fma %n2f{tag}_{wi}_{r}, %x2_{wi}, %d0{tag}_{wi}_{r}");
                let _ = writeln!(s, "        %d3{tag}_{wi}_{r} = f32.fma %n3f{tag}_{wi}_{r}, %x3_{wi}, %d1{tag}_{wi}_{r}");
                let _ = writeln!(s, "        %d4{tag}_{wi}_{r} = f32.fma %n4f{tag}_{wi}_{r}, %x4_{wi}, %d2{tag}_{wi}_{r}");
                let _ = writeln!(s, "        %d5{tag}_{wi}_{r} = f32.fma %n5f{tag}_{wi}_{r}, %x5_{wi}, %d3{tag}_{wi}_{r}");
                let _ = writeln!(s, "        %d6{tag}_{wi}_{r} = f32.fma %n6f{tag}_{wi}_{r}, %x6_{wi}, %d4{tag}_{wi}_{r}");
                let _ = writeln!(s, "        %d7{tag}_{wi}_{r} = f32.fma %n7f{tag}_{wi}_{r}, %x7_{wi}, %d5{tag}_{wi}_{r}");
                let _ = writeln!(
                    s,
                    "        %dq{tag}_{wi}_{r} = f32.add %d6{tag}_{wi}_{r}, %d7{tag}_{wi}_{r}"
                );
                if wi == 0 {
                    prev_vec.push(format!("%dq{tag}_{wi}_{r}"));
                } else {
                    prev_vec[r as usize] = format!("%dq{tag}_{wi}_{r}");
                }
            }
        }
    }
    for r in 0..rows_per_group {
        let dg_fin = &dqg_prev[r as usize];
        let du_fin = &dqu_prev[r as usize];
        let _ = writeln!(s, "        %abg_{r} = f32.fma {dg_fin}, %sgf_{r}, %ag_{r}");
        let _ = writeln!(
            s,
            "        %agn_{r} = f32.fma {xs_prev}, %bgf_{r}, %abg_{r}"
        );
        let _ = writeln!(s, "        %abu_{r} = f32.fma {du_fin}, %suf_{r}, %au_{r}");
        let _ = writeln!(
            s,
            "        %aun_{r} = f32.fma {xs_prev}, %buf_{r}, %abu_{r}"
        );
    }
    let _ = writeln!(s, "        %u_n = u32.add %u, %c_lr");
    let mut out_next = String::from("%u_n");
    for r in 0..rows_per_group {
        let _ = write!(out_next, ", %agn_{r}, %aun_{r}");
    }
    let _ = writeln!(s, "        next ({out_next})");
    let _ = writeln!(s, "    }}");

    let xor_steps: &[&str] = match lanes_per_row {
        16 => &["%c8", "%c4", "%c2", "%c1"],
        8 => &["%c4", "%c2", "%c1"],
        _ => &["%c8", "%c4", "%c2", "%c1"],
    };
    for r in 0..rows_per_group {
        let mut cg = format!("%ag_{r}");
        let mut cu = format!("%au_{r}");
        for (si, xm) in xor_steps.iter().enumerate() {
            let _ = writeln!(s, "    %shg_{r}_{si} = subgroup.shuffle_xor.f32 {cg}, {xm}");
            let _ = writeln!(s, "    %rdg_{r}_{si} = f32.add {cg}, %shg_{r}_{si}");
            cg = format!("%rdg_{r}_{si}");
            let _ = writeln!(s, "    %shu_{r}_{si} = subgroup.shuffle_xor.f32 {cu}, {xm}");
            let _ = writeln!(s, "    %rdu_{r}_{si} = f32.add {cu}, %shu_{r}_{si}");
            cu = format!("%rdu_{r}_{si}");
        }
        let _ = writeln!(s, "    %wr_{r} = u32.eq %lane, %c0");
        let _ = writeln!(s, "    if %wr_{r} {{");
        let _ = writeln!(s, "        if %ok_{r} {{");
        let _ = writeln!(s, "            %ng_{r}   = f32.neg {cg}");
        let _ = writeln!(s, "            %eg_{r}   = f32.exp %ng_{r}");
        let _ = writeln!(s, "            %den_{r}  = f32.add %cf1, %eg_{r}");
        let _ = writeln!(s, "            %silu_{r} = f32.div {cg}, %den_{r}");
        let _ = writeln!(s, "            %out_{r}  = f32.mul %silu_{r}, {cu}");
        let _ = writeln!(s, "            buf.store %y[%rr_{r}], %out_{r}");
        let _ = writeln!(s, "        }}");
        let _ = writeln!(s, "    }}");
    }
    let _ = writeln!(s, "}}");
    s
}

/// Generate specialized register-cached single-pass `vec4` RMSNorm (`arch 26`: N=2560, `arch 34`: N=4096).
pub fn render_rmsnorm_reg_vec4_nssa(entry: &str, specialized_n: u32) -> String {
    let vecs_per_thread = specialized_n / (128 * 4);
    let mut s = String::with_capacity(3000);
    let _ = writeln!(
        s,
        "// Auto-instantiated .nssa.gpu Register-Cached vec4 RMSNorm: {entry} (N={specialized_n})"
    );
    let _ = writeln!(s, "gpu_kernel @{entry} local_size(128, 1, 1) {{");
    let _ = writeln!(s, "    @buf(0) %x : buf<vec4>");
    let _ = writeln!(s, "    @buf(1) %w : buf<uvec2>");
    let _ = writeln!(s, "    @buf(2) %y : buf<vec4>");
    let _ = writeln!(s, "    @wg %wg_sum : wg<f32>[4]");
    let _ = writeln!(s, "    %tid   = gpu.lid.x");
    let _ = writeln!(s, "    %eps   = pc.f32 1");
    let _ = writeln!(s, "    %c0    = const.u32 0");
    let _ = writeln!(s, "    %c1    = const.u32 1");
    let _ = writeln!(s, "    %c2    = const.u32 2");
    let _ = writeln!(s, "    %c3    = const.u32 3");
    let _ = writeln!(s, "    %c5    = const.u32 5");
    let _ = writeln!(s, "    %c16   = const.u32 16");
    let _ = writeln!(s, "    %c31   = const.u32 31");
    let _ = writeln!(s, "    %c128  = const.u32 128");
    let _ = writeln!(s, "    %c_hi  = const.u32 0xFFFF0000");
    let _ = writeln!(s, "    %cf_n  = const.f32 {specialized_n}.0");
    let _ = writeln!(s, "    %cf0   = const.f32 0.0");
    let mut ss_cur = "%cf0".to_string();
    for k in 0..vecs_per_thread {
        let _ = write!(
            s,
            "    %ck_{k}  = const.u32 {k}
    %off_{k} = u32.mul %ck_{k}, %c128
    %idx_{k} = u32.add %off_{k}, %tid
    %xv_{k}  = buf.load %x[%idx_{k}]
    %x0_{k}  = vec.extract %xv_{k}, 0
    %x1_{k}  = vec.extract %xv_{k}, 1
    %x2_{k}  = vec.extract %xv_{k}, 2
    %x3_{k}  = vec.extract %xv_{k}, 3
    %s0_{k}  = f32.fma %x0_{k}, %x0_{k}, {ss_cur}
    %s1_{k}  = f32.fma %x1_{k}, %x1_{k}, %s0_{k}
    %s2_{k}  = f32.fma %x2_{k}, %x2_{k}, %s1_{k}
    %s3_{k}  = f32.fma %x3_{k}, %x3_{k}, %s2_{k}\n",
        );
        ss_cur = format!("%s3_{k}");
    }
    let _ = writeln!(s, "    %sg_s  = subgroup.add.f32 {ss_cur}");
    let _ = writeln!(s, "    %lane  = u32.and %tid, %c31");
    let _ = writeln!(s, "    %sg    = u32.shr %tid, %c5");
    let _ = writeln!(s, "    %is_l0 = u32.eq %lane, %c0");
    let _ = writeln!(s, "    if %is_l0 {{");
    let _ = writeln!(s, "        wg.store %wg_sum[%sg], %sg_s");
    let _ = writeln!(s, "    }}");
    let _ = writeln!(s, "    gpu.barrier.wg");
    let _ = writeln!(s, "    %ws0  = wg.load %wg_sum[%c0]");
    let _ = writeln!(s, "    %ws1  = wg.load %wg_sum[%c1]");
    let _ = writeln!(s, "    %ws2  = wg.load %wg_sum[%c2]");
    let _ = writeln!(s, "    %ws3  = wg.load %wg_sum[%c3]");
    let _ = writeln!(s, "    %w01  = f32.add %ws0, %ws1");
    let _ = writeln!(s, "    %w23  = f32.add %ws2, %ws3");
    let _ = writeln!(s, "    %tot  = f32.add %w01, %w23");
    let _ = writeln!(s, "    %mean = f32.div %tot, %cf_n");
    let _ = writeln!(s, "    %me   = f32.add %mean, %eps");
    let _ = writeln!(s, "    %inv  = f32.rsqrt %me");
    for k in 0..vecs_per_thread {
        let _ = write!(
            s,
            "    %wp_{k}  = buf.load %w[%idx_{k}]
    %wp0_{k} = vec.extract %wp_{k}, 0
    %wp1_{k} = vec.extract %wp_{k}, 1
    %wb0_{k} = u32.shl %wp0_{k}, %c16
    %wf0_{k} = u32.bitcast_f32 %wb0_{k}
    %wb1_{k} = u32.and %wp0_{k}, %c_hi
    %wf1_{k} = u32.bitcast_f32 %wb1_{k}
    %wb2_{k} = u32.shl %wp1_{k}, %c16
    %wf2_{k} = u32.bitcast_f32 %wb2_{k}
    %wb3_{k} = u32.and %wp1_{k}, %c_hi
    %wf3_{k} = u32.bitcast_f32 %wb3_{k}
    %y0a_{k} = f32.mul %x0_{k}, %inv
    %y0_{k}  = f32.mul %y0a_{k}, %wf0_{k}
    %y1a_{k} = f32.mul %x1_{k}, %inv
    %y1_{k}  = f32.mul %y1a_{k}, %wf1_{k}
    %y2a_{k} = f32.mul %x2_{k}, %inv
    %y2_{k}  = f32.mul %y2a_{k}, %wf2_{k}
    %y3a_{k} = f32.mul %x3_{k}, %inv
    %y3_{k}  = f32.mul %y3a_{k}, %wf3_{k}
    %yv_{k}  = vec4.make %y0_{k}, %y1_{k}, %y2_{k}, %y3_{k}
    buf.store %y[%idx_{k}], %yv_{k}\n",
        );
    }
    let _ = writeln!(s, "}}");
    s
}

/// Generate `arch_id = 9`: Scalar 32-lane Q4 GEMV BF16 (`LocalSize = (32, 4, 1)`).
pub fn render_q4_gemv_scalar_arch9_nssa() -> String {
    r#"// .nssa.gpu arch_id = 9: Coalesced 32-lane scalar Q4 GEMV BF16
gpu_kernel @noble_q4_gemv_bf16 local_size(32, 4, 1) {
    @buf(0) %x : buf<f32>
    @buf(1) %w : buf<u32>
    @buf(2) %s : buf<u32>
    @buf(3) %b : buf<u32>
    @buf(4) %y : buf<f32>

    %wg_y    = gpu.wg_id.y
    %lane    = gpu.lid.x
    %ly      = gpu.lid.y
    %n_val   = pc.u32 0
    %k_val   = pc.u32 1
    %add_res = pc.u32 2
    %dst_off = pc.u32 3

    %c0   = const.u32 0
    %c1   = const.u32 1
    %c2   = const.u32 2
    %c3   = const.u32 3
    %c4   = const.u32 4
    %c6   = const.u32 6
    %c8   = const.u32 8
    %c12  = const.u32 12
    %c15  = const.u32 15
    %c16  = const.u32 16
    %c20  = const.u32 20
    %c24  = const.u32 24
    %c28  = const.u32 28
    %c32  = const.u32 32
    %c_hi = const.u32 0xFFFF0000
    %cf0  = const.f32 0.0

    %wgy4 = u32.shl %wg_y, %c2
    %row  = u32.add %wgy4, %ly
    %in_n = u32.ult %row, %n_val
    if %in_n {
        %k_words  = u32.shr %k_val, %c3
        %k_groups = u32.shr %k_val, %c6
        %w_base   = u32.mul %row, %k_words
        %g_base   = u32.mul %row, %k_groups

        for (%wi: u32 = %lane, %acc: f32 = %cf0) bounded u32.ult %wi, %k_words {
            %w_idx = u32.add %w_base, %wi
            %word  = buf.load %w[%w_idx]
            %g_off = u32.shr %wi, %c3
            %g_idx = u32.add %g_base, %g_off
            %sb_w  = u32.shr %g_idx, %c1
            %par   = u32.and %g_idx, %c1
            %inv_p = u32.xor %par, %c1
            %bf_sh = u32.shl %inv_p, %c4
            %sp    = buf.load %s[%sb_w]
            %bp    = buf.load %b[%sb_w]
            %s_sh  = u32.shl %sp, %bf_sh
            %s_b   = u32.and %s_sh, %c_hi
            %sc    = u32.bitcast_f32 %s_b
            %b_sh  = u32.shl %bp, %bf_sh
            %b_b   = u32.and %b_sh, %c_hi
            %bi    = u32.bitcast_f32 %b_b

            %xb = u32.shl %wi, %c3
            %i0 = u32.add %xb, %c0
            %i1 = u32.add %xb, %c1
            %i2 = u32.add %xb, %c2
            %i3 = u32.add %xb, %c3
            %i4 = u32.add %xb, %c4
            %c5 = const.u32 5
            %i5 = u32.add %xb, %c5
            %i6 = u32.add %xb, %c6
            %c7 = const.u32 7
            %i7 = u32.add %xb, %c7
            %x0 = buf.load %x[%i0]
            %x1 = buf.load %x[%i1]
            %x2 = buf.load %x[%i2]
            %x3 = buf.load %x[%i3]
            %x4 = buf.load %x[%i4]
            %x5 = buf.load %x[%i5]
            %x6 = buf.load %x[%i6]
            %x7 = buf.load %x[%i7]

            %n0u = u32.and %word, %c15
            %n0f = u32.to_f32 %n0u
            %n1s = u32.shr %word, %c4
            %n1u = u32.and %n1s, %c15
            %n1f = u32.to_f32 %n1u
            %n2s = u32.shr %word, %c8
            %n2u = u32.and %n2s, %c15
            %n2f = u32.to_f32 %n2u
            %n3s = u32.shr %word, %c12
            %n3u = u32.and %n3s, %c15
            %n3f = u32.to_f32 %n3u
            %n4s = u32.shr %word, %c16
            %n4u = u32.and %n4s, %c15
            %n4f = u32.to_f32 %n4u
            %n5s = u32.shr %word, %c20
            %n5u = u32.and %n5s, %c15
            %n5f = u32.to_f32 %n5u
            %n6s = u32.shr %word, %c24
            %n6u = u32.and %n6s, %c15
            %n6f = u32.to_f32 %n6u
            %n7u = u32.shr %word, %c28
            %n7f = u32.to_f32 %n7u

            %s0 = f32.add %x0, %x1
            %s1 = f32.add %s0, %x2
            %s2 = f32.add %s1, %x3
            %s3 = f32.add %s2, %x4
            %s4 = f32.add %s3, %x5
            %s5 = f32.add %s4, %x6
            %xs = f32.add %s5, %x7

            %d0 = f32.mul %n0f, %x0
            %d1 = f32.fma %n1f, %x1, %d0
            %d2 = f32.fma %n2f, %x2, %d1
            %d3 = f32.fma %n3f, %x3, %d2
            %d4 = f32.fma %n4f, %x4, %d3
            %d5 = f32.fma %n5f, %x5, %d4
            %d6 = f32.fma %n6f, %x6, %d5
            %dq = f32.fma %n7f, %x7, %d6

            %ab    = f32.fma %bi, %xs, %acc
            %acc_n = f32.fma %sc, %dq, %ab
            %wi_n  = u32.add %wi, %c32
            next (%wi_n, %acc_n)
        }
        %tot   = subgroup.add.f32 %acc
        %is_l0 = u32.eq %lane, %c0
        if %is_l0 {
            %yi  = u32.add %dst_off, %row
            %has = u32.ne %add_res, %c0
            if %has {
                %old = buf.load %y[%yi]
                %sum = f32.add %old, %tot
                buf.store %y[%yi], %sum
            } else {
                buf.store %y[%yi], %tot
            }
        }
    }
}
"#
    .to_string()
}

/// Generate `arch_id = 10`: Scalar `f32[]` RMSNorm BF16 (`LocalSize = (256, 1, 1)`).
pub fn render_rmsnorm_scalar_arch10_nssa() -> String {
    r#"// .nssa.gpu arch_id = 10: Scalar f32[] RMSNorm with BF16 weights
gpu_kernel @noble_rmsnorm_bf16 local_size(256, 1, 1) {
    @buf(0) %x : buf<f32>
    @buf(1) %w : buf<u32>
    @buf(2) %y : buf<f32>
    @wg %wg_sum : wg<f32>[8]

    %tid   = gpu.lid.x
    %n_val = pc.u32 0
    %eps   = pc.f32 1

    %c0   = const.u32 0
    %c1   = const.u32 1
    %c4   = const.u32 4
    %c5   = const.u32 5
    %c8   = const.u32 8
    %c31  = const.u32 31
    %c256 = const.u32 256
    %c_hi = const.u32 0xFFFF0000
    %cf0  = const.f32 0.0

    for (%i: u32 = %tid, %ss: f32 = %cf0) bounded u32.ult %i, %n_val {
        %xv   = buf.load %x[%i]
        %ss_n = f32.fma %xv, %xv, %ss
        %i_n  = u32.add %i, %c256
        next (%i_n, %ss_n)
    }
    %sg_s  = subgroup.add.f32 %ss
    %lane  = u32.and %tid, %c31
    %sg    = u32.shr %tid, %c5
    %is_l0 = u32.eq %lane, %c0
    if %is_l0 {
        wg.store %wg_sum[%sg], %sg_s
    }
    gpu.barrier.wg

    for (%s: u32 = %c0, %tot: f32 = %cf0) bounded u32.ult %s, %c8 {
        %ws    = wg.load %wg_sum[%s]
        %tot_n = f32.add %tot, %ws
        %s_n   = u32.add %s, %c1
        next (%s_n, %tot_n)
    }
    %nf   = u32.to_f32 %n_val
    %mean = f32.div %tot, %nf
    %me   = f32.add %mean, %eps
    %inv  = f32.rsqrt %me

    for (%j: u32 = %tid) bounded u32.ult %j, %n_val {
        %xj   = buf.load %x[%j]
        %wj_i = u32.shr %j, %c1
        %par  = u32.and %j, %c1
        %ip   = u32.xor %par, %c1
        %bsh  = u32.shl %ip, %c4
        %wp   = buf.load %w[%wj_i]
        %wsh  = u32.shl %wp, %bsh
        %wb   = u32.and %wsh, %c_hi
        %wf   = u32.bitcast_f32 %wb
        %ya   = f32.mul %xj, %inv
        %yv   = f32.mul %ya, %wf
        buf.store %y[%j], %yv
        %j_n  = u32.add %j, %c256
        next (%j_n)
    }
}
"#
    .to_string()
}

/// Generate `arch_id = 12`: 1-Subgroup Online-Softmax GQA Decode (`head_dim = 128`, `LocalSize = (32, 1, 1)`).
pub fn render_gqa_decode_arch12_nssa() -> String {
    r#"// .nssa.gpu arch_id = 12: 1-Subgroup Online-Softmax GQA Decode (d = 128, zero barriers)
gpu_kernel @noble_gqa_attn_decode local_size(32, 1, 1) {
    @buf(0) %q   : buf<f32>
    @buf(1) %kc  : buf<f32>
    @buf(2) %vc  : buf<f32>
    @buf(3) %out : buf<f32>

    %qh        = gpu.wg_id.x
    %lane      = gpu.lid.x
    %seq_len   = pc.u32 0
    %kv_stride = pc.u32 1
    %gqa_shift = pc.u32 2
    %scale     = pc.f32 3

    %c1      = const.u32 1
    %c32     = const.u32 32
    %c64     = const.u32 64
    %c96     = const.u32 96
    %c128    = const.u32 128
    %cf0     = const.f32 0.0
    %cf1     = const.f32 1.0
    %neg_inf = const.f32 -1.0e30
    %cf_eps  = const.f32 1.0e-30

    %kv_h    = u32.shr %qh, %gqa_shift
    %q_base  = u32.mul %qh, %c128
    %kv_base = u32.mul %kv_h, %c128
    %d1      = u32.add %lane, %c32
    %d2      = u32.add %lane, %c64
    %d3      = u32.add %lane, %c96

    %qi0 = u32.add %q_base, %lane
    %qi1 = u32.add %q_base, %d1
    %qi2 = u32.add %q_base, %d2
    %qi3 = u32.add %q_base, %d3
    %q0  = buf.load %q[%qi0]
    %q1  = buf.load %q[%qi1]
    %q2  = buf.load %q[%qi2]
    %q3  = buf.load %q[%qi3]

    for (%t: u32 = %c0_init, %m: f32 = %neg_inf, %l: f32 = %cf0, %o0: f32 = %cf0, %o1: f32 = %cf0, %o2: f32 = %cf0, %o3: f32 = %cf0) bounded u32.ult %t, %seq_len {
        %t_off = u32.mul %t, %kv_stride
        %tb    = u32.add %t_off, %kv_base
        %ki0   = u32.add %tb, %lane
        %ki1   = u32.add %tb, %d1
        %ki2   = u32.add %tb, %d2
        %ki3   = u32.add %tb, %d3
        %k0    = buf.load %kc[%ki0]
        %k1    = buf.load %kc[%ki1]
        %k2    = buf.load %kc[%ki2]
        %k3    = buf.load %kc[%ki3]
        %dp0   = f32.mul %q0, %k0
        %dp1   = f32.fma %q1, %k1, %dp0
        %dp2   = f32.fma %q2, %k2, %dp1
        %dp    = f32.fma %q3, %k3, %dp2
        %dot   = subgroup.add.f32 %dp
        %sc    = f32.mul %dot, %scale
        %nm    = f32.max %m, %sc
        %dm    = f32.sub %m, %nm
        %alpha = f32.exp %dm
        %ds    = f32.sub %sc, %nm
        %pv    = f32.exp %ds
        %nl    = f32.fma %l, %alpha, %pv
        %v0    = buf.load %vc[%ki0]
        %v1    = buf.load %vc[%ki1]
        %v2    = buf.load %vc[%ki2]
        %v3    = buf.load %vc[%ki3]
        %a0    = f32.mul %o0, %alpha
        %n0    = f32.fma %pv, %v0, %a0
        %a1    = f32.mul %o1, %alpha
        %n1    = f32.fma %pv, %v1, %a1
        %a2    = f32.mul %o2, %alpha
        %n2    = f32.fma %pv, %v2, %a2
        %a3    = f32.mul %o3, %alpha
        %n3    = f32.fma %pv, %v3, %a3
        %t_n   = u32.add %t, %c1
        next (%t_n, %nm, %nl, %n0, %n1, %n2, %n3)
    }
    %safe_l = f32.max %l, %cf_eps
    %inv_l  = f32.div %cf1, %safe_l
    %r0     = f32.mul %o0, %inv_l
    %r1     = f32.mul %o1, %inv_l
    %r2     = f32.mul %o2, %inv_l
    %r3     = f32.mul %o3, %inv_l
    buf.store %out[%qi0], %r0
    buf.store %out[%qi1], %r1
    buf.store %out[%qi2], %r2
    buf.store %out[%qi3], %r3
}
"#
    .replace("    %c1      = const.u32 1", "    %c0_init = const.u32 0\n    %c1      = const.u32 1")
}

/// Generate `arch_id = 15`: Scalar parallel argmax over `f32[]` (`LocalSize = (256, 1, 1)`).
pub fn render_argmax_scalar_arch15_nssa() -> String {
    r#"// .nssa.gpu arch_id = 15: Parallel f32[] argmax (256 threads)
gpu_kernel @noble_argmax_f32 local_size(256, 1, 1) {
    @buf(0) %logits : buf<f32>
    @buf(1) %out    : buf<u32>
    @wg %wv : wg<f32>[256]
    @wg %wi : wg<u32>[256]

    %tid   = gpu.lid.x
    %n_val = pc.u32 0

    %c0      = const.u32 0
    %c1      = const.u32 1
    %c256    = const.u32 256
    %neg_inf = const.f32 -1.0e38

    for (%i: u32 = %tid, %bv: f32 = %neg_inf, %bi: u32 = %c0) bounded u32.ult %i, %n_val {
        %val  = buf.load %logits[%i]
        %gt   = f32.ogt %val, %bv
        %bv_n = select %gt, %val, %bv
        %bi_n = select %gt, %i, %bi
        %i_n  = u32.add %i, %c256
        next (%i_n, %bv_n, %bi_n)
    }
    wg.store %wv[%tid], %bv
    wg.store %wi[%tid], %bi
    gpu.barrier.wg

    %is_t0 = u32.eq %tid, %c0
    if %is_t0 {
        for (%k: u32 = %c0, %fv: f32 = %neg_inf, %fi: u32 = %c0) bounded u32.ult %k, %c256 {
            %cv   = wg.load %wv[%k]
            %ci   = wg.load %wi[%k]
            %gt2  = f32.ogt %cv, %fv
            %fv_n = select %gt2, %cv, %fv
            %fi_n = select %gt2, %ci, %fi
            %k_n  = u32.add %k, %c1
            next (%k_n, %fv_n, %fi_n)
        }
        buf.store %out[%c0], %fi
    }
}
"#
    .to_string()
}

/// Generate `arch_id = 21`: 4-token weight-reusing prefill Q4 GEMM (`LocalSize = (32, 2, 1)`).
pub fn render_q4_gemm_prefill4_arch21_nssa() -> String {
    r#"// .nssa.gpu arch_id = 21: 4-Token Prefill Q4 GEMM (16 lanes/row, 4 rows/WG)
gpu_kernel @noble_q4_gemm_prefill4_uvec4_bf16 local_size(32, 2, 1) {
    @buf(0) %x : buf<vec4>
    @buf(1) %w : buf<uvec4>
    @buf(2) %s : buf<u32>
    @buf(3) %b : buf<u32>
    @buf(4) %y : buf<f32>

    %wg_y    = gpu.wg_id.y
    %lx      = gpu.lid.x
    %ly      = gpu.lid.y
    %n_val   = pc.u32 0
    %k_val   = pc.u32 1
    %add_res = pc.u32 2
    %dst_off = pc.u32 3

    %c0   = const.u32 0
    %c1   = const.u32 1
    %c2   = const.u32 2
    %c3   = const.u32 3
    %c4   = const.u32 4
    %c5   = const.u32 5
    %c6   = const.u32 6
    %c8   = const.u32 8
    %c12  = const.u32 12
    %c15  = const.u32 15
    %c16  = const.u32 16
    %c20  = const.u32 20
    %c24  = const.u32 24
    %c28  = const.u32 28
    %c_hi = const.u32 0xFFFF0000
    %cf0  = const.f32 0.0

    %lane = u32.and %lx, %c15
    %hw   = u32.shr %lx, %c4
    %ly2  = u32.shl %ly, %c1
    %lrow = u32.add %ly2, %hw
    %wgy4 = u32.shl %wg_y, %c2
    %row  = u32.add %wgy4, %lrow

    %in_n = u32.ult %row, %n_val
    if %in_n {
        %k_uvec   = u32.shr %k_val, %c5
        %k_groups = u32.shr %k_val, %c6
        %k_vec4   = u32.shr %k_val, %c2
        %w_base   = u32.mul %row, %k_uvec
        %g_base   = u32.mul %row, %k_groups
        %kv4_2    = u32.shl %k_vec4, %c1
        %kv4_3    = u32.add %kv4_2, %k_vec4

        for (%u: u32 = %lane, %a0: f32 = %cf0, %a1: f32 = %cf0, %a2: f32 = %cf0, %a3: f32 = %cf0) bounded u32.ult %u, %k_uvec {
            %w_idx = u32.add %w_base, %u
            %g_off = u32.shr %u, %c1
            %g_idx = u32.add %g_base, %g_off
            %wv    = buf.load %w[%w_idx]
            %w0    = vec.extract %wv, 0
            %w1    = vec.extract %wv, 1
            %w2    = vec.extract %wv, 2
            %w3    = vec.extract %wv, 3

            %sb_w  = u32.shr %g_idx, %c1
            %par   = u32.and %g_idx, %c1
            %inv_p = u32.xor %par, %c1
            %bf_sh = u32.shl %inv_p, %c4
            %sp    = buf.load %s[%sb_w]
            %bp    = buf.load %b[%sb_w]
            %s_sh  = u32.shl %sp, %bf_sh
            %s_b   = u32.and %s_sh, %c_hi
            %sc    = u32.bitcast_f32 %s_b
            %b_sh  = u32.shl %bp, %bf_sh
            %b_b   = u32.and %b_sh, %c_hi
            %bi    = u32.bitcast_f32 %b_b

            %xb0 = u32.shl %u, %c3
            %xb1 = u32.add %xb0, %k_vec4
            %xb2 = u32.add %xb0, %kv4_2
            %xb3 = u32.add %xb0, %kv4_3
            for (%wi: u32 = %c0, %dq0: f32 = %cf0, %xs0: f32 = %cf0, %dq1: f32 = %cf0, %xs1: f32 = %cf0, %dq2: f32 = %cf0, %xs2: f32 = %cf0, %dq3: f32 = %cf0, %xs3: f32 = %cf0) bounded u32.ult %wi, %c4 {
                %is1  = u32.eq %wi, %c1
                %is3  = u32.eq %wi, %c3
                %is2p = u32.uge %wi, %c2
                %wa   = select %is1, %w1, %w0
                %wb   = select %is3, %w3, %w2
                %word = select %is2p, %wb, %wa

                %n0u = u32.and %word, %c15
                %n0f = u32.to_f32 %n0u
                %n1s = u32.shr %word, %c4
                %n1u = u32.and %n1s, %c15
                %n1f = u32.to_f32 %n1u
                %n2s = u32.shr %word, %c8
                %n2u = u32.and %n2s, %c15
                %n2f = u32.to_f32 %n2u
                %n3s = u32.shr %word, %c12
                %n3u = u32.and %n3s, %c15
                %n3f = u32.to_f32 %n3u
                %n4s = u32.shr %word, %c16
                %n4u = u32.and %n4s, %c15
                %n4f = u32.to_f32 %n4u
                %n5s = u32.shr %word, %c20
                %n5u = u32.and %n5s, %c15
                %n5f = u32.to_f32 %n5u
                %n6s = u32.shr %word, %c24
                %n6u = u32.and %n6s, %c15
                %n6f = u32.to_f32 %n6u
                %n7u = u32.shr %word, %c28
                %n7f = u32.to_f32 %n7u
                %wi2 = u32.shl %wi, %c1

                %t0_i0 = u32.add %xb0, %wi2
                %t0_i1 = u32.add %t0_i0, %c1
                %t0_v0 = buf.load %x[%t0_i0]
                %t0_v1 = buf.load %x[%t0_i1]
                %t0_0 = vec.extract %t0_v0, 0
                %t0_1 = vec.extract %t0_v0, 1
                %t0_2 = vec.extract %t0_v0, 2
                %t0_3 = vec.extract %t0_v0, 3
                %t0_4 = vec.extract %t0_v1, 0
                %t0_5 = vec.extract %t0_v1, 1
                %t0_6 = vec.extract %t0_v1, 2
                %t0_7 = vec.extract %t0_v1, 3
                %m0_0 = f32.add %t0_0, %t0_1
                %m0_1 = f32.add %t0_2, %t0_3
                %m0_2 = f32.add %t0_4, %t0_5
                %m0_3 = f32.add %t0_6, %t0_7
                %m0_a = f32.add %m0_0, %m0_1
                %m0_b = f32.add %m0_2, %m0_3
                %m0_c = f32.add %m0_a, %m0_b
                %xs0_n = f32.add %xs0, %m0_c
                %d0_0 = f32.fma %n0f, %t0_0, %dq0
                %d0_1 = f32.fma %n1f, %t0_1, %d0_0
                %d0_2 = f32.fma %n2f, %t0_2, %d0_1
                %d0_3 = f32.fma %n3f, %t0_3, %d0_2
                %d0_4 = f32.fma %n4f, %t0_4, %d0_3
                %d0_5 = f32.fma %n5f, %t0_5, %d0_4
                %d0_6 = f32.fma %n6f, %t0_6, %d0_5
                %dq0_n = f32.fma %n7f, %t0_7, %d0_6

                %t1_i0 = u32.add %xb1, %wi2
                %t1_i1 = u32.add %t1_i0, %c1
                %t1_v0 = buf.load %x[%t1_i0]
                %t1_v1 = buf.load %x[%t1_i1]
                %t1_0 = vec.extract %t1_v0, 0
                %t1_1 = vec.extract %t1_v0, 1
                %t1_2 = vec.extract %t1_v0, 2
                %t1_3 = vec.extract %t1_v0, 3
                %t1_4 = vec.extract %t1_v1, 0
                %t1_5 = vec.extract %t1_v1, 1
                %t1_6 = vec.extract %t1_v1, 2
                %t1_7 = vec.extract %t1_v1, 3
                %m1_0 = f32.add %t1_0, %t1_1
                %m1_1 = f32.add %t1_2, %t1_3
                %m1_2 = f32.add %t1_4, %t1_5
                %m1_3 = f32.add %t1_6, %t1_7
                %m1_a = f32.add %m1_0, %m1_1
                %m1_b = f32.add %m1_2, %m1_3
                %m1_c = f32.add %m1_a, %m1_b
                %xs1_n = f32.add %xs1, %m1_c
                %d1_0 = f32.fma %n0f, %t1_0, %dq1
                %d1_1 = f32.fma %n1f, %t1_1, %d1_0
                %d1_2 = f32.fma %n2f, %t1_2, %d1_1
                %d1_3 = f32.fma %n3f, %t1_3, %d1_2
                %d1_4 = f32.fma %n4f, %t1_4, %d1_3
                %d1_5 = f32.fma %n5f, %t1_5, %d1_4
                %d1_6 = f32.fma %n6f, %t1_6, %d1_5
                %dq1_n = f32.fma %n7f, %t1_7, %d1_6

                %t2_i0 = u32.add %xb2, %wi2
                %t2_i1 = u32.add %t2_i0, %c1
                %t2_v0 = buf.load %x[%t2_i0]
                %t2_v1 = buf.load %x[%t2_i1]
                %t2_0 = vec.extract %t2_v0, 0
                %t2_1 = vec.extract %t2_v0, 1
                %t2_2 = vec.extract %t2_v0, 2
                %t2_3 = vec.extract %t2_v0, 3
                %t2_4 = vec.extract %t2_v1, 0
                %t2_5 = vec.extract %t2_v1, 1
                %t2_6 = vec.extract %t2_v1, 2
                %t2_7 = vec.extract %t2_v1, 3
                %m2_0 = f32.add %t2_0, %t2_1
                %m2_1 = f32.add %t2_2, %t2_3
                %m2_2 = f32.add %t2_4, %t2_5
                %m2_3 = f32.add %t2_6, %t2_7
                %m2_a = f32.add %m2_0, %m2_1
                %m2_b = f32.add %m2_2, %m2_3
                %m2_c = f32.add %m2_a, %m2_b
                %xs2_n = f32.add %xs2, %m2_c
                %d2_0 = f32.fma %n0f, %t2_0, %dq2
                %d2_1 = f32.fma %n1f, %t2_1, %d2_0
                %d2_2 = f32.fma %n2f, %t2_2, %d2_1
                %d2_3 = f32.fma %n3f, %t2_3, %d2_2
                %d2_4 = f32.fma %n4f, %t2_4, %d2_3
                %d2_5 = f32.fma %n5f, %t2_5, %d2_4
                %d2_6 = f32.fma %n6f, %t2_6, %d2_5
                %dq2_n = f32.fma %n7f, %t2_7, %d2_6

                %t3_i0 = u32.add %xb3, %wi2
                %t3_i1 = u32.add %t3_i0, %c1
                %t3_v0 = buf.load %x[%t3_i0]
                %t3_v1 = buf.load %x[%t3_i1]
                %t3_0 = vec.extract %t3_v0, 0
                %t3_1 = vec.extract %t3_v0, 1
                %t3_2 = vec.extract %t3_v0, 2
                %t3_3 = vec.extract %t3_v0, 3
                %t3_4 = vec.extract %t3_v1, 0
                %t3_5 = vec.extract %t3_v1, 1
                %t3_6 = vec.extract %t3_v1, 2
                %t3_7 = vec.extract %t3_v1, 3
                %m3_0 = f32.add %t3_0, %t3_1
                %m3_1 = f32.add %t3_2, %t3_3
                %m3_2 = f32.add %t3_4, %t3_5
                %m3_3 = f32.add %t3_6, %t3_7
                %m3_a = f32.add %m3_0, %m3_1
                %m3_b = f32.add %m3_2, %m3_3
                %m3_c = f32.add %m3_a, %m3_b
                %xs3_n = f32.add %xs3, %m3_c
                %d3_0 = f32.fma %n0f, %t3_0, %dq3
                %d3_1 = f32.fma %n1f, %t3_1, %d3_0
                %d3_2 = f32.fma %n2f, %t3_2, %d3_1
                %d3_3 = f32.fma %n3f, %t3_3, %d3_2
                %d3_4 = f32.fma %n4f, %t3_4, %d3_3
                %d3_5 = f32.fma %n5f, %t3_5, %d3_4
                %d3_6 = f32.fma %n6f, %t3_6, %d3_5
                %dq3_n = f32.fma %n7f, %t3_7, %d3_6

                %wi_n = u32.add %wi, %c1
                next (%wi_n, %dq0_n, %xs0_n, %dq1_n, %xs1_n, %dq2_n, %xs2_n, %dq3_n, %xs3_n)
            }
            %b0 = f32.fma %dq0, %sc, %a0
            %a0_n = f32.fma %xs0, %bi, %b0
            %b1 = f32.fma %dq1, %sc, %a1
            %a1_n = f32.fma %xs1, %bi, %b1
            %b2 = f32.fma %dq2, %sc, %a2
            %a2_n = f32.fma %xs2, %bi, %b2
            %b3 = f32.fma %dq3, %sc, %a3
            %a3_n = f32.fma %xs3, %bi, %b3
            %u_n = u32.add %u, %c16
            next (%u_n, %a0_n, %a1_n, %a2_n, %a3_n)
        }

        %r0_8 = subgroup.shuffle_xor.f32 %a0, %c8
        %r0_a = f32.add %a0, %r0_8
        %r0_4 = subgroup.shuffle_xor.f32 %r0_a, %c4
        %r0_b = f32.add %r0_a, %r0_4
        %r0_2 = subgroup.shuffle_xor.f32 %r0_b, %c2
        %r0_c = f32.add %r0_b, %r0_2
        %r0_1 = subgroup.shuffle_xor.f32 %r0_c, %c1
        %tot0 = f32.add %r0_c, %r0_1

        %r1_8 = subgroup.shuffle_xor.f32 %a1, %c8
        %r1_a = f32.add %a1, %r1_8
        %r1_4 = subgroup.shuffle_xor.f32 %r1_a, %c4
        %r1_b = f32.add %r1_a, %r1_4
        %r1_2 = subgroup.shuffle_xor.f32 %r1_b, %c2
        %r1_c = f32.add %r1_b, %r1_2
        %r1_1 = subgroup.shuffle_xor.f32 %r1_c, %c1
        %tot1 = f32.add %r1_c, %r1_1

        %r2_8 = subgroup.shuffle_xor.f32 %a2, %c8
        %r2_a = f32.add %a2, %r2_8
        %r2_4 = subgroup.shuffle_xor.f32 %r2_a, %c4
        %r2_b = f32.add %r2_a, %r2_4
        %r2_2 = subgroup.shuffle_xor.f32 %r2_b, %c2
        %r2_c = f32.add %r2_b, %r2_2
        %r2_1 = subgroup.shuffle_xor.f32 %r2_c, %c1
        %tot2 = f32.add %r2_c, %r2_1

        %r3_8 = subgroup.shuffle_xor.f32 %a3, %c8
        %r3_a = f32.add %a3, %r3_8
        %r3_4 = subgroup.shuffle_xor.f32 %r3_a, %c4
        %r3_b = f32.add %r3_a, %r3_4
        %r3_2 = subgroup.shuffle_xor.f32 %r3_b, %c2
        %r3_c = f32.add %r3_b, %r3_2
        %r3_1 = subgroup.shuffle_xor.f32 %r3_c, %c1
        %tot3 = f32.add %r3_c, %r3_1

        %is_l0 = u32.eq %lane, %c0
        if %is_l0 {
            %has = u32.ne %add_res, %c0
            %y0  = u32.add %dst_off, %row
            %y1  = u32.add %y0, %n_val
            %y2  = u32.add %y1, %n_val
            %y3  = u32.add %y2, %n_val
            if %has {
                %o0 = buf.load %y[%y0]
                %v0 = f32.add %o0, %tot0
                buf.store %y[%y0], %v0
                %o1 = buf.load %y[%y1]
                %v1 = f32.add %o1, %tot1
                buf.store %y[%y1], %v1
                %o2 = buf.load %y[%y2]
                %v2 = f32.add %o2, %tot2
                buf.store %y[%y2], %v2
                %o3 = buf.load %y[%y3]
                %v3 = f32.add %o3, %tot3
                buf.store %y[%y3], %v3
            } else {
                buf.store %y[%y0], %tot0
                buf.store %y[%y1], %tot1
                buf.store %y[%y2], %tot2
                buf.store %y[%y3], %tot3
            }
        }
    }
}
"#
    .to_string()
}

/// Generate `arch_id = 30`: MoE Gathered Top-K Expert Q4 GEMV (`LocalSize = (32, 2, 1)`).
pub fn render_moe_q4_gemv_arch30_nssa() -> String {
    r#"// .nssa.gpu arch_id = 30: MoE Gathered Expert Q4 GEMV (16 lanes/row, 4 rows/WG)
gpu_kernel @noble_moe_q4_gemv_uvec4_bf16 local_size(32, 2, 1) {
    @buf(0) %x    : buf<vec4>
    @buf(1) %w    : buf<uvec4>
    @buf(2) %s    : buf<u32>
    @buf(3) %b    : buf<u32>
    @buf(4) %y    : buf<f32>
    @buf(5) %eids : buf<u32>
    @buf(6) %ewts : buf<f32>

    %wg_y     = gpu.wg_id.y
    %lx       = gpu.lid.x
    %ly       = gpu.lid.y
    %n_val    = pc.u32 0
    %k_val    = pc.u32 1
    %flags    = pc.u32 2
    %slot_idx = pc.u32 3

    %c0   = const.u32 0
    %c1   = const.u32 1
    %c2   = const.u32 2
    %c3   = const.u32 3
    %c4   = const.u32 4
    %c5   = const.u32 5
    %c6   = const.u32 6
    %c8   = const.u32 8
    %c12  = const.u32 12
    %c15  = const.u32 15
    %c16  = const.u32 16
    %c20  = const.u32 20
    %c24  = const.u32 24
    %c28  = const.u32 28
    %c_hi = const.u32 0xFFFF0000
    %cf0  = const.f32 0.0

    %lane = u32.and %lx, %c15
    %hw   = u32.shr %lx, %c4
    %ly2  = u32.shl %ly, %c1
    %lrow = u32.add %ly2, %hw
    %wgy4 = u32.shl %wg_y, %c2
    %row  = u32.add %wgy4, %lrow

    %in_n = u32.ult %row, %n_val
    if %in_n {
        %eid      = buf.load %eids[%slot_idx]
        %ewt      = buf.load %ewts[%slot_idx]
        %e_base   = u32.mul %eid, %n_val
        %flat_row = u32.add %e_base, %row
        %k_uvec   = u32.shr %k_val, %c5
        %k_groups = u32.shr %k_val, %c6
        %w_base   = u32.mul %flat_row, %k_uvec
        %g_base   = u32.mul %flat_row, %k_groups

        for (%u: u32 = %lane, %acc: f32 = %cf0) bounded u32.ult %u, %k_uvec {
            %w_idx = u32.add %w_base, %u
            %g_off = u32.shr %u, %c1
            %g_idx = u32.add %g_base, %g_off
            %wv    = buf.load %w[%w_idx]
            %w0    = vec.extract %wv, 0
            %w1    = vec.extract %wv, 1
            %w2    = vec.extract %wv, 2
            %w3    = vec.extract %wv, 3

            %sb_w  = u32.shr %g_idx, %c1
            %par   = u32.and %g_idx, %c1
            %inv_p = u32.xor %par, %c1
            %bf_sh = u32.shl %inv_p, %c4
            %sp    = buf.load %s[%sb_w]
            %bp    = buf.load %b[%sb_w]
            %s_sh  = u32.shl %sp, %bf_sh
            %s_b   = u32.and %s_sh, %c_hi
            %sc    = u32.bitcast_f32 %s_b
            %b_sh  = u32.shl %bp, %bf_sh
            %b_b   = u32.and %b_sh, %c_hi
            %bi    = u32.bitcast_f32 %b_b

            %xb = u32.shl %u, %c3
            for (%wi: u32 = %c0, %dq: f32 = %cf0, %xs: f32 = %cf0) bounded u32.ult %wi, %c4 {
                %is1  = u32.eq %wi, %c1
                %is3  = u32.eq %wi, %c3
                %is2p = u32.uge %wi, %c2
                %wa   = select %is1, %w1, %w0
                %wb   = select %is3, %w3, %w2
                %word = select %is2p, %wb, %wa

                %wi2 = u32.shl %wi, %c1
                %xi0 = u32.add %xb, %wi2
                %xi1 = u32.add %xi0, %c1
                %xv0 = buf.load %x[%xi0]
                %xv1 = buf.load %x[%xi1]
                %x0  = vec.extract %xv0, 0
                %x1  = vec.extract %xv0, 1
                %x2  = vec.extract %xv0, 2
                %x3  = vec.extract %xv0, 3
                %x4  = vec.extract %xv1, 0
                %x5  = vec.extract %xv1, 1
                %x6  = vec.extract %xv1, 2
                %x7  = vec.extract %xv1, 3

                %n0u = u32.and %word, %c15
                %n0f = u32.to_f32 %n0u
                %n1s = u32.shr %word, %c4
                %n1u = u32.and %n1s, %c15
                %n1f = u32.to_f32 %n1u
                %n2s = u32.shr %word, %c8
                %n2u = u32.and %n2s, %c15
                %n2f = u32.to_f32 %n2u
                %n3s = u32.shr %word, %c12
                %n3u = u32.and %n3s, %c15
                %n3f = u32.to_f32 %n3u
                %n4s = u32.shr %word, %c16
                %n4u = u32.and %n4s, %c15
                %n4f = u32.to_f32 %n4u
                %n5s = u32.shr %word, %c20
                %n5u = u32.and %n5s, %c15
                %n5f = u32.to_f32 %n5u
                %n6s = u32.shr %word, %c24
                %n6u = u32.and %n6s, %c15
                %n6f = u32.to_f32 %n6u
                %n7u = u32.shr %word, %c28
                %n7f = u32.to_f32 %n7u

                %m0   = f32.add %x0, %x1
                %m1   = f32.add %x2, %x3
                %m2   = f32.add %x4, %x5
                %m3   = f32.add %x6, %x7
                %ma   = f32.add %m0, %m1
                %mb   = f32.add %m2, %m3
                %mc   = f32.add %ma, %mb
                %xs_n = f32.add %xs, %mc

                %d0   = f32.fma %n0f, %x0, %dq
                %d1   = f32.fma %n1f, %x1, %d0
                %d2   = f32.fma %n2f, %x2, %d1
                %d3   = f32.fma %n3f, %x3, %d2
                %d4   = f32.fma %n4f, %x4, %d3
                %d5   = f32.fma %n5f, %x5, %d4
                %d6   = f32.fma %n6f, %x6, %d5
                %dq_n = f32.fma %n7f, %x7, %d6

                %wi_n = u32.add %wi, %c1
                next (%wi_n, %dq_n, %xs_n)
            }
            %ab    = f32.fma %dq, %sc, %acc
            %acc_n = f32.fma %xs, %bi, %ab
            %u_n   = u32.add %u, %c16
            next (%u_n, %acc_n)
        }

        %sh8 = subgroup.shuffle_xor.f32 %acc, %c8
        %r8  = f32.add %acc, %sh8
        %sh4 = subgroup.shuffle_xor.f32 %r8, %c4
        %r4  = f32.add %r8, %sh4
        %sh2 = subgroup.shuffle_xor.f32 %r4, %c2
        %r2  = f32.add %r4, %sh2
        %sh1 = subgroup.shuffle_xor.f32 %r2, %c1
        %red = f32.add %r2, %sh1

        %is_l0 = u32.eq %lane, %c0
        if %is_l0 {
            %f_mul  = u32.and %flags, %c2
            %do_mul = u32.ne %f_mul, %c0
            %scaled = f32.mul %red, %ewt
            %val    = select %do_mul, %scaled, %red
            %f_res  = u32.and %flags, %c1
            %has_r  = u32.ne %f_res, %c0
            if %has_r {
                %old = buf.load %y[%row]
                %sum = f32.add %old, %val
                buf.store %y[%row], %sum
            } else {
                buf.store %y[%row], %val
            }
        }
    }
}
"#
    .to_string()
}

/// Generate `arch_id = 33`: Flash8 GQA Decode for `head_dim = 64` (`vec2` x 32 lanes).
pub fn render_gqa_flash8_d64_arch33_nssa() -> String {
    r#"// .nssa.gpu arch_id = 33: 8-SIMDgroup FlashDecoding GQA Attention (head_dim = 64, vec2 x 32)
gpu_kernel @noble_gqa_attn_flash8_d64 local_size(32, 8, 1) {
    @buf(0) %q   : buf<vec2>
    @buf(1) %kc  : buf<vec2>
    @buf(2) %vc  : buf<vec2>
    @buf(3) %out : buf<vec2>
    @wg %sm  : wg<f32>[8]
    @wg %sl  : wg<f32>[8]
    @wg %so0 : wg<f32>[256]
    @wg %so1 : wg<f32>[256]

    %qh        = gpu.wg_id.x
    %lane      = gpu.lid.x
    %sg        = gpu.lid.y
    %seq_len   = pc.u32 0
    %kv_stride = pc.u32 1
    %gqa_shift = pc.u32 2
    %scale     = pc.f32 3

    %c0      = const.u32 0
    %c1      = const.u32 1
    %c5      = const.u32 5
    %c8      = const.u32 8
    %cf0     = const.f32 0.0
    %cf1     = const.f32 1.0
    %neg_inf = const.f32 -1.0e30
    %cf_eps  = const.f32 1.0e-30

    %kv_h      = u32.shr %qh, %gqa_shift
    %kv_s2     = u32.shr %kv_stride, %c1
    %q_base    = u32.shl %qh, %c5
    %kv_base   = u32.shl %kv_h, %c5
    %q_idx     = u32.add %q_base, %lane
    %qv        = buf.load %q[%q_idx]
    %q0        = vec.extract %qv, 0
    %q1        = vec.extract %qv, 1

    for (%t: u32 = %sg, %m: f32 = %neg_inf, %l: f32 = %cf0, %o0: f32 = %cf0, %o1: f32 = %cf0) bounded u32.ult %t, %seq_len {
        %t_off = u32.mul %t, %kv_s2
        %tb    = u32.add %t_off, %kv_base
        %ki    = u32.add %tb, %lane
        %kv    = buf.load %kc[%ki]
        %k0    = vec.extract %kv, 0
        %k1    = vec.extract %kv, 1
        %dp0   = f32.mul %q0, %k0
        %dp    = f32.fma %q1, %k1, %dp0
        %dot   = subgroup.add.f32 %dp
        %sc    = f32.mul %dot, %scale
        %nm    = f32.max %m, %sc
        %dm    = f32.sub %m, %nm
        %alpha = f32.exp %dm
        %ds    = f32.sub %sc, %nm
        %pv    = f32.exp %ds
        %nl    = f32.fma %l, %alpha, %pv
        %vv    = buf.load %vc[%ki]
        %v0    = vec.extract %vv, 0
        %v1    = vec.extract %vv, 1
        %a0    = f32.mul %o0, %alpha
        %n0    = f32.fma %pv, %v0, %a0
        %a1    = f32.mul %o1, %alpha
        %n1    = f32.fma %pv, %v1, %a1
        %t_n   = u32.add %t, %c8
        next (%t_n, %nm, %nl, %n0, %n1)
    }

    %is_l0 = u32.eq %lane, %c0
    if %is_l0 {
        wg.store %sm[%sg], %m
        wg.store %sl[%sg], %l
    }
    %sg_sh = u32.shl %sg, %c5
    %so_i  = u32.add %sg_sh, %lane
    wg.store %so0[%so_i], %o0
    wg.store %so1[%so_i], %o1
    gpu.barrier.wg

    %is_sg0 = u32.eq %sg, %c0
    if %is_sg0 {
        for (%s1: u32 = %c0, %gm: f32 = %neg_inf) bounded u32.ult %s1, %c8 {
            %ms   = wg.load %sm[%s1]
            %gm_n = f32.max %gm, %ms
            %s1_n = u32.add %s1, %c1
            next (%s1_n, %gm_n)
        }
        for (%s2: u32 = %c0, %ltot: f32 = %cf0, %f0: f32 = %cf0, %f1: f32 = %cf0) bounded u32.ult %s2, %c8 {
            %ms2    = wg.load %sm[%s2]
            %ls2    = wg.load %sl[%s2]
            %dm2    = f32.sub %ms2, %gm
            %w2     = f32.exp %dm2
            %ltot_n = f32.fma %ls2, %w2, %ltot
            %s2_sh  = u32.shl %s2, %c5
            %s2_i   = u32.add %s2_sh, %lane
            %os0    = wg.load %so0[%s2_i]
            %os1    = wg.load %so1[%s2_i]
            %f0_n   = f32.fma %os0, %w2, %f0
            %f1_n   = f32.fma %os1, %w2, %f1
            %s2_n   = u32.add %s2, %c1
            next (%s2_n, %ltot_n, %f0_n, %f1_n)
        }
        %safe_l = f32.max %ltot, %cf_eps
        %inv_l  = f32.div %cf1, %safe_l
        %r0     = f32.mul %f0, %inv_l
        %r1     = f32.mul %f1, %inv_l
        %rv     = vec2.make %r0, %r1
        buf.store %out[%q_idx], %rv
    }
}
"#
    .to_string()
}

/// Complete sorted list of ALL 49 `.nssa.gpu` compute kernels (`33` on-disk + `16` parameterized
/// templates) covering every non-CoopMat slice in the 53-slice Universal Transformer Bundle.
pub fn all_49_nssa_gpu_compute_sources() -> Vec<(u32, String)> {
    let mut out: Vec<(u32, String)> = STATIC_33_NSSA_GPU_SOURCES
        .iter()
        .map(|&(id, src)| (id, src.to_string()))
        .collect();
    out.extend([
        (9, render_q4_gemv_scalar_arch9_nssa()),
        (10, render_rmsnorm_scalar_arch10_nssa()),
        (12, render_gqa_decode_arch12_nssa()),
        (15, render_argmax_scalar_arch15_nssa()),
        (
            17,
            render_q4_gemv_uvec4_nssa("noble_q4_gemv_uvec4_2row_bf16", 16, 2),
        ),
        (
            18,
            render_q4_fused_gate_up_swiglu_nssa("noble_q4_fused_gate_up_swiglu_uvec4_bf16", 16, 2),
        ),
        (
            20,
            render_q4_gemv_uvec4_nssa("noble_q4_gemv_uvec4_4row_bf16", 16, 4),
        ),
        (21, render_q4_gemm_prefill4_arch21_nssa()),
        (
            24,
            render_q4_gemv_uvec4_nssa("noble_q4_gemv_uvec4_32lane_bf16", 32, 1),
        ),
        (
            26,
            render_rmsnorm_reg_vec4_nssa("noble_rmsnorm_reg_vec4_bf16", 2560),
        ),
        (
            27,
            render_q4_gemv_uvec4_nssa("noble_q4_gemv_uvec4_8lane_bf16", 8, 1),
        ),
        (
            28,
            render_q4_fused_gate_up_swiglu_nssa(
                "noble_q4_fused_gate_up_swiglu_8lane_uvec4_bf16",
                8,
                1,
            ),
        ),
        (
            29,
            render_q4_gemv_uvec4_nssa("noble_q4_gemv_uvec4_8lane_2row_bf16", 8, 2),
        ),
        (30, render_moe_q4_gemv_arch30_nssa()),
        (33, render_gqa_flash8_d64_arch33_nssa()),
        (
            34,
            render_rmsnorm_reg_vec4_nssa("noble_rmsnorm_reg_vec4_4096_bf16", 4096),
        ),
        (
            64,
            render_rmsnorm_reg_vec4_nssa("noble_rmsnorm_reg_vec4_2048_bf16", 2048),
        ),
        (
            68,
            render_q4_fused_gate_up_swiglu_nssa(
                "noble_q4_fused_gate_up_swiglu_8lane_2row_uvec4_bf16",
                8,
                2,
            ),
        ),
    ]);
    out.sort_by_key(|(id, _)| *id);
    out
}

/// Look up the single-source `.nssa.gpu` text for any of the 49 compute `arch_id`s.
pub fn nssa_gpu_source_for_arch(arch_id: u32) -> Option<String> {
    if let Some((_, src)) = STATIC_33_NSSA_GPU_SOURCES
        .iter()
        .find(|&&(id, _)| id == arch_id)
    {
        return Some((*src).to_string());
    }
    match arch_id {
        9 => Some(render_q4_gemv_scalar_arch9_nssa()),
        10 => Some(render_rmsnorm_scalar_arch10_nssa()),
        12 => Some(render_gqa_decode_arch12_nssa()),
        15 => Some(render_argmax_scalar_arch15_nssa()),
        17 => Some(render_q4_gemv_uvec4_nssa(
            "noble_q4_gemv_uvec4_2row_bf16",
            16,
            2,
        )),
        18 => Some(render_q4_fused_gate_up_swiglu_nssa(
            "noble_q4_fused_gate_up_swiglu_uvec4_bf16",
            16,
            2,
        )),
        20 => Some(render_q4_gemv_uvec4_nssa(
            "noble_q4_gemv_uvec4_4row_bf16",
            16,
            4,
        )),
        21 => Some(render_q4_gemm_prefill4_arch21_nssa()),
        24 => Some(render_q4_gemv_uvec4_nssa(
            "noble_q4_gemv_uvec4_32lane_bf16",
            32,
            1,
        )),
        26 => Some(render_rmsnorm_reg_vec4_nssa(
            "noble_rmsnorm_reg_vec4_bf16",
            2560,
        )),
        27 => Some(render_q4_gemv_uvec4_nssa(
            "noble_q4_gemv_uvec4_8lane_bf16",
            8,
            1,
        )),
        28 => Some(render_q4_fused_gate_up_swiglu_nssa(
            "noble_q4_fused_gate_up_swiglu_8lane_uvec4_bf16",
            8,
            1,
        )),
        29 => Some(render_q4_gemv_uvec4_nssa(
            "noble_q4_gemv_uvec4_8lane_2row_bf16",
            8,
            2,
        )),
        30 => Some(render_moe_q4_gemv_arch30_nssa()),
        33 => Some(render_gqa_flash8_d64_arch33_nssa()),
        34 => Some(render_rmsnorm_reg_vec4_nssa(
            "noble_rmsnorm_reg_vec4_4096_bf16",
            4096,
        )),
        64 => Some(render_rmsnorm_reg_vec4_nssa(
            "noble_rmsnorm_reg_vec4_2048_bf16",
            2048,
        )),
        68 => Some(render_q4_fused_gate_up_swiglu_nssa(
            "noble_q4_fused_gate_up_swiglu_8lane_2row_uvec4_bf16",
            8,
            2,
        )),
        _ => None,
    }
}

/// Parse, statically VC-verify (uniform barriers, `<= 32 KiB` SRAM, bounded loops), and compile
/// any of the 49 compute `.nssa.gpu` kernels to validated SPIR-V 1.5.
pub fn compile_nssa_gpu_arch_to_spirv15(
    arch_id: u32,
) -> Result<crate::tensor_kernels::SpirvModuleArtifact, crate::tensor_kernels::TensorKernelError> {
    let src = nssa_gpu_source_for_arch(arch_id).ok_or_else(|| {
        crate::tensor_kernels::TensorKernelError::SpirvValidation(format!(
            "no .nssa.gpu compute source registered for arch_id={arch_id}"
        ))
    })?;
    let prog = crate::nssa_gpu_ir::parse_nssa_gpu(&src)?;
    let _vc = crate::nssa_gpu_vcgen::verify_nssa_gpu_vc(&prog)?;
    crate::nssa_gpu_spirv::compile_nssa_gpu_to_spirv15(&prog)
}
