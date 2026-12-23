#![forbid(unsafe_code)]
//! Untrusted Noble SSA code generators and compilers (`noble-lower`).
//!
//! Includes:
//! - Direct x86_64 / AVX2 / AVX-512BW PCC kernel emitters (`avx2_emit`, `emit_kernels`,
//!   `literal_find_avx2`)
//! - Bare-metal x86_64 PVH unikernel builder (`unikernel`, `unikernel_net`, `unikernel_resp`)
//! - Noble OS Ring-0 microkernel (`unikernel_os`, `unikernel_blk`) with the OS-3 live PCC service
//!   loader and OS-4 UDP 4242 multi-node mesh (`unikernel_mesh`)
//! - Native FFI / LLVM / MLIR / CUDA / HIP / MLX / RWKV-7 lowering pipelines
//! - Noble SSA LSP server & crossover search
//!
//! `noble-lower` is strictly **out of the TCB**: every emitted machine-code artifact is
//! independently verified by trusted `noble-pcc` + pure Lean 4.35 + `nanoda_bin`.

pub mod aarch64_lower;
pub mod aarch64_superopt;
pub mod aarch64_typed;
pub mod apple_amx_v2;
pub mod avx2_emit;
pub mod bp_o1_dispatch;
pub mod bridge_audit;
pub mod build_ffi;
pub mod certify_pipeline;
pub mod crossover_search;
pub mod emit_kernels;
pub use noble_ssa::flat_eval;
pub mod literal_find_avx2;
pub mod lower_llvm_gpu;
pub mod lower_noble_native;
pub mod multi_target_npkg;
pub mod native_refine_bridge;
pub mod noble_store_publish;
pub mod nssa_call_emit;
pub mod nssa_gpu_eval;
pub mod nssa_gpu_ir;
pub mod nssa_gpu_msl;
pub mod nssa_gpu_ptx;
pub mod nssa_gpu_spirv;
pub mod nssa_gpu_templates;
pub mod nssa_gpu_vcgen;
pub mod opt_path_groupoid;
pub mod package_so;
pub mod pcc_mem;
pub mod proof_scope;
pub mod propagate_hash;
pub mod pure_noble_os;
pub mod recipe_runner;
pub mod rep_transport_rsi;
pub mod self_evolving_passes;
pub mod shared_ra;
pub mod spirv_coopmat;
pub mod spirv_qwen3_borealis;
pub mod spirv_qwen3_superopt;
pub mod spirv_qwen3_superopt_v2;
pub mod store_linked_emit;
pub mod store_world_emit;
pub mod store_world_locations;
pub mod store_world_regalloc;
pub mod store_world_superopt;
pub mod tensor_kernels;
pub mod tensor_spirv_compiler;
pub mod tensor_spirv_v6_ext;
pub mod tensor_spirv_v7_100x;
pub mod tensor_spirv_v8_deepseek;
pub mod unikernel;
pub mod unikernel_blk;
pub mod unikernel_mesh;
pub mod unikernel_net;
pub mod unikernel_os;
pub mod unikernel_resp;
pub mod vc_cert_solver;
pub mod vcgen_synth;
pub mod verify_elf;
pub mod wasm_emit;
pub mod x86_typed;
pub mod zk_air_emit;

pub use noble_isa_lap;
pub use noble_pcc::pcc_elf;
pub use noble_research::{
    certify, equiv, lower_cuda_hip, lower_gemm_tiled, lower_mlir, lower_mlx, lower_rwkv7_1b5,
    lower_rwkv7_1b5_fast, lower_rwkv7_layer, lower_rwkv7_scaled, lower_wkv7_scan, lsp_server,
    rwkv7_constrained_decode, rwkv7_tensor_superopt,
};
pub use noble_ssa::{
    affine_check, ir, nssa_call_ir, nssa_merkle, nssa_module, pcc_ssa, ssa_surface,
};

pub mod nssa_fast_codegen;
pub mod adler32_avx512;
pub mod blake3_superopt_x86;
pub mod levenshtein_superopt;
pub mod literal_find_avx512;
