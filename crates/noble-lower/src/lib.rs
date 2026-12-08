#![forbid(unsafe_code)]
//! Untrusted Noble SSA code generators and compilers (`noble-lower`).
//!
//! Includes:
//! - Direct x86_64 / AVX2 / AVX-512BW PCC kernel emitters (`avx2_emit`, `emit_kernels`)
//! - Bare-metal x86_64 PVH unikernel builder (`unikernel`, `unikernel_net`, `unikernel_resp`)
//! - Noble OS Ring-0 microkernel (`unikernel_os`, `unikernel_blk`) with the OS-3 live PCC service
//!   loader and OS-4 UDP 4242 multi-node mesh (`unikernel_mesh`)
//! - Native FFI / LLVM / MLIR / CUDA / HIP / MLX / RWKV-7 lowering pipelines
//! - Noble SSA LSP server & crossover search
//!
//! `noble-lower` is strictly **out of the TCB**: every emitted machine-code artifact is
//! independently verified by trusted `noble-pcc` + pure Lean 4.35 + `nanoda_bin`.

pub mod avx2_emit;
pub mod bp_o1_dispatch;
pub mod build_ffi;
pub mod certify_pipeline;
pub mod crossover_search;
pub mod emit_kernels;
pub mod lower_cuda_hip;
pub mod lower_gemm_tiled;
pub mod lower_llvm_gpu;
pub mod lower_mlir;
pub mod lower_mlx;
pub mod lower_noble_native;
pub mod lower_rwkv7_1b5;
pub mod lower_rwkv7_1b5_fast;
pub mod lower_rwkv7_layer;
pub mod lower_rwkv7_scaled;
pub mod lower_wkv7_scan;
pub mod lsp_server;
pub mod nssa_call_emit;
pub mod package_so;
pub mod propagate_hash;
pub mod pure_noble_os;
pub mod rwkv7_constrained_decode;
pub mod rwkv7_tensor_superopt;
pub mod store_world_emit;
pub mod store_world_regalloc;
pub mod store_world_superopt;
pub mod unikernel;
pub mod unikernel_blk;
pub mod unikernel_mesh;
pub mod unikernel_net;
pub mod unikernel_os;
pub mod unikernel_resp;

pub use noble_pcc::{certify, equiv, pcc_elf, pcc_mem, refinement_store, verify_elf};
pub use noble_ssa::{
    affine_check, ir, nssa_call_ir, nssa_merkle, nssa_module, pcc_ssa, ssa_surface,
};
