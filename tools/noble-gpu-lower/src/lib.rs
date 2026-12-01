#![forbid(unsafe_code)]
//! Out-of-TCB `ngraph-ir/0` lowering to MLIR, CUDA, HIP, and MLX with:
//! - Tier 0 formal translation validation via `noble-egglog-worker` + pinned Lean 4.35 (`I64`)
//! - Tier 0 `NGRAPH-ERR-01` numerical error-bound certificates (`F32`, fail-closed on unsupported ops / omitted input relation)
//! - Tier 1 `compiler-lab` 128-vector differential replay bundles & live C11 `-O0`/`-O2` parity verification.

pub mod affine_check;
pub mod avx2_emit;
pub mod build_ffi;
pub mod certify;
pub mod crossover_search;
pub mod equiv;
pub mod ir;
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
pub mod nssa_merkle;
pub mod nssa_module;
pub mod pcc_elf;
pub mod pcc_mem;
pub mod refinement_store;
pub mod rwkv7_constrained_decode;
pub mod rwkv7_tensor_superopt;
pub mod ssa_surface;
pub mod unikernel;
pub mod unikernel_net;
pub mod unikernel_resp;
pub mod verify_elf;
