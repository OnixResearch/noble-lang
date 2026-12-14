#![forbid(unsafe_code)]
//! Untrusted opt-in research/experimental Noble emitters and legacy helpers (`noble-research`).
//!
//! Strictly **out of the TCB**:
//! - Zero dependency on trusted `noble-pcc` or `noble-pcc-core`.
//! - Hosts experimental GPU/MLIR/MLX/RWKV-7 emitters, human-only LSP server, and legacy
//!   `ngraph-ir/0` `certify`/`equiv` helpers extracted out of `noble-pcc` and `noble-lower`.

pub mod certify;
pub mod equiv;
pub mod lower_cuda_hip;
pub mod lower_gemm_tiled;
pub mod lower_mlir;
pub mod lower_mlx;
pub mod lower_rwkv7_1b5;
pub mod lower_rwkv7_1b5_fast;
pub mod lower_rwkv7_layer;
pub mod lower_rwkv7_scaled;
pub mod lower_wkv7_scan;
pub mod lsp_server;
pub mod rewrite_trace;
pub mod rwkv7_constrained_decode;
pub mod rwkv7_tensor_superopt;
