#![forbid(unsafe_code)]
//! Out-of-TCB batch stack-effect prefix-masking stepper, stateless batch evaluator,
//! and split-plane RWKV control plane (`STP-MASK-01`, `RWKV-PLANE-01`).

pub mod eval_pool;
pub mod rwkv_plane;
pub mod stepper;
