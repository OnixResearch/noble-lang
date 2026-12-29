//! Self-hosted pure `.nssa` CIC proof-checker fixed-point parity definitions (`#![no_std]`).
//!
//! Maps exact `stage0_cic.h` error codes (`0`, `100..=121`) across 4 independent engines:
//! Stage0 ISO C89, Rust `NoStdLeanKernel`, Self-Hosted x86-64 `.nssa`, and Self-Hosted `wasm32` `.nssa`.

pub const CIC_OK: i64 = 0;
pub const CIC_ERR_UNKNOWN_CONST: i64 = 100;
pub const CIC_ERR_CYCLIC_DECL: i64 = 101;
pub const CIC_ERR_FORBIDDEN_AXIOM: i64 = 102;
pub const CIC_ERR_UNBOUND_LEVEL_PARAM: i64 = 103;
pub const CIC_ERR_LEVEL_ARITY: i64 = 104;
pub const CIC_ERR_TYPE_MISMATCH: i64 = 105;
pub const CIC_ERR_THEOREM_NOT_PROP: i64 = 106;
pub const CIC_ERR_NOT_A_TYPE: i64 = 107;
pub const CIC_ERR_NOT_A_FUNCTION: i64 = 108;
pub const CIC_ERR_UNBOUND_BVAR: i64 = 116;
pub const CIC_ERR_FUEL_EXHAUSTED: i64 = 117;
pub const CIC_ERR_WIRE_INVALID: i64 = 120;
pub const CIC_ERR_UNPINNED_NESTED: i64 = 121;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourWayCicVerdict {
    pub stage0_rc: i64,
    pub rust_ok: bool,
    pub x86_rc: i64,
    pub wasm_rc: i64,
    pub x86_digest: u64,
    pub wasm_digest: u64,
}

impl FourWayCicVerdict {
    pub const fn is_exact_parity(&self) -> bool {
        self.stage0_rc == self.x86_rc
            && self.x86_rc == self.wasm_rc
            && ((self.stage0_rc == CIC_OK) == self.rust_ok)
            && self.x86_digest == self.wasm_digest
    }
}
