//! Verus-verified Pure `#![no_std]` Zero-Dependency Bounded-Fuel WebAssembly 1.0
//! Validator & Deterministic Interpreter Core (`r[METAAUD-WASM-01]`, `r[METAWASM-WASM-01]`).
//!
//! Guarantees proven by Verus (`--no-cheating`):
//! 1. **Strict 5th-Byte ULEB128 Overflow Rejection (`decode_uleb128_u32_core`)**:
//!    Any 5-byte ULEB128 sequence with 5th byte `> 0x0f` (`>= 0x10`, including
//!    `20 80 80 80 80 10 0b`) or truncated stream is rejected fail-closed.
//! 2. **Strict Module Import Allowlist & Zero Host Escape (`check_import_allowed_core`,
//!    `validate_wasm_module_core`)**:
//!    Under `WasmImportAllowlistPolicy::DenyAll`, zero imports are permitted; under
//!    `WasmImportAllowlistPolicy::EnvMemoryOnly`, ONLY `("env", "memory", Memory)` is
//!    permitted and ZERO host function imports are ever allowed.
//! 3. **Linear-Memory Bounds Safety (`checked_linear_mem_ea`, `wasm_mem_load_*`,
//!    `wasm_mem_store_*`)**:
//!    Pre-wrap `u64` address checks prove every `i32`/`i64` load and store stays strictly
//!    within `[0, mem.len())` with zero 32-bit wrap and zero out-of-bounds panic.
//! 4. **Guarded 64-to-32 Narrowing (`check_guarded_i32_wrap_i64_ops`)**:
//!    Every `i32.wrap_i64` (`0xA7`) is verified to be preceded by the exact 9-instruction
//!    upper-32-bit-zero trap guard matching `NobleCoreWasmModuleSem.lean`.
//! 5. **Bounded-Fuel Deterministic Execution (`exec_wasm_ops_bounded`)**:
//!    Strict `decreases remaining_fuel` termination within `fuel` steps, bounded operand &
//!    control stacks, zero host capability escalation, and bit-exact WASM 1.0 semantics for
//!    Noble's `wasm_emit.rs` subset.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Standard WebAssembly 1.0 binary magic (`\0asm`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_MAGIC: [u8; 4] = [0x00, 0x61, 0x73, 0x6d];

/// Standard WebAssembly 1.0 binary version (`1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_VERSION: [u8; 4] = [0x01, 0x00, 0x00, 0x00];

/// WebAssembly 1.0 linear-memory page size (64 KiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_PAGE_SIZE: u64 = 65_536;

/// WebAssembly 1.0 `wasm32` linear-memory page ceiling (`65536` pages = 4 GiB).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_MAX_PAGES: u32 = 65_536;

/// Maximum permitted 5th byte of a canonical 32-bit ULEB128 integer (`<= 0x0f`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_ULEB_MAX_FIFTH_BYTE: u8 = 0x0f;

/// Maximum structured control-flow nesting depth (`block`/`loop`/`if`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_MAX_CTRL_DEPTH: usize = 128;

/// Maximum parameters per exported function tracked in `#![no_std]` metadata.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_MAX_PARAMS: usize = 16;

/// Maximum types/functions/exports tracked in `#![no_std]` fixed-capacity validation tables.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_MAX_TYPES: usize = 64;

/// Maximum function bodies per module in `#![no_std]` fixed-capacity validation tables.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_MAX_FUNCS: usize = 64;

/// Maximum exports per module tracked for `#![no_std]` duplicate-export rejection.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const WASM_CORE_MAX_EXPORTS: usize = 64;

/// Closed fail-closed error enum for WASM validation and bounded-fuel execution.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmInterpError {
    BadMagic,
    BadVersion,
    Truncated,
    Uleb128Overflow,
    Sleb128Overflow,
    UnknownSection,
    DuplicateSection,
    OutOfOrderSection,
    TrailingBytes,
    InvalidUtf8,
    UnauthorizedImport,
    MultipleMemories,
    MemoryPagesExceeded,
    InvalidMemoryLimits,
    InvalidTypeTag,
    InvalidValType,
    InvalidBlockType,
    InvalidIndex,
    ExportNotFound,
    UnsupportedOpcode,
    UnguardedI32WrapI64,
    ControlDepthExceeded,
    UnbalancedControlFlow,
    OpsBufferTooSmall,
    TableCapacityExceeded,
    OutOfFuel,
    UnreachableTrap,
    MemoryOutOfBounds,
    StackUnderflow,
    StackOverflow,
    TypeMismatch,
    LocalOutOfBounds,
    DivByZero,
    IntegerOverflow,
    InvalidArgCount,
    InvalidMemorySize,
    InvalidMemArg,
    DuplicateExport,
    NoMemoryDeclared,
}

/// WebAssembly 1.0 integer value type (`i32 = 0x7f`, `i64 = 0x7e`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmCoreValType {
    I32,
    I64,
}

/// WebAssembly 1.0 structured block result type (`empty = 0x40`, `i32 = 0x7f`, `i64 = 0x7e`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmCoreBlockType {
    Empty,
    I32,
    I64,
}

/// Closed host import allowlist policy preventing unauthorized host capability escalation.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmImportAllowlistPolicy {
    /// Reject ALL imports (pure self-contained module with zero host imports).
    DenyAll,
    /// Permit ONLY `("env", "memory", Memory)` linear-memory import and ZERO function imports.
    EnvMemoryOnly,
}

/// Runtime WebAssembly 1.0 typed scalar value.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmCoreVal {
    I32(u32),
    I64(u64),
}

/// Structured control-flow block kind on the interpreter control stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmCtrlKind {
    Block,
    Loop,
    If,
}

/// Pre-resolved control-flow branch target indices for each instruction slot.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmCtrlTarget {
    pub has_else: bool,
    pub else_pc: usize,
    pub end_pc: usize,
}

/// Active control-flow frame on the bounded interpreter control stack.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmCtrlFrame {
    pub kind: WasmCtrlKind,
    pub start_pc: usize,
    pub end_pc: usize,
    pub stack_height: usize,
    pub has_result: bool,
    pub result_is_i64: bool,
}

/// Decoded WebAssembly 1.0 instruction covering Noble's `wasm_emit.rs` subset.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WasmCoreOp {
    Unreachable,
    Nop,
    Block(WasmCoreBlockType),
    Loop(WasmCoreBlockType),
    If(WasmCoreBlockType),
    Else,
    End,
    Br(u32),
    BrIf(u32),
    Return,
    Drop,
    Select,
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    I32Load(u32),
    I64Load(u32),
    I32Load8U(u32),
    I32Load16U(u32),
    I64Load8U(u32),
    I64Load16U(u32),
    I64Load32U(u32),
    I32Store(u32),
    I64Store(u32),
    I32Store8(u32),
    I32Store16(u32),
    I64Store8(u32),
    I64Store16(u32),
    I64Store32(u32),
    MemorySize,
    I32Const(i32),
    I64Const(i64),
    I32Eqz,
    I32Eq,
    I32Ne,
    I32LtS,
    I32LtU,
    I32GtS,
    I32GtU,
    I32LeS,
    I32LeU,
    I32GeS,
    I32GeU,
    I64Eqz,
    I64Eq,
    I64Ne,
    I64LtS,
    I64LtU,
    I64GtS,
    I64GtU,
    I64LeS,
    I64LeU,
    I64GeS,
    I64GeU,
    I32Add,
    I32Sub,
    I32Mul,
    I32And,
    I32Or,
    I32Xor,
    I32Shl,
    I32ShrS,
    I32ShrU,
    I64Add,
    I64Sub,
    I64Mul,
    I64DivS,
    I64DivU,
    I64RemS,
    I64RemU,
    I64And,
    I64Or,
    I64Xor,
    I64Shl,
    I64ShrS,
    I64ShrU,
    I64Rotl,
    I64Rotr,
    I32WrapI64,
    I64ExtendI32S,
    I64ExtendI32U,
}

/// Verified structural summary of a decoded WebAssembly 1.0 module.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmModuleSummary {
    pub type_count: u32,
    pub import_count: u32,
    pub imported_func_count: u32,
    pub imported_mem_count: u32,
    pub func_count: u32,
    pub defined_mem_count: u32,
    pub mem_min_pages: u32,
    pub mem_has_max: bool,
    pub mem_max_pages: u32,
    pub export_count: u32,
    pub code_count: u32,
}

/// Verified metadata for a resolved exported function inside a `.wasm` binary.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmExportedFuncMeta {
    pub func_idx: u32,
    pub type_idx: u32,
    pub param_count: usize,
    pub param_types: [WasmCoreValType; WASM_CORE_MAX_PARAMS],
    pub has_result: bool,
    pub result_type: WasmCoreValType,
    pub code_body_start: usize,
    pub code_body_end: usize,
    pub mem_min_pages: u32,
    pub mem_has_max: bool,
    pub mem_max_pages: u32,
}

/// Deterministic bounded-fuel interpreter execution outcome.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WasmExecOutcome {
    pub result: WasmCoreVal,
    pub steps_executed: u64,
    pub fuel_remaining: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure spec predicate for whether `(module, field, kind_byte)` is permitted under `policy`.
pub open spec fn spec_import_allowed(
    policy: WasmImportAllowlistPolicy,
    module: Seq<u8>,
    field: Seq<u8>,
    kind_byte: u8,
) -> bool {
    match policy {
        WasmImportAllowlistPolicy::DenyAll => false,
        WasmImportAllowlistPolicy::EnvMemoryOnly =>
            kind_byte == 0x02u8
                && module.len() == 3
                && module[0] == 0x65u8 && module[1] == 0x6eu8 && module[2] == 0x76u8
                && field.len() == 6
                && field[0] == 0x6du8 && field[1] == 0x65u8 && field[2] == 0x6du8
                && field[3] == 0x6fu8 && field[4] == 0x72u8 && field[5] == 0x79u8,
    }
}

/// Pure spec predicate for pre-wrap linear-memory bounds safety (`addr + offset + width <= mem_len`).
pub open spec fn spec_mem_in_bounds(addr: u32, offset: u32, width: u64, mem_len: int) -> bool {
    (addr as int) + (offset as int) + (width as int) <= mem_len
}

/// Pure spec predicate for valid WASM 1.0 linear-memory limits (`min <= max <= 65536`).
pub open spec fn spec_mem_limits_valid(min_pages: u32, has_max: bool, max_pages: u32) -> bool {
    min_pages <= WASM_CORE_MAX_PAGES
        && (!has_max || (min_pages <= max_pages && max_pages <= WASM_CORE_MAX_PAGES))
}

/// Pure spec predicate for canonical 5th-byte ULEB128 overflow (`b0..b3` have bit 7 set, `b4 > 0x0f`).
pub open spec fn spec_is_fifth_byte_uleb_overflow(bytes: Seq<u8>, offset: int) -> bool {
    offset >= 0
        && offset + 5 <= bytes.len()
        && (bytes[offset] & 0x80u8) != 0u8
        && (bytes[offset + 1] & 0x80u8) != 0u8
        && (bytes[offset + 2] & 0x80u8) != 0u8
        && (bytes[offset + 3] & 0x80u8) != 0u8
        && bytes[offset + 4] > WASM_CORE_ULEB_MAX_FIFTH_BYTE
}

/// Pure spec predicate that `targets` has in-bounds control targets for `ops[..ops_len]`.
pub open spec fn spec_targets_in_bounds(targets: Seq<WasmCtrlTarget>, ops_len: int) -> bool {
    ops_len <= targets.len()
        && (forall|i: int| 0 <= i < ops_len ==>
            (#[trigger] targets[i]).end_pc < ops_len
                && (!targets[i].has_else || targets[i].else_pc < ops_len))
}

/// Proves that NO host function import (`kind_byte == 0x00`) is EVER permitted under any
/// `WasmImportAllowlistPolicy`, eliminating unauthorized host capability escape.
pub proof fn lemma_import_allowlist_forbids_all_host_funcs(
    policy: WasmImportAllowlistPolicy,
    module: Seq<u8>,
    field: Seq<u8>,
)
    ensures
        !spec_import_allowed(policy, module, field, 0x00u8),
{
}

/// Proves that `DenyAll` rejects EVERY import regardless of module, field, or kind.
pub proof fn lemma_deny_all_rejects_every_import(
    module: Seq<u8>,
    field: Seq<u8>,
    kind_byte: u8,
)
    ensures
        !spec_import_allowed(WasmImportAllowlistPolicy::DenyAll, module, field, kind_byte),
{
}

/// Proves that valid linear-memory limits stay strictly within the 4 GiB (`2^32` byte) ceiling.
pub proof fn lemma_mem_limits_4gib_ceiling(min_pages: u32, has_max: bool, max_pages: u32)
    requires
        spec_mem_limits_valid(min_pages, has_max, max_pages),
    ensures
        (min_pages as u64) * WASM_CORE_PAGE_SIZE <= 4_294_967_296u64,
        has_max ==> (max_pages as u64) * WASM_CORE_PAGE_SIZE <= 4_294_967_296u64,
{
}

/// Proves that pre-wrap linear-memory bounds safety rules out any 32-bit wrap aliasing.
pub proof fn lemma_mem_in_bounds_exact_no_wrap(addr: u32, offset: u32, width: u64, mem_len: int)
    requires
        spec_mem_in_bounds(addr, offset, width, mem_len),
        width > 0,
    ensures
        0 <= (addr as int) + (offset as int),
        (addr as int) + (offset as int) + (width as int) <= mem_len,
{
}

} // verus!

// ============================================================================
// 1. Canonical ULEB128 / SLEB128 Decoders (5th-Byte <= 0x0f Strictly Proved)
// ============================================================================

/// Strictly decode a canonical WebAssembly 1.0 32-bit ULEB128 integer at `bytes[offset..]`,
/// returning `(value, next_offset)`.
///
/// Rejects truncated streams (`Truncated`) and ANY 5th byte `> 0x0f` (`>= 0x10`, including
/// `20 80 80 80 80 10 0b`) fail-closed with `WasmInterpError::Uleb128Overflow`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        offset <= bytes@.len(),
    ensures
        match res {
            Ok((_val, next)) => offset < next && next <= bytes@.len() && next - offset <= 5
                && !spec_is_fifth_byte_uleb_overflow(bytes@, offset as int),
            Err(WasmInterpError::Uleb128Overflow) => true,
            Err(WasmInterpError::Truncated) => true,
            Err(_) => false,
        },
        spec_is_fifth_byte_uleb_overflow(bytes@, offset as int)
            ==> res == Err::<(u32, usize), WasmInterpError>(WasmInterpError::Uleb128Overflow),
))]
pub fn decode_uleb128_u32_core(
    bytes: &[u8],
    offset: usize,
) -> Result<(u32, usize), WasmInterpError> {
    if offset >= bytes.len() {
        return Err(WasmInterpError::Truncated);
    }
    let b0 = bytes[offset];
    let mut acc: u32 = (b0 & 0x7fu8) as u32;
    if (b0 & 0x80u8) == 0u8 {
        return Ok((acc, offset + 1));
    }

    if offset + 1 >= bytes.len() {
        return Err(WasmInterpError::Truncated);
    }
    let b1 = bytes[offset + 1];
    acc = acc | (((b1 & 0x7fu8) as u32) << 7u32);
    if (b1 & 0x80u8) == 0u8 {
        return Ok((acc, offset + 2));
    }

    if offset + 2 >= bytes.len() {
        return Err(WasmInterpError::Truncated);
    }
    let b2 = bytes[offset + 2];
    acc = acc | (((b2 & 0x7fu8) as u32) << 14u32);
    if (b2 & 0x80u8) == 0u8 {
        return Ok((acc, offset + 3));
    }

    if offset + 3 >= bytes.len() {
        return Err(WasmInterpError::Truncated);
    }
    let b3 = bytes[offset + 3];
    acc = acc | (((b3 & 0x7fu8) as u32) << 21u32);
    if (b3 & 0x80u8) == 0u8 {
        return Ok((acc, offset + 4));
    }

    if offset + 4 >= bytes.len() {
        return Err(WasmInterpError::Truncated);
    }
    let b4 = bytes[offset + 4];
    if b4 > WASM_CORE_ULEB_MAX_FIFTH_BYTE {
        return Err(WasmInterpError::Uleb128Overflow);
    }
    acc = acc | (((b4 & 0x0fu8) as u32) << 28u32);
    Ok((acc, offset + 5))
}

/// Strictly decode a WebAssembly 1.0 signed 32-bit SLEB128 integer at `bytes[offset..]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        offset <= bytes@.len(),
    ensures
        match res {
            Ok((_val, next)) => offset < next && next <= bytes@.len() && next - offset <= 5,
            Err(WasmInterpError::Sleb128Overflow) => true,
            Err(WasmInterpError::Truncated) => true,
            Err(_) => false,
        }
))]
pub fn decode_sleb128_i32_core(
    bytes: &[u8],
    offset: usize,
) -> Result<(i32, usize), WasmInterpError> {
    let mut acc: u32 = 0;
    let mut shift: u32 = 0;
    let mut idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            offset <= bytes@.len(),
            idx <= 5,
            shift == (idx as u32) * 7u32,
        decreases 5usize - idx,
    ))]
    while idx < 5 {
        if bytes.len() - offset <= idx {
            return Err(WasmInterpError::Truncated);
        }
        let b = bytes[offset + idx];
        let low: u32 = (b & 0x7fu8) as u32;
        if idx == 4 {
            if (b & 0x80u8) != 0u8 {
                return Err(WasmInterpError::Sleb128Overflow);
            }
            let sign_bits = b & 0x78u8;
            if sign_bits != 0x00u8 && sign_bits != 0x78u8 {
                return Err(WasmInterpError::Sleb128Overflow);
            }
            acc = acc | ((low & 0x0fu32) << 28u32);
            return Ok((acc as i32, offset + 5));
        }
        acc = acc | (low << shift);
        shift = shift + 7u32;
        if (b & 0x80u8) == 0u8 {
            if shift < 32u32 && (b & 0x40u8) != 0u8 {
                acc = acc | (!0u32 << shift);
            }
            return Ok((acc as i32, offset + idx + 1));
        }
        idx = idx + 1;
    }
    Err(WasmInterpError::Sleb128Overflow)
}

/// Strictly decode a WebAssembly 1.0 signed 64-bit SLEB128 integer at `bytes[offset..]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        offset <= bytes@.len(),
    ensures
        match res {
            Ok((_val, next)) => offset < next && next <= bytes@.len() && next - offset <= 10,
            Err(WasmInterpError::Sleb128Overflow) => true,
            Err(WasmInterpError::Truncated) => true,
            Err(_) => false,
        }
))]
pub fn decode_sleb128_i64_core(
    bytes: &[u8],
    offset: usize,
) -> Result<(i64, usize), WasmInterpError> {
    let mut acc: u64 = 0;
    let mut shift: u32 = 0;
    let mut idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            offset <= bytes@.len(),
            idx <= 10,
            shift == (idx as u32) * 7u32,
        decreases 10usize - idx,
    ))]
    while idx < 10 {
        if bytes.len() - offset <= idx {
            return Err(WasmInterpError::Truncated);
        }
        let b = bytes[offset + idx];
        let low: u64 = (b & 0x7fu8) as u64;
        if idx == 9 {
            if (b & 0x80u8) != 0u8 {
                return Err(WasmInterpError::Sleb128Overflow);
            }
            let sign_bits = b & 0x7eu8;
            if sign_bits != 0x00u8 && sign_bits != 0x7eu8 {
                return Err(WasmInterpError::Sleb128Overflow);
            }
            acc = acc | ((low & 0x01u64) << 63u32);
            return Ok((acc as i64, offset + 10));
        }
        acc = acc | (low << shift);
        shift = shift + 7u32;
        if (b & 0x80u8) == 0u8 {
            if shift < 64u32 && (b & 0x40u8) != 0u8 {
                acc = acc | (!0u64 << shift);
            }
            return Ok((acc as i64, offset + idx + 1));
        }
        idx = idx + 1;
    }
    Err(WasmInterpError::Sleb128Overflow)
}

// ============================================================================
// 2. Strict Import Allowlist & Linear-Memory Bounds Safety
// ============================================================================

/// Enforce strict WebAssembly Section 2 import allowlist policy.
///
/// Proves zero host capability escalation: no function import (`kind_byte == 0x00`) is ever
/// permitted, `DenyAll` rejects every import, and `EnvMemoryOnly` permits ONLY `env.memory`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_import_allowed(policy, module@, field@, kind_byte),
        res.is_ok() ==> kind_byte != 0x00u8,
        policy == WasmImportAllowlistPolicy::DenyAll ==> res == Err::<(), WasmInterpError>(WasmInterpError::UnauthorizedImport),
))]
pub fn check_import_allowed_core(
    policy: WasmImportAllowlistPolicy,
    module: &[u8],
    field: &[u8],
    kind_byte: u8,
) -> Result<(), WasmInterpError> {
    match policy {
        WasmImportAllowlistPolicy::DenyAll => Err(WasmInterpError::UnauthorizedImport),
        WasmImportAllowlistPolicy::EnvMemoryOnly => {
            if kind_byte == 0x02u8
                && module.len() == 3
                && module[0] == 0x65u8
                && module[1] == 0x6eu8
                && module[2] == 0x76u8
                && field.len() == 6
                && field[0] == 0x6du8
                && field[1] == 0x65u8
                && field[2] == 0x6du8
                && field[3] == 0x6fu8
                && field[4] == 0x72u8
                && field[5] == 0x79u8
            {
                Ok(())
            } else {
                Err(WasmInterpError::UnauthorizedImport)
            }
        }
    }
}

/// Pre-wrap mathematical linear-memory effective-address bounds gate.
///
/// Computes `ea = (addr as u64) + (offset as u64)` without 32-bit wrap and verifies
/// `ea + width <= mem_len`, proving zero OOB panic or wrap-around.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        width == 1u64 || width == 2u64 || width == 4u64 || width == 8u64,
    ensures
        match res {
            Ok(ea) => (ea as int) == (addr as int) + (offset as int)
                && spec_mem_in_bounds(addr, offset, width, mem_len as int)
                && ea + (width as usize) <= mem_len,
            Err(WasmInterpError::MemoryOutOfBounds) =>
                !spec_mem_in_bounds(addr, offset, width, mem_len as int),
            Err(_) => false,
        }
))]
pub fn checked_linear_mem_ea(
    addr: u32,
    offset: u32,
    width: u64,
    mem_len: usize,
) -> Result<usize, WasmInterpError> {
    let ea: u64 = (addr as u64) + (offset as u64);
    let end: u64 = ea + width;
    if end > (mem_len as u64) {
        return Err(WasmInterpError::MemoryOutOfBounds);
    }
    Ok(ea as usize)
}

/// Bounds-proved 1-byte load from WASM linear memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_mem_in_bounds(addr, offset, 1u64, mem@.len() as int),
        match res {
            Ok(v) => v == mem@[(addr as int) + (offset as int)],
            Err(WasmInterpError::MemoryOutOfBounds) => true,
            Err(_) => false,
        }
))]
pub fn wasm_mem_load_u8(mem: &[u8], addr: u32, offset: u32) -> Result<u8, WasmInterpError> {
    let ea = checked_linear_mem_ea(addr, offset, 1u64, mem.len())?;
    Ok(mem[ea])
}

/// Bounds-proved little-endian 2-byte load from WASM linear memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_mem_in_bounds(addr, offset, 2u64, mem@.len() as int),
))]
pub fn wasm_mem_load_u16(mem: &[u8], addr: u32, offset: u32) -> Result<u16, WasmInterpError> {
    let ea = checked_linear_mem_ea(addr, offset, 2u64, mem.len())?;
    let b0 = mem[ea] as u16;
    let b1 = mem[ea + 1] as u16;
    Ok(b0 | (b1 << 8u16))
}

/// Bounds-proved little-endian 4-byte load (`i32.load`) from WASM linear memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_mem_in_bounds(addr, offset, 4u64, mem@.len() as int),
))]
pub fn wasm_mem_load_u32(mem: &[u8], addr: u32, offset: u32) -> Result<u32, WasmInterpError> {
    let ea = checked_linear_mem_ea(addr, offset, 4u64, mem.len())?;
    let b0 = mem[ea] as u32;
    let b1 = mem[ea + 1] as u32;
    let b2 = mem[ea + 2] as u32;
    let b3 = mem[ea + 3] as u32;
    Ok(b0 | (b1 << 8u32) | (b2 << 16u32) | (b3 << 24u32))
}

/// Bounds-proved little-endian 8-byte load (`i64.load`) from WASM linear memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.is_ok() <==> spec_mem_in_bounds(addr, offset, 8u64, mem@.len() as int),
))]
pub fn wasm_mem_load_u64(mem: &[u8], addr: u32, offset: u32) -> Result<u64, WasmInterpError> {
    let ea = checked_linear_mem_ea(addr, offset, 8u64, mem.len())?;
    let b0 = mem[ea] as u64;
    let b1 = mem[ea + 1] as u64;
    let b2 = mem[ea + 2] as u64;
    let b3 = mem[ea + 3] as u64;
    let b4 = mem[ea + 4] as u64;
    let b5 = mem[ea + 5] as u64;
    let b6 = mem[ea + 6] as u64;
    let b7 = mem[ea + 7] as u64;
    Ok(b0
        | (b1 << 8u64)
        | (b2 << 16u64)
        | (b3 << 24u64)
        | (b4 << 32u64)
        | (b5 << 40u64)
        | (b6 << 48u64)
        | (b7 << 56u64))
}

/// Bounds-proved 1-byte store (`i32.store8` / `i64.store8`) into WASM linear memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(mem)@.len() == old(mem)@.len(),
        res.is_ok() <==> spec_mem_in_bounds(addr, offset, 1u64, old(mem)@.len() as int),
))]
pub fn wasm_mem_store_u8(
    mem: &mut [u8],
    addr: u32,
    offset: u32,
    val: u8,
) -> Result<(), WasmInterpError> {
    let ea = checked_linear_mem_ea(addr, offset, 1u64, mem.len())?;
    mem[ea] = val;
    Ok(())
}

/// Bounds-proved little-endian 2-byte store (`i32.store16` / `i64.store16`) into linear memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(mem)@.len() == old(mem)@.len(),
        res.is_ok() <==> spec_mem_in_bounds(addr, offset, 2u64, old(mem)@.len() as int),
))]
pub fn wasm_mem_store_u16(
    mem: &mut [u8],
    addr: u32,
    offset: u32,
    val: u16,
) -> Result<(), WasmInterpError> {
    let ea = checked_linear_mem_ea(addr, offset, 2u64, mem.len())?;
    mem[ea] = (val & 0xffu16) as u8;
    mem[ea + 1] = ((val >> 8u16) & 0xffu16) as u8;
    Ok(())
}

/// Bounds-proved little-endian 4-byte store (`i32.store` / `i64.store32`) into linear memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(mem)@.len() == old(mem)@.len(),
        res.is_ok() <==> spec_mem_in_bounds(addr, offset, 4u64, old(mem)@.len() as int),
))]
pub fn wasm_mem_store_u32(
    mem: &mut [u8],
    addr: u32,
    offset: u32,
    val: u32,
) -> Result<(), WasmInterpError> {
    let ea = checked_linear_mem_ea(addr, offset, 4u64, mem.len())?;
    mem[ea] = (val & 0xffu32) as u8;
    mem[ea + 1] = ((val >> 8u32) & 0xffu32) as u8;
    mem[ea + 2] = ((val >> 16u32) & 0xffu32) as u8;
    mem[ea + 3] = ((val >> 24u32) & 0xffu32) as u8;
    Ok(())
}

/// Bounds-proved little-endian 8-byte store (`i64.store`) into linear memory.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        final(mem)@.len() == old(mem)@.len(),
        res.is_ok() <==> spec_mem_in_bounds(addr, offset, 8u64, old(mem)@.len() as int),
))]
pub fn wasm_mem_store_u64(
    mem: &mut [u8],
    addr: u32,
    offset: u32,
    val: u64,
) -> Result<(), WasmInterpError> {
    let ea = checked_linear_mem_ea(addr, offset, 8u64, mem.len())?;
    mem[ea] = (val & 0xffu64) as u8;
    mem[ea + 1] = ((val >> 8u64) & 0xffu64) as u8;
    mem[ea + 2] = ((val >> 16u64) & 0xffu64) as u8;
    mem[ea + 3] = ((val >> 24u64) & 0xffu64) as u8;
    mem[ea + 4] = ((val >> 32u64) & 0xffu64) as u8;
    mem[ea + 5] = ((val >> 40u64) & 0xffu64) as u8;
    mem[ea + 6] = ((val >> 48u64) & 0xffu64) as u8;
    mem[ea + 7] = ((val >> 56u64) & 0xffu64) as u8;
    Ok(())
}

// ============================================================================
// 3. Guarded `i32.wrap_i64` Checker & Function Body Bytecode Decoder
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures true,
))]
fn decode_valtype_byte(b: u8) -> Result<WasmCoreValType, WasmInterpError> {
    match b {
        0x7fu8 => Ok(WasmCoreValType::I32),
        0x7eu8 => Ok(WasmCoreValType::I64),
        _ => Err(WasmInterpError::InvalidValType),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures true,
))]
fn decode_blocktype_byte(b: u8) -> Result<WasmCoreBlockType, WasmInterpError> {
    match b {
        0x40u8 => Ok(WasmCoreBlockType::Empty),
        0x7fu8 => Ok(WasmCoreBlockType::I32),
        0x7eu8 => Ok(WasmCoreBlockType::I64),
        _ => Err(WasmInterpError::InvalidBlockType),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        offset <= bytes@.len(),
        max_align_log2 <= 3u32,
    ensures
        match res {
            Ok((_off, next)) => offset < next && next <= bytes@.len(),
            Err(_) => true,
        }
))]
fn decode_memarg_offset(
    bytes: &[u8],
    offset: usize,
    max_align_log2: u32,
) -> Result<(u32, usize), WasmInterpError> {
    let (align_log2, pos1) = decode_uleb128_u32_core(bytes, offset)?;
    if align_log2 > max_align_log2 {
        return Err(WasmInterpError::InvalidMemArg);
    }
    let (mem_off, pos2) = decode_uleb128_u32_core(bytes, pos1)?;
    Ok((mem_off, pos2))
}

/// Verify that EVERY `WasmCoreOp::I32WrapI64` in `ops[..ops_len]` is immediately preceded by
/// the exact 9-instruction canonical upper-32-bit-zero trap guard on the same `local_idx`:
/// `local.get $x; i64.const 32; i64.shr_u; i64.const 0; i64.ne; if; unreachable; end; local.get $x; i32.wrap_i64`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        ops_len <= ops@.len(),
    ensures
        res.is_ok() ==> (forall|k: int| 0 <= k < ops_len ==>
            (#[trigger] ops@[k]) == WasmCoreOp::I32WrapI64 ==> k >= 9),
))]
pub fn check_guarded_i32_wrap_i64_ops(
    ops: &[WasmCoreOp],
    ops_len: usize,
) -> Result<(), WasmInterpError> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ops_len <= ops@.len(),
            i <= ops_len,
            forall|k: int| 0 <= k < i as int ==>
                (#[trigger] ops@[k]) == WasmCoreOp::I32WrapI64 ==> k >= 9,
        decreases ops_len - i,
    ))]
    while i < ops_len {
        let is_wrap = match ops[i] {
            WasmCoreOp::I32WrapI64 => true,
            _ => false,
        };
        if is_wrap {
            if i < 9 {
                return Err(WasmInterpError::UnguardedI32WrapI64);
            }
            let g0 = match ops[i - 9] {
                WasmCoreOp::LocalGet(idx) => idx,
                _ => return Err(WasmInterpError::UnguardedI32WrapI64),
            };
            let g8 = match ops[i - 1] {
                WasmCoreOp::LocalGet(idx) => idx,
                _ => return Err(WasmInterpError::UnguardedI32WrapI64),
            };
            let g1_ok = match ops[i - 8] { WasmCoreOp::I64Const(32i64) => true, _ => false };
            let g2_ok = match ops[i - 7] { WasmCoreOp::I64ShrU => true, _ => false };
            let g3_ok = match ops[i - 6] { WasmCoreOp::I64Const(0i64) => true, _ => false };
            let g4_ok = match ops[i - 5] { WasmCoreOp::I64Ne => true, _ => false };
            let g5_ok = match ops[i - 4] { WasmCoreOp::If(WasmCoreBlockType::Empty) => true, _ => false };
            let g6_ok = match ops[i - 3] { WasmCoreOp::Unreachable => true, _ => false };
            let g7_ok = match ops[i - 2] { WasmCoreOp::End => true, _ => false };
            if g0 != g8 || !g1_ok || !g2_ok || !g3_ok || !g4_ok || !g5_ok || !g6_ok || !g7_ok {
                return Err(WasmInterpError::UnguardedI32WrapI64);
            }
        }
        i = i + 1;
    }
    Ok(())
}

/// Decode a complete WebAssembly 1.0 function body expression into `ops_out` and pre-resolve
/// all structured control-flow `else`/`end` jump targets into `targets_out`.
///
/// Proves whole-input exhaustion, balanced `block`/`loop`/`if`/`else`/`end` nesting within
/// `WASM_CORE_MAX_CTRL_DEPTH`, and strictly in-bounds jump targets (`spec_targets_in_bounds`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        ops_out@.len() == targets_out@.len(),
    ensures
        final(ops_out)@.len() == old(ops_out)@.len(),
        final(targets_out)@.len() == old(targets_out)@.len(),
        match res {
            Ok(count) => count > 0 && count <= final(ops_out)@.len()
                && spec_targets_in_bounds(final(targets_out)@, count as int),
            Err(_) => true,
        }
))]
pub fn decode_wasm_body_ops(
    expr_bytes: &[u8],
    ops_out: &mut [WasmCoreOp],
    targets_out: &mut [WasmCtrlTarget],
) -> Result<usize, WasmInterpError> {
    let cap = ops_out.len();
    let mut pos: usize = 0;
    let mut count: usize = 0;
    let mut open_pcs: [usize; WASM_CORE_MAX_CTRL_DEPTH] = [0usize; WASM_CORE_MAX_CTRL_DEPTH];
    let mut open_is_if: [bool; WASM_CORE_MAX_CTRL_DEPTH] = [false; WASM_CORE_MAX_CTRL_DEPTH];
    let mut open_has_else: [bool; WASM_CORE_MAX_CTRL_DEPTH] = [false; WASM_CORE_MAX_CTRL_DEPTH];
    let mut depth: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            cap == old(ops_out)@.len(),
            ops_out@.len() == old(ops_out)@.len(),
            targets_out@.len() == old(targets_out)@.len(),
            cap == ops_out@.len(),
            cap == targets_out@.len(),
            pos <= expr_bytes@.len(),
            count <= cap,
            depth <= WASM_CORE_MAX_CTRL_DEPTH,
            forall|k: int| 0 <= k < depth as int ==> (#[trigger] open_pcs[k]) < count,
            forall|k: int| 0 <= k < count as int ==>
                (#[trigger] targets_out@[k]).end_pc < count
                    && (!targets_out@[k].has_else || targets_out@[k].else_pc < count),
        decreases expr_bytes@.len() - pos,
    ))]
    while pos < expr_bytes.len() {
        let op_byte = expr_bytes[pos];
        pos = pos + 1;
        if count >= cap {
            return Err(WasmInterpError::OpsBufferTooSmall);
        }

        let op = match op_byte {
            0x00u8 => WasmCoreOp::Unreachable,
            0x01u8 => WasmCoreOp::Nop,
            0x02u8 => {
                if pos >= expr_bytes.len() {
                    return Err(WasmInterpError::Truncated);
                }
                let bt = decode_blocktype_byte(expr_bytes[pos])?;
                pos = pos + 1;
                if depth >= WASM_CORE_MAX_CTRL_DEPTH {
                    return Err(WasmInterpError::ControlDepthExceeded);
                }
                open_pcs[depth] = count;
                open_is_if[depth] = false;
                open_has_else[depth] = false;
                depth = depth + 1;
                WasmCoreOp::Block(bt)
            }
            0x03u8 => {
                if pos >= expr_bytes.len() {
                    return Err(WasmInterpError::Truncated);
                }
                let bt = decode_blocktype_byte(expr_bytes[pos])?;
                pos = pos + 1;
                if depth >= WASM_CORE_MAX_CTRL_DEPTH {
                    return Err(WasmInterpError::ControlDepthExceeded);
                }
                open_pcs[depth] = count;
                open_is_if[depth] = false;
                open_has_else[depth] = false;
                depth = depth + 1;
                WasmCoreOp::Loop(bt)
            }
            0x04u8 => {
                if pos >= expr_bytes.len() {
                    return Err(WasmInterpError::Truncated);
                }
                let bt = decode_blocktype_byte(expr_bytes[pos])?;
                pos = pos + 1;
                if depth >= WASM_CORE_MAX_CTRL_DEPTH {
                    return Err(WasmInterpError::ControlDepthExceeded);
                }
                open_pcs[depth] = count;
                open_is_if[depth] = true;
                open_has_else[depth] = false;
                depth = depth + 1;
                WasmCoreOp::If(bt)
            }
            0x05u8 => {
                if depth == 0 {
                    return Err(WasmInterpError::UnbalancedControlFlow);
                }
                let top = depth - 1;
                if !open_is_if[top] || open_has_else[top] {
                    return Err(WasmInterpError::UnbalancedControlFlow);
                }
                let if_pc = open_pcs[top];
                open_has_else[top] = true;
                ops_out[count] = WasmCoreOp::Else;
                targets_out[count] = WasmCtrlTarget {
                    has_else: false,
                    else_pc: 0,
                    end_pc: count,
                };
                targets_out[if_pc] = WasmCtrlTarget {
                    has_else: true,
                    else_pc: count,
                    end_pc: targets_out[if_pc].end_pc,
                };
                count = count + 1;
                continue;
            }
            0x0bu8 => {
                ops_out[count] = WasmCoreOp::End;
                targets_out[count] = WasmCtrlTarget {
                    has_else: false,
                    else_pc: 0,
                    end_pc: count,
                };
                if depth == 0 {
                    if pos != expr_bytes.len() {
                        return Err(WasmInterpError::TrailingBytes);
                    }
                    return Ok(count + 1);
                }
                let top = depth - 1;
                let start_pc = open_pcs[top];
                let prev = targets_out[start_pc];
                targets_out[start_pc] = WasmCtrlTarget {
                    has_else: prev.has_else,
                    else_pc: prev.else_pc,
                    end_pc: count,
                };
                if prev.has_else {
                    let e_pc = prev.else_pc;
                    targets_out[e_pc] = WasmCtrlTarget {
                        has_else: false,
                        else_pc: 0,
                        end_pc: count,
                    };
                }
                depth = top;
                count = count + 1;
                continue;
            }
            0x0cu8 => {
                let (d, next) = decode_uleb128_u32_core(expr_bytes, pos)?;
                pos = next;
                WasmCoreOp::Br(d)
            }
            0x0du8 => {
                let (d, next) = decode_uleb128_u32_core(expr_bytes, pos)?;
                pos = next;
                WasmCoreOp::BrIf(d)
            }
            0x0fu8 => WasmCoreOp::Return,
            0x1au8 => WasmCoreOp::Drop,
            0x1bu8 => WasmCoreOp::Select,
            0x20u8 => {
                let (idx, next) = decode_uleb128_u32_core(expr_bytes, pos)?;
                pos = next;
                WasmCoreOp::LocalGet(idx)
            }
            0x21u8 => {
                let (idx, next) = decode_uleb128_u32_core(expr_bytes, pos)?;
                pos = next;
                WasmCoreOp::LocalSet(idx)
            }
            0x22u8 => {
                let (idx, next) = decode_uleb128_u32_core(expr_bytes, pos)?;
                pos = next;
                WasmCoreOp::LocalTee(idx)
            }
            0x28u8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 2u32)?;
                pos = next;
                WasmCoreOp::I32Load(off)
            }
            0x29u8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 3u32)?;
                pos = next;
                WasmCoreOp::I64Load(off)
            }
            0x2du8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 0u32)?;
                pos = next;
                WasmCoreOp::I32Load8U(off)
            }
            0x2fu8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 1u32)?;
                pos = next;
                WasmCoreOp::I32Load16U(off)
            }
            0x31u8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 0u32)?;
                pos = next;
                WasmCoreOp::I64Load8U(off)
            }
            0x33u8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 1u32)?;
                pos = next;
                WasmCoreOp::I64Load16U(off)
            }
            0x35u8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 2u32)?;
                pos = next;
                WasmCoreOp::I64Load32U(off)
            }
            0x36u8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 2u32)?;
                pos = next;
                WasmCoreOp::I32Store(off)
            }
            0x37u8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 3u32)?;
                pos = next;
                WasmCoreOp::I64Store(off)
            }
            0x3au8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 0u32)?;
                pos = next;
                WasmCoreOp::I32Store8(off)
            }
            0x3bu8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 1u32)?;
                pos = next;
                WasmCoreOp::I32Store16(off)
            }
            0x3cu8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 0u32)?;
                pos = next;
                WasmCoreOp::I64Store8(off)
            }
            0x3du8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 1u32)?;
                pos = next;
                WasmCoreOp::I64Store16(off)
            }
            0x3eu8 => {
                let (off, next) = decode_memarg_offset(expr_bytes, pos, 2u32)?;
                pos = next;
                WasmCoreOp::I64Store32(off)
            }
            0x3fu8 => {
                if pos >= expr_bytes.len() {
                    return Err(WasmInterpError::Truncated);
                }
                if expr_bytes[pos] != 0x00u8 {
                    return Err(WasmInterpError::UnsupportedOpcode);
                }
                pos = pos + 1;
                WasmCoreOp::MemorySize
            }
            0x41u8 => {
                let (v, next) = decode_sleb128_i32_core(expr_bytes, pos)?;
                pos = next;
                WasmCoreOp::I32Const(v)
            }
            0x42u8 => {
                let (v, next) = decode_sleb128_i64_core(expr_bytes, pos)?;
                pos = next;
                WasmCoreOp::I64Const(v)
            }
            0x45u8 => WasmCoreOp::I32Eqz,
            0x46u8 => WasmCoreOp::I32Eq,
            0x47u8 => WasmCoreOp::I32Ne,
            0x48u8 => WasmCoreOp::I32LtS,
            0x49u8 => WasmCoreOp::I32LtU,
            0x4au8 => WasmCoreOp::I32GtS,
            0x4bu8 => WasmCoreOp::I32GtU,
            0x4cu8 => WasmCoreOp::I32LeS,
            0x4du8 => WasmCoreOp::I32LeU,
            0x4eu8 => WasmCoreOp::I32GeS,
            0x4fu8 => WasmCoreOp::I32GeU,
            0x50u8 => WasmCoreOp::I64Eqz,
            0x51u8 => WasmCoreOp::I64Eq,
            0x52u8 => WasmCoreOp::I64Ne,
            0x53u8 => WasmCoreOp::I64LtS,
            0x54u8 => WasmCoreOp::I64LtU,
            0x55u8 => WasmCoreOp::I64GtS,
            0x56u8 => WasmCoreOp::I64GtU,
            0x57u8 => WasmCoreOp::I64LeS,
            0x58u8 => WasmCoreOp::I64LeU,
            0x59u8 => WasmCoreOp::I64GeS,
            0x5au8 => WasmCoreOp::I64GeU,
            0x6au8 => WasmCoreOp::I32Add,
            0x6bu8 => WasmCoreOp::I32Sub,
            0x6cu8 => WasmCoreOp::I32Mul,
            0x71u8 => WasmCoreOp::I32And,
            0x72u8 => WasmCoreOp::I32Or,
            0x73u8 => WasmCoreOp::I32Xor,
            0x74u8 => WasmCoreOp::I32Shl,
            0x75u8 => WasmCoreOp::I32ShrS,
            0x76u8 => WasmCoreOp::I32ShrU,
            0x7cu8 => WasmCoreOp::I64Add,
            0x7du8 => WasmCoreOp::I64Sub,
            0x7eu8 => WasmCoreOp::I64Mul,
            0x7fu8 => WasmCoreOp::I64DivS,
            0x80u8 => WasmCoreOp::I64DivU,
            0x81u8 => WasmCoreOp::I64RemS,
            0x82u8 => WasmCoreOp::I64RemU,
            0x83u8 => WasmCoreOp::I64And,
            0x84u8 => WasmCoreOp::I64Or,
            0x85u8 => WasmCoreOp::I64Xor,
            0x86u8 => WasmCoreOp::I64Shl,
            0x87u8 => WasmCoreOp::I64ShrS,
            0x88u8 => WasmCoreOp::I64ShrU,
            0x89u8 => WasmCoreOp::I64Rotl,
            0x8au8 => WasmCoreOp::I64Rotr,
            0xa7u8 => WasmCoreOp::I32WrapI64,
            0xacu8 => WasmCoreOp::I64ExtendI32S,
            0xadu8 => WasmCoreOp::I64ExtendI32U,
            _ => return Err(WasmInterpError::UnsupportedOpcode),
        };

        ops_out[count] = op;
        targets_out[count] = WasmCtrlTarget {
            has_else: false,
            else_pc: 0,
            end_pc: count,
        };
        count = count + 1;
    }

    Err(WasmInterpError::Truncated)
}

// ============================================================================
// 4. Full `.wasm` 1.0 Binary Module Validator & Export Resolver
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures true,
))]
fn validate_utf8_name_bytes(name: &[u8]) -> Result<(), WasmInterpError> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= name@.len(),
        decreases name@.len() - i,
    ))]
    while i < name.len() {
        let step = match super::strict_json_core::validate_utf8_char_at(name, i) {
            Ok(s) => s,
            Err(_) => return Err(WasmInterpError::InvalidUtf8),
        };
        i = i + step;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        offset <= bytes@.len(),
    ensures
        match res {
            Ok((start, end)) => offset < start && start <= end && end <= bytes@.len(),
            Err(_) => true,
        }
))]
fn decode_name_span(bytes: &[u8], offset: usize) -> Result<(usize, usize), WasmInterpError> {
    let (len_u32, start) = decode_uleb128_u32_core(bytes, offset)?;
    let len = len_u32 as usize;
    if bytes.len() - start < len {
        return Err(WasmInterpError::Truncated);
    }
    let end = start + len;
    validate_utf8_name_bytes(&bytes[start..end])?;
    Ok((start, end))
}

/// Zero-allocation expression scanner run during Section 10 validation to enforce:
/// - Reject ANY memory opcode (`0x28..=0x3f`) when `has_memory == false` (`NoMemoryDeclared`),
/// - Reject ANY `memarg` with `align_log2 > log2(width)` (`InvalidMemArg`),
/// - Balanced structured control flow ending in `0x0b` (`end`) with zero trailing bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures true,
))]
fn validate_wasm_body_mem_and_align(
    expr_bytes: &[u8],
    has_memory: bool,
) -> Result<(), WasmInterpError> {
    let mut pos: usize = 0;
    let mut depth: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= expr_bytes@.len(),
            depth <= WASM_CORE_MAX_CTRL_DEPTH,
        decreases expr_bytes@.len() - pos,
    ))]
    while pos < expr_bytes.len() {
        let op_byte = expr_bytes[pos];
        pos = pos + 1;
        match op_byte {
            0x00u8 | 0x01u8 | 0x0fu8 | 0x1au8 | 0x1bu8 => {}
            0x02u8..=0x04u8 => {
                if pos >= expr_bytes.len() {
                    return Err(WasmInterpError::Truncated);
                }
                let _bt = decode_blocktype_byte(expr_bytes[pos])?;
                pos = pos + 1;
                if depth >= WASM_CORE_MAX_CTRL_DEPTH {
                    return Err(WasmInterpError::ControlDepthExceeded);
                }
                depth = depth + 1;
            }
            0x05u8 => {
                if depth == 0 {
                    return Err(WasmInterpError::UnbalancedControlFlow);
                }
            }
            0x0bu8 => {
                if depth == 0 {
                    if pos != expr_bytes.len() {
                        return Err(WasmInterpError::TrailingBytes);
                    }
                    return Ok(());
                }
                depth = depth - 1;
            }
            0x0cu8 | 0x0du8 | 0x20u8 | 0x21u8 | 0x22u8 => {
                let (_v, next) = decode_uleb128_u32_core(expr_bytes, pos)?;
                pos = next;
            }
            0x28u8 | 0x35u8 | 0x36u8 | 0x3eu8 => {
                if !has_memory {
                    return Err(WasmInterpError::NoMemoryDeclared);
                }
                let (_off, next) = decode_memarg_offset(expr_bytes, pos, 2u32)?;
                pos = next;
            }
            0x29u8 | 0x37u8 => {
                if !has_memory {
                    return Err(WasmInterpError::NoMemoryDeclared);
                }
                let (_off, next) = decode_memarg_offset(expr_bytes, pos, 3u32)?;
                pos = next;
            }
            0x2du8 | 0x31u8 | 0x3au8 | 0x3cu8 => {
                if !has_memory {
                    return Err(WasmInterpError::NoMemoryDeclared);
                }
                let (_off, next) = decode_memarg_offset(expr_bytes, pos, 0u32)?;
                pos = next;
            }
            0x2fu8 | 0x33u8 | 0x3bu8 | 0x3du8 => {
                if !has_memory {
                    return Err(WasmInterpError::NoMemoryDeclared);
                }
                let (_off, next) = decode_memarg_offset(expr_bytes, pos, 1u32)?;
                pos = next;
            }
            0x3fu8 => {
                if !has_memory {
                    return Err(WasmInterpError::NoMemoryDeclared);
                }
                if pos >= expr_bytes.len() {
                    return Err(WasmInterpError::Truncated);
                }
                if expr_bytes[pos] != 0x00u8 {
                    return Err(WasmInterpError::UnsupportedOpcode);
                }
                pos = pos + 1;
            }
            0x41u8 => {
                let (_v, next) = decode_sleb128_i32_core(expr_bytes, pos)?;
                pos = next;
            }
            0x42u8 => {
                let (_v, next) = decode_sleb128_i64_core(expr_bytes, pos)?;
                pos = next;
            }
            0x45u8..=0x5au8
            | 0x6au8..=0x6cu8
            | 0x71u8..=0x76u8
            | 0x7cu8..=0x8au8
            | 0xa7u8
            | 0xacu8
            | 0xadu8 => {}
            _ => return Err(WasmInterpError::UnsupportedOpcode),
        }
    }
    Err(WasmInterpError::Truncated)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        offset <= bytes@.len(),
    ensures
        match res {
            Ok((min_p, has_max, max_p, next)) => offset < next && next <= bytes@.len()
                && spec_mem_limits_valid(min_p, has_max, max_p),
            Err(_) => true,
        }
))]
fn decode_mem_limits_core(
    bytes: &[u8],
    offset: usize,
) -> Result<(u32, bool, u32, usize), WasmInterpError> {
    if offset >= bytes.len() {
        return Err(WasmInterpError::Truncated);
    }
    let flag = bytes[offset];
    if flag == 0x00u8 {
        let (min_p, next) = decode_uleb128_u32_core(bytes, offset + 1)?;
        if min_p > WASM_CORE_MAX_PAGES {
            return Err(WasmInterpError::MemoryPagesExceeded);
        }
        Ok((min_p, false, 0u32, next))
    } else if flag == 0x01u8 {
        let (min_p, p1) = decode_uleb128_u32_core(bytes, offset + 1)?;
        let (max_p, p2) = decode_uleb128_u32_core(bytes, p1)?;
        if min_p > WASM_CORE_MAX_PAGES || max_p > WASM_CORE_MAX_PAGES {
            return Err(WasmInterpError::MemoryPagesExceeded);
        }
        if min_p > max_p {
            return Err(WasmInterpError::InvalidMemoryLimits);
        }
        Ok((min_p, true, max_p, p2))
    } else {
        Err(WasmInterpError::InvalidMemoryLimits)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (a@ == b@),
))]
fn slice_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|k: int| 0 <= k < i as int ==> a@[k] == b@[k],
        decreases a@.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Validate raw WebAssembly 1.0 module binary bytes and optionally resolve `target_export`.
///
/// Proves:
/// - Exact `\0asm\x01\x00\x00\x00` header, strictly ascending non-duplicate sections (`1,2,3,5,7,10`),
/// - Exact payload exhaustion (zero trailing bytes in any section),
/// - Canonical 5th-byte ULEB128 (`<= 0x0f`) everywhere,
/// - Strict import allowlist (`DenyAll` => `import_count == 0`; `EnvMemoryOnly` => zero function imports),
/// - Linear-memory bounds `min_pages <= max_pages <= 65536` and single-memory invariant (`<= 1`),
/// - Function/type/code/export index bounds and valid local declarations in every code body.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(summary) =>
                (policy == WasmImportAllowlistPolicy::DenyAll ==> summary.import_count == 0u32)
                    && summary.imported_func_count == 0u32
                    && summary.imported_mem_count + summary.defined_mem_count <= 1u32
                    && summary.func_count == summary.code_count
                    && spec_mem_limits_valid(summary.mem_min_pages, summary.mem_has_max, summary.mem_max_pages),
            Err(_) => true,
        }
))]
pub fn validate_wasm_module_core(
    bytes: &[u8],
    policy: WasmImportAllowlistPolicy,
) -> Result<WasmModuleSummary, WasmInterpError> {
    let (summary, _found, _span) = parse_wasm_module_internal(bytes, policy, &[], false, 0usize, false)?;
    Ok(summary)
}

/// Validate a raw WebAssembly 1.0 module under `policy` and resolve the exact metadata & code-body
/// byte span for exported function `export_name`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(meta) => meta.param_count <= WASM_CORE_MAX_PARAMS
                && meta.code_body_start <= meta.code_body_end
                && meta.code_body_end <= bytes@.len()
                && spec_mem_limits_valid(meta.mem_min_pages, meta.mem_has_max, meta.mem_max_pages),
            Err(_) => true,
        }
))]
pub fn find_exported_func_core(
    bytes: &[u8],
    policy: WasmImportAllowlistPolicy,
    export_name: &[u8],
) -> Result<WasmExportedFuncMeta, WasmInterpError> {
    let (_summary, maybe_meta, _span) = parse_wasm_module_internal(bytes, policy, export_name, true, 0usize, false)?;
    match maybe_meta {
        Some(meta) => Ok(meta),
        None => Err(WasmInterpError::ExportNotFound),
    }
}

/// Validate a raw WebAssembly 1.0 module under `policy` and return the exact `(start, end)` byte
/// span of code body `code_idx` (including its local-declarations prefix).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((start, end)) => start <= end && end <= bytes@.len(),
            Err(_) => true,
        }
))]
pub fn lookup_code_body_span_core(
    bytes: &[u8],
    policy: WasmImportAllowlistPolicy,
    code_idx: usize,
) -> Result<(usize, usize), WasmInterpError> {
    let (_summary, _meta, maybe_span) =
        parse_wasm_module_internal(bytes, policy, &[], false, code_idx, true)?;
    match maybe_span {
        Some(span) => Ok(span),
        None => Err(WasmInterpError::InvalidIndex),
    }
}

type WasmModuleParseOutput = (
    WasmModuleSummary,
    Option<WasmExportedFuncMeta>,
    Option<(usize, usize)>,
);

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok((summary, maybe_meta, maybe_span)) =>
                (policy == WasmImportAllowlistPolicy::DenyAll ==> summary.import_count == 0u32)
                    && summary.imported_func_count == 0u32
                    && summary.imported_mem_count + summary.defined_mem_count <= 1u32
                    && summary.func_count == summary.code_count
                    && spec_mem_limits_valid(summary.mem_min_pages, summary.mem_has_max, summary.mem_max_pages)
                    && match maybe_meta {
                        Some(m) => m.param_count <= WASM_CORE_MAX_PARAMS
                            && m.code_body_start <= m.code_body_end
                            && m.code_body_end <= bytes@.len()
                            && spec_mem_limits_valid(m.mem_min_pages, m.mem_has_max, m.mem_max_pages),
                        None => true,
                    }
                    && match maybe_span {
                        Some((s, e)) => s <= e && e <= bytes@.len(),
                        None => true,
                    },
            Err(_) => true,
        }
))]
fn parse_wasm_module_internal(
    bytes: &[u8],
    policy: WasmImportAllowlistPolicy,
    target_export: &[u8],
    lookup_export: bool,
    target_code_idx: usize,
    lookup_code_span: bool,
) -> Result<WasmModuleParseOutput, WasmInterpError> {
    if bytes.len() < 8 {
        return Err(WasmInterpError::BadMagic);
    }
    if bytes[0] != WASM_CORE_MAGIC[0]
        || bytes[1] != WASM_CORE_MAGIC[1]
        || bytes[2] != WASM_CORE_MAGIC[2]
        || bytes[3] != WASM_CORE_MAGIC[3]
    {
        return Err(WasmInterpError::BadMagic);
    }
    if bytes[4] != WASM_CORE_VERSION[0]
        || bytes[5] != WASM_CORE_VERSION[1]
        || bytes[6] != WASM_CORE_VERSION[2]
        || bytes[7] != WASM_CORE_VERSION[3]
    {
        return Err(WasmInterpError::BadVersion);
    }

    let mut pos: usize = 8;
    let mut prev_sec: u8 = 0;
    let mut type_count: u32 = 0;
    let mut type_param_counts: [usize; WASM_CORE_MAX_TYPES] = [0usize; WASM_CORE_MAX_TYPES];
    let mut type_params: [[WasmCoreValType; WASM_CORE_MAX_PARAMS]; WASM_CORE_MAX_TYPES] =
        [[WasmCoreValType::I64; WASM_CORE_MAX_PARAMS]; WASM_CORE_MAX_TYPES];
    let mut type_has_result: [bool; WASM_CORE_MAX_TYPES] = [false; WASM_CORE_MAX_TYPES];
    let mut type_results: [WasmCoreValType; WASM_CORE_MAX_TYPES] =
        [WasmCoreValType::I64; WASM_CORE_MAX_TYPES];

    let mut import_count: u32 = 0;
    let mut imported_mem_count: u32 = 0;
    let mut func_count: u32 = 0;
    let mut func_type_idxs: [u32; WASM_CORE_MAX_FUNCS] = [0u32; WASM_CORE_MAX_FUNCS];

    let mut defined_mem_count: u32 = 0;
    let mut mem_min_pages: u32 = 0;
    let mut mem_has_max: bool = false;
    let mut mem_max_pages: u32 = 0;

    let mut export_count: u32 = 0;
    let mut found_export: bool = false;
    let mut found_func_idx: u32 = 0;

    let mut code_count: u32 = 0;
    let mut code_starts: [usize; WASM_CORE_MAX_FUNCS] = [0usize; WASM_CORE_MAX_FUNCS];
    let mut code_ends: [usize; WASM_CORE_MAX_FUNCS] = [0usize; WASM_CORE_MAX_FUNCS];

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= bytes@.len(),
            prev_sec < 1u8 ==> type_count == 0u32 && func_count == 0u32 && !found_export,
            prev_sec < 3u8 ==> func_count == 0u32 && !found_export,
            prev_sec < 7u8 ==> !found_export,
            policy == WasmImportAllowlistPolicy::DenyAll ==> import_count == 0u32,
            imported_mem_count <= 1u32,
            defined_mem_count <= 1u32,
            imported_mem_count + defined_mem_count <= 1u32,
            (type_count as usize) <= WASM_CORE_MAX_TYPES,
            (func_count as usize) <= WASM_CORE_MAX_FUNCS,
            (code_count as usize) <= WASM_CORE_MAX_FUNCS,
            spec_mem_limits_valid(mem_min_pages, mem_has_max, mem_max_pages),
            forall|k: int| 0 <= k < (type_count as int) ==>
                (#[trigger] type_param_counts[k]) <= WASM_CORE_MAX_PARAMS,
            forall|k: int| 0 <= k < (func_count as int) ==>
                (#[trigger] func_type_idxs[k]) < type_count,
            forall|k: int| 0 <= k < (code_count as int) ==>
                (#[trigger] code_starts[k]) <= code_ends[k] && code_ends[k] <= bytes@.len(),
            found_export ==> found_func_idx < func_count,
        decreases bytes@.len() - pos,
    ))]
    while pos < bytes.len() {
        let sec_id = bytes[pos];
        pos = pos + 1;
        if sec_id != 1u8
            && sec_id != 2u8
            && sec_id != 3u8
            && sec_id != 5u8
            && sec_id != 7u8
            && sec_id != 10u8
        {
            return Err(WasmInterpError::UnknownSection);
        }
        if prev_sec != 0u8 {
            if sec_id == prev_sec {
                return Err(WasmInterpError::DuplicateSection);
            }
            if sec_id < prev_sec {
                return Err(WasmInterpError::OutOfOrderSection);
            }
        }
        prev_sec = sec_id;

        let (sec_len_u32, payload_start) = decode_uleb128_u32_core(bytes, pos)?;
        let sec_len = sec_len_u32 as usize;
        if bytes.len() - payload_start < sec_len {
            return Err(WasmInterpError::Truncated);
        }
        let sec_end = payload_start + sec_len;
        let mut p = payload_start;

        if sec_id == 1u8 {
            let (cnt, p_next) = decode_uleb128_u32_core(bytes, p)?;
            p = p_next;
            if p > sec_end {
                return Err(WasmInterpError::Truncated);
            }
            if (cnt as usize) > WASM_CORE_MAX_TYPES {
                return Err(WasmInterpError::TableCapacityExceeded);
            }
            let mut ti: u32 = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sec_end <= bytes@.len(),
                    p <= sec_end,
                    ti <= cnt,
                    (cnt as usize) <= WASM_CORE_MAX_TYPES,
                    forall|k: int| 0 <= k < (ti as int) ==>
                        (#[trigger] type_param_counts[k]) <= WASM_CORE_MAX_PARAMS,
                decreases cnt - ti,
            ))]
            while ti < cnt {
                if p >= sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                if bytes[p] != 0x60u8 {
                    return Err(WasmInterpError::InvalidTypeTag);
                }
                p = p + 1;
                let (pcnt, p_after_pcnt) = decode_uleb128_u32_core(bytes, p)?;
                p = p_after_pcnt;
                if p > sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                if (pcnt as usize) > WASM_CORE_MAX_PARAMS {
                    return Err(WasmInterpError::TableCapacityExceeded);
                }
                let mut params_row = [WasmCoreValType::I64; WASM_CORE_MAX_PARAMS];
                let mut pi: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        sec_end <= bytes@.len(),
                        p <= sec_end,
                        pi <= (pcnt as usize),
                        (pcnt as usize) <= WASM_CORE_MAX_PARAMS,
                    decreases (pcnt as usize) - pi,
                ))]
                while pi < (pcnt as usize) {
                    if p >= sec_end {
                        return Err(WasmInterpError::Truncated);
                    }
                    params_row[pi] = decode_valtype_byte(bytes[p])?;
                    p = p + 1;
                    pi = pi + 1;
                }
                let (rcnt, p_after_rcnt) = decode_uleb128_u32_core(bytes, p)?;
                p = p_after_rcnt;
                if p > sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                if rcnt > 1u32 {
                    return Err(WasmInterpError::TableCapacityExceeded);
                }
                let mut has_res = false;
                let mut res_ty = WasmCoreValType::I64;
                if rcnt == 1u32 {
                    if p >= sec_end {
                        return Err(WasmInterpError::Truncated);
                    }
                    res_ty = decode_valtype_byte(bytes[p])?;
                    p = p + 1;
                    has_res = true;
                }
                let idx = ti as usize;
                type_param_counts[idx] = pcnt as usize;
                type_params[idx] = params_row;
                type_has_result[idx] = has_res;
                type_results[idx] = res_ty;
                ti = ti + 1;
            }
            if p != sec_end {
                return Err(WasmInterpError::TrailingBytes);
            }
            type_count = cnt;
        } else if sec_id == 2u8 {
            let (cnt, p_next) = decode_uleb128_u32_core(bytes, p)?;
            p = p_next;
            if p > sec_end {
                return Err(WasmInterpError::Truncated);
            }
            let mut ii: u32 = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sec_end <= bytes@.len(),
                    p <= sec_end,
                    ii <= cnt,
                    policy == WasmImportAllowlistPolicy::DenyAll ==> ii == 0u32 && import_count == 0u32,
                    imported_mem_count <= 1u32,
                    defined_mem_count <= 1u32,
                    imported_mem_count + defined_mem_count <= 1u32,
                    spec_mem_limits_valid(mem_min_pages, mem_has_max, mem_max_pages),
                decreases cnt - ii,
            ))]
            while ii < cnt {
                let (ms, me) = decode_name_span(bytes, p)?;
                if me > sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                let (fs, fe) = decode_name_span(bytes, me)?;
                if fe >= sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                let kind_byte = bytes[fe];
                check_import_allowed_core(policy, &bytes[ms..me], &bytes[fs..fe], kind_byte)?;
                // `check_import_allowed_core` proves `kind_byte == 0x02` (Memory) and policy != DenyAll!
                let (min_p, hmax, max_p, next_p) = decode_mem_limits_core(bytes, fe + 1)?;
                if next_p > sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                if imported_mem_count + defined_mem_count >= 1u32 {
                    return Err(WasmInterpError::MultipleMemories);
                }
                imported_mem_count = 1u32;
                mem_min_pages = min_p;
                mem_has_max = hmax;
                mem_max_pages = max_p;
                p = next_p;
                ii = ii + 1;
            }
            if p != sec_end {
                return Err(WasmInterpError::TrailingBytes);
            }
            import_count = cnt;
        } else if sec_id == 3u8 {
            let (cnt, p_next) = decode_uleb128_u32_core(bytes, p)?;
            p = p_next;
            if p > sec_end {
                return Err(WasmInterpError::Truncated);
            }
            if (cnt as usize) > WASM_CORE_MAX_FUNCS {
                return Err(WasmInterpError::TableCapacityExceeded);
            }
            let mut fi: u32 = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sec_end <= bytes@.len(),
                    p <= sec_end,
                    fi <= cnt,
                    (cnt as usize) <= WASM_CORE_MAX_FUNCS,
                    forall|k: int| 0 <= k < (fi as int) ==>
                        (#[trigger] func_type_idxs[k]) < type_count,
                decreases cnt - fi,
            ))]
            while fi < cnt {
                let (tidx, next_p) = decode_uleb128_u32_core(bytes, p)?;
                if next_p > sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                if tidx >= type_count {
                    return Err(WasmInterpError::InvalidIndex);
                }
                func_type_idxs[fi as usize] = tidx;
                p = next_p;
                fi = fi + 1;
            }
            if p != sec_end {
                return Err(WasmInterpError::TrailingBytes);
            }
            func_count = cnt;
        } else if sec_id == 5u8 {
            let (cnt, p_next) = decode_uleb128_u32_core(bytes, p)?;
            p = p_next;
            if p > sec_end {
                return Err(WasmInterpError::Truncated);
            }
            if cnt > 1u32 || (cnt == 1u32 && imported_mem_count >= 1u32) {
                return Err(WasmInterpError::MultipleMemories);
            }
            if cnt == 1u32 {
                let (min_p, hmax, max_p, next_p) = decode_mem_limits_core(bytes, p)?;
                if next_p > sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                defined_mem_count = 1u32;
                mem_min_pages = min_p;
                mem_has_max = hmax;
                mem_max_pages = max_p;
                p = next_p;
            }
            if p != sec_end {
                return Err(WasmInterpError::TrailingBytes);
            }
        } else if sec_id == 7u8 {
            let (cnt, p_next) = decode_uleb128_u32_core(bytes, p)?;
            p = p_next;
            if p > sec_end {
                return Err(WasmInterpError::Truncated);
            }
            if (cnt as usize) > WASM_CORE_MAX_EXPORTS {
                return Err(WasmInterpError::TableCapacityExceeded);
            }
            let total_mems = imported_mem_count + defined_mem_count;
            let mut export_starts: [usize; WASM_CORE_MAX_EXPORTS] = [0usize; WASM_CORE_MAX_EXPORTS];
            let mut export_ends: [usize; WASM_CORE_MAX_EXPORTS] = [0usize; WASM_CORE_MAX_EXPORTS];
            let mut ei: u32 = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sec_end <= bytes@.len(),
                    p <= sec_end,
                    ei <= cnt,
                    (cnt as usize) <= WASM_CORE_MAX_EXPORTS,
                    found_export ==> found_func_idx < func_count,
                    forall|k: int| 0 <= k < (ei as int) ==>
                        (#[trigger] export_starts[k]) <= export_ends[k]
                            && export_ends[k] <= bytes@.len(),
                decreases cnt - ei,
            ))]
            while ei < cnt {
                let (ns, ne) = decode_name_span(bytes, p)?;
                if ne >= sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                let mut prev_e: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        ei < cnt,
                        (cnt as usize) <= WASM_CORE_MAX_EXPORTS,
                        prev_e <= (ei as usize),
                        ns <= ne && ne <= bytes@.len(),
                        forall|k: int| 0 <= k < (ei as int) ==>
                            (#[trigger] export_starts[k]) <= export_ends[k]
                                && export_ends[k] <= bytes@.len(),
                    decreases (ei as usize) - prev_e,
                ))]
                while prev_e < (ei as usize) {
                    if slice_eq_bytes(
                        &bytes[export_starts[prev_e]..export_ends[prev_e]],
                        &bytes[ns..ne],
                    ) {
                        return Err(WasmInterpError::DuplicateExport);
                    }
                    prev_e = prev_e + 1;
                }
                export_starts[ei as usize] = ns;
                export_ends[ei as usize] = ne;
                let kind_byte = bytes[ne];
                let (idx, next_p) = decode_uleb128_u32_core(bytes, ne + 1)?;
                if next_p > sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                if kind_byte == 0x00u8 {
                    if idx >= func_count {
                        return Err(WasmInterpError::InvalidIndex);
                    }
                    if lookup_export && !found_export && slice_eq_bytes(&bytes[ns..ne], target_export) {
                        found_export = true;
                        found_func_idx = idx;
                    }
                } else if kind_byte == 0x02u8 {
                    if idx >= total_mems {
                        return Err(WasmInterpError::InvalidIndex);
                    }
                } else {
                    return Err(WasmInterpError::UnsupportedOpcode);
                }
                p = next_p;
                ei = ei + 1;
            }
            if p != sec_end {
                return Err(WasmInterpError::TrailingBytes);
            }
            export_count = cnt;
        } else {
            // Section 10: Code
            let (cnt, p_next) = decode_uleb128_u32_core(bytes, p)?;
            p = p_next;
            if p > sec_end {
                return Err(WasmInterpError::Truncated);
            }
            if (cnt as usize) > WASM_CORE_MAX_FUNCS {
                return Err(WasmInterpError::TableCapacityExceeded);
            }
            let has_memory = (imported_mem_count + defined_mem_count) > 0u32;
            let mut ci: u32 = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    sec_end <= bytes@.len(),
                    p <= sec_end,
                    ci <= cnt,
                    (cnt as usize) <= WASM_CORE_MAX_FUNCS,
                    forall|k: int| 0 <= k < (ci as int) ==>
                        (#[trigger] code_starts[k]) <= code_ends[k] && code_ends[k] <= bytes@.len(),
                decreases cnt - ci,
            ))]
            while ci < cnt {
                let (body_len_u32, body_start) = decode_uleb128_u32_core(bytes, p)?;
                if body_start > sec_end {
                    return Err(WasmInterpError::Truncated);
                }
                let body_len = body_len_u32 as usize;
                if sec_end - body_start < body_len {
                    return Err(WasmInterpError::Truncated);
                }
                let body_end = body_start + body_len;
                // Validate local declarations prefix inside body
                let (decl_cnt, mut bp) = decode_uleb128_u32_core(bytes, body_start)?;
                if bp > body_end {
                    return Err(WasmInterpError::Truncated);
                }
                let mut di: u32 = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        body_end <= bytes@.len(),
                        bp <= body_end,
                        di <= decl_cnt,
                    decreases decl_cnt - di,
                ))]
                while di < decl_cnt {
                    let (_lcnt, next_bp) = decode_uleb128_u32_core(bytes, bp)?;
                    if next_bp >= body_end {
                        return Err(WasmInterpError::Truncated);
                    }
                    let _vt = decode_valtype_byte(bytes[next_bp])?;
                    bp = next_bp + 1;
                    di = di + 1;
                }
                validate_wasm_body_mem_and_align(&bytes[bp..body_end], has_memory)?;
                code_starts[ci as usize] = body_start;
                code_ends[ci as usize] = body_end;
                p = body_end;
                ci = ci + 1;
            }
            if p != sec_end {
                return Err(WasmInterpError::TrailingBytes);
            }
            code_count = cnt;
        }

        pos = sec_end;
    }

    if func_count != code_count {
        return Err(WasmInterpError::InvalidIndex);
    }

    let summary = WasmModuleSummary {
        type_count,
        import_count,
        imported_func_count: 0u32,
        imported_mem_count,
        func_count,
        defined_mem_count,
        mem_min_pages,
        mem_has_max,
        mem_max_pages,
        export_count,
        code_count,
    };

    let meta = if lookup_export && found_export {
        let fidx = found_func_idx as usize;
        let tidx = func_type_idxs[fidx] as usize;
        Some(WasmExportedFuncMeta {
            func_idx: found_func_idx,
            type_idx: func_type_idxs[fidx],
            param_count: type_param_counts[tidx],
            param_types: type_params[tidx],
            has_result: type_has_result[tidx],
            result_type: type_results[tidx],
            code_body_start: code_starts[fidx],
            code_body_end: code_ends[fidx],
            mem_min_pages,
            mem_has_max,
            mem_max_pages,
        })
    } else {
        None
    };

    let span = if lookup_code_span && target_code_idx < (code_count as usize) {
        Some((code_starts[target_code_idx], code_ends[target_code_idx]))
    } else {
        None
    };

    Ok((summary, meta, span))
}

/// Initialize function `locals` from `args` plus zero-initialized declared locals in `body_bytes`,
/// returning `(total_locals, expr_start_offset)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        meta.param_count <= WASM_CORE_MAX_PARAMS,
    ensures
        final(locals)@.len() == old(locals)@.len(),
        match res {
            Ok((total_locals, expr_start)) => total_locals <= final(locals)@.len()
                && expr_start <= body_bytes@.len(),
            Err(_) => true,
        }
))]
pub fn init_func_locals_from_body(
    meta: &WasmExportedFuncMeta,
    body_bytes: &[u8],
    args: &[WasmCoreVal],
    locals: &mut [WasmCoreVal],
) -> Result<(usize, usize), WasmInterpError> {
    if args.len() != meta.param_count {
        return Err(WasmInterpError::InvalidArgCount);
    }
    if meta.param_count > locals.len() {
        return Err(WasmInterpError::LocalOutOfBounds);
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            locals@.len() == old(locals)@.len(),
            meta.param_count <= WASM_CORE_MAX_PARAMS,
            meta.param_count == args@.len(),
            meta.param_count <= locals@.len(),
            i <= meta.param_count,
        decreases meta.param_count - i,
    ))]
    while i < meta.param_count {
        let expected_ty = meta.param_types[i];
        let arg = args[i];
        let matches_ty = match (expected_ty, arg) {
            (WasmCoreValType::I32, WasmCoreVal::I32(_)) => true,
            (WasmCoreValType::I64, WasmCoreVal::I64(_)) => true,
            _ => false,
        };
        if !matches_ty {
            return Err(WasmInterpError::TypeMismatch);
        }
        locals[i] = arg;
        i = i + 1;
    }

    let mut total_locals: usize = meta.param_count;
    let (decl_cnt, mut pos) = decode_uleb128_u32_core(body_bytes, 0)?;
    let mut di: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            locals@.len() == old(locals)@.len(),
            total_locals <= locals@.len(),
            pos <= body_bytes@.len(),
            di <= decl_cnt,
        decreases decl_cnt - di,
    ))]
    while di < decl_cnt {
        let (run_cnt, p1) = decode_uleb128_u32_core(body_bytes, pos)?;
        if p1 >= body_bytes.len() {
            return Err(WasmInterpError::Truncated);
        }
        let vt = decode_valtype_byte(body_bytes[p1])?;
        pos = p1 + 1;
        let run = run_cnt as usize;
        if locals.len() - total_locals < run {
            return Err(WasmInterpError::LocalOutOfBounds);
        }
        let zero_val = match vt {
            WasmCoreValType::I32 => WasmCoreVal::I32(0u32),
            WasmCoreValType::I64 => WasmCoreVal::I64(0u64),
        };
        let mut r: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                locals@.len() == old(locals)@.len(),
                total_locals <= locals@.len(),
                r <= run,
                locals@.len() - total_locals >= run - r,
            decreases run - r,
        ))]
        while r < run {
            locals[total_locals] = zero_val;
            total_locals = total_locals + 1;
            r = r + 1;
        }
        di = di + 1;
    }

    Ok((total_locals, pos))
}

/// Skip and validate the local-declaration prefix of a WASM code body, returning the byte offset
/// where the instruction expression stream begins.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Ok(expr_start) => expr_start <= body_bytes@.len(),
            Err(_) => true,
        }
))]
pub fn skip_code_body_locals_prefix(body_bytes: &[u8]) -> Result<usize, WasmInterpError> {
    let (decl_cnt, mut pos) = decode_uleb128_u32_core(body_bytes, 0)?;
    let mut di: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pos <= body_bytes@.len(),
            di <= decl_cnt,
        decreases decl_cnt - di,
    ))]
    while di < decl_cnt {
        let (_run_cnt, p1) = decode_uleb128_u32_core(body_bytes, pos)?;
        if p1 >= body_bytes.len() {
            return Err(WasmInterpError::Truncated);
        }
        let _vt = decode_valtype_byte(body_bytes[p1])?;
        pos = p1 + 1;
        di = di + 1;
    }
    Ok(pos)
}

// ============================================================================
// 5. Bounded-Fuel Deterministic WebAssembly 1.0 Interpreter Core
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        sp <= stack@.len(),
    ensures
        match res {
            Ok((_v, new_sp)) => new_sp < sp && new_sp < stack@.len(),
            Err(_) => true,
        }
))]
fn pop_i32(stack: &[WasmCoreVal], sp: usize) -> Result<(u32, usize), WasmInterpError> {
    if sp == 0 {
        return Err(WasmInterpError::StackUnderflow);
    }
    let next_sp = sp - 1;
    match stack[next_sp] {
        WasmCoreVal::I32(v) => Ok((v, next_sp)),
        WasmCoreVal::I64(_) => Err(WasmInterpError::TypeMismatch),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        sp <= stack@.len(),
    ensures
        match res {
            Ok((_v, new_sp)) => new_sp < sp && new_sp < stack@.len(),
            Err(_) => true,
        }
))]
fn pop_i64(stack: &[WasmCoreVal], sp: usize) -> Result<(u64, usize), WasmInterpError> {
    if sp == 0 {
        return Err(WasmInterpError::StackUnderflow);
    }
    let next_sp = sp - 1;
    match stack[next_sp] {
        WasmCoreVal::I64(v) => Ok((v, next_sp)),
        WasmCoreVal::I32(_) => Err(WasmInterpError::TypeMismatch),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        sp <= stack@.len(),
    ensures
        final(stack)@.len() == old(stack)@.len(),
        match res {
            Ok(new_sp) => new_sp == sp + 1 && new_sp <= final(stack)@.len(),
            Err(_) => true,
        }
))]
fn push_val(
    stack: &mut [WasmCoreVal],
    sp: usize,
    val: WasmCoreVal,
) -> Result<usize, WasmInterpError> {
    if sp >= stack.len() {
        return Err(WasmInterpError::StackOverflow);
    }
    stack[sp] = val;
    Ok(sp + 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.0 == (bt != WasmCoreBlockType::Empty),
))]
fn block_result_info(bt: WasmCoreBlockType) -> (bool, bool) {
    match bt {
        WasmCoreBlockType::Empty => (false, false),
        WasmCoreBlockType::I32 => (true, false),
        WasmCoreBlockType::I64 => (true, true),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> (
            (expect_i64 && match val { WasmCoreVal::I64(_) => true, WasmCoreVal::I32(_) => false })
            || (!expect_i64 && match val { WasmCoreVal::I32(_) => true, WasmCoreVal::I64(_) => false })
        ),
))]
fn val_matches_i64(val: WasmCoreVal, expect_i64: bool) -> bool {
    match val {
        WasmCoreVal::I64(_) => expect_i64,
        WasmCoreVal::I32(_) => !expect_i64,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res <==> match (a, b) {
            (WasmCoreVal::I32(_), WasmCoreVal::I32(_)) => true,
            (WasmCoreVal::I64(_), WasmCoreVal::I64(_)) => true,
            (WasmCoreVal::I32(_), WasmCoreVal::I64(_)) => false,
            (WasmCoreVal::I64(_), WasmCoreVal::I32(_)) => false,
        },
))]
fn same_val_type(a: WasmCoreVal, b: WasmCoreVal) -> bool {
    match (a, b) {
        (WasmCoreVal::I32(_), WasmCoreVal::I32(_)) => true,
        (WasmCoreVal::I64(_), WasmCoreVal::I64(_)) => true,
        (WasmCoreVal::I32(_), WasmCoreVal::I64(_))
        | (WasmCoreVal::I64(_), WasmCoreVal::I32(_)) => false,
    }
}

/// Execute decoded instructions `ops[..ops_len]` with pre-resolved jump table `targets[..ops_len]`
/// strictly within `fuel` steps and strictly within linear memory `mem[0..mem.len())`.
///
/// Proves:
/// - **Guaranteed Termination Within Fuel**: `steps_executed <= fuel`, `remaining_fuel + steps_executed == fuel`.
/// - **Memory Safety**: `mem.len()` is preserved and every load/store passes `checked_linear_mem_ea`.
/// - **Zero Host Escalation**: zero host callbacks, zero syscalls, zero `unsafe`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        ops_len > 0,
        ops_len <= ops@.len(),
        spec_targets_in_bounds(targets@, ops_len as int),
        num_locals <= locals@.len(),
        (mem_pages as int) * (WASM_CORE_PAGE_SIZE as int) == mem@.len(),
    ensures
        final(locals)@.len() == old(locals)@.len(),
        final(val_stack)@.len() == old(val_stack)@.len(),
        final(ctrl_stack)@.len() == old(ctrl_stack)@.len(),
        final(mem)@.len() == old(mem)@.len(),
        match res {
            Ok(out) => out.steps_executed <= fuel
                && out.fuel_remaining + out.steps_executed == fuel
                && (expect_i64_result ==> match out.result { WasmCoreVal::I64(_) => true, WasmCoreVal::I32(_) => false })
                && (!expect_i64_result ==> match out.result { WasmCoreVal::I32(_) => true, WasmCoreVal::I64(_) => false }),
            Err(_) => true,
        }
))]
pub fn exec_wasm_ops_bounded(
    ops: &[WasmCoreOp],
    targets: &[WasmCtrlTarget],
    ops_len: usize,
    locals: &mut [WasmCoreVal],
    num_locals: usize,
    val_stack: &mut [WasmCoreVal],
    ctrl_stack: &mut [WasmCtrlFrame],
    mem: &mut [u8],
    mem_pages: u32,
    fuel: u64,
    expect_i64_result: bool,
) -> Result<WasmExecOutcome, WasmInterpError> {
    let mut pc: usize = 0;
    let mut sp: usize = 0;
    let mut cp: usize = 0;
    let mut remaining_fuel: u64 = fuel;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ops_len > 0,
            ops_len <= ops@.len(),
            spec_targets_in_bounds(targets@, ops_len as int),
            num_locals <= locals@.len(),
            locals@.len() == old(locals)@.len(),
            val_stack@.len() == old(val_stack)@.len(),
            ctrl_stack@.len() == old(ctrl_stack)@.len(),
            mem@.len() == old(mem)@.len(),
            (mem_pages as int) * (WASM_CORE_PAGE_SIZE as int) == mem@.len(),
            pc <= ops_len,
            sp <= val_stack@.len(),
            cp <= ctrl_stack@.len(),
            remaining_fuel <= fuel,
            forall|k: int| 0 <= k < cp as int ==>
                (#[trigger] ctrl_stack@[k]).start_pc < ops_len
                    && ctrl_stack@[k].end_pc < ops_len
                    && ctrl_stack@[k].stack_height <= val_stack@.len(),
        decreases remaining_fuel,
    ))]
    while pc < ops_len {
        if remaining_fuel == 0u64 {
            return Err(WasmInterpError::OutOfFuel);
        }
        remaining_fuel = remaining_fuel - 1u64;

        let op = ops[pc];
        match op {
            WasmCoreOp::Unreachable => return Err(WasmInterpError::UnreachableTrap),
            WasmCoreOp::Nop => {
                pc = pc + 1;
            }
            WasmCoreOp::Block(bt) => {
                if cp >= ctrl_stack.len() {
                    return Err(WasmInterpError::ControlDepthExceeded);
                }
                let (has_result, result_is_i64) = block_result_info(bt);
                let end_pc = targets[pc].end_pc;
                ctrl_stack[cp] = WasmCtrlFrame {
                    kind: WasmCtrlKind::Block,
                    start_pc: pc,
                    end_pc,
                    stack_height: sp,
                    has_result,
                    result_is_i64,
                };
                cp = cp + 1;
                pc = pc + 1;
            }
            WasmCoreOp::Loop(bt) => {
                if cp >= ctrl_stack.len() {
                    return Err(WasmInterpError::ControlDepthExceeded);
                }
                let (has_result, result_is_i64) = block_result_info(bt);
                let end_pc = targets[pc].end_pc;
                ctrl_stack[cp] = WasmCtrlFrame {
                    kind: WasmCtrlKind::Loop,
                    start_pc: pc,
                    end_pc,
                    stack_height: sp,
                    has_result,
                    result_is_i64,
                };
                cp = cp + 1;
                pc = pc + 1;
            }
            WasmCoreOp::If(bt) => {
                let (cond, sp1) = pop_i32(val_stack, sp)?;
                sp = sp1;
                let (has_result, result_is_i64) = block_result_info(bt);
                let tgt = targets[pc];
                if cond != 0u32 {
                    if cp >= ctrl_stack.len() {
                        return Err(WasmInterpError::ControlDepthExceeded);
                    }
                    ctrl_stack[cp] = WasmCtrlFrame {
                        kind: WasmCtrlKind::If,
                        start_pc: pc,
                        end_pc: tgt.end_pc,
                        stack_height: sp,
                        has_result,
                        result_is_i64,
                    };
                    cp = cp + 1;
                    pc = pc + 1;
                } else if tgt.has_else {
                    if cp >= ctrl_stack.len() {
                        return Err(WasmInterpError::ControlDepthExceeded);
                    }
                    ctrl_stack[cp] = WasmCtrlFrame {
                        kind: WasmCtrlKind::If,
                        start_pc: pc,
                        end_pc: tgt.end_pc,
                        stack_height: sp,
                        has_result,
                        result_is_i64,
                    };
                    cp = cp + 1;
                    pc = tgt.else_pc + 1;
                } else {
                    if has_result {
                        return Err(WasmInterpError::UnbalancedControlFlow);
                    }
                    pc = tgt.end_pc + 1;
                }
            }
            WasmCoreOp::Else => {
                if cp == 0 {
                    return Err(WasmInterpError::UnbalancedControlFlow);
                }
                let frame = ctrl_stack[cp - 1];
                if !matches!(frame.kind, WasmCtrlKind::If) {
                    return Err(WasmInterpError::UnbalancedControlFlow);
                }
                if frame.has_result {
                    if sp <= frame.stack_height || sp != frame.stack_height + 1 {
                        return Err(WasmInterpError::StackUnderflow);
                    }
                    if !val_matches_i64(val_stack[sp - 1], frame.result_is_i64) {
                        return Err(WasmInterpError::TypeMismatch);
                    }
                } else if sp != frame.stack_height {
                    return Err(WasmInterpError::StackUnderflow);
                }
                cp = cp - 1;
                pc = frame.end_pc + 1;
            }
            WasmCoreOp::End => {
                if cp == 0 {
                    // Function return at top-level `end`.
                    break;
                }
                let frame = ctrl_stack[cp - 1];
                if frame.has_result {
                    if sp <= frame.stack_height || sp != frame.stack_height + 1 {
                        return Err(WasmInterpError::StackUnderflow);
                    }
                    if !val_matches_i64(val_stack[sp - 1], frame.result_is_i64) {
                        return Err(WasmInterpError::TypeMismatch);
                    }
                } else if sp != frame.stack_height {
                    return Err(WasmInterpError::StackUnderflow);
                }
                cp = cp - 1;
                pc = pc + 1;
            }
            WasmCoreOp::Br(depth_u32) => {
                let depth = depth_u32 as usize;
                if depth == cp {
                    // Branch to function top-level = return.
                    break;
                }
                if depth > cp {
                    return Err(WasmInterpError::UnbalancedControlFlow);
                }
                let target_idx = cp - 1 - depth;
                let frame = ctrl_stack[target_idx];
                match frame.kind {
                    WasmCtrlKind::Loop => {
                        if sp < frame.stack_height {
                            return Err(WasmInterpError::StackUnderflow);
                        }
                        sp = frame.stack_height;
                        cp = target_idx + 1;
                        pc = frame.start_pc + 1;
                    }
                    WasmCtrlKind::Block | WasmCtrlKind::If => {
                        if frame.has_result {
                            if sp <= frame.stack_height || frame.stack_height >= val_stack.len() {
                                return Err(WasmInterpError::StackUnderflow);
                            }
                            let top_val = val_stack[sp - 1];
                            if !val_matches_i64(top_val, frame.result_is_i64) {
                                return Err(WasmInterpError::TypeMismatch);
                            }
                            sp = frame.stack_height;
                            val_stack[sp] = top_val;
                            sp = sp + 1;
                        } else {
                            if sp < frame.stack_height {
                                return Err(WasmInterpError::StackUnderflow);
                            }
                            sp = frame.stack_height;
                        }
                        cp = target_idx;
                        pc = frame.end_pc + 1;
                    }
                }
            }
            WasmCoreOp::BrIf(depth_u32) => {
                let (cond, sp1) = pop_i32(val_stack, sp)?;
                sp = sp1;
                if cond == 0u32 {
                    pc = pc + 1;
                } else {
                    let depth = depth_u32 as usize;
                    if depth == cp {
                        break;
                    }
                    if depth > cp {
                        return Err(WasmInterpError::UnbalancedControlFlow);
                    }
                    let target_idx = cp - 1 - depth;
                    let frame = ctrl_stack[target_idx];
                    match frame.kind {
                        WasmCtrlKind::Loop => {
                            if sp < frame.stack_height {
                                return Err(WasmInterpError::StackUnderflow);
                            }
                            sp = frame.stack_height;
                            cp = target_idx + 1;
                            pc = frame.start_pc + 1;
                        }
                        WasmCtrlKind::Block | WasmCtrlKind::If => {
                            if frame.has_result {
                                if sp <= frame.stack_height || frame.stack_height >= val_stack.len() {
                                    return Err(WasmInterpError::StackUnderflow);
                                }
                                let top_val = val_stack[sp - 1];
                                if !val_matches_i64(top_val, frame.result_is_i64) {
                                    return Err(WasmInterpError::TypeMismatch);
                                }
                                sp = frame.stack_height;
                                val_stack[sp] = top_val;
                                sp = sp + 1;
                            } else {
                                if sp < frame.stack_height {
                                    return Err(WasmInterpError::StackUnderflow);
                                }
                                sp = frame.stack_height;
                            }
                            cp = target_idx;
                            pc = frame.end_pc + 1;
                        }
                    }
                }
            }
            WasmCoreOp::Return => {
                break;
            }
            WasmCoreOp::Drop => {
                if sp == 0 {
                    return Err(WasmInterpError::StackUnderflow);
                }
                sp = sp - 1;
                pc = pc + 1;
            }
            WasmCoreOp::Select => {
                let (cond, sp1) = pop_i32(val_stack, sp)?;
                if sp1 < 2 {
                    return Err(WasmInterpError::StackUnderflow);
                }
                let v2 = val_stack[sp1 - 1];
                let v1 = val_stack[sp1 - 2];
                if !same_val_type(v1, v2) {
                    return Err(WasmInterpError::TypeMismatch);
                }
                let chosen = if cond != 0u32 { v1 } else { v2 };
                val_stack[sp1 - 2] = chosen;
                sp = sp1 - 1;
                pc = pc + 1;
            }
            WasmCoreOp::LocalGet(idx_u32) => {
                let idx = idx_u32 as usize;
                if idx >= num_locals {
                    return Err(WasmInterpError::LocalOutOfBounds);
                }
                sp = push_val(val_stack, sp, locals[idx])?;
                pc = pc + 1;
            }
            WasmCoreOp::LocalSet(idx_u32) => {
                let idx = idx_u32 as usize;
                if idx >= num_locals {
                    return Err(WasmInterpError::LocalOutOfBounds);
                }
                if sp == 0 {
                    return Err(WasmInterpError::StackUnderflow);
                }
                let v = val_stack[sp - 1];
                let same_ty = match (locals[idx], v) {
                    (WasmCoreVal::I32(_), WasmCoreVal::I32(_)) => true,
                    (WasmCoreVal::I64(_), WasmCoreVal::I64(_)) => true,
                    _ => false,
                };
                if !same_ty {
                    return Err(WasmInterpError::TypeMismatch);
                }
                locals[idx] = v;
                sp = sp - 1;
                pc = pc + 1;
            }
            WasmCoreOp::LocalTee(idx_u32) => {
                let idx = idx_u32 as usize;
                if idx >= num_locals {
                    return Err(WasmInterpError::LocalOutOfBounds);
                }
                if sp == 0 {
                    return Err(WasmInterpError::StackUnderflow);
                }
                let v = val_stack[sp - 1];
                let same_ty = match (locals[idx], v) {
                    (WasmCoreVal::I32(_), WasmCoreVal::I32(_)) => true,
                    (WasmCoreVal::I64(_), WasmCoreVal::I64(_)) => true,
                    _ => false,
                };
                if !same_ty {
                    return Err(WasmInterpError::TypeMismatch);
                }
                locals[idx] = v;
                pc = pc + 1;
            }
            WasmCoreOp::I32Load(off) => {
                let (addr, sp1) = pop_i32(val_stack, sp)?;
                let v = wasm_mem_load_u32(mem, addr, off)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I32(v))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Load(off) => {
                let (addr, sp1) = pop_i32(val_stack, sp)?;
                let v = wasm_mem_load_u64(mem, addr, off)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I64(v))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Load8U(off) => {
                let (addr, sp1) = pop_i32(val_stack, sp)?;
                let v = wasm_mem_load_u8(mem, addr, off)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I32(v as u32))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Load16U(off) => {
                let (addr, sp1) = pop_i32(val_stack, sp)?;
                let v = wasm_mem_load_u16(mem, addr, off)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I32(v as u32))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Load8U(off) => {
                let (addr, sp1) = pop_i32(val_stack, sp)?;
                let v = wasm_mem_load_u8(mem, addr, off)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I64(v as u64))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Load16U(off) => {
                let (addr, sp1) = pop_i32(val_stack, sp)?;
                let v = wasm_mem_load_u16(mem, addr, off)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I64(v as u64))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Load32U(off) => {
                let (addr, sp1) = pop_i32(val_stack, sp)?;
                let v = wasm_mem_load_u32(mem, addr, off)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I64(v as u64))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Store(off) => {
                let (v, sp1) = pop_i32(val_stack, sp)?;
                let (addr, sp2) = pop_i32(val_stack, sp1)?;
                wasm_mem_store_u32(mem, addr, off, v)?;
                sp = sp2;
                pc = pc + 1;
            }
            WasmCoreOp::I64Store(off) => {
                let (v, sp1) = pop_i64(val_stack, sp)?;
                let (addr, sp2) = pop_i32(val_stack, sp1)?;
                wasm_mem_store_u64(mem, addr, off, v)?;
                sp = sp2;
                pc = pc + 1;
            }
            WasmCoreOp::I32Store8(off) => {
                let (v, sp1) = pop_i32(val_stack, sp)?;
                let (addr, sp2) = pop_i32(val_stack, sp1)?;
                wasm_mem_store_u8(mem, addr, off, (v % 256u32) as u8)?;
                sp = sp2;
                pc = pc + 1;
            }
            WasmCoreOp::I32Store16(off) => {
                let (v, sp1) = pop_i32(val_stack, sp)?;
                let (addr, sp2) = pop_i32(val_stack, sp1)?;
                wasm_mem_store_u16(mem, addr, off, (v % 65536u32) as u16)?;
                sp = sp2;
                pc = pc + 1;
            }
            WasmCoreOp::I64Store8(off) => {
                let (v, sp1) = pop_i64(val_stack, sp)?;
                let (addr, sp2) = pop_i32(val_stack, sp1)?;
                wasm_mem_store_u8(mem, addr, off, (v % 256u64) as u8)?;
                sp = sp2;
                pc = pc + 1;
            }
            WasmCoreOp::I64Store16(off) => {
                let (v, sp1) = pop_i64(val_stack, sp)?;
                let (addr, sp2) = pop_i32(val_stack, sp1)?;
                wasm_mem_store_u16(mem, addr, off, (v % 65536u64) as u16)?;
                sp = sp2;
                pc = pc + 1;
            }
            WasmCoreOp::I64Store32(off) => {
                let (v, sp1) = pop_i64(val_stack, sp)?;
                let (addr, sp2) = pop_i32(val_stack, sp1)?;
                wasm_mem_store_u32(mem, addr, off, (v % 4_294_967_296u64) as u32)?;
                sp = sp2;
                pc = pc + 1;
            }
            WasmCoreOp::MemorySize => {
                sp = push_val(val_stack, sp, WasmCoreVal::I32(mem_pages))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Const(v) => {
                sp = push_val(val_stack, sp, WasmCoreVal::I32(v as u32))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Const(v) => {
                sp = push_val(val_stack, sp, WasmCoreVal::I64(v as u64))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Eqz => {
                let (a, sp1) = pop_i32(val_stack, sp)?;
                let r = if a == 0u32 { 1u32 } else { 0u32 };
                sp = push_val(val_stack, sp1, WasmCoreVal::I32(r))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Eq => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a == b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Ne => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a != b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32LtS => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if (a as i32) < (b as i32) { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32LtU => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a < b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32GtS => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if (a as i32) > (b as i32) { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32GtU => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a > b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32LeS => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if (a as i32) <= (b as i32) { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32LeU => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a <= b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32GeS => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if (a as i32) >= (b as i32) { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32GeU => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a >= b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Eqz => {
                let (a, sp1) = pop_i64(val_stack, sp)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I32(if a == 0u64 { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Eq => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a == b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Ne => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a != b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64LtS => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if (a as i64) < (b as i64) { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64LtU => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a < b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64GtS => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if (a as i64) > (b as i64) { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64GtU => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a > b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64LeS => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if (a as i64) <= (b as i64) { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64LeU => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a <= b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64GeS => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if (a as i64) >= (b as i64) { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64GeU => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(if a >= b { 1u32 } else { 0u32 }))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Add => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(a.wrapping_add(b)))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Sub => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(a.wrapping_sub(b)))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Mul => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(a.wrapping_mul(b)))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32And => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(a & b))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Or => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(a | b))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Xor => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(a ^ b))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32Shl => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                let sh = b % 32u32;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(a << sh))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32ShrS => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                let sh = b % 32u32;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(((a as i32) >> sh) as u32))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32ShrU => {
                let (b, sp1) = pop_i32(val_stack, sp)?;
                let (a, sp2) = pop_i32(val_stack, sp1)?;
                let sh = b % 32u32;
                sp = push_val(val_stack, sp2, WasmCoreVal::I32(a >> sh))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Add => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a.wrapping_add(b)))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Sub => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a.wrapping_sub(b)))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Mul => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a.wrapping_mul(b)))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64DivS => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                let sa = a as i64;
                let sb = b as i64;
                if sb == 0i64 {
                    return Err(WasmInterpError::DivByZero);
                }
                if sa == i64::MIN && sb == -1i64 {
                    return Err(WasmInterpError::IntegerOverflow);
                }
                sp = push_val(val_stack, sp2, WasmCoreVal::I64((sa / sb) as u64))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64DivU => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                if b == 0u64 {
                    return Err(WasmInterpError::DivByZero);
                }
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a / b))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64RemS => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                let sa = a as i64;
                let sb = b as i64;
                if sb == 0i64 {
                    return Err(WasmInterpError::DivByZero);
                }
                let rem = if sa == i64::MIN && sb == -1i64 {
                    0i64
                } else {
                    sa % sb
                };
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(rem as u64))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64RemU => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                if b == 0u64 {
                    return Err(WasmInterpError::DivByZero);
                }
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a % b))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64And => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a & b))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Or => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a | b))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Xor => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a ^ b))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Shl => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                let sh = (b % 64u64) as u32;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a << sh))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64ShrS => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                let sh = (b % 64u64) as u32;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(((a as i64) >> sh) as u64))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64ShrU => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                let sh = (b % 64u64) as u32;
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(a >> sh))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Rotl => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                let sh = (b % 64u64) as u32;
                let r = if sh == 0u32 {
                    a
                } else {
                    (a << sh) | (a >> (64u32 - sh))
                };
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(r))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64Rotr => {
                let (b, sp1) = pop_i64(val_stack, sp)?;
                let (a, sp2) = pop_i64(val_stack, sp1)?;
                let sh = (b % 64u64) as u32;
                let r = if sh == 0u32 {
                    a
                } else {
                    (a >> sh) | (a << (64u32 - sh))
                };
                sp = push_val(val_stack, sp2, WasmCoreVal::I64(r))?;
                pc = pc + 1;
            }
            WasmCoreOp::I32WrapI64 => {
                let (a, sp1) = pop_i64(val_stack, sp)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I32((a % 4_294_967_296u64) as u32))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64ExtendI32S => {
                let (a, sp1) = pop_i32(val_stack, sp)?;
                let ext = ((a as i32) as i64) as u64;
                sp = push_val(val_stack, sp1, WasmCoreVal::I64(ext))?;
                pc = pc + 1;
            }
            WasmCoreOp::I64ExtendI32U => {
                let (a, sp1) = pop_i32(val_stack, sp)?;
                sp = push_val(val_stack, sp1, WasmCoreVal::I64(a as u64))?;
                pc = pc + 1;
            }
        }
    }

    let result = if expect_i64_result {
        let (v, _sp1) = pop_i64(val_stack, sp)?;
        WasmCoreVal::I64(v)
    } else {
        let (v, _sp1) = pop_i32(val_stack, sp)?;
        WasmCoreVal::I32(v)
    };

    Ok(WasmExecOutcome {
        result,
        steps_executed: fuel - remaining_fuel,
        fuel_remaining: remaining_fuel,
    })
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    fn run_expr(expr: &[u8], expect_i64: bool) -> Result<WasmExecOutcome, WasmInterpError> {
        let mut ops = [WasmCoreOp::Nop; 64];
        let mut targets = [WasmCtrlTarget {
            has_else: false,
            else_pc: 0,
            end_pc: 0,
        }; 64];
        let ops_len = decode_wasm_body_ops(expr, &mut ops, &mut targets)?;
        let mut locals = [WasmCoreVal::I32(0); 8];
        let mut val_stack = [WasmCoreVal::I32(0); 64];
        let mut ctrl_stack = [WasmCtrlFrame {
            kind: WasmCtrlKind::Block,
            start_pc: 0,
            end_pc: 0,
            stack_height: 0,
            has_result: false,
            result_is_i64: false,
        }; 16];
        let mut mem = [0u8; 0];
        exec_wasm_ops_bounded(
            &ops,
            &targets,
            ops_len,
            &mut locals,
            0,
            &mut val_stack,
            &mut ctrl_stack,
            &mut mem,
            0,
            1000,
            expect_i64,
        )
    }

    #[test]
    fn pass3_p1_wasm_rejects_stack_stealing_br_wrong_block_type_and_mixed_select() {
        // 1. Stack-stealing Br: i32.const 7; block (result i32); br 0; end; i32.add; end
        let stack_steal_br = [
            0x41, 0x07, // i32.const 7 (outside block -> stack_height = 1)
            0x02, 0x7f, // block (result i32)
            0x0c, 0x00, // br 0 (sp == 1 == frame.stack_height -> MUST fail!)
            0x0b,       // end block
            0x6a,       // i32.add
            0x0b,       // end func
        ];
        assert_eq!(run_expr(&stack_steal_br, false), Err(WasmInterpError::StackUnderflow));

        // 2. Wrong result type on Br: block (result i64); i32.const 1; br 0; end; end
        let bad_type_br = [
            0x02, 0x7e, // block (result i64)
            0x41, 0x01, // i32.const 1 (wrong type!)
            0x0c, 0x00, // br 0
            0x0b,       // end block
            0x0b,       // end func
        ];
        assert_eq!(run_expr(&bad_type_br, true), Err(WasmInterpError::TypeMismatch));

        // 3. Wrong result type on End: block (result i64); i32.const 1; end; end
        let bad_type_end = [
            0x02, 0x7e, // block (result i64)
            0x41, 0x01, // i32.const 1
            0x0b,       // end block
            0x0b,       // end func
        ];
        assert_eq!(run_expr(&bad_type_end, true), Err(WasmInterpError::TypeMismatch));

        // 4. Wrong result type on Else: i32.const 1; if (result i64); i32.const 2; else; i64.const 3; end; end
        let bad_type_else = [
            0x41, 0x01, // cond = 1
            0x04, 0x7e, // if (result i64)
            0x41, 0x02, // i32.const 2 (wrong type!)
            0x05,       // else
            0x42, 0x03, // i64.const 3
            0x0b,       // end if
            0x0b,       // end func
        ];
        assert_eq!(run_expr(&bad_type_else, true), Err(WasmInterpError::TypeMismatch));

        // 5. Mixed-type Select: i32.const 1; i64.const 2; i32.const 1; select; end
        let mixed_select = [
            0x41, 0x01, // i32.const 1
            0x42, 0x02, // i64.const 2
            0x41, 0x01, // cond = 1
            0x1b,       // select
            0x0b,       // end
        ];
        assert_eq!(run_expr(&mixed_select, false), Err(WasmInterpError::TypeMismatch));

        // 6. Bad align_log2 in decode_memarg_offset: i32.load align=3 (max is log2(4)=2)
        let bad_align_expr = [
            0x41, 0x00,       // i32.const 0
            0x28, 0x03, 0x00, // i32.load align=3 offset=0
            0x0b,             // end
        ];
        let mut ops = [WasmCoreOp::Nop; 16];
        let mut targets = [WasmCtrlTarget {
            has_else: false,
            else_pc: 0,
            end_pc: 0,
        }; 16];
        assert_eq!(
            decode_wasm_body_ops(&bad_align_expr, &mut ops, &mut targets),
            Err(WasmInterpError::InvalidMemArg)
        );
    }

    #[test]
    fn pass3_p1_wasm_module_rejects_bad_utf8_dup_exports_and_undeclared_mem_ops() {
        // 1. Invalid UTF-8 in Section 7 export name ([0xff, 0xfe]) -> InvalidUtf8
        let bad_utf8_mod: &[u8] = &[
            0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // header
            0x01, 0x04, 0x01, 0x60, 0x00, 0x00, // type 0: () -> ()
            0x03, 0x02, 0x01, 0x00, // func 0: type 0
            0x07, 0x06, 0x01, 0x02, 0xff, 0xfe, 0x00, 0x00, // export invalid UTF-8
            0x0a, 0x04, 0x01, 0x02, 0x00, 0x0b, // code 0: 0 locals, end
        ];
        assert_eq!(
            validate_wasm_module_core(bad_utf8_mod, WasmImportAllowlistPolicy::DenyAll),
            Err(WasmInterpError::InvalidUtf8)
        );

        // 2. Duplicate export name "f" in Section 7 -> DuplicateExport
        let dup_export_mod: &[u8] = &[
            0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
            0x01, 0x04, 0x01, 0x60, 0x00, 0x00,
            0x03, 0x02, 0x01, 0x00,
            0x07, 0x09, 0x02,
            0x01, b'f', 0x00, 0x00,
            0x01, b'f', 0x00, 0x00,
            0x0a, 0x04, 0x01, 0x02, 0x00, 0x0b,
        ];
        assert_eq!(
            validate_wasm_module_core(dup_export_mod, WasmImportAllowlistPolicy::DenyAll),
            Err(WasmInterpError::DuplicateExport)
        );

        // 3. Memory op (memory.size = 0x3f 0x00) with zero memories declared -> NoMemoryDeclared
        let no_mem_mod: &[u8] = &[
            0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
            0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f, // () -> i32
            0x03, 0x02, 0x01, 0x00,
            0x0a, 0x06, 0x01, 0x04, 0x00, 0x3f, 0x00, 0x0b, // memory.size; end
        ];
        assert_eq!(
            validate_wasm_module_core(no_mem_mod, WasmImportAllowlistPolicy::DenyAll),
            Err(WasmInterpError::NoMemoryDeclared)
        );

        // 4. Positive control: same module WITH Section 5 memory (min=1) passes validation!
        let with_mem_mod: &[u8] = &[
            0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
            0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f,
            0x03, 0x02, 0x01, 0x00,
            0x05, 0x03, 0x01, 0x00, 0x01, // memory min=1
            0x0a, 0x06, 0x01, 0x04, 0x00, 0x3f, 0x00, 0x0b,
        ];
        assert!(validate_wasm_module_core(with_mem_mod, WasmImportAllowlistPolicy::DenyAll).is_ok());
    }
}
