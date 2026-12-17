#![forbid(unsafe_code)]
//! Typed WebAssembly 1.0 (`wasm32`) Module Lowerer & Validator (`noble-lower::wasm_emit`).
//!
//! Migrates `.nssa -> .wasm` lowering into the Rust pipeline (`T2_PORTABLE_BYTECODE`) with:
//! - Zero `unsafe`, zero `#[allow(...)]`, and zero raw ad-hoc opcode/section encoding sites;
//! - Canonical 5th-byte-bounded ULEB128 (`<= 0x0f`, rejecting 33-bit overflow fail-closed)
//!   and canonical SLEB128 (`i32`/`i64`) matching `NobleCoreWasmModuleSem.lean`;
//! - Strictly ascending WebAssembly 1.0 sections: Type (`1`), Import (`2`), Function (`3`),
//!   Memory (`5`, bounded `min <= max <= 65536` pages = 4 GiB), Export (`7`), Code (`10`);
//! - Explicit guarded `i32.wrap_i64` (`0xA7`) enforcement rejecting unguarded 64->32 index
//!   truncation/aliasing across `2^32` plus pre-wrap linear-memory bounds checks;
//! - Full `StoreWorld` `.nssa -> .wasm` lowering (`Nop`, `SetConst`, `Copy`, all 14 `ScalarBinOp`s,
//!   LE/BE `Load`/`Store` across `u8`/`u16`/`u32`/`u64`, `IfNz`, nested `ForLoop`, and `BreakIf`);
//! - Honest `T2_PORTABLE_BYTECODE` + `HostWasmJitOutsideLeanTcb` metadata stamped on every
//!   emitted artifact (never fabricating `independent_kernel_verified: true`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use noble_ssa::identity::VerificationTier;
use noble_ssa::nssa_call_ir::{CalleeRegistry, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, MemRegionClass, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};
use serde::Serialize;

/// Standard WebAssembly 1.0 binary magic (`\0asm`).
pub const WASM_MAGIC: [u8; 4] = [0x00, 0x61, 0x73, 0x6d];

/// Standard WebAssembly 1.0 binary version (`1`).
pub const WASM_VERSION: [u8; 4] = [0x01, 0x00, 0x00, 0x00];

/// WebAssembly 1.0 linear-memory page size (64 KiB).
pub const WASM_PAGE_SIZE_BYTES: u64 = 65_536;

/// WebAssembly 1.0 `wasm32` linear-memory page ceiling (`65536` pages = 4 GiB).
pub const WASM_MAX_PAGES: u32 = 65_536;

/// Maximum permitted 5th byte of a canonical 32-bit unsigned LEB128 integer (`<= 0x0f`).
pub const WASM_ULEB128_U32_MAX_FIFTH_BYTE: u8 = 0x0f;

/// Canonical domain tag for BLAKE3 digests of emitted `.wasm` module artifacts.
pub const WASM_MODULE_ARTIFACT_DOMAIN: &str = "noble-wasm-module-artifact/v1";

/// Maximum permitted function body nesting depth during binary decoding.
const MAX_WASM_DECODE_DEPTH: usize = 256;

/// Structured fail-closed error returned by the typed WASM lowerer, builder, and validator.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WasmEmitError {
    pub code: &'static str,
    pub message: String,
}

impl WasmEmitError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for WasmEmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for WasmEmitError {}

// ============================================================================
// Canonical LEB128 Encoding & Strict Decoding (5th-byte <= 0x0f Enforced)
// ============================================================================

/// Encode an unsigned 32-bit integer in canonical WebAssembly ULEB128 (1..=5 bytes;
/// when 5 bytes are emitted, the 5th byte is strictly `<= 0x0f`).
pub fn encode_uleb128_u32(mut value: u32, out: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
            out.push(byte);
        } else {
            out.push(byte);
            break;
        }
    }
}

/// Strictly decode a WebAssembly 1.0 32-bit ULEB128 integer, returning `(value, bytes_consumed)`.
///
/// Rejects truncated streams (`E_WASM_TRUNCATED`), sequences longer than 5 bytes, and any
/// 5th byte `> 0x0f` (`>= 0x10`) fail-closed with `E_WASM_ULEB128_OVERFLOW` — matching
/// `NobleCoreWasmModuleSem.decodeUleb128_fifth_byte_overflow_rejected`.
pub fn decode_uleb128_u32(bytes: &[u8]) -> Result<(u32, usize), WasmEmitError> {
    let mut acc: u32 = 0;
    let mut shift: u32 = 0;
    for (idx, &b) in bytes.iter().enumerate() {
        if idx == 4 {
            if (b & 0x80) != 0 || b > WASM_ULEB128_U32_MAX_FIFTH_BYTE {
                return Err(WasmEmitError::new(
                    "E_WASM_ULEB128_OVERFLOW",
                    format!(
                        "5th ULEB128 byte 0x{b:02x} exceeds canonical u32 limit 0x{:02x}",
                        WASM_ULEB128_U32_MAX_FIFTH_BYTE
                    ),
                ));
            }
            acc |= u32::from(b & 0x0f) << 28;
            return Ok((acc, 5));
        }
        let low = u32::from(b & 0x7f);
        acc |= low << shift;
        if (b & 0x80) == 0 {
            return Ok((acc, idx + 1));
        }
        shift += 7;
    }
    Err(WasmEmitError::new(
        "E_WASM_TRUNCATED",
        "unexpected EOF while decoding ULEB128 u32",
    ))
}

/// Encode a signed 32-bit integer in canonical WebAssembly SLEB128 (1..=5 bytes).
pub fn encode_sleb128_i32(mut value: i32, out: &mut Vec<u8>) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        let sign_bit = (byte & 0x40) != 0;
        if (value == 0 && !sign_bit) || (value == -1 && sign_bit) {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}

/// Strictly decode a WebAssembly 1.0 signed 32-bit SLEB128 integer.
pub fn decode_sleb128_i32(bytes: &[u8]) -> Result<(i32, usize), WasmEmitError> {
    let mut acc: u32 = 0;
    let mut shift: u32 = 0;
    for (idx, &b) in bytes.iter().enumerate() {
        let low = u32::from(b & 0x7f);
        if idx == 4 {
            if (b & 0x80) != 0 {
                return Err(WasmEmitError::new(
                    "E_WASM_SLEB128_OVERFLOW",
                    "SLEB128 i32 exceeds 5 bytes",
                ));
            }
            let sign_bits = b & 0x78;
            if sign_bits != 0x00 && sign_bits != 0x78 {
                return Err(WasmEmitError::new(
                    "E_WASM_SLEB128_OVERFLOW",
                    format!("5th SLEB128 i32 byte 0x{b:02x} has invalid sign-extension bits"),
                ));
            }
            acc |= (low & 0x0f) << 28;
            return Ok((acc as i32, 5));
        }
        acc |= low << shift;
        shift += 7;
        if (b & 0x80) == 0 {
            if shift < 32 && (b & 0x40) != 0 {
                acc |= !0u32 << shift;
            }
            return Ok((acc as i32, idx + 1));
        }
    }
    Err(WasmEmitError::new(
        "E_WASM_TRUNCATED",
        "unexpected EOF while decoding SLEB128 i32",
    ))
}

/// Encode a signed 64-bit integer in canonical WebAssembly SLEB128 (1..=10 bytes).
pub fn encode_sleb128_i64(mut value: i64, out: &mut Vec<u8>) {
    loop {
        let byte = (value & 0x7f) as u8;
        value >>= 7;
        let sign_bit = (byte & 0x40) != 0;
        if (value == 0 && !sign_bit) || (value == -1 && sign_bit) {
            out.push(byte);
            break;
        }
        out.push(byte | 0x80);
    }
}

/// Strictly decode a WebAssembly 1.0 signed 64-bit SLEB128 integer (matching
/// `NobleCoreWasmModuleSem.decodeSleb128_i64`).
pub fn decode_sleb128_i64(bytes: &[u8]) -> Result<(i64, usize), WasmEmitError> {
    let mut acc: u64 = 0;
    let mut shift: u32 = 0;
    for (idx, &b) in bytes.iter().enumerate() {
        let low = u64::from(b & 0x7f);
        if idx == 9 {
            if (b & 0x80) != 0 {
                return Err(WasmEmitError::new(
                    "E_WASM_SLEB128_OVERFLOW",
                    "SLEB128 i64 exceeds 10 bytes",
                ));
            }
            let sign_bits = b & 0x7e;
            if sign_bits != 0x00 && sign_bits != 0x7e {
                return Err(WasmEmitError::new(
                    "E_WASM_SLEB128_OVERFLOW",
                    format!("10th SLEB128 i64 byte 0x{b:02x} has invalid sign-extension bits"),
                ));
            }
            acc |= (low & 0x01) << 63;
            return Ok((acc as i64, 10));
        }
        acc |= low << shift;
        shift += 7;
        if (b & 0x80) == 0 {
            if shift < 64 && (b & 0x40) != 0 {
                acc |= !0u64 << shift;
            }
            return Ok((acc as i64, idx + 1));
        }
    }
    Err(WasmEmitError::new(
        "E_WASM_TRUNCATED",
        "unexpected EOF while decoding SLEB128 i64",
    ))
}

fn encode_utf8_name(name: &str, out: &mut Vec<u8>) -> Result<(), WasmEmitError> {
    let raw = name.as_bytes();
    let len = u32::try_from(raw.len()).map_err(|_| {
        WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "UTF-8 name length exceeds u32")
    })?;
    encode_uleb128_u32(len, out);
    out.extend_from_slice(raw);
    Ok(())
}

fn decode_utf8_name(bytes: &[u8]) -> Result<(String, usize), WasmEmitError> {
    let (len_u32, consumed) = decode_uleb128_u32(bytes)?;
    let len = usize::try_from(len_u32).map_err(|_| {
        WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "name length overflows usize")
    })?;
    let end = consumed
        .checked_add(len)
        .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "name length overflow"))?;
    let slice = bytes
        .get(consumed..end)
        .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated UTF-8 name"))?;
    let text = std::str::from_utf8(slice)
        .map_err(|e| WasmEmitError::new("E_WASM_INVALID_UTF8", format!("invalid UTF-8: {e}")))?;
    Ok((text.to_string(), end))
}

// ============================================================================
// Typed WebAssembly 1.0 AST & Module Types
// ============================================================================

/// WebAssembly 1.0 section IDs supported by Noble's canonical module subset.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum WasmSectionId {
    Type = 1,
    Import = 2,
    Function = 3,
    Memory = 5,
    Export = 7,
    Code = 10,
}

impl WasmSectionId {
    pub const fn as_u8(self) -> u8 {
        self as u8
    }

    pub fn from_u8(byte: u8) -> Result<Self, WasmEmitError> {
        match byte {
            1 => Ok(Self::Type),
            2 => Ok(Self::Import),
            3 => Ok(Self::Function),
            5 => Ok(Self::Memory),
            7 => Ok(Self::Export),
            10 => Ok(Self::Code),
            other => Err(WasmEmitError::new(
                "E_WASM_UNKNOWN_SECTION",
                format!("unsupported WebAssembly section id {other}"),
            )),
        }
    }
}

/// WebAssembly 1.0 integer value types (`i32 = 0x7f`, `i64 = 0x7e`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum WasmValType {
    I32,
    I64,
}

impl WasmValType {
    pub const fn encode_byte(self) -> u8 {
        match self {
            Self::I32 => 0x7f,
            Self::I64 => 0x7e,
        }
    }

    pub fn decode_byte(byte: u8) -> Result<Self, WasmEmitError> {
        match byte {
            0x7f => Ok(Self::I32),
            0x7e => Ok(Self::I64),
            other => Err(WasmEmitError::new(
                "E_WASM_INVALID_OPCODE",
                format!("unsupported WASM valtype byte 0x{other:02x}"),
            )),
        }
    }
}

/// WebAssembly 1.0 structured control-flow block type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmBlockType {
    Empty,
    Val(WasmValType),
}

impl WasmBlockType {
    pub const fn encode_byte(self) -> u8 {
        match self {
            Self::Empty => 0x40,
            Self::Val(vt) => vt.encode_byte(),
        }
    }

    pub fn decode_byte(byte: u8) -> Result<Self, WasmEmitError> {
        match byte {
            0x40 => Ok(Self::Empty),
            0x7f => Ok(Self::Val(WasmValType::I32)),
            0x7e => Ok(Self::Val(WasmValType::I64)),
            other => Err(WasmEmitError::new(
                "E_WASM_INVALID_OPCODE",
                format!("unsupported WASM blocktype byte 0x{other:02x}"),
            )),
        }
    }
}

/// WebAssembly 1.0 memory immediate (`align_log2`, `offset`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WasmMemArg {
    pub align_log2: u32,
    pub offset: u32,
}

impl WasmMemArg {
    pub const fn unaligned(offset: u32) -> Self {
        Self {
            align_log2: 0,
            offset,
        }
    }

    fn encode(self, out: &mut Vec<u8>) {
        let Self { align_log2, offset } = self;
        encode_uleb128_u32(align_log2, out);
        encode_uleb128_u32(offset, out);
    }

    fn decode(bytes: &[u8]) -> Result<(Self, usize), WasmEmitError> {
        let (align_log2, c1) = decode_uleb128_u32(bytes)?;
        let rest = bytes
            .get(c1..)
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated memarg"))?;
        let (offset, c2) = decode_uleb128_u32(rest)?;
        Ok((Self { align_log2, offset }, c1 + c2))
    }
}

/// Validated WebAssembly 1.0 linear-memory limits (`min_pages <= max_pages <= 65536`).
///
/// Private fields + validated constructor make out-of-range page counts unrepresentable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize)]
pub struct WasmMemLimits {
    min_pages: u32,
    max_pages: Option<u32>,
}

impl WasmMemLimits {
    /// Construct validated linear-memory limits enforcing `min_pages <= 65536` and
    /// `min_pages <= max_pages <= 65536` (4 GiB `wasm32` ceiling).
    pub fn new(min_pages: u32, max_pages: Option<u32>) -> Result<Self, WasmEmitError> {
        if min_pages > WASM_MAX_PAGES {
            return Err(WasmEmitError::new(
                "E_WASM_MEMORY_PAGES_EXCEEDED",
                format!(
                    "memory min_pages {min_pages} exceeds WASM 1.0 4 GiB ceiling {WASM_MAX_PAGES}"
                ),
            ));
        }
        if let Some(mx) = max_pages {
            if mx > WASM_MAX_PAGES {
                return Err(WasmEmitError::new(
                    "E_WASM_MEMORY_PAGES_EXCEEDED",
                    format!(
                        "memory max_pages {mx} exceeds WASM 1.0 4 GiB ceiling {WASM_MAX_PAGES}"
                    ),
                ));
            }
            if min_pages > mx {
                return Err(WasmEmitError::new(
                    "E_WASM_INVALID_MEMORY_LIMITS",
                    format!("memory min_pages {min_pages} exceeds max_pages {mx}"),
                ));
            }
        }
        Ok(Self {
            min_pages,
            max_pages,
        })
    }

    pub const fn min_pages(self) -> u32 {
        self.min_pages
    }

    pub const fn max_pages(self) -> Option<u32> {
        self.max_pages
    }

    pub const fn min_bytes(self) -> u64 {
        (self.min_pages as u64) * WASM_PAGE_SIZE_BYTES
    }

    fn encode(self, out: &mut Vec<u8>) {
        let Self {
            min_pages,
            max_pages,
        } = self;
        match max_pages {
            None => {
                out.push(0x00);
                encode_uleb128_u32(min_pages, out);
            }
            Some(mx) => {
                out.push(0x01);
                encode_uleb128_u32(min_pages, out);
                encode_uleb128_u32(mx, out);
            }
        }
    }

    fn decode(bytes: &[u8]) -> Result<(Self, usize), WasmEmitError> {
        let &flag = bytes
            .first()
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated memory limits"))?;
        let rest = &bytes[1..];
        match flag {
            0x00 => {
                let (min_pages, c1) = decode_uleb128_u32(rest)?;
                let lim = Self::new(min_pages, None)?;
                Ok((lim, 1 + c1))
            }
            0x01 => {
                let (min_pages, c1) = decode_uleb128_u32(rest)?;
                let rest2 = rest.get(c1..).ok_or_else(|| {
                    WasmEmitError::new("E_WASM_TRUNCATED", "truncated memory max_pages")
                })?;
                let (max_pages, c2) = decode_uleb128_u32(rest2)?;
                let lim = Self::new(min_pages, Some(max_pages))?;
                Ok((lim, 1 + c1 + c2))
            }
            other => Err(WasmEmitError::new(
                "E_WASM_INVALID_MEMORY_LIMITS",
                format!("invalid WASM memory limits flag 0x{other:02x}"),
            )),
        }
    }
}

/// WebAssembly 1.0 function type (`0x60 vec(params) vec(results)`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WasmFuncType {
    pub params: Vec<WasmValType>,
    pub results: Vec<WasmValType>,
}

impl WasmFuncType {
    fn encode(&self, out: &mut Vec<u8>) -> Result<(), WasmEmitError> {
        let Self { params, results } = self;
        out.push(0x60);
        let p_len = u32::try_from(params.len()).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "param count exceeds u32")
        })?;
        encode_uleb128_u32(p_len, out);
        for &p in params {
            out.push(p.encode_byte());
        }
        let r_len = u32::try_from(results.len()).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "result count exceeds u32")
        })?;
        encode_uleb128_u32(r_len, out);
        for &r in results {
            out.push(r.encode_byte());
        }
        Ok(())
    }

    fn decode(bytes: &[u8]) -> Result<(Self, usize), WasmEmitError> {
        let &tag = bytes
            .first()
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated functype"))?;
        if tag != 0x60 {
            return Err(WasmEmitError::new(
                "E_WASM_INVALID_OPCODE",
                format!("expected functype tag 0x60, got 0x{tag:02x}"),
            ));
        }
        let mut pos = 1usize;
        let (p_cnt, c1) = decode_uleb128_u32(&bytes[pos..])?;
        pos += c1;
        let p_len = usize::try_from(p_cnt).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "param count overflows usize")
        })?;
        let mut params = Vec::with_capacity(p_len.min(1024));
        for _ in 0..p_len {
            let &b = bytes.get(pos).ok_or_else(|| {
                WasmEmitError::new("E_WASM_TRUNCATED", "truncated functype params")
            })?;
            params.push(WasmValType::decode_byte(b)?);
            pos += 1;
        }
        let (r_cnt, c2) = decode_uleb128_u32(&bytes[pos..])?;
        pos += c2;
        let r_len = usize::try_from(r_cnt).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "result count overflows usize")
        })?;
        let mut results = Vec::with_capacity(r_len.min(1024));
        for _ in 0..r_len {
            let &b = bytes.get(pos).ok_or_else(|| {
                WasmEmitError::new("E_WASM_TRUNCATED", "truncated functype results")
            })?;
            results.push(WasmValType::decode_byte(b)?);
            pos += 1;
        }
        Ok((Self { params, results }, pos))
    }
}

/// Kind of WebAssembly import entry (`Func` or `Memory`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum WasmImportKind {
    Func,
    Memory,
}

/// Descriptor for a WebAssembly Section 2 import entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmImportDesc {
    Func { type_idx: u32 },
    Memory(WasmMemLimits),
}

impl WasmImportDesc {
    pub const fn kind(self) -> WasmImportKind {
        match self {
            Self::Func { type_idx: _ } => WasmImportKind::Func,
            Self::Memory(_) => WasmImportKind::Memory,
        }
    }

    fn encode(self, out: &mut Vec<u8>) {
        match self {
            Self::Func { type_idx } => {
                out.push(0x00);
                encode_uleb128_u32(type_idx, out);
            }
            Self::Memory(limits) => {
                out.push(0x02);
                limits.encode(out);
            }
        }
    }

    fn decode(bytes: &[u8]) -> Result<(Self, usize), WasmEmitError> {
        let &kind = bytes
            .first()
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated import desc"))?;
        let rest = &bytes[1..];
        match kind {
            0x00 => {
                let (type_idx, c1) = decode_uleb128_u32(rest)?;
                Ok((Self::Func { type_idx }, 1 + c1))
            }
            0x02 => {
                let (limits, c1) = WasmMemLimits::decode(rest)?;
                Ok((Self::Memory(limits), 1 + c1))
            }
            other => Err(WasmEmitError::new(
                "E_WASM_INVALID_OPCODE",
                format!("unsupported WASM import kind 0x{other:02x}"),
            )),
        }
    }
}

/// WebAssembly Section 2 import entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WasmImportEntry {
    pub module: String,
    pub field: String,
    pub desc: WasmImportDesc,
}

impl WasmImportEntry {
    fn encode(&self, out: &mut Vec<u8>) -> Result<(), WasmEmitError> {
        let Self {
            module,
            field,
            desc,
        } = self;
        encode_utf8_name(module, out)?;
        encode_utf8_name(field, out)?;
        desc.encode(out);
        Ok(())
    }

    fn decode(bytes: &[u8]) -> Result<(Self, usize), WasmEmitError> {
        let (module, c1) = decode_utf8_name(bytes)?;
        let (field, c2) = decode_utf8_name(&bytes[c1..])?;
        let (desc, c3) = WasmImportDesc::decode(&bytes[c1 + c2..])?;
        Ok((
            Self {
                module,
                field,
                desc,
            },
            c1 + c2 + c3,
        ))
    }
}

/// Closed capability allowlist gating which Section 2 imports a module may declare.
///
/// Any import not explicitly listed in `allowed` is rejected fail-closed with
/// `E_WASM_UNDECLARED_IMPORT`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmImportPolicy {
    allowed: BTreeSet<(String, String, WasmImportKind)>,
}

impl WasmImportPolicy {
    /// Reject ALL imports (pure self-contained module with its own defined memory).
    pub fn deny_all() -> Self {
        Self {
            allowed: BTreeSet::new(),
        }
    }

    /// Permit ONLY the canonical `env.memory` linear-memory import (matching `nssa-to-wasm.mjs`).
    pub fn env_memory_only() -> Self {
        let mut policy = Self::deny_all();
        policy.allow("env", "memory", WasmImportKind::Memory);
        policy
    }

    /// Add one explicitly authorized `(module, field, kind)` import capability.
    pub fn allow(
        &mut self,
        module: impl Into<String>,
        field: impl Into<String>,
        kind: WasmImportKind,
    ) {
        self.allowed.insert((module.into(), field.into(), kind));
    }

    /// Fail closed if `entry` is not explicitly allowed by this policy.
    pub fn check_import(&self, entry: &WasmImportEntry) -> Result<(), WasmEmitError> {
        let WasmImportEntry {
            module,
            field,
            desc,
        } = entry;
        let key = (module.clone(), field.clone(), desc.kind());
        if !self.allowed.contains(&key) {
            return Err(WasmEmitError::new(
                "E_WASM_UNDECLARED_IMPORT",
                format!(
                    "import `{module}.{field}` ({:?}) is not permitted by WasmImportPolicy",
                    desc.kind()
                ),
            ));
        }
        Ok(())
    }
}

/// WebAssembly Section 7 export kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmExportKind {
    Func,
    Memory,
}

impl WasmExportKind {
    pub const fn encode_byte(self) -> u8 {
        match self {
            Self::Func => 0x00,
            Self::Memory => 0x02,
        }
    }

    pub fn decode_byte(byte: u8) -> Result<Self, WasmEmitError> {
        match byte {
            0x00 => Ok(Self::Func),
            0x02 => Ok(Self::Memory),
            other => Err(WasmEmitError::new(
                "E_WASM_INVALID_OPCODE",
                format!("unsupported WASM export kind 0x{other:02x}"),
            )),
        }
    }
}

/// WebAssembly Section 7 export entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct WasmExport {
    pub name: String,
    pub kind: WasmExportKind,
    pub index: u32,
}

impl WasmExport {
    fn encode(&self, out: &mut Vec<u8>) -> Result<(), WasmEmitError> {
        let Self { name, kind, index } = self;
        encode_utf8_name(name, out)?;
        out.push(kind.encode_byte());
        encode_uleb128_u32(*index, out);
        Ok(())
    }

    fn decode(bytes: &[u8]) -> Result<(Self, usize), WasmEmitError> {
        let (name, c1) = decode_utf8_name(bytes)?;
        let &kind_byte = bytes
            .get(c1)
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated export kind"))?;
        let kind = WasmExportKind::decode_byte(kind_byte)?;
        let (index, c2) = decode_uleb128_u32(&bytes[c1 + 1..])?;
        Ok((Self { name, kind, index }, c1 + 1 + c2))
    }
}

/// Run-length local declaration (`count` locals of `val_type`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WasmLocalDecl {
    pub count: u32,
    pub val_type: WasmValType,
}

impl WasmLocalDecl {
    fn encode(self, out: &mut Vec<u8>) {
        let Self { count, val_type } = self;
        encode_uleb128_u32(count, out);
        out.push(val_type.encode_byte());
    }

    fn decode(bytes: &[u8]) -> Result<(Self, usize), WasmEmitError> {
        let (count, c1) = decode_uleb128_u32(bytes)?;
        let &vt_byte = bytes
            .get(c1)
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated local valtype"))?;
        let val_type = WasmValType::decode_byte(vt_byte)?;
        Ok((Self { count, val_type }, c1 + 1))
    }
}

// ============================================================================
// Typed WebAssembly 1.0 Instruction Enum (Zero Raw Encoding Sites)
// ============================================================================

/// Complete typed WebAssembly 1.0 instruction enum for Noble's `wasm32` lowerer.
///
/// Every instruction encodes and decodes exclusively through [`WasmInst::encode`] and
/// [`decode_insts`] — there are zero raw opcode byte pushes anywhere outside this enum.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WasmInst {
    // Control flow
    Unreachable,
    Nop,
    Block(WasmBlockType),
    Loop(WasmBlockType),
    If(WasmBlockType),
    Else,
    End,
    Br(u32),
    BrIf(u32),
    Return,
    Call(u32),
    // Parametric
    Drop,
    Select,
    // Locals
    LocalGet(u32),
    LocalSet(u32),
    LocalTee(u32),
    // Linear memory
    I32Load(WasmMemArg),
    I64Load(WasmMemArg),
    I32Load8U(WasmMemArg),
    I32Load16U(WasmMemArg),
    I64Load8U(WasmMemArg),
    I64Load16U(WasmMemArg),
    I64Load32U(WasmMemArg),
    I32Store(WasmMemArg),
    I64Store(WasmMemArg),
    I32Store8(WasmMemArg),
    I32Store16(WasmMemArg),
    I64Store8(WasmMemArg),
    I64Store16(WasmMemArg),
    I64Store32(WasmMemArg),
    MemorySize,
    // Constants
    I32Const(i32),
    I64Const(i64),
    // i32 comparisons & arithmetic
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
    I32Add,
    I32Sub,
    I32Mul,
    I32And,
    I32Or,
    I32Xor,
    I32Shl,
    I32ShrS,
    I32ShrU,
    // i64 comparisons & arithmetic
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
    // Width conversions (I32WrapI64 is strictly gated by check_guarded_i32_wrap_i64)
    I32WrapI64,
    I64ExtendI32S,
    I64ExtendI32U,
}

impl WasmInst {
    /// Encode a single typed WebAssembly 1.0 instruction into canonical binary bytes.
    pub fn encode(self, out: &mut Vec<u8>) {
        match self {
            Self::Unreachable => out.push(0x00),
            Self::Nop => out.push(0x01),
            Self::Block(bt) => {
                out.push(0x02);
                out.push(bt.encode_byte());
            }
            Self::Loop(bt) => {
                out.push(0x03);
                out.push(bt.encode_byte());
            }
            Self::If(bt) => {
                out.push(0x04);
                out.push(bt.encode_byte());
            }
            Self::Else => out.push(0x05),
            Self::End => out.push(0x0b),
            Self::Br(depth) => {
                out.push(0x0c);
                encode_uleb128_u32(depth, out);
            }
            Self::BrIf(depth) => {
                out.push(0x0d);
                encode_uleb128_u32(depth, out);
            }
            Self::Return => out.push(0x0f),
            Self::Call(idx) => {
                out.push(0x10);
                encode_uleb128_u32(idx, out);
            }
            Self::Drop => out.push(0x1a),
            Self::Select => out.push(0x1b),
            Self::LocalGet(idx) => {
                out.push(0x20);
                encode_uleb128_u32(idx, out);
            }
            Self::LocalSet(idx) => {
                out.push(0x21);
                encode_uleb128_u32(idx, out);
            }
            Self::LocalTee(idx) => {
                out.push(0x22);
                encode_uleb128_u32(idx, out);
            }
            Self::I32Load(ma) => {
                out.push(0x28);
                ma.encode(out);
            }
            Self::I64Load(ma) => {
                out.push(0x29);
                ma.encode(out);
            }
            Self::I32Load8U(ma) => {
                out.push(0x2d);
                ma.encode(out);
            }
            Self::I32Load16U(ma) => {
                out.push(0x2f);
                ma.encode(out);
            }
            Self::I64Load8U(ma) => {
                out.push(0x31);
                ma.encode(out);
            }
            Self::I64Load16U(ma) => {
                out.push(0x33);
                ma.encode(out);
            }
            Self::I64Load32U(ma) => {
                out.push(0x35);
                ma.encode(out);
            }
            Self::I32Store(ma) => {
                out.push(0x36);
                ma.encode(out);
            }
            Self::I64Store(ma) => {
                out.push(0x37);
                ma.encode(out);
            }
            Self::I32Store8(ma) => {
                out.push(0x3a);
                ma.encode(out);
            }
            Self::I32Store16(ma) => {
                out.push(0x3b);
                ma.encode(out);
            }
            Self::I64Store8(ma) => {
                out.push(0x3c);
                ma.encode(out);
            }
            Self::I64Store16(ma) => {
                out.push(0x3d);
                ma.encode(out);
            }
            Self::I64Store32(ma) => {
                out.push(0x3e);
                ma.encode(out);
            }
            Self::MemorySize => {
                out.push(0x3f);
                out.push(0x00);
            }
            Self::I32Const(v) => {
                out.push(0x41);
                encode_sleb128_i32(v, out);
            }
            Self::I64Const(v) => {
                out.push(0x42);
                encode_sleb128_i64(v, out);
            }
            Self::I32Eqz => out.push(0x45),
            Self::I32Eq => out.push(0x46),
            Self::I32Ne => out.push(0x47),
            Self::I32LtS => out.push(0x48),
            Self::I32LtU => out.push(0x49),
            Self::I32GtS => out.push(0x4a),
            Self::I32GtU => out.push(0x4b),
            Self::I32LeS => out.push(0x4c),
            Self::I32LeU => out.push(0x4d),
            Self::I32GeS => out.push(0x4e),
            Self::I32GeU => out.push(0x4f),
            Self::I64Eqz => out.push(0x50),
            Self::I64Eq => out.push(0x51),
            Self::I64Ne => out.push(0x52),
            Self::I64LtS => out.push(0x53),
            Self::I64LtU => out.push(0x54),
            Self::I64GtS => out.push(0x55),
            Self::I64GtU => out.push(0x56),
            Self::I64LeS => out.push(0x57),
            Self::I64LeU => out.push(0x58),
            Self::I64GeS => out.push(0x59),
            Self::I64GeU => out.push(0x5a),
            Self::I32Add => out.push(0x6a),
            Self::I32Sub => out.push(0x6b),
            Self::I32Mul => out.push(0x6c),
            Self::I32And => out.push(0x71),
            Self::I32Or => out.push(0x72),
            Self::I32Xor => out.push(0x73),
            Self::I32Shl => out.push(0x74),
            Self::I32ShrS => out.push(0x75),
            Self::I32ShrU => out.push(0x76),
            Self::I64Add => out.push(0x7c),
            Self::I64Sub => out.push(0x7d),
            Self::I64Mul => out.push(0x7e),
            Self::I64DivS => out.push(0x7f),
            Self::I64DivU => out.push(0x80),
            Self::I64RemS => out.push(0x81),
            Self::I64RemU => out.push(0x82),
            Self::I64And => out.push(0x83),
            Self::I64Or => out.push(0x84),
            Self::I64Xor => out.push(0x85),
            Self::I64Shl => out.push(0x86),
            Self::I64ShrS => out.push(0x87),
            Self::I64ShrU => out.push(0x88),
            Self::I64Rotl => out.push(0x89),
            Self::I64Rotr => out.push(0x8a),
            Self::I32WrapI64 => out.push(0xa7),
            Self::I64ExtendI32S => out.push(0xac),
            Self::I64ExtendI32U => out.push(0xad),
        }
    }
}

/// Block-depth-aware decoder for a complete WebAssembly 1.0 function body expression
/// (must terminate with matching `End` at depth `0` and exhaust all input bytes).
pub fn decode_insts(bytes: &[u8]) -> Result<Vec<WasmInst>, WasmEmitError> {
    let mut insts = Vec::new();
    let mut pos = 0usize;
    let mut depth = 0usize;

    while pos < bytes.len() {
        let op = bytes[pos];
        pos += 1;
        let rest = &bytes[pos..];
        let inst = match op {
            0x00 => WasmInst::Unreachable,
            0x01 => WasmInst::Nop,
            0x02 => {
                let &bt = rest.first().ok_or_else(|| {
                    WasmEmitError::new("E_WASM_TRUNCATED", "truncated block type")
                })?;
                pos += 1;
                depth += 1;
                if depth > MAX_WASM_DECODE_DEPTH {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_OPCODE",
                        "WASM control-flow nesting depth exceeded cap",
                    ));
                }
                WasmInst::Block(WasmBlockType::decode_byte(bt)?)
            }
            0x03 => {
                let &bt = rest.first().ok_or_else(|| {
                    WasmEmitError::new("E_WASM_TRUNCATED", "truncated loop type")
                })?;
                pos += 1;
                depth += 1;
                if depth > MAX_WASM_DECODE_DEPTH {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_OPCODE",
                        "WASM control-flow nesting depth exceeded cap",
                    ));
                }
                WasmInst::Loop(WasmBlockType::decode_byte(bt)?)
            }
            0x04 => {
                let &bt = rest
                    .first()
                    .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated if type"))?;
                pos += 1;
                depth += 1;
                if depth > MAX_WASM_DECODE_DEPTH {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_OPCODE",
                        "WASM control-flow nesting depth exceeded cap",
                    ));
                }
                WasmInst::If(WasmBlockType::decode_byte(bt)?)
            }
            0x05 => {
                if depth == 0 {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_OPCODE",
                        "unexpected `else` at block depth 0",
                    ));
                }
                WasmInst::Else
            }
            0x0b => {
                insts.push(WasmInst::End);
                if depth == 0 {
                    if pos != bytes.len() {
                        return Err(WasmEmitError::new(
                            "E_WASM_TRAILING_BYTES",
                            format!(
                                "{} trailing byte(s) after top-level function `end`",
                                bytes.len() - pos
                            ),
                        ));
                    }
                    return Ok(insts);
                }
                depth -= 1;
                continue;
            }
            0x0c => {
                let (d, c) = decode_uleb128_u32(rest)?;
                pos += c;
                WasmInst::Br(d)
            }
            0x0d => {
                let (d, c) = decode_uleb128_u32(rest)?;
                pos += c;
                WasmInst::BrIf(d)
            }
            0x0f => WasmInst::Return,
            0x10 => {
                let (idx, c) = decode_uleb128_u32(rest)?;
                pos += c;
                WasmInst::Call(idx)
            }
            0x1a => WasmInst::Drop,
            0x1b => WasmInst::Select,
            0x20 => {
                let (idx, c) = decode_uleb128_u32(rest)?;
                pos += c;
                WasmInst::LocalGet(idx)
            }
            0x21 => {
                let (idx, c) = decode_uleb128_u32(rest)?;
                pos += c;
                WasmInst::LocalSet(idx)
            }
            0x22 => {
                let (idx, c) = decode_uleb128_u32(rest)?;
                pos += c;
                WasmInst::LocalTee(idx)
            }
            0x28 => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I32Load(ma)
            }
            0x29 => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I64Load(ma)
            }
            0x2d => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I32Load8U(ma)
            }
            0x2f => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I32Load16U(ma)
            }
            0x31 => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I64Load8U(ma)
            }
            0x33 => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I64Load16U(ma)
            }
            0x35 => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I64Load32U(ma)
            }
            0x36 => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I32Store(ma)
            }
            0x37 => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I64Store(ma)
            }
            0x3a => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I32Store8(ma)
            }
            0x3b => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I32Store16(ma)
            }
            0x3c => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I64Store8(ma)
            }
            0x3d => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I64Store16(ma)
            }
            0x3e => {
                let (ma, c) = WasmMemArg::decode(rest)?;
                pos += c;
                WasmInst::I64Store32(ma)
            }
            0x3f => {
                let &mem_idx = rest.first().ok_or_else(|| {
                    WasmEmitError::new("E_WASM_TRUNCATED", "truncated memory.size immediate")
                })?;
                if mem_idx != 0x00 {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_OPCODE",
                        format!("memory.size reserved byte must be 0x00, got 0x{mem_idx:02x}"),
                    ));
                }
                pos += 1;
                WasmInst::MemorySize
            }
            0x41 => {
                let (v, c) = decode_sleb128_i32(rest)?;
                pos += c;
                WasmInst::I32Const(v)
            }
            0x42 => {
                let (v, c) = decode_sleb128_i64(rest)?;
                pos += c;
                WasmInst::I64Const(v)
            }
            0x45 => WasmInst::I32Eqz,
            0x46 => WasmInst::I32Eq,
            0x47 => WasmInst::I32Ne,
            0x48 => WasmInst::I32LtS,
            0x49 => WasmInst::I32LtU,
            0x4a => WasmInst::I32GtS,
            0x4b => WasmInst::I32GtU,
            0x4c => WasmInst::I32LeS,
            0x4d => WasmInst::I32LeU,
            0x4e => WasmInst::I32GeS,
            0x4f => WasmInst::I32GeU,
            0x50 => WasmInst::I64Eqz,
            0x51 => WasmInst::I64Eq,
            0x52 => WasmInst::I64Ne,
            0x53 => WasmInst::I64LtS,
            0x54 => WasmInst::I64LtU,
            0x55 => WasmInst::I64GtS,
            0x56 => WasmInst::I64GtU,
            0x57 => WasmInst::I64LeS,
            0x58 => WasmInst::I64LeU,
            0x59 => WasmInst::I64GeS,
            0x5a => WasmInst::I64GeU,
            0x6a => WasmInst::I32Add,
            0x6b => WasmInst::I32Sub,
            0x6c => WasmInst::I32Mul,
            0x71 => WasmInst::I32And,
            0x72 => WasmInst::I32Or,
            0x73 => WasmInst::I32Xor,
            0x74 => WasmInst::I32Shl,
            0x75 => WasmInst::I32ShrS,
            0x76 => WasmInst::I32ShrU,
            0x7c => WasmInst::I64Add,
            0x7d => WasmInst::I64Sub,
            0x7e => WasmInst::I64Mul,
            0x7f => WasmInst::I64DivS,
            0x80 => WasmInst::I64DivU,
            0x81 => WasmInst::I64RemS,
            0x82 => WasmInst::I64RemU,
            0x83 => WasmInst::I64And,
            0x84 => WasmInst::I64Or,
            0x85 => WasmInst::I64Xor,
            0x86 => WasmInst::I64Shl,
            0x87 => WasmInst::I64ShrS,
            0x88 => WasmInst::I64ShrU,
            0x89 => WasmInst::I64Rotl,
            0x8a => WasmInst::I64Rotr,
            0xa7 => WasmInst::I32WrapI64,
            0xac => WasmInst::I64ExtendI32S,
            0xad => WasmInst::I64ExtendI32U,
            other => {
                return Err(WasmEmitError::new(
                    "E_WASM_INVALID_OPCODE",
                    format!("unsupported WASM opcode 0x{other:02x}"),
                ));
            }
        };
        insts.push(inst);
    }

    Err(WasmEmitError::new(
        "E_WASM_TRUNCATED",
        "function body missing terminating top-level `end` (0x0b)",
    ))
}

// ============================================================================
// Explicit Guarded `i32.wrap_i64` Safety Enforcement (Zero 64->32 Aliasing)
// ============================================================================

/// Emit the canonical WASM 1.0 upper-32-bit-zero trap guard immediately followed by
/// `i32.wrap_i64` for local `local_idx`:
///
/// ```wat
/// local.get $local_idx
/// i64.const 32
/// i64.shr_u
/// i64.const 0
/// i64.ne
/// if
///   unreachable
/// end
/// local.get $local_idx
/// i32.wrap_i64
/// ```
///
/// Guarantees that any 64-bit value `>= 2^32` traps fail-closed with `unreachable` BEFORE
/// narrowing to `i32`, making silent 64->32 aliasing across 4 GiB impossible.
pub fn emit_guarded_i32_wrap_i64(local_idx: u32, out: &mut Vec<WasmInst>) {
    out.push(WasmInst::LocalGet(local_idx));
    out.push(WasmInst::I64Const(32));
    out.push(WasmInst::I64ShrU);
    out.push(WasmInst::I64Const(0));
    out.push(WasmInst::I64Ne);
    out.push(WasmInst::If(WasmBlockType::Empty));
    out.push(WasmInst::Unreachable);
    out.push(WasmInst::End);
    out.push(WasmInst::LocalGet(local_idx));
    out.push(WasmInst::I32WrapI64);
}

/// Verify that EVERY `WasmInst::I32WrapI64` in `insts` is immediately preceded by the exact
/// upper-32-bit-zero trap guard on the same `local_idx` emitted by [`emit_guarded_i32_wrap_i64`].
///
/// Fails closed with `E_WASM_UNGUARDED_I32_WRAP_I64` on any unguarded or mismatched wrap.
pub fn check_guarded_i32_wrap_i64(insts: &[WasmInst]) -> Result<(), WasmEmitError> {
    for (idx, &inst) in insts.iter().enumerate() {
        if inst != WasmInst::I32WrapI64 {
            continue;
        }
        if idx < 9 {
            return Err(WasmEmitError::new(
                "E_WASM_UNGUARDED_I32_WRAP_I64",
                format!(
                    "unguarded i32.wrap_i64 at instruction offset {idx} (missing upper-32-bit trap guard)"
                ),
            ));
        }
        let guard = &insts[idx - 9..=idx];
        let valid = matches!(
            guard,
            [
                WasmInst::LocalGet(g_local),
                WasmInst::I64Const(32),
                WasmInst::I64ShrU,
                WasmInst::I64Const(0),
                WasmInst::I64Ne,
                WasmInst::If(WasmBlockType::Empty),
                WasmInst::Unreachable,
                WasmInst::End,
                WasmInst::LocalGet(w_local),
                WasmInst::I32WrapI64,
            ] if g_local == w_local
        );
        if !valid {
            return Err(WasmEmitError::new(
                "E_WASM_UNGUARDED_I32_WRAP_I64",
                format!(
                    "i32.wrap_i64 at instruction offset {idx} does not match canonical upper-32-bit-zero trap guard"
                ),
            ));
        }
    }
    Ok(())
}

// ============================================================================
// Typed Function Body, Module Builder & Strict Binary Validator
// ============================================================================

/// Typed WebAssembly 1.0 function code body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmFuncBody {
    pub locals: Vec<WasmLocalDecl>,
    pub instructions: Vec<WasmInst>,
}

impl WasmFuncBody {
    fn encode_payload(&self, out: &mut Vec<u8>) -> Result<(), WasmEmitError> {
        let Self {
            locals,
            instructions,
        } = self;
        check_guarded_i32_wrap_i64(instructions)?;
        if instructions.last().copied() != Some(WasmInst::End) {
            return Err(WasmEmitError::new(
                "E_WASM_TRUNCATED",
                "function body instruction stream must end with WasmInst::End",
            ));
        }
        let mut payload = Vec::new();
        let decl_len = u32::try_from(locals.len()).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "local decl count exceeds u32")
        })?;
        encode_uleb128_u32(decl_len, &mut payload);
        for &decl in locals {
            decl.encode(&mut payload);
        }
        for &inst in instructions {
            inst.encode(&mut payload);
        }
        let body_len = u32::try_from(payload.len()).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "code body byte length exceeds u32")
        })?;
        encode_uleb128_u32(body_len, out);
        out.extend_from_slice(&payload);
        Ok(())
    }

    fn decode(bytes: &[u8]) -> Result<(Self, usize), WasmEmitError> {
        let (body_len_u32, c1) = decode_uleb128_u32(bytes)?;
        let body_len = usize::try_from(body_len_u32).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "code body size overflows usize")
        })?;
        let end = c1
            .checked_add(body_len)
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "code body length overflow"))?;
        let payload = bytes
            .get(c1..end)
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated code body"))?;

        let (decl_cnt, mut pos) = decode_uleb128_u32(payload)?;
        let decl_len = usize::try_from(decl_cnt).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "local decl count overflows usize")
        })?;
        let mut locals = Vec::with_capacity(decl_len.min(1024));
        for _ in 0..decl_len {
            let (decl, c) = WasmLocalDecl::decode(&payload[pos..])?;
            locals.push(decl);
            pos += c;
        }
        let instructions = decode_insts(&payload[pos..])?;
        check_guarded_i32_wrap_i64(&instructions)?;
        Ok((Self { locals, instructions }, end))
    }
}

/// Decoded and validated WebAssembly 1.0 binary module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmDecodedModule {
    pub types: Vec<WasmFuncType>,
    pub imports: Vec<WasmImportEntry>,
    pub funcs: Vec<u32>,
    pub memories: Vec<WasmMemLimits>,
    pub exports: Vec<WasmExport>,
    pub codes: Vec<WasmFuncBody>,
}

/// Typed WebAssembly 1.0 module builder enforcing section ordering, capability import policy,
/// linear-memory page bounds (`<= 65536`), export index bounds, and guarded `i32.wrap_i64`.
#[derive(Clone, Debug)]
pub struct WasmModuleBuilder {
    import_policy: WasmImportPolicy,
    types: Vec<WasmFuncType>,
    type_index: BTreeMap<WasmFuncType, u32>,
    imports: Vec<WasmImportEntry>,
    imported_func_count: u32,
    imported_mem_count: u32,
    funcs: Vec<u32>,
    memories: Vec<WasmMemLimits>,
    exports: Vec<WasmExport>,
    export_names: BTreeSet<String>,
    codes: Vec<WasmFuncBody>,
}

impl WasmModuleBuilder {
    pub fn new(import_policy: WasmImportPolicy) -> Self {
        Self {
            import_policy,
            types: Vec::new(),
            type_index: BTreeMap::new(),
            imports: Vec::new(),
            imported_func_count: 0,
            imported_mem_count: 0,
            funcs: Vec::new(),
            memories: Vec::new(),
            exports: Vec::new(),
            export_names: BTreeSet::new(),
            codes: Vec::new(),
        }
    }

    /// Intern a function signature in Section 1 (Type), returning its canonical type index.
    pub fn intern_type(&mut self, func_type: WasmFuncType) -> Result<u32, WasmEmitError> {
        if let Some(&idx) = self.type_index.get(&func_type) {
            return Ok(idx);
        }
        let idx = u32::try_from(self.types.len()).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "type section index exceeds u32")
        })?;
        self.type_index.insert(func_type.clone(), idx);
        self.types.push(func_type);
        Ok(idx)
    }

    /// Add a policy-checked import entry in Section 2 (Import), returning the assigned
    /// function or memory index.
    pub fn add_import(&mut self, entry: WasmImportEntry) -> Result<u32, WasmEmitError> {
        self.import_policy.check_import(&entry)?;
        match entry.desc {
            WasmImportDesc::Func { type_idx } => {
                if usize::try_from(type_idx).map_or(true, |i| i >= self.types.len()) {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_INDEX",
                        format!("import func type_idx {type_idx} out of bounds"),
                    ));
                }
                let assigned = self.imported_func_count;
                self.imported_func_count = self
                    .imported_func_count
                    .checked_add(1)
                    .ok_or_else(|| WasmEmitError::new("E_WASM_INVALID_INDEX", "func idx overflow"))?;
                self.imports.push(entry);
                Ok(assigned)
            }
            WasmImportDesc::Memory(_) => {
                let total_mems = self
                    .imported_mem_count
                    .saturating_add(u32::try_from(self.memories.len()).unwrap_or(u32::MAX));
                if total_mems >= 1 {
                    return Err(WasmEmitError::new(
                        "E_WASM_MULTIPLE_MEMORIES",
                        "WebAssembly 1.0 permits at most 1 linear memory per module",
                    ));
                }
                let assigned = self.imported_mem_count;
                self.imported_mem_count = 1;
                self.imports.push(entry);
                Ok(assigned)
            }
        }
    }

    /// Define a module-owned linear memory in Section 5 (Memory), returning memory index `0`.
    pub fn add_memory(&mut self, limits: WasmMemLimits) -> Result<u32, WasmEmitError> {
        let total_mems = self
            .imported_mem_count
            .saturating_add(u32::try_from(self.memories.len()).unwrap_or(u32::MAX));
        if total_mems >= 1 {
            return Err(WasmEmitError::new(
                "E_WASM_MULTIPLE_MEMORIES",
                "WebAssembly 1.0 permits at most 1 linear memory per module",
            ));
        }
        self.memories.push(limits);
        Ok(0)
    }

    /// Define a typed function in Section 3 (Function) + Section 10 (Code), validating
    /// guarded `i32.wrap_i64` immediately and returning its module function index.
    pub fn add_function(
        &mut self,
        func_type: WasmFuncType,
        body: WasmFuncBody,
    ) -> Result<u32, WasmEmitError> {
        check_guarded_i32_wrap_i64(&body.instructions)?;
        if body.instructions.last().copied() != Some(WasmInst::End) {
            return Err(WasmEmitError::new(
                "E_WASM_TRUNCATED",
                "function body must terminate with WasmInst::End",
            ));
        }
        let type_idx = self.intern_type(func_type)?;
        let defined_idx = u32::try_from(self.funcs.len()).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "function count exceeds u32")
        })?;
        let func_idx = self
            .imported_func_count
            .checked_add(defined_idx)
            .ok_or_else(|| WasmEmitError::new("E_WASM_INVALID_INDEX", "func index overflow"))?;
        self.funcs.push(type_idx);
        self.codes.push(body);
        Ok(func_idx)
    }

    /// Export a function or linear memory in Section 7 (Export) after checking uniqueness & bounds.
    pub fn add_export(
        &mut self,
        name: impl Into<String>,
        kind: WasmExportKind,
        index: u32,
    ) -> Result<(), WasmEmitError> {
        let name = name.into();
        if name.is_empty() {
            return Err(WasmEmitError::new(
                "E_WASM_INVALID_INDEX",
                "export name must be non-empty",
            ));
        }
        if !self.export_names.insert(name.clone()) {
            return Err(WasmEmitError::new(
                "E_WASM_DUPLICATE_EXPORT",
                format!("duplicate export name `{name}`"),
            ));
        }
        let total_funcs = self
            .imported_func_count
            .saturating_add(u32::try_from(self.funcs.len()).unwrap_or(u32::MAX));
        let total_mems = self
            .imported_mem_count
            .saturating_add(u32::try_from(self.memories.len()).unwrap_or(u32::MAX));
        match kind {
            WasmExportKind::Func => {
                if index >= total_funcs {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_INDEX",
                        format!("export func `{name}` index {index} >= total funcs {total_funcs}"),
                    ));
                }
            }
            WasmExportKind::Memory => {
                if index >= total_mems {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_INDEX",
                        format!("export memory `{name}` index {index} >= total memories {total_mems}"),
                    ));
                }
            }
        }
        self.exports.push(WasmExport { name, kind, index });
        Ok(())
    }

    /// Emit canonical WebAssembly 1.0 binary bytes in strictly ascending section order
    /// (`Type < Import < Function < Memory < Export < Code`) and self-verify via
    /// [`validate_wasm_module_bytes`].
    pub fn build_bytes(&self) -> Result<Vec<u8>, WasmEmitError> {
        let Self {
            import_policy,
            types,
            type_index: _,
            imports,
            imported_func_count: _,
            imported_mem_count: _,
            funcs,
            memories,
            exports,
            export_names: _,
            codes,
        } = self;

        let mut out = Vec::with_capacity(256);
        out.extend_from_slice(&WASM_MAGIC);
        out.extend_from_slice(&WASM_VERSION);

        if !types.is_empty() {
            let mut payload = Vec::new();
            let count = u32::try_from(types.len()).map_err(|_| {
                WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "type count exceeds u32")
            })?;
            encode_uleb128_u32(count, &mut payload);
            for ft in types {
                ft.encode(&mut payload)?;
            }
            encode_section(WasmSectionId::Type, &payload, &mut out)?;
        }

        if !imports.is_empty() {
            let mut payload = Vec::new();
            let count = u32::try_from(imports.len()).map_err(|_| {
                WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "import count exceeds u32")
            })?;
            encode_uleb128_u32(count, &mut payload);
            for imp in imports {
                imp.encode(&mut payload)?;
            }
            encode_section(WasmSectionId::Import, &payload, &mut out)?;
        }

        if !funcs.is_empty() {
            let mut payload = Vec::new();
            let count = u32::try_from(funcs.len()).map_err(|_| {
                WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "func count exceeds u32")
            })?;
            encode_uleb128_u32(count, &mut payload);
            for &tidx in funcs {
                encode_uleb128_u32(tidx, &mut payload);
            }
            encode_section(WasmSectionId::Function, &payload, &mut out)?;
        }

        if !memories.is_empty() {
            let mut payload = Vec::new();
            let count = u32::try_from(memories.len()).map_err(|_| {
                WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "memory count exceeds u32")
            })?;
            encode_uleb128_u32(count, &mut payload);
            for &lim in memories {
                lim.encode(&mut payload);
            }
            encode_section(WasmSectionId::Memory, &payload, &mut out)?;
        }

        if !exports.is_empty() {
            let mut payload = Vec::new();
            let count = u32::try_from(exports.len()).map_err(|_| {
                WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "export count exceeds u32")
            })?;
            encode_uleb128_u32(count, &mut payload);
            for ex in exports {
                ex.encode(&mut payload)?;
            }
            encode_section(WasmSectionId::Export, &payload, &mut out)?;
        }

        if !codes.is_empty() {
            let mut payload = Vec::new();
            let count = u32::try_from(codes.len()).map_err(|_| {
                WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "code count exceeds u32")
            })?;
            encode_uleb128_u32(count, &mut payload);
            for cb in codes {
                cb.encode_payload(&mut payload)?;
            }
            encode_section(WasmSectionId::Code, &payload, &mut out)?;
        }

        let _ = validate_wasm_module_bytes(&out, import_policy)?;
        Ok(out)
    }
}

fn encode_section(
    id: WasmSectionId,
    payload: &[u8],
    out: &mut Vec<u8>,
) -> Result<(), WasmEmitError> {
    let len = u32::try_from(payload.len()).map_err(|_| {
        WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "section payload exceeds u32")
    })?;
    out.push(id.as_u8());
    encode_uleb128_u32(len, out);
    out.extend_from_slice(payload);
    Ok(())
}

/// Strictly decode and validate a full WebAssembly 1.0 binary module.
///
/// Enforces:
/// 1. Exact magic `\0asm` (`E_WASM_BAD_MAGIC`) and version `1` (`E_WASM_BAD_VERSION`);
/// 2. Canonical 5th-byte-bounded ULEB128 (`<= 0x0f`, `E_WASM_ULEB128_OVERFLOW`);
/// 3. Strictly ascending non-duplicate section IDs (`E_WASM_OUT_OF_ORDER_SECTION`,
///    `E_WASM_DUPLICATE_SECTION`);
/// 4. Whole-section payload exhaustion (`E_WASM_TRAILING_BYTES`);
/// 5. Capability-checked imports (`E_WASM_UNDECLARED_IMPORT`);
/// 6. Linear-memory bounds `min_pages <= max_pages <= 65536` and single-memory invariant;
/// 7. Valid function/type/export index bounds and unique export names;
/// 8. Guarded `i32.wrap_i64` on EVERY code body (`E_WASM_UNGUARDED_I32_WRAP_I64`).
pub fn validate_wasm_module_bytes(
    bytes: &[u8],
    policy: &WasmImportPolicy,
) -> Result<WasmDecodedModule, WasmEmitError> {
    if bytes.len() < 8 {
        return Err(WasmEmitError::new(
            "E_WASM_BAD_MAGIC",
            format!("module shorter than 8-byte header ({} bytes)", bytes.len()),
        ));
    }
    if bytes[0..4] != WASM_MAGIC {
        return Err(WasmEmitError::new(
            "E_WASM_BAD_MAGIC",
            format!("invalid WASM magic bytes {:02x?}", &bytes[0..4]),
        ));
    }
    if bytes[4..8] != WASM_VERSION {
        return Err(WasmEmitError::new(
            "E_WASM_BAD_VERSION",
            format!("unsupported WASM version bytes {:02x?}", &bytes[4..8]),
        ));
    }

    let mut pos = 8usize;
    let mut prev_sec: Option<WasmSectionId> = None;
    let mut types = Vec::new();
    let mut imports = Vec::new();
    let mut funcs = Vec::new();
    let mut memories = Vec::new();
    let mut exports = Vec::new();
    let mut codes = Vec::new();

    while pos < bytes.len() {
        let sec_byte = bytes[pos];
        pos += 1;
        let sec_id = WasmSectionId::from_u8(sec_byte)?;
        if let Some(prev) = prev_sec {
            if sec_id == prev {
                return Err(WasmEmitError::new(
                    "E_WASM_DUPLICATE_SECTION",
                    format!("duplicate section id {}", sec_id.as_u8()),
                ));
            }
            if sec_id < prev {
                return Err(WasmEmitError::new(
                    "E_WASM_OUT_OF_ORDER_SECTION",
                    format!(
                        "section id {} appeared after higher section id {}",
                        sec_id.as_u8(),
                        prev.as_u8()
                    ),
                ));
            }
        }
        prev_sec = Some(sec_id);

        let (sec_len_u32, c1) = decode_uleb128_u32(&bytes[pos..])?;
        pos += c1;
        let sec_len = usize::try_from(sec_len_u32).map_err(|_| {
            WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "section length overflows usize")
        })?;
        let sec_end = pos
            .checked_add(sec_len)
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "section length overflow"))?;
        let payload = bytes
            .get(pos..sec_end)
            .ok_or_else(|| WasmEmitError::new("E_WASM_TRUNCATED", "truncated section payload"))?;
        pos = sec_end;

        match sec_id {
            WasmSectionId::Type => {
                types = decode_vec_exact(payload, WasmFuncType::decode)?;
            }
            WasmSectionId::Import => {
                imports = decode_vec_exact(payload, WasmImportEntry::decode)?;
            }
            WasmSectionId::Function => {
                funcs = decode_vec_exact(payload, decode_uleb128_u32)?;
            }
            WasmSectionId::Memory => {
                memories = decode_vec_exact(payload, WasmMemLimits::decode)?;
            }
            WasmSectionId::Export => {
                exports = decode_vec_exact(payload, WasmExport::decode)?;
            }
            WasmSectionId::Code => {
                codes = decode_vec_exact(payload, WasmFuncBody::decode)?;
            }
        }
    }

    // Validate imports against capability policy & count imported funcs/memories.
    let mut imported_funcs: u32 = 0;
    let mut imported_mems: u32 = 0;
    for imp in &imports {
        policy.check_import(imp)?;
        match imp.desc {
            WasmImportDesc::Func { type_idx } => {
                if usize::try_from(type_idx).map_or(true, |i| i >= types.len()) {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_INDEX",
                        format!("import func type_idx {type_idx} out of bounds"),
                    ));
                }
                imported_funcs = imported_funcs.checked_add(1).ok_or_else(|| {
                    WasmEmitError::new("E_WASM_INVALID_INDEX", "imported func count overflow")
                })?;
            }
            WasmImportDesc::Memory(_) => {
                imported_mems = imported_mems.checked_add(1).ok_or_else(|| {
                    WasmEmitError::new("E_WASM_MULTIPLE_MEMORIES", "imported memory count overflow")
                })?;
            }
        }
    }

    let total_mems = imported_mems.saturating_add(u32::try_from(memories.len()).unwrap_or(u32::MAX));
    if total_mems > 1 {
        return Err(WasmEmitError::new(
            "E_WASM_MULTIPLE_MEMORIES",
            format!("module declares {total_mems} linear memories (WASM 1.0 ceiling is 1)"),
        ));
    }

    if funcs.len() != codes.len() {
        return Err(WasmEmitError::new(
            "E_WASM_INVALID_INDEX",
            format!(
                "function section count ({}) != code section count ({})",
                funcs.len(),
                codes.len()
            ),
        ));
    }
    for &tidx in &funcs {
        if usize::try_from(tidx).map_or(true, |i| i >= types.len()) {
            return Err(WasmEmitError::new(
                "E_WASM_INVALID_INDEX",
                format!("function type_idx {tidx} out of bounds (types={})", types.len()),
            ));
        }
    }

    let total_funcs = imported_funcs.saturating_add(u32::try_from(funcs.len()).unwrap_or(u32::MAX));
    let mut seen_exports = BTreeSet::new();
    for ex in &exports {
        if !seen_exports.insert(ex.name.as_str()) {
            return Err(WasmEmitError::new(
                "E_WASM_DUPLICATE_EXPORT",
                format!("duplicate export `{}`", ex.name),
            ));
        }
        match ex.kind {
            WasmExportKind::Func => {
                if ex.index >= total_funcs {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_INDEX",
                        format!("export func `{}` index {} >= {}", ex.name, ex.index, total_funcs),
                    ));
                }
            }
            WasmExportKind::Memory => {
                if ex.index >= total_mems {
                    return Err(WasmEmitError::new(
                        "E_WASM_INVALID_INDEX",
                        format!(
                            "export memory `{}` index {} >= {}",
                            ex.name, ex.index, total_mems
                        ),
                    ));
                }
            }
        }
    }

    Ok(WasmDecodedModule {
        types,
        imports,
        funcs,
        memories,
        exports,
        codes,
    })
}

fn decode_vec_exact<T, F>(payload: &[u8], decode_elem: F) -> Result<Vec<T>, WasmEmitError>
where
    F: Fn(&[u8]) -> Result<(T, usize), WasmEmitError>,
{
    let (count_u32, mut pos) = decode_uleb128_u32(payload)?;
    let count = usize::try_from(count_u32).map_err(|_| {
        WasmEmitError::new("E_WASM_ULEB128_OVERFLOW", "vector count overflows usize")
    })?;
    let mut items = Vec::with_capacity(count.min(1024));
    for _ in 0..count {
        let (item, consumed) = decode_elem(&payload[pos..])?;
        items.push(item);
        pos += consumed;
    }
    if pos != payload.len() {
        return Err(WasmEmitError::new(
            "E_WASM_TRAILING_BYTES",
            format!("{} trailing byte(s) inside section payload", payload.len() - pos),
        ));
    }
    Ok(items)
}

// ============================================================================
// Honest T2_PORTABLE_BYTECODE + Residual TCB Metadata
// ============================================================================

/// Closed non-dischargeable residual TCB assumptions stamped on every emitted `.wasm` artifact,
/// matching `crates/noble-spec-dossier/src/residual.rs` canonical tokens.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub enum WasmResidualAssumption {
    #[serde(rename = "physical_cpu_silicon")]
    PhysicalCpuSilicon,
    #[serde(rename = "microarchitectural_side_channels")]
    MicroarchitecturalSideChannels,
    #[serde(rename = "pinned_external_verifier_binaries")]
    PinnedExternalVerifierBinaries,
    #[serde(rename = "host_wasm_jit_outside_lean_tcb")]
    HostWasmJitOutsideLeanTcb,
}

impl WasmResidualAssumption {
    pub const fn canonical_str(self) -> &'static str {
        match self {
            Self::PhysicalCpuSilicon => "physical_cpu_silicon",
            Self::MicroarchitecturalSideChannels => "microarchitectural_side_channels",
            Self::PinnedExternalVerifierBinaries => "pinned_external_verifier_binaries",
            Self::HostWasmJitOutsideLeanTcb => "host_wasm_jit_outside_lean_tcb",
        }
    }

    /// Canonical mandatory residual assumption set for `T2_PORTABLE_BYTECODE` WASM artifacts.
    pub fn canonical_wasm_t2_set() -> BTreeSet<Self> {
        let mut set = BTreeSet::new();
        set.insert(Self::PhysicalCpuSilicon);
        set.insert(Self::MicroarchitecturalSideChannels);
        set.insert(Self::PinnedExternalVerifierBinaries);
        set.insert(Self::HostWasmJitOutsideLeanTcb);
        set
    }
}

/// Honest `T2_PORTABLE_BYTECODE` lowering metadata bound to an emitted `.wasm` binary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WasmArtifactMetadata {
    pub schema: &'static str,
    pub verification_tier: VerificationTier,
    pub host_wasm_jit_outside_lean_tcb: bool,
    pub residual_assumptions: BTreeSet<WasmResidualAssumption>,
    pub fn_name: String,
    pub arity: usize,
    pub exports: Vec<String>,
    pub memory_limits: WasmMemLimits,
    pub ssa_blake3: String,
    pub wasm_raw_blake3: String,
    pub wasm_artifact_blake3: String,
}

/// Emitted WebAssembly 1.0 artifact + honest `T2_PORTABLE_BYTECODE` metadata.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct WasmEmittedArtifact {
    pub wasm_bytes: Vec<u8>,
    pub metadata: WasmArtifactMetadata,
}

/// Linear-memory linkage mode for lowered `.nssa -> .wasm` modules.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WasmMemoryMode {
    /// Define and export `"memory"` directly in Section 5 + Section 7 (self-contained module).
    Defined {
        limits: WasmMemLimits,
        export_name: String,
    },
    /// Import shared linear memory from the host/linker in Section 2 (e.g., `env.memory`).
    Imported {
        module: String,
        field: String,
        limits: WasmMemLimits,
    },
}

/// Configuration options for lowering a `StoreWorld` `.nssa` program to `.wasm`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WasmEmitOptions {
    pub memory_mode: WasmMemoryMode,
}

impl WasmEmitOptions {
    /// Self-contained `.wasm` module exporting `"memory"` with `min_pages..=max_pages`.
    pub fn defined_memory(min_pages: u32, max_pages: Option<u32>) -> Result<Self, WasmEmitError> {
        Ok(Self {
            memory_mode: WasmMemoryMode::Defined {
                limits: WasmMemLimits::new(min_pages, max_pages)?,
                export_name: "memory".to_string(),
            },
        })
    }

    /// Linkable `.wasm` module importing `env.memory` with `min_pages..=max_pages`.
    pub fn imported_env_memory(
        min_pages: u32,
        max_pages: Option<u32>,
    ) -> Result<Self, WasmEmitError> {
        Ok(Self {
            memory_mode: WasmMemoryMode::Imported {
                module: "env".to_string(),
                field: "memory".to_string(),
                limits: WasmMemLimits::new(min_pages, max_pages)?,
            },
        })
    }
}

// ============================================================================
// StoreWorld `.nssa` -> WebAssembly 1.0 Lowering
// ============================================================================

struct StoreWorldWasmLowerer {
    tmp_ea: u32,
    tmp_val: u32,
    next_local: u32,
    insts: Vec<WasmInst>,
    loop_break_depths: Vec<u32>,
    block_depth: u32,
}

impl StoreWorldWasmLowerer {
    fn new(num_slots: u32) -> Result<Self, WasmEmitError> {
        let tmp_ea = num_slots;
        let tmp_val = num_slots
            .checked_add(1)
            .ok_or_else(|| WasmEmitError::new("E_WASM_INVALID_INDEX", "local index overflow"))?;
        let next_local = tmp_val
            .checked_add(1)
            .ok_or_else(|| WasmEmitError::new("E_WASM_INVALID_INDEX", "local index overflow"))?;
        Ok(Self {
            tmp_ea,
            tmp_val,
            next_local,
            insts: Vec::new(),
            loop_break_depths: Vec::new(),
            block_depth: 0,
        })
    }

    fn alloc_i64_local(&mut self) -> Result<u32, WasmEmitError> {
        let idx = self.next_local;
        self.next_local = self
            .next_local
            .checked_add(1)
            .ok_or_else(|| WasmEmitError::new("E_WASM_INVALID_INDEX", "local index overflow"))?;
        Ok(idx)
    }

    fn slot_u32(slot: usize, num_slots: usize) -> Result<u32, WasmEmitError> {
        if slot >= num_slots {
            return Err(WasmEmitError::new(
                "E_WASM_INVALID_INDEX",
                format!("StoreWorld slot {slot} out of bounds (num_slots={num_slots})"),
            ));
        }
        u32::try_from(slot)
            .map_err(|_| WasmEmitError::new("E_WASM_INVALID_INDEX", "slot index exceeds u32"))
    }

    /// Emit pre-wrap mathematical linear-memory bounds check + guarded `i32.wrap_i64`,
    /// leaving a proven-in-bounds `i32` byte address on the WASM operand stack.
    fn emit_checked_linear_addr(
        &mut self,
        base_slot: u32,
        idx_slot: u32,
        width_bytes: u64,
    ) {
        // 1. Reject base >= 2^32 (no 64->32 wrap/aliasing).
        self.insts.push(WasmInst::LocalGet(base_slot));
        self.insts.push(WasmInst::I64Const(32));
        self.insts.push(WasmInst::I64ShrU);
        self.insts.push(WasmInst::I64Const(0));
        self.insts.push(WasmInst::I64Ne);
        self.insts.push(WasmInst::If(WasmBlockType::Empty));
        self.insts.push(WasmInst::Unreachable);
        self.insts.push(WasmInst::End);

        // 2. Reject idx >= 2^32 (no 64->32 wrap/aliasing).
        self.insts.push(WasmInst::LocalGet(idx_slot));
        self.insts.push(WasmInst::I64Const(32));
        self.insts.push(WasmInst::I64ShrU);
        self.insts.push(WasmInst::I64Const(0));
        self.insts.push(WasmInst::I64Ne);
        self.insts.push(WasmInst::If(WasmBlockType::Empty));
        self.insts.push(WasmInst::Unreachable);
        self.insts.push(WasmInst::End);

        // 3. tmp_ea = base + idx (both < 2^32 => sum <= 2^33 - 2, zero 64-bit wrap).
        self.insts.push(WasmInst::LocalGet(base_slot));
        self.insts.push(WasmInst::LocalGet(idx_slot));
        self.insts.push(WasmInst::I64Add);
        self.insts.push(WasmInst::LocalSet(self.tmp_ea));

        // 4. Pre-wrap mathematical bounds check: tmp_ea + width_bytes <= (memory.size << 16).
        self.insts.push(WasmInst::LocalGet(self.tmp_ea));
        self.insts.push(WasmInst::I64Const(width_bytes as i64));
        self.insts.push(WasmInst::I64Add);
        self.insts.push(WasmInst::MemorySize);
        self.insts.push(WasmInst::I64ExtendI32U);
        self.insts.push(WasmInst::I64Const(16));
        self.insts.push(WasmInst::I64Shl);
        self.insts.push(WasmInst::I64GtU);
        self.insts.push(WasmInst::If(WasmBlockType::Empty));
        self.insts.push(WasmInst::Unreachable);
        self.insts.push(WasmInst::End);

        // 5. Explicit guarded i32.wrap_i64 on tmp_ea (checked by check_guarded_i32_wrap_i64).
        emit_guarded_i32_wrap_i64(self.tmp_ea, &mut self.insts);
    }

    /// Byte-swap the low `byte_len` bytes of `src_local` (`2`, `4`, or `8`), leaving the
    /// swapped `i64` value on top of the stack.
    fn emit_bswap_from_local(&mut self, src_local: u32, byte_len: usize) {
        for k in 0..byte_len {
            let src_shift = (k * 8) as i64;
            let dst_shift = ((byte_len - 1 - k) * 8) as i64;
            self.insts.push(WasmInst::LocalGet(src_local));
            if src_shift > 0 {
                self.insts.push(WasmInst::I64Const(src_shift));
                self.insts.push(WasmInst::I64ShrU);
            }
            self.insts.push(WasmInst::I64Const(0xff));
            self.insts.push(WasmInst::I64And);
            if dst_shift > 0 {
                self.insts.push(WasmInst::I64Const(dst_shift));
                self.insts.push(WasmInst::I64Shl);
            }
            if k > 0 {
                self.insts.push(WasmInst::I64Or);
            }
        }
    }

    fn lower_stmt(&mut self, stmt: &StoreWorldStmt, num_slots: usize) -> Result<(), WasmEmitError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(()),
            StoreWorldStmt::SetConst { dst, imm } => {
                let d = Self::slot_u32(*dst, num_slots)?;
                self.insts.push(WasmInst::I64Const(*imm as i64));
                self.insts.push(WasmInst::LocalSet(d));
                Ok(())
            }
            StoreWorldStmt::Copy { dst, src } => {
                let d = Self::slot_u32(*dst, num_slots)?;
                let s = Self::slot_u32(*src, num_slots)?;
                self.insts.push(WasmInst::LocalGet(s));
                self.insts.push(WasmInst::LocalSet(d));
                Ok(())
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                let d = Self::slot_u32(*dst, num_slots)?;
                let l = Self::slot_u32(*lhs, num_slots)?;
                let r = Self::slot_u32(*rhs, num_slots)?;
                self.insts.push(WasmInst::LocalGet(l));
                self.insts.push(WasmInst::LocalGet(r));
                let (wasm_op, is_cmp) = match op {
                    ScalarBinOp::Add => (WasmInst::I64Add, false),
                    ScalarBinOp::Sub => (WasmInst::I64Sub, false),
                    ScalarBinOp::Mul => (WasmInst::I64Mul, false),
                    ScalarBinOp::Band => (WasmInst::I64And, false),
                    ScalarBinOp::Bor => (WasmInst::I64Or, false),
                    ScalarBinOp::Bxor => (WasmInst::I64Xor, false),
                    ScalarBinOp::Shl => (WasmInst::I64Shl, false),
                    ScalarBinOp::Shr => (WasmInst::I64ShrU, false),
                    ScalarBinOp::Eq => (WasmInst::I64Eq, true),
                    ScalarBinOp::Ne => (WasmInst::I64Ne, true),
                    ScalarBinOp::Ult => (WasmInst::I64LtU, true),
                    ScalarBinOp::Ule => (WasmInst::I64LeU, true),
                    ScalarBinOp::Slt => (WasmInst::I64LtS, true),
                    ScalarBinOp::Sle => (WasmInst::I64LeS, true),
                };
                self.insts.push(wasm_op);
                if is_cmp {
                    self.insts.push(WasmInst::I64ExtendI32U);
                }
                self.insts.push(WasmInst::LocalSet(d));
                Ok(())
            }
            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                if *rc != MemRegionClass::Ram {
                    return Err(WasmEmitError::new(
                        "E_WASM_UNSUPPORTED_MMIO",
                        "MMIO volatile loads are not supported on T2_PORTABLE_BYTECODE linear memory",
                    ));
                }
                let d = Self::slot_u32(*dst, num_slots)?;
                let b = Self::slot_u32(*base, num_slots)?;
                let i = Self::slot_u32(*idx, num_slots)?;
                self.emit_checked_linear_addr(b, i, width.byte_len() as u64);
                let load_inst = match width {
                    LoadWidth::U8 => WasmInst::I64Load8U(WasmMemArg::unaligned(0)),
                    LoadWidth::U16 => WasmInst::I64Load16U(WasmMemArg::unaligned(0)),
                    LoadWidth::U32 => WasmInst::I64Load32U(WasmMemArg::unaligned(0)),
                    LoadWidth::U64 => WasmInst::I64Load(WasmMemArg::unaligned(0)),
                };
                self.insts.push(load_inst);
                self.insts.push(WasmInst::LocalSet(d));
                Ok(())
            }
            StoreWorldStmt::LoadBE {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                if *rc != MemRegionClass::Ram {
                    return Err(WasmEmitError::new(
                        "E_WASM_UNSUPPORTED_MMIO",
                        "MMIO volatile loads are not supported on T2_PORTABLE_BYTECODE linear memory",
                    ));
                }
                let d = Self::slot_u32(*dst, num_slots)?;
                let b = Self::slot_u32(*base, num_slots)?;
                let i = Self::slot_u32(*idx, num_slots)?;
                self.emit_checked_linear_addr(b, i, width.byte_len() as u64);
                match width {
                    LoadWidth::U8 => {
                        self.insts.push(WasmInst::I64Load8U(WasmMemArg::unaligned(0)));
                        self.insts.push(WasmInst::LocalSet(d));
                    }
                    LoadWidth::U16 => {
                        self.insts.push(WasmInst::I64Load16U(WasmMemArg::unaligned(0)));
                        self.insts.push(WasmInst::LocalSet(self.tmp_val));
                        self.emit_bswap_from_local(self.tmp_val, 2);
                        self.insts.push(WasmInst::LocalSet(d));
                    }
                    LoadWidth::U32 => {
                        self.insts.push(WasmInst::I64Load32U(WasmMemArg::unaligned(0)));
                        self.insts.push(WasmInst::LocalSet(self.tmp_val));
                        self.emit_bswap_from_local(self.tmp_val, 4);
                        self.insts.push(WasmInst::LocalSet(d));
                    }
                    LoadWidth::U64 => {
                        self.insts.push(WasmInst::I64Load(WasmMemArg::unaligned(0)));
                        self.insts.push(WasmInst::LocalSet(self.tmp_val));
                        self.emit_bswap_from_local(self.tmp_val, 8);
                        self.insts.push(WasmInst::LocalSet(d));
                    }
                }
                Ok(())
            }
            StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            } => {
                if *rc != MemRegionClass::Ram {
                    return Err(WasmEmitError::new(
                        "E_WASM_UNSUPPORTED_MMIO",
                        "MMIO volatile stores are not supported on T2_PORTABLE_BYTECODE linear memory",
                    ));
                }
                let b = Self::slot_u32(*base, num_slots)?;
                let i = Self::slot_u32(*idx, num_slots)?;
                let v = Self::slot_u32(*val, num_slots)?;
                self.emit_checked_linear_addr(b, i, width.byte_len() as u64);
                self.insts.push(WasmInst::LocalGet(v));
                let store_inst = match width {
                    StoreWidth::U8 => WasmInst::I64Store8(WasmMemArg::unaligned(0)),
                    StoreWidth::U16 => WasmInst::I64Store16(WasmMemArg::unaligned(0)),
                    StoreWidth::U32 => WasmInst::I64Store32(WasmMemArg::unaligned(0)),
                    StoreWidth::U64 => WasmInst::I64Store(WasmMemArg::unaligned(0)),
                };
                self.insts.push(store_inst);
                Ok(())
            }
            StoreWorldStmt::StoreBE {
                rc,
                width,
                base,
                idx,
                val,
            } => {
                if *rc != MemRegionClass::Ram {
                    return Err(WasmEmitError::new(
                        "E_WASM_UNSUPPORTED_MMIO",
                        "MMIO volatile stores are not supported on T2_PORTABLE_BYTECODE linear memory",
                    ));
                }
                let b = Self::slot_u32(*base, num_slots)?;
                let i = Self::slot_u32(*idx, num_slots)?;
                let v = Self::slot_u32(*val, num_slots)?;
                self.emit_checked_linear_addr(b, i, width.byte_len() as u64);
                match width {
                    StoreWidth::U8 => {
                        self.insts.push(WasmInst::LocalGet(v));
                        self.insts.push(WasmInst::I64Store8(WasmMemArg::unaligned(0)));
                    }
                    StoreWidth::U16 => {
                        self.emit_bswap_from_local(v, 2);
                        self.insts.push(WasmInst::I64Store16(WasmMemArg::unaligned(0)));
                    }
                    StoreWidth::U32 => {
                        self.emit_bswap_from_local(v, 4);
                        self.insts.push(WasmInst::I64Store32(WasmMemArg::unaligned(0)));
                    }
                    StoreWidth::U64 => {
                        self.emit_bswap_from_local(v, 8);
                        self.insts.push(WasmInst::I64Store(WasmMemArg::unaligned(0)));
                    }
                }
                Ok(())
            }
            StoreWorldStmt::Call {
                dst: _,
                callee_idx,
                callee_hash: _,
                args: _,
            } => Err(WasmEmitError::new(
                "E_WASM_UNSUPPORTED_CALL",
                format!("unresolved built-in Call(callee_idx={callee_idx}) in standalone WASM lowering"),
            )),
            StoreWorldStmt::CallSW {
                dst: _,
                callee_idx,
                callee_hash: _,
                args: _,
            } => Err(WasmEmitError::new(
                "E_WASM_UNSUPPORTED_CALL",
                format!("unresolved CallSW(callee_idx={callee_idx}) in standalone WASM lowering"),
            )),
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                let c = Self::slot_u32(*cond, num_slots)?;
                self.insts.push(WasmInst::LocalGet(c));
                self.insts.push(WasmInst::I64Const(0));
                self.insts.push(WasmInst::I64Ne);
                self.insts.push(WasmInst::If(WasmBlockType::Empty));
                self.block_depth += 1;
                self.lower_stmt(then_body, num_slots)?;
                if !matches!(else_body.as_ref(), StoreWorldStmt::Nop) {
                    self.insts.push(WasmInst::Else);
                    self.lower_stmt(else_body, num_slots)?;
                }
                self.block_depth -= 1;
                self.insts.push(WasmInst::End);
                Ok(())
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let c_slot = Self::slot_u32(*count_slot, num_slots)?;
                let i_slot = Self::slot_u32(*iter_slot, num_slots)?;
                let cnt_local = self.alloc_i64_local()?;

                // Snapshot loop trip count at loop entry (exact match with eval_sw_stmt).
                self.insts.push(WasmInst::LocalGet(c_slot));
                self.insts.push(WasmInst::LocalSet(cnt_local));
                self.insts.push(WasmInst::I64Const(0));
                self.insts.push(WasmInst::LocalSet(i_slot));

                // block $break { loop $cont { if i >=_u cnt break; body; i = i + 1; br $cont } }
                self.insts.push(WasmInst::Block(WasmBlockType::Empty));
                let break_block_level = self.block_depth;
                self.block_depth += 1;
                self.insts.push(WasmInst::Loop(WasmBlockType::Empty));
                self.block_depth += 1;
                self.loop_break_depths.push(break_block_level);

                self.insts.push(WasmInst::LocalGet(i_slot));
                self.insts.push(WasmInst::LocalGet(cnt_local));
                self.insts.push(WasmInst::I64GeU);
                self.insts.push(WasmInst::BrIf(1));

                self.lower_stmt(body, num_slots)?;

                self.insts.push(WasmInst::LocalGet(i_slot));
                self.insts.push(WasmInst::I64Const(1));
                self.insts.push(WasmInst::I64Add);
                self.insts.push(WasmInst::LocalSet(i_slot));
                self.insts.push(WasmInst::Br(0));

                let _ = self.loop_break_depths.pop();
                self.block_depth -= 1;
                self.insts.push(WasmInst::End); // end loop
                self.block_depth -= 1;
                self.insts.push(WasmInst::End); // end block
                Ok(())
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                let c = Self::slot_u32(*cond_slot, num_slots)?;
                let Some(&break_block_level) = self.loop_break_depths.last() else {
                    return Err(WasmEmitError::new(
                        "E_WASM_BREAK_OUTSIDE_LOOP",
                        "BreakIf encountered outside any enclosing ForLoop",
                    ));
                };
                // Target depth = (current block_depth - 1) - break_block_level.
                let rel_depth = self
                    .block_depth
                    .checked_sub(break_block_level + 1)
                    .ok_or_else(|| {
                        WasmEmitError::new(
                            "E_WASM_BREAK_OUTSIDE_LOOP",
                            "internal block depth underflow on BreakIf",
                        )
                    })?;
                self.insts.push(WasmInst::LocalGet(c));
                self.insts.push(WasmInst::I64Const(0));
                self.insts.push(WasmInst::I64Ne);
                self.insts.push(WasmInst::BrIf(rel_depth));
                Ok(())
            }
            StoreWorldStmt::Pair(a, b) => {
                self.lower_stmt(a, num_slots)?;
                self.lower_stmt(b, num_slots)
            }
        }
    }
}

/// Lower a parsed & definite-assignment-checked [`StoreWorldSsaProgram`] into a spec-valid
/// WebAssembly 1.0 module binary stamped with `T2_PORTABLE_BYTECODE` and
/// `HostWasmJitOutsideLeanTcb` metadata.
///
/// The exported WebAssembly function accepts `prog.arity()` `i64` parameters (mapped directly
/// to `StoreWorld` slots `0..arity`) and returns `i64` (`slots[prog.ret_slot()]`).
pub fn lower_store_world_to_wasm(
    prog: &StoreWorldSsaProgram,
    opts: &WasmEmitOptions,
) -> Result<WasmEmittedArtifact, WasmEmitError> {
    let arity = prog.arity();
    let num_slots = prog.num_slots();
    if num_slots < arity || prog.ret_slot() >= num_slots {
        return Err(WasmEmitError::new(
            "E_WASM_INVALID_INDEX",
            format!(
                "invalid StoreWorld slot layout (arity={arity}, num_slots={num_slots}, ret_slot={})",
                prog.ret_slot()
            ),
        ));
    }
    let num_slots_u32 = u32::try_from(num_slots).map_err(|_| {
        WasmEmitError::new("E_WASM_INVALID_INDEX", "StoreWorld num_slots exceeds u32")
    })?;
    let arity_u32 = u32::try_from(arity).map_err(|_| {
        WasmEmitError::new("E_WASM_INVALID_INDEX", "StoreWorld arity exceeds u32")
    })?;
    let ret_slot_u32 = u32::try_from(prog.ret_slot()).map_err(|_| {
        WasmEmitError::new("E_WASM_INVALID_INDEX", "StoreWorld ret_slot exceeds u32")
    })?;

    let mut lowerer = StoreWorldWasmLowerer::new(num_slots_u32)?;
    lowerer.lower_stmt(prog.body(), num_slots)?;
    lowerer.insts.push(WasmInst::LocalGet(ret_slot_u32));
    lowerer.insts.push(WasmInst::End);

    let non_param_i64_locals = lowerer.next_local.saturating_sub(arity_u32);
    let locals = if non_param_i64_locals > 0 {
        vec![WasmLocalDecl {
            count: non_param_i64_locals,
            val_type: WasmValType::I64,
        }]
    } else {
        Vec::new()
    };

    let (policy, memory_limits) = match &opts.memory_mode {
        WasmMemoryMode::Defined {
            limits,
            export_name: _,
        } => (WasmImportPolicy::deny_all(), *limits),
        WasmMemoryMode::Imported {
            module,
            field,
            limits,
        } => {
            let mut p = WasmImportPolicy::deny_all();
            p.allow(module.clone(), field.clone(), WasmImportKind::Memory);
            (p, *limits)
        }
    };

    let mut builder = WasmModuleBuilder::new(policy);
    let mut export_names = Vec::new();
    match &opts.memory_mode {
        WasmMemoryMode::Defined {
            limits,
            export_name,
        } => {
            let mem_idx = builder.add_memory(*limits)?;
            builder.add_export(export_name.clone(), WasmExportKind::Memory, mem_idx)?;
            export_names.push(export_name.clone());
        }
        WasmMemoryMode::Imported {
            module,
            field,
            limits,
        } => {
            let _ = builder.add_import(WasmImportEntry {
                module: module.clone(),
                field: field.clone(),
                desc: WasmImportDesc::Memory(*limits),
            })?;
        }
    }

    let func_type = WasmFuncType {
        params: vec![WasmValType::I64; arity],
        results: vec![WasmValType::I64],
    };
    let func_idx = builder.add_function(
        func_type,
        WasmFuncBody {
            locals,
            instructions: lowerer.insts,
        },
    )?;
    builder.add_export(prog.fn_name(), WasmExportKind::Func, func_idx)?;
    export_names.push(prog.fn_name().to_string());

    let wasm_bytes = builder.build_bytes()?;
    let wasm_raw_blake3 = blake3::hash(&wasm_bytes).to_hex().to_string();
    let wasm_artifact_blake3 = compute_wasm_artifact_blake3(
        prog.ssa_blake3(),
        &wasm_bytes,
        VerificationTier::T2PortableBytecode,
    );

    let metadata = WasmArtifactMetadata {
        schema: "noble-wasm-t2-artifact/v1",
        verification_tier: VerificationTier::T2PortableBytecode,
        host_wasm_jit_outside_lean_tcb: true,
        residual_assumptions: WasmResidualAssumption::canonical_wasm_t2_set(),
        fn_name: prog.fn_name().to_string(),
        arity,
        exports: export_names,
        memory_limits,
        ssa_blake3: prog.ssa_blake3().to_string(),
        wasm_raw_blake3,
        wasm_artifact_blake3,
    };

    Ok(WasmEmittedArtifact {
        wasm_bytes,
        metadata,
    })
}

/// Parse raw `StoreWorld` `.nssa` source and lower it directly to a validated WebAssembly 1.0
/// artifact stamped with `T2_PORTABLE_BYTECODE` + `HostWasmJitOutsideLeanTcb` metadata.
pub fn lower_store_world_source_to_wasm(
    src: &str,
    opts: &WasmEmitOptions,
) -> Result<WasmEmittedArtifact, WasmEmitError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(src, &reg).map_err(|e| {
        WasmEmitError::new("E_WASM_PARSE_NSSA", format!("StoreWorld parse failed: {e}"))
    })?;
    lower_store_world_to_wasm(&prog, opts)
}

fn compute_wasm_artifact_blake3(
    ssa_blake3: &str,
    wasm_bytes: &[u8],
    tier: VerificationTier,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(WASM_MODULE_ARTIFACT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(tier.canonical_name().as_bytes());
    h.update(&[0u8]);
    h.update(ssa_blake3.as_bytes());
    h.update(&[0u8]);
    h.update(&(wasm_bytes.len() as u64).to_le_bytes());
    h.update(wasm_bytes);
    h.finalize().to_hex().to_string()
}

// ============================================================================
// Multi-Function Noble-SSA Module -> WebAssembly 1.0 Compiler (r[WASMCT-RUST-01])
// ============================================================================
// Replaces `tools/noble-wasm-unikernel/nssa-to-wasm.mjs` completely in Rust:
// - Supports multi-function modules (`fn f1(...) -> i64 { ... } fn f2(...) -> i64 { ... }`);
// - Covers 100% of `tools/noble-wasm-unikernel/` kernels (`kernels/*.nssa`, `mandelbrot.nssa`,
//   `noble_snake.nssa`, `rwkv_tiny.nssa`, `pure_unikernel.nssa`);
// - Enforces guarded `i32.wrap_i64` (`check_guarded_i32_wrap_i64`) and pre-wrap linear-memory
//   bounds checks on EVERY `buf`/`slice` access (blocking 64->32 wrap bypass at `0x20000000`
//   and `2^32`);
// - Enforces explicit `WasmImportPolicy` allowlists and stamps honest `T2_PORTABLE_BYTECODE`
//   + `HostWasmJitOutsideLeanTcb` metadata.

#[derive(Clone, Debug)]
struct NssaModTok {
    text: String,
    line: usize,
}

fn tokenize_nssa_module(src: &str) -> Vec<NssaModTok> {
    let mut toks = Vec::new();
    for (line_idx, raw_line) in src.lines().enumerate() {
        let mut code = raw_line;
        if let Some(pos) = code.find("//") {
            code = &code[..pos];
        }
        if let Some(pos) = code.find('#') {
            code = &code[..pos];
        }
        let bytes = code.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            let ch = bytes[i];
            if matches!(ch, b' ' | b'\t' | b'\r' | b'\n') {
                i += 1;
                continue;
            }
            if i + 1 < bytes.len()
                && ((ch == b'-' && bytes[i + 1] == b'>') || (ch == b'.' && bytes[i + 1] == b'.'))
            {
                toks.push(NssaModTok {
                    text: code[i..i + 2].to_string(),
                    line: line_idx + 1,
                });
                i += 2;
                continue;
            }
            if matches!(ch, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';') {
                toks.push(NssaModTok {
                    text: code[i..i + 1].to_string(),
                    line: line_idx + 1,
                });
                i += 1;
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i];
                if matches!(
                    c,
                    b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';'
                ) {
                    break;
                }
                if i + 1 < bytes.len()
                    && ((c == b'-' && bytes[i + 1] == b'>') || (c == b'.' && bytes[i + 1] == b'.'))
                {
                    break;
                }
                i += 1;
            }
            toks.push(NssaModTok {
                text: code[start..i].to_string(),
                line: line_idx + 1,
            });
        }
    }
    toks
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NssaModParamKind {
    I64,
    BufU64,
    BufU8,
}

#[derive(Clone, Debug)]
struct NssaModVarInfo {
    val_type: WasmValType,
    is_param: bool,
}

#[derive(Clone, Copy, Debug)]
enum NssaModOperand {
    Var(usize),
    Imm(i64),
}

#[derive(Clone, Copy, Debug)]
struct NssaModSliceBinding {
    base_op: NssaModOperand,
    len_op: NssaModOperand,
    is_u8: bool,
}

#[derive(Clone, Copy, Debug)]
struct NssaModBinOpMeta {
    inst: WasmInst,
    is_cmp: bool,
}

fn lookup_nssa_mod_binop(op: &str) -> Option<NssaModBinOpMeta> {
    let meta = match op {
        "i64.add" => NssaModBinOpMeta { inst: WasmInst::I64Add, is_cmp: false },
        "i64.sub" => NssaModBinOpMeta { inst: WasmInst::I64Sub, is_cmp: false },
        "i64.mul" => NssaModBinOpMeta { inst: WasmInst::I64Mul, is_cmp: false },
        "i64.div_s" => NssaModBinOpMeta { inst: WasmInst::I64DivS, is_cmp: false },
        "i64.div_u" => NssaModBinOpMeta { inst: WasmInst::I64DivU, is_cmp: false },
        "i64.rem_s" => NssaModBinOpMeta { inst: WasmInst::I64RemS, is_cmp: false },
        "i64.rem_u" => NssaModBinOpMeta { inst: WasmInst::I64RemU, is_cmp: false },
        "i64.and" => NssaModBinOpMeta { inst: WasmInst::I64And, is_cmp: false },
        "i64.or" => NssaModBinOpMeta { inst: WasmInst::I64Or, is_cmp: false },
        "i64.xor" => NssaModBinOpMeta { inst: WasmInst::I64Xor, is_cmp: false },
        "i64.shl" => NssaModBinOpMeta { inst: WasmInst::I64Shl, is_cmp: false },
        "i64.shr" | "i64.shr_u" => NssaModBinOpMeta { inst: WasmInst::I64ShrU, is_cmp: false },
        "i64.shr_s" => NssaModBinOpMeta { inst: WasmInst::I64ShrS, is_cmp: false },
        "i64.eq" => NssaModBinOpMeta { inst: WasmInst::I64Eq, is_cmp: true },
        "i64.ne" => NssaModBinOpMeta { inst: WasmInst::I64Ne, is_cmp: true },
        "i64.lt" | "i64.lt_s" => NssaModBinOpMeta { inst: WasmInst::I64LtS, is_cmp: true },
        "i64.lt_u" | "i64.ult" => NssaModBinOpMeta { inst: WasmInst::I64LtU, is_cmp: true },
        "i64.gt" | "i64.gt_s" => NssaModBinOpMeta { inst: WasmInst::I64GtS, is_cmp: true },
        "i64.gt_u" | "i64.ugt" => NssaModBinOpMeta { inst: WasmInst::I64GtU, is_cmp: true },
        "i64.le" | "i64.le_s" => NssaModBinOpMeta { inst: WasmInst::I64LeS, is_cmp: true },
        "i64.le_u" | "i64.ule" => NssaModBinOpMeta { inst: WasmInst::I64LeU, is_cmp: true },
        "i64.ge" | "i64.ge_s" => NssaModBinOpMeta { inst: WasmInst::I64GeS, is_cmp: true },
        "i64.ge_u" | "i64.uge" => NssaModBinOpMeta { inst: WasmInst::I64GeU, is_cmp: true },
        "i64.slt" => NssaModBinOpMeta { inst: WasmInst::I64LtS, is_cmp: true },
        "i64.sle" => NssaModBinOpMeta { inst: WasmInst::I64LeS, is_cmp: true },
        _ => return None,
    };
    Some(meta)
}

#[derive(Clone, Debug)]
enum NssaModStmt {
    Copy {
        dst: usize,
        src: NssaModOperand,
    },
    PtrOffset {
        dst: usize,
        base: NssaModOperand,
        off: NssaModOperand,
        shift: u32,
    },
    Neg {
        dst: usize,
        arg: NssaModOperand,
    },
    Bin {
        dst: usize,
        meta: NssaModBinOpMeta,
        lhs: NssaModOperand,
        rhs: NssaModOperand,
    },
    BufLoad {
        dst: usize,
        base: NssaModOperand,
        idx: NssaModOperand,
        is_u8: bool,
    },
    BufStore {
        base: NssaModOperand,
        idx: NssaModOperand,
        val: NssaModOperand,
        is_u8: bool,
    },
    SliceLoad {
        dst: usize,
        base: NssaModOperand,
        len: NssaModOperand,
        idx: NssaModOperand,
        is_u8: bool,
    },
    SliceStore {
        base: NssaModOperand,
        len: NssaModOperand,
        idx: NssaModOperand,
        val: NssaModOperand,
        is_u8: bool,
    },
    Ite {
        dst: usize,
        cond: NssaModOperand,
        then_stmts: Vec<NssaModStmt>,
        then_yield: NssaModOperand,
        else_stmts: Vec<NssaModStmt>,
        else_yield: NssaModOperand,
    },
    IfVoid {
        cond: NssaModOperand,
        then_stmts: Vec<NssaModStmt>,
        else_stmts: Vec<NssaModStmt>,
    },
    ForLoop {
        iter_var: usize,
        bound: NssaModOperand,
        acc_init: Option<(usize, NssaModOperand)>,
        body: Vec<NssaModStmt>,
        acc_yield: Option<NssaModOperand>,
        final_dst: Option<usize>,
    },
}

#[derive(Clone, Debug)]
struct NssaModFn {
    name: String,
    params: Vec<(usize, WasmValType)>,
    vars: Vec<NssaModVarInfo>,
    stmts: Vec<NssaModStmt>,
    ret: NssaModOperand,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BlockEndMode {
    Ret,
    Yield,
    None,
}

struct NssaModParser {
    toks: Vec<NssaModTok>,
    pos: usize,
    defined: BTreeSet<String>,
    vars: Vec<NssaModVarInfo>,
    bufs: BTreeMap<String, (usize, NssaModParamKind)>,
    slices: BTreeMap<String, NssaModSliceBinding>,
}

impl NssaModParser {
    fn new(toks: Vec<NssaModTok>) -> Self {
        Self {
            toks,
            pos: 0,
            defined: BTreeSet::new(),
            vars: Vec::new(),
            bufs: BTreeMap::new(),
            slices: BTreeMap::new(),
        }
    }

    fn peek(&self) -> Option<&str> {
        self.toks.get(self.pos).map(|t| t.text.as_str())
    }

    fn cur_line(&self) -> usize {
        self.toks
            .get(self.pos)
            .or_else(|| self.toks.last())
            .map_or(1, |t| t.line)
    }

    fn next_tok(&mut self) -> Result<NssaModTok, WasmEmitError> {
        let Some(t) = self.toks.get(self.pos).cloned() else {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: unexpected EOF in Noble-SSA module", self.cur_line()),
            ));
        };
        self.pos += 1;
        Ok(t)
    }

    fn expect(&mut self, expected: &str) -> Result<NssaModTok, WasmEmitError> {
        let t = self.next_tok()?;
        if t.text != expected {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: expected `{expected}`, got `{}`", t.line, t.text),
            ));
        }
        Ok(t)
    }

    fn skip_semis(&mut self) {
        while self.peek() == Some(";") {
            self.pos += 1;
        }
    }

    fn validate_fn_name(name: &str, line: usize) -> Result<(), WasmEmitError> {
        let bytes = name.as_bytes();
        let valid = !bytes.is_empty()
            && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
            && bytes
                .iter()
                .all(|b| b.is_ascii_alphanumeric() || *b == b'_');
        if !valid {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {line}: invalid Noble-SSA function name `{name}`"),
            ));
        }
        Ok(())
    }

    fn validate_ssa_ident(name: &str, line: usize) -> Result<(), WasmEmitError> {
        let bytes = name.as_bytes();
        let valid = bytes.len() >= 2
            && bytes[0] == b'%'
            && bytes[1..]
                .iter()
                .all(|b| b.is_ascii_alphanumeric() || *b == b'_');
        if !valid {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {line}: invalid Noble-SSA identifier `{name}`"),
            ));
        }
        Ok(())
    }

    fn parse_int_literal(tok: &NssaModTok) -> Result<i64, WasmEmitError> {
        let s = tok.text.as_str();
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
            let u = u64::from_str_radix(hex, 16).map_err(|_| {
                WasmEmitError::new(
                    "E_WASM_PARSE_NSSA",
                    format!("Line {}: invalid 64-bit hex literal `{s}`", tok.line),
                )
            })?;
            return Ok(u as i64);
        }
        s.parse::<i64>().map_err(|_| {
            WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: invalid i64 literal `{s}`", tok.line),
            )
        })
    }

    fn parse_operand(
        &mut self,
        env: &BTreeMap<String, usize>,
    ) -> Result<NssaModOperand, WasmEmitError> {
        let tok = self.next_tok()?;
        if tok.text.starts_with('%') {
            let Some(&id) = env.get(&tok.text) else {
                return Err(WasmEmitError::new(
                    "E_WASM_PARSE_NSSA",
                    format!("Line {}: undefined SSA variable `{}`", tok.line, tok.text),
                ));
            };
            Ok(NssaModOperand::Var(id))
        } else {
            Ok(NssaModOperand::Imm(Self::parse_int_literal(&tok)?))
        }
    }

    fn define_var(
        &mut self,
        name: &str,
        val_type: WasmValType,
        is_param: bool,
        line: usize,
    ) -> Result<usize, WasmEmitError> {
        Self::validate_ssa_ident(name, line)?;
        if !self.defined.insert(name.to_string()) {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {line}: SSA variable `{name}` defined more than once"),
            ));
        }
        let id = self.vars.len();
        self.vars.push(NssaModVarInfo { val_type, is_param });
        Ok(id)
    }

    fn alloc_temp(&mut self, val_type: WasmValType) -> usize {
        let id = self.vars.len();
        self.vars.push(NssaModVarInfo {
            val_type,
            is_param: false,
        });
        id
    }

    fn resolve_buf(
        &self,
        tok: &NssaModTok,
        expected: NssaModParamKind,
    ) -> Result<usize, WasmEmitError> {
        let Some(&(id, kind)) = self.bufs.get(&tok.text) else {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: unknown buffer parameter `{}`", tok.line, tok.text),
            ));
        };
        if kind != expected {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!(
                    "Line {}: buffer `{}` kind mismatch (expected {:?}, got {:?})",
                    tok.line, tok.text, expected, kind
                ),
            ));
        }
        Ok(id)
    }

    fn resolve_slice(
        &self,
        tok: &NssaModTok,
        expected_u8: bool,
    ) -> Result<NssaModSliceBinding, WasmEmitError> {
        let Some(&sb) = self.slices.get(&tok.text) else {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: unknown slice binding `{}`", tok.line, tok.text),
            ));
        };
        if sb.is_u8 != expected_u8 {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: slice `{}` width mismatch", tok.line, tok.text),
            ));
        }
        Ok(sb)
    }

    fn parse_module(&mut self) -> Result<Vec<NssaModFn>, WasmEmitError> {
        let mut fns = Vec::new();
        let mut seen_names = BTreeSet::new();
        while self.peek().is_some() {
            self.skip_semis();
            if self.peek().is_none() {
                break;
            }
            let f = self.parse_fn()?;
            if !seen_names.insert(f.name.clone()) {
                return Err(WasmEmitError::new(
                    "E_WASM_DUPLICATE_EXPORT",
                    format!("duplicate function definition `{}`", f.name),
                ));
            }
            fns.push(f);
        }
        if fns.is_empty() {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                "empty Noble-SSA module (expected at least one `fn ...`)",
            ));
        }
        Ok(fns)
    }

    fn parse_fn(&mut self) -> Result<NssaModFn, WasmEmitError> {
        self.defined.clear();
        self.vars.clear();
        self.bufs.clear();
        self.slices.clear();

        self.expect("fn")?;
        let name_tok = self.next_tok()?;
        Self::validate_fn_name(&name_tok.text, name_tok.line)?;
        let fn_name = name_tok.text;

        self.expect("(")?;
        let mut env = BTreeMap::new();
        let mut params = Vec::new();

        while self.peek() != Some(")") {
            let (pname, line, pkind) = if self.peek() == Some("buf.u8") {
                self.next_tok()?;
                let nt = self.next_tok()?;
                (nt.text, nt.line, NssaModParamKind::BufU8)
            } else if self.peek() == Some("buf") {
                self.next_tok()?;
                let nt = self.next_tok()?;
                (nt.text, nt.line, NssaModParamKind::BufU64)
            } else {
                let nt = self.next_tok()?;
                self.expect(":")?;
                let ty = self.next_tok()?;
                if ty.text != "i64" {
                    return Err(WasmEmitError::new(
                        "E_WASM_PARSE_NSSA",
                        format!("Line {}: unsupported parameter type `{}`", ty.line, ty.text),
                    ));
                }
                (nt.text, nt.line, NssaModParamKind::I64)
            };

            let val_type = match pkind {
                NssaModParamKind::I64 => WasmValType::I64,
                NssaModParamKind::BufU64 | NssaModParamKind::BufU8 => WasmValType::I32,
            };
            let id = self.define_var(&pname, val_type, true, line)?;
            if pkind != NssaModParamKind::I64 {
                self.bufs.insert(pname.clone(), (id, pkind));
            }
            env.insert(pname, id);
            params.push((id, val_type));

            if self.peek() == Some(",") {
                self.next_tok()?;
            } else if self.peek() != Some(")") {
                return Err(WasmEmitError::new(
                    "E_WASM_PARSE_NSSA",
                    format!(
                        "Line {}: expected `,` or `)`, got `{:?}`",
                        self.cur_line(),
                        self.peek()
                    ),
                ));
            }
        }
        self.expect(")")?;
        self.expect("->")?;
        let ret_ty = self.next_tok()?;
        if ret_ty.text != "i64" {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: unsupported return type `{}`", ret_ty.line, ret_ty.text),
            ));
        }

        let (stmts, result) = self.parse_block(&env, BlockEndMode::Ret)?;
        let Some(ret) = result else {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("function `{fn_name}` missing `ret` terminator"),
            ));
        };

        Ok(NssaModFn {
            name: fn_name,
            params,
            vars: self.vars.clone(),
            stmts,
            ret,
        })
    }

    fn parse_iterate_stmt(
        &mut self,
        env: &BTreeMap<String, usize>,
        dst_id: Option<usize>,
    ) -> Result<NssaModStmt, WasmEmitError> {
        self.expect("iterate")?;
        let bound = self.parse_operand(env)?;
        self.expect("(")?;
        let iter_tok = self.next_tok()?;
        let iter_var = self.define_var(&iter_tok.text, WasmValType::I64, false, iter_tok.line)?;
        let mut body_env = env.clone();
        body_env.insert(iter_tok.text.clone(), iter_var);

        let mut acc_inits = Vec::new();
        while self.peek() == Some(",") {
            self.next_tok()?;
            let acc_tok = self.next_tok()?;
            let acc_id = self.define_var(&acc_tok.text, WasmValType::I64, false, acc_tok.line)?;
            self.expect("=")?;
            let init_op = self.parse_operand(env)?;
            body_env.insert(acc_tok.text, acc_id);
            acc_inits.push((acc_id, init_op));
        }
        self.expect(")")?;

        if acc_inits.is_empty() {
            if dst_id.is_some() {
                return Err(WasmEmitError::new(
                    "E_WASM_PARSE_NSSA",
                    format!(
                        "Line {}: `iterate` result binding requires an accumulator",
                        iter_tok.line
                    ),
                ));
            }
            let (body, _) = self.parse_block(&body_env, BlockEndMode::None)?;
            return Ok(NssaModStmt::ForLoop {
                iter_var,
                bound,
                acc_init: None,
                body,
                acc_yield: None,
                final_dst: None,
            });
        }

        if acc_inits.len() > 1 {
            return Err(WasmEmitError::new(
                "E_UNSUPPORTED_MULTI_ACCUMULATOR",
                format!(
                    "Line {}: E_UNSUPPORTED_MULTI_ACCUMULATOR: `iterate` supports at most 1 accumulator (got {})",
                    iter_tok.line,
                    acc_inits.len()
                ),
            ));
        }

        let Some(final_dst) = dst_id else {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!(
                    "Line {}: `iterate` with accumulator must bind `%dst = iterate ...`",
                    iter_tok.line
                ),
            ));
        };
        let (body, result) = self.parse_block(&body_env, BlockEndMode::Yield)?;
        let Some(yield_op) = result else {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: missing `yield` in `iterate` body", iter_tok.line),
            ));
        };
        Ok(NssaModStmt::ForLoop {
            iter_var,
            bound,
            acc_init: Some(acc_inits[0]),
            body,
            acc_yield: Some(yield_op),
            final_dst: Some(final_dst),
        })
    }

    fn parse_for_stmt(&mut self, env: &BTreeMap<String, usize>) -> Result<NssaModStmt, WasmEmitError> {
        self.expect("for")?;
        let iter_tok = self.next_tok()?;
        let iter_var = self.define_var(&iter_tok.text, WasmValType::I64, false, iter_tok.line)?;
        let sep = self.next_tok()?;
        if sep.text != "=" && sep.text != "in" {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: expected `=` or `in` in `for` loop, got `{}`", sep.line, sep.text),
            ));
        }
        let start_tok = self.next_tok()?;
        if Self::parse_int_literal(&start_tok)? != 0 {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: `for` loop must start at 0", start_tok.line),
            ));
        }
        self.expect("..")?;
        let bound = self.parse_operand(env)?;
        let mut body_env = env.clone();
        body_env.insert(iter_tok.text, iter_var);
        let (body, _) = self.parse_block(&body_env, BlockEndMode::None)?;
        Ok(NssaModStmt::ForLoop {
            iter_var,
            bound,
            acc_init: None,
            body,
            acc_yield: None,
            final_dst: None,
        })
    }

    fn parse_block(
        &mut self,
        parent_env: &BTreeMap<String, usize>,
        end_mode: BlockEndMode,
    ) -> Result<(Vec<NssaModStmt>, Option<NssaModOperand>), WasmEmitError> {
        self.expect("{")?;
        let mut env = parent_env.clone();
        let mut stmts = Vec::new();
        let mut result = None;

        loop {
            self.skip_semis();
            let Some(tok_str) = self.peek().map(ToOwned::to_owned) else {
                return Err(WasmEmitError::new(
                    "E_WASM_PARSE_NSSA",
                    format!("Line {}: unclosed `{{` block", self.cur_line()),
                ));
            };
            if tok_str == "}" {
                self.next_tok()?;
                break;
            }
            if tok_str == "yield" {
                let yt = self.next_tok()?;
                if end_mode != BlockEndMode::Yield {
                    return Err(WasmEmitError::new(
                        "E_WASM_PARSE_NSSA",
                        format!("Line {}: unexpected `yield` in this block", yt.line),
                    ));
                }
                result = Some(self.parse_operand(&env)?);
                self.skip_semis();
                self.expect("}")?;
                break;
            }
            if tok_str == "ret" || tok_str == "return" {
                let rt = self.next_tok()?;
                if end_mode != BlockEndMode::Ret {
                    return Err(WasmEmitError::new(
                        "E_WASM_PARSE_NSSA",
                        format!("Line {}: unexpected `{}` inside nested block", rt.line, rt.text),
                    ));
                }
                result = Some(self.parse_operand(&env)?);
                self.skip_semis();
                self.expect("}")?;
                break;
            }
            if tok_str == "buf.store.u8" || tok_str == "buf.store" {
                let op_tok = self.next_tok()?;
                let is_u8 = op_tok.text == "buf.store.u8";
                let buf_tok = self.next_tok()?;
                let buf_id = self.resolve_buf(
                    &buf_tok,
                    if is_u8 { NssaModParamKind::BufU8 } else { NssaModParamKind::BufU64 },
                )?;
                self.expect(",")?;
                let idx = self.parse_operand(&env)?;
                self.expect(",")?;
                let val = self.parse_operand(&env)?;
                stmts.push(NssaModStmt::BufStore {
                    base: NssaModOperand::Var(buf_id),
                    idx,
                    val,
                    is_u8,
                });
                continue;
            }
            if tok_str == "slice.store.u8" || tok_str == "slice.store" {
                let op_tok = self.next_tok()?;
                let is_u8 = op_tok.text == "slice.store.u8";
                let sl_tok = self.next_tok()?;
                let sb = self.resolve_slice(&sl_tok, is_u8)?;
                self.expect(",")?;
                let idx = self.parse_operand(&env)?;
                self.expect(",")?;
                let val = self.parse_operand(&env)?;
                stmts.push(NssaModStmt::SliceStore {
                    base: sb.base_op,
                    len: sb.len_op,
                    idx,
                    val,
                    is_u8,
                });
                continue;
            }
            if tok_str == "iterate" {
                stmts.push(self.parse_iterate_stmt(&env, None)?);
                continue;
            }
            if tok_str == "for" {
                stmts.push(self.parse_for_stmt(&env)?);
                continue;
            }
            if tok_str == "if" {
                self.next_tok()?;
                let cond = self.parse_operand(&env)?;
                let (then_stmts, _) = self.parse_block(&env, BlockEndMode::None)?;
                let else_stmts = if self.peek() == Some("else") {
                    self.next_tok()?;
                    self.parse_block(&env, BlockEndMode::None)?.0
                } else {
                    Vec::new()
                };
                stmts.push(NssaModStmt::IfVoid {
                    cond,
                    then_stmts,
                    else_stmts,
                });
                continue;
            }
            if tok_str.starts_with('%') {
                let dst_tok = self.next_tok()?;
                self.expect("=")?;
                let Some(rhs) = self.peek().map(ToOwned::to_owned) else {
                    return Err(WasmEmitError::new(
                        "E_WASM_PARSE_NSSA",
                        format!("Line {}: unexpected EOF after `=`", dst_tok.line),
                    ));
                };
                if rhs == "slice.view.u8" || rhs == "slice.view" {
                    let op_tok = self.next_tok()?;
                    let is_u8 = op_tok.text == "slice.view.u8";
                    let buf_tok = self.next_tok()?;
                    let buf_id = self.resolve_buf(
                        &buf_tok,
                        if is_u8 { NssaModParamKind::BufU8 } else { NssaModParamKind::BufU64 },
                    )?;
                    self.expect(",")?;
                    let off = self.parse_operand(&env)?;
                    self.expect(",")?;
                    let len = self.parse_operand(&env)?;

                    let zero_imm = NssaModOperand::Imm(0);
                    let off_non_neg = matches!(off, NssaModOperand::Imm(v) if v >= 0);
                    let len_non_neg = matches!(len, NssaModOperand::Imm(v) if v >= 0);
                    let (safe_off, safe_len) = if !off_non_neg || !len_non_neg {
                        let off_neg_id = self.alloc_temp(WasmValType::I64);
                        let len_neg_id = self.alloc_temp(WasmValType::I64);
                        let bad_id = self.alloc_temp(WasmValType::I64);
                        let safe_off_id = self.alloc_temp(WasmValType::I64);
                        let safe_len_id = self.alloc_temp(WasmValType::I64);
                        stmts.push(NssaModStmt::Bin {
                            dst: off_neg_id,
                            meta: NssaModBinOpMeta { inst: WasmInst::I64LtS, is_cmp: true },
                            lhs: off,
                            rhs: zero_imm,
                        });
                        stmts.push(NssaModStmt::Bin {
                            dst: len_neg_id,
                            meta: NssaModBinOpMeta { inst: WasmInst::I64LtS, is_cmp: true },
                            lhs: len,
                            rhs: zero_imm,
                        });
                        stmts.push(NssaModStmt::Bin {
                            dst: bad_id,
                            meta: NssaModBinOpMeta { inst: WasmInst::I64Or, is_cmp: false },
                            lhs: NssaModOperand::Var(off_neg_id),
                            rhs: NssaModOperand::Var(len_neg_id),
                        });
                        stmts.push(NssaModStmt::Ite {
                            dst: safe_off_id,
                            cond: NssaModOperand::Var(bad_id),
                            then_stmts: Vec::new(),
                            then_yield: zero_imm,
                            else_stmts: Vec::new(),
                            else_yield: off,
                        });
                        stmts.push(NssaModStmt::Ite {
                            dst: safe_len_id,
                            cond: NssaModOperand::Var(bad_id),
                            then_stmts: Vec::new(),
                            then_yield: zero_imm,
                            else_stmts: Vec::new(),
                            else_yield: len,
                        });
                        (NssaModOperand::Var(safe_off_id), NssaModOperand::Var(safe_len_id))
                    } else {
                        (off, len)
                    };

                    let mut base_op = NssaModOperand::Var(buf_id);
                    if !matches!(safe_off, NssaModOperand::Imm(0)) {
                        let ptr_id = self.alloc_temp(WasmValType::I32);
                        stmts.push(NssaModStmt::PtrOffset {
                            dst: ptr_id,
                            base: base_op,
                            off: safe_off,
                            shift: if is_u8 { 0 } else { 3 },
                        });
                        base_op = NssaModOperand::Var(ptr_id);
                    }
                    Self::validate_ssa_ident(&dst_tok.text, dst_tok.line)?;
                    if !self.defined.insert(dst_tok.text.clone()) {
                        return Err(WasmEmitError::new(
                            "E_WASM_PARSE_NSSA",
                            format!(
                                "Line {}: slice binding `{}` defined more than once",
                                dst_tok.line, dst_tok.text
                            ),
                        ));
                    }
                    self.slices.insert(
                        dst_tok.text,
                        NssaModSliceBinding {
                            base_op,
                            len_op: safe_len,
                            is_u8,
                        },
                    );
                    continue;
                }
                if rhs == "slice.len.u8" || rhs == "slice.len" {
                    let op_tok = self.next_tok()?;
                    let is_u8 = op_tok.text == "slice.len.u8";
                    let dst_id = self.define_var(&dst_tok.text, WasmValType::I64, false, dst_tok.line)?;
                    let sl_tok = self.next_tok()?;
                    let sb = self.resolve_slice(&sl_tok, is_u8)?;
                    stmts.push(NssaModStmt::Copy {
                        dst: dst_id,
                        src: sb.len_op,
                    });
                    env.insert(dst_tok.text, dst_id);
                    continue;
                }
                if rhs == "buf.load.u8" || rhs == "buf.load" {
                    let op_tok = self.next_tok()?;
                    let is_u8 = op_tok.text == "buf.load.u8";
                    let dst_id = self.define_var(&dst_tok.text, WasmValType::I64, false, dst_tok.line)?;
                    let buf_tok = self.next_tok()?;
                    let buf_id = self.resolve_buf(
                        &buf_tok,
                        if is_u8 { NssaModParamKind::BufU8 } else { NssaModParamKind::BufU64 },
                    )?;
                    self.expect(",")?;
                    let idx = self.parse_operand(&env)?;
                    stmts.push(NssaModStmt::BufLoad {
                        dst: dst_id,
                        base: NssaModOperand::Var(buf_id),
                        idx,
                        is_u8,
                    });
                    env.insert(dst_tok.text, dst_id);
                    continue;
                }
                if rhs == "slice.load.u8" || rhs == "slice.load" {
                    let op_tok = self.next_tok()?;
                    let is_u8 = op_tok.text == "slice.load.u8";
                    let dst_id = self.define_var(&dst_tok.text, WasmValType::I64, false, dst_tok.line)?;
                    let sl_tok = self.next_tok()?;
                    let sb = self.resolve_slice(&sl_tok, is_u8)?;
                    self.expect(",")?;
                    let idx = self.parse_operand(&env)?;
                    stmts.push(NssaModStmt::SliceLoad {
                        dst: dst_id,
                        base: sb.base_op,
                        len: sb.len_op,
                        idx,
                        is_u8,
                    });
                    env.insert(dst_tok.text, dst_id);
                    continue;
                }
                if rhs == "if" {
                    self.next_tok()?;
                    let dst_id = self.define_var(&dst_tok.text, WasmValType::I64, false, dst_tok.line)?;
                    let cond = self.parse_operand(&env)?;
                    let (then_stmts, then_res) = self.parse_block(&env, BlockEndMode::Yield)?;
                    self.expect("else")?;
                    let (else_stmts, else_res) = self.parse_block(&env, BlockEndMode::Yield)?;
                    let (Some(then_yield), Some(else_yield)) = (then_res, else_res) else {
                        return Err(WasmEmitError::new(
                            "E_WASM_PARSE_NSSA",
                            format!("Line {}: missing `yield` in `if`/`else` expression", dst_tok.line),
                        ));
                    };
                    stmts.push(NssaModStmt::Ite {
                        dst: dst_id,
                        cond,
                        then_stmts,
                        then_yield,
                        else_stmts,
                        else_yield,
                    });
                    env.insert(dst_tok.text, dst_id);
                    continue;
                }
                if rhs == "iterate" {
                    let dst_id = self.define_var(&dst_tok.text, WasmValType::I64, false, dst_tok.line)?;
                    let stmt = self.parse_iterate_stmt(&env, Some(dst_id))?;
                    stmts.push(stmt);
                    env.insert(dst_tok.text, dst_id);
                    continue;
                }
                let dst_id = self.define_var(&dst_tok.text, WasmValType::I64, false, dst_tok.line)?;
                let op_tok = self.next_tok()?;
                let mut args = vec![self.parse_operand(&env)?];
                while self.peek() == Some(",") {
                    self.next_tok()?;
                    args.push(self.parse_operand(&env)?);
                }
                if op_tok.text == "i64.neg" && args.len() == 1 {
                    stmts.push(NssaModStmt::Neg {
                        dst: dst_id,
                        arg: args[0],
                    });
                } else if let Some(meta) = lookup_nssa_mod_binop(&op_tok.text) {
                    if args.len() != 2 {
                        return Err(WasmEmitError::new(
                            "E_WASM_PARSE_NSSA",
                            format!(
                                "Line {}: op `{}` requires 2 args, got {}",
                                op_tok.line,
                                op_tok.text,
                                args.len()
                            ),
                        ));
                    }
                    stmts.push(NssaModStmt::Bin {
                        dst: dst_id,
                        meta,
                        lhs: args[0],
                        rhs: args[1],
                    });
                } else {
                    return Err(WasmEmitError::new(
                        "E_WASM_PARSE_NSSA",
                        format!(
                            "Line {}: unsupported Noble-SSA op `{}` with {} arg(s)",
                            op_tok.line,
                            op_tok.text,
                            args.len()
                        ),
                    ));
                }
                env.insert(dst_tok.text, dst_id);
                continue;
            }
            let bad = self.next_tok()?;
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                format!("Line {}: unexpected token `{}` in Noble-SSA block", bad.line, bad.text),
            ));
        }

        if end_mode == BlockEndMode::Ret && result.is_none() {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                "missing `ret` at end of function body",
            ));
        }
        if end_mode == BlockEndMode::Yield && result.is_none() {
            return Err(WasmEmitError::new(
                "E_WASM_PARSE_NSSA",
                "missing `yield` at end of block",
            ));
        }
        Ok((stmts, result))
    }
}

struct NssaModFuncCodegen<'a> {
    f: &'a NssaModFn,
    local_idx: Vec<u32>,
    tmp_ea_local: u32,
    insts: Vec<WasmInst>,
}

impl<'a> NssaModFuncCodegen<'a> {
    fn compile(f: &'a NssaModFn) -> Result<(WasmFuncType, WasmFuncBody), WasmEmitError> {
        let mut local_idx = vec![0u32; f.vars.len()];
        let mut next_idx: u32 = 0;
        let mut param_types = Vec::with_capacity(f.params.len());
        for &(id, vt) in &f.params {
            local_idx[id] = next_idx;
            next_idx = next_idx
                .checked_add(1)
                .ok_or_else(|| WasmEmitError::new("E_WASM_INVALID_INDEX", "local index overflow"))?;
            param_types.push(vt);
        }
        let mut non_param_types = Vec::new();
        for (id, info) in f.vars.iter().enumerate() {
            if !info.is_param {
                local_idx[id] = next_idx;
                next_idx = next_idx.checked_add(1).ok_or_else(|| {
                    WasmEmitError::new("E_WASM_INVALID_INDEX", "local index overflow")
                })?;
                non_param_types.push(info.val_type);
            }
        }
        // Dedicated i64 scratch local for guarded `i32.wrap_i64` effective addresses.
        let tmp_ea_local = next_idx;
        non_param_types.push(WasmValType::I64);

        let mut cg = Self {
            f,
            local_idx,
            tmp_ea_local,
            insts: Vec::new(),
        };
        cg.emit_stmts(&f.stmts);
        cg.emit_i64_op(f.ret);
        cg.insts.push(WasmInst::End);

        // Run-length compress non-param local declarations.
        let mut locals: Vec<WasmLocalDecl> = Vec::new();
        for vt in non_param_types {
            if let Some(last) = locals.last_mut() {
                if last.val_type == vt {
                    last.count += 1;
                    continue;
                }
            }
            locals.push(WasmLocalDecl {
                count: 1,
                val_type: vt,
            });
        }

        let func_type = WasmFuncType {
            params: param_types,
            results: vec![WasmValType::I64],
        };
        let body = WasmFuncBody {
            locals,
            instructions: cg.insts,
        };
        Ok((func_type, body))
    }

    fn emit_i64_op(&mut self, op: NssaModOperand) {
        match op {
            NssaModOperand::Imm(v) => self.insts.push(WasmInst::I64Const(v)),
            NssaModOperand::Var(id) => {
                let lidx = self.local_idx[id];
                self.insts.push(WasmInst::LocalGet(lidx));
                if self.f.vars[id].val_type == WasmValType::I32 {
                    self.insts.push(WasmInst::I64ExtendI32U);
                }
            }
        }
    }

    fn emit_ptr_op_as_i64(&mut self, op: NssaModOperand) {
        match op {
            NssaModOperand::Imm(v) => {
                self.insts.push(WasmInst::I64Const((v as u32) as i64));
            }
            NssaModOperand::Var(id) => {
                let lidx = self.local_idx[id];
                self.insts.push(WasmInst::LocalGet(lidx));
                if self.f.vars[id].val_type == WasmValType::I32 {
                    self.insts.push(WasmInst::I64ExtendI32U);
                }
            }
        }
    }

    fn emit_ptr_op_i32(&mut self, op: NssaModOperand) {
        match op {
            NssaModOperand::Imm(v) => self.insts.push(WasmInst::I32Const(v as i32)),
            NssaModOperand::Var(id) => {
                let lidx = self.local_idx[id];
                if self.f.vars[id].val_type == WasmValType::I32 {
                    self.insts.push(WasmInst::LocalGet(lidx));
                } else {
                    self.insts.push(WasmInst::LocalGet(lidx));
                    self.insts.push(WasmInst::LocalSet(self.tmp_ea_local));
                    emit_guarded_i32_wrap_i64(self.tmp_ea_local, &mut self.insts);
                }
            }
        }
    }

    /// Push `i32` condition (`1` iff `idx <=_u max_idx` AND `base + (idx << shift) + elem_size <=_u mem_bytes`,
    /// and if `require_u32_ptr`, `base + (idx << shift) <=_u 0xffff_ffff`).
    fn emit_checked_mem_fit_cond(
        &mut self,
        base: NssaModOperand,
        idx: NssaModOperand,
        shift: u32,
        elem_size: i64,
        require_u32_ptr: bool,
    ) {
        let max_idx: i64 = if shift == 3 { 0x1fff_ffff } else { 0xffff_ffff };

        // 1. idx <=_u max_idx
        self.emit_i64_op(idx);
        self.insts.push(WasmInst::I64Const(max_idx));
        self.insts.push(WasmInst::I64LeU);

        // 2. tmp_ea = i64.extend_i32_u(base) + (idx << shift)
        self.emit_ptr_op_as_i64(base);
        self.emit_i64_op(idx);
        if shift > 0 {
            self.insts.push(WasmInst::I64Const(i64::from(shift)));
            self.insts.push(WasmInst::I64Shl);
        }
        self.insts.push(WasmInst::I64Add);
        self.insts.push(WasmInst::LocalTee(self.tmp_ea_local));

        if elem_size > 0 {
            self.insts.push(WasmInst::I64Const(elem_size));
            self.insts.push(WasmInst::I64Add);
        }
        self.insts.push(WasmInst::MemorySize);
        self.insts.push(WasmInst::I64ExtendI32U);
        self.insts.push(WasmInst::I64Const(16));
        self.insts.push(WasmInst::I64Shl);
        self.insts.push(WasmInst::I64LeU);
        self.insts.push(WasmInst::I32And);

        if require_u32_ptr {
            self.insts.push(WasmInst::LocalGet(self.tmp_ea_local));
            self.insts.push(WasmInst::I64Const(0xffff_ffff));
            self.insts.push(WasmInst::I64LeU);
            self.insts.push(WasmInst::I32And);
        }
    }

    fn emit_trap_unless_mem_fits(
        &mut self,
        base: NssaModOperand,
        idx: NssaModOperand,
        shift: u32,
        elem_size: i64,
        require_u32_ptr: bool,
    ) {
        self.emit_checked_mem_fit_cond(base, idx, shift, elem_size, require_u32_ptr);
        self.insts.push(WasmInst::I32Eqz);
        self.insts.push(WasmInst::If(WasmBlockType::Empty));
        self.insts.push(WasmInst::Unreachable);
        self.insts.push(WasmInst::End);
    }

    /// Push a proven-in-bounds `i32` effective byte address onto the stack, returning any
    /// constant memarg offset. Every `i32.wrap_i64` uses canonical `emit_guarded_i32_wrap_i64`.
    fn emit_effective_addr(&mut self, base: NssaModOperand, idx: NssaModOperand, shift: u32) -> u32 {
        let max_idx: i64 = if shift == 3 { 0x1fff_ffff } else { 0xffff_ffff };
        let elem_size: i64 = 1i64 << shift;
        if let NssaModOperand::Imm(v) = idx {
            if v < 0 || v > max_idx {
                self.insts.push(WasmInst::Unreachable);
                self.insts.push(WasmInst::I32Const(0));
                return 0;
            }
            self.emit_ptr_op_i32(base);
            return (v << shift) as u32;
        }
        self.emit_trap_unless_mem_fits(base, idx, shift, elem_size, true);
        // `tmp_ea_local` already holds `i64.extend_i32_u(base) + (idx << shift) <= 0xffff_ffff`.
        emit_guarded_i32_wrap_i64(self.tmp_ea_local, &mut self.insts);
        0
    }

    fn emit_slice_in_bounds_cond(
        &mut self,
        base: NssaModOperand,
        idx: NssaModOperand,
        len: NssaModOperand,
        shift: u32,
    ) {
        let elem_size: i64 = 1i64 << shift;
        // (len >=_s 0) && (idx <_u len) && mem_fits(base, idx, shift, elem_size, true)
        self.emit_i64_op(len);
        self.insts.push(WasmInst::I64Const(0));
        self.insts.push(WasmInst::I64GeS);

        self.emit_i64_op(idx);
        self.emit_i64_op(len);
        self.insts.push(WasmInst::I64LtU);
        self.insts.push(WasmInst::I32And);

        self.emit_checked_mem_fit_cond(base, idx, shift, elem_size, true);
        self.insts.push(WasmInst::I32And);
    }

    fn emit_stmts(&mut self, stmts: &[NssaModStmt]) {
        for s in stmts {
            self.emit_stmt(s);
        }
    }

    fn emit_stmt(&mut self, s: &NssaModStmt) {
        match s {
            NssaModStmt::Copy { dst, src } => {
                self.emit_i64_op(*src);
                self.insts.push(WasmInst::LocalSet(self.local_idx[*dst]));
            }
            NssaModStmt::PtrOffset {
                dst,
                base,
                off,
                shift,
            } => {
                self.emit_trap_unless_mem_fits(*base, *off, *shift, 0, true);
                emit_guarded_i32_wrap_i64(self.tmp_ea_local, &mut self.insts);
                self.insts.push(WasmInst::LocalSet(self.local_idx[*dst]));
            }
            NssaModStmt::Neg { dst, arg } => {
                self.insts.push(WasmInst::I64Const(0));
                self.emit_i64_op(*arg);
                self.insts.push(WasmInst::I64Sub);
                self.insts.push(WasmInst::LocalSet(self.local_idx[*dst]));
            }
            NssaModStmt::Bin {
                dst,
                meta,
                lhs,
                rhs,
            } => {
                self.emit_i64_op(*lhs);
                self.emit_i64_op(*rhs);
                self.insts.push(meta.inst);
                if meta.is_cmp {
                    self.insts.push(WasmInst::I64ExtendI32U);
                }
                self.insts.push(WasmInst::LocalSet(self.local_idx[*dst]));
            }
            NssaModStmt::BufLoad {
                dst,
                base,
                idx,
                is_u8,
            } => {
                let shift = if *is_u8 { 0 } else { 3 };
                let off = self.emit_effective_addr(*base, *idx, shift);
                if *is_u8 {
                    self.insts.push(WasmInst::I64Load8U(WasmMemArg { align_log2: 0, offset: off }));
                } else {
                    self.insts.push(WasmInst::I64Load(WasmMemArg { align_log2: 3, offset: off }));
                }
                self.insts.push(WasmInst::LocalSet(self.local_idx[*dst]));
            }
            NssaModStmt::BufStore {
                base,
                idx,
                val,
                is_u8,
            } => {
                let shift = if *is_u8 { 0 } else { 3 };
                let off = self.emit_effective_addr(*base, *idx, shift);
                self.emit_i64_op(*val);
                if *is_u8 {
                    self.insts.push(WasmInst::I64Store8(WasmMemArg { align_log2: 0, offset: off }));
                } else {
                    self.insts.push(WasmInst::I64Store(WasmMemArg { align_log2: 3, offset: off }));
                }
            }
            NssaModStmt::SliceLoad {
                dst,
                base,
                len,
                idx,
                is_u8,
            } => {
                let shift = if *is_u8 { 0 } else { 3 };
                self.emit_slice_in_bounds_cond(*base, *idx, *len, shift);
                self.insts.push(WasmInst::If(WasmBlockType::Val(WasmValType::I64)));
                let off = self.emit_effective_addr(*base, *idx, shift);
                if *is_u8 {
                    self.insts.push(WasmInst::I64Load8U(WasmMemArg { align_log2: 0, offset: off }));
                } else {
                    self.insts.push(WasmInst::I64Load(WasmMemArg { align_log2: 3, offset: off }));
                }
                self.insts.push(WasmInst::Else);
                self.insts.push(WasmInst::I64Const(0));
                self.insts.push(WasmInst::End);
                self.insts.push(WasmInst::LocalSet(self.local_idx[*dst]));
            }
            NssaModStmt::SliceStore {
                base,
                len,
                idx,
                val,
                is_u8,
            } => {
                let shift = if *is_u8 { 0 } else { 3 };
                self.emit_slice_in_bounds_cond(*base, *idx, *len, shift);
                self.insts.push(WasmInst::If(WasmBlockType::Empty));
                let off = self.emit_effective_addr(*base, *idx, shift);
                self.emit_i64_op(*val);
                if *is_u8 {
                    self.insts.push(WasmInst::I64Store8(WasmMemArg { align_log2: 0, offset: off }));
                } else {
                    self.insts.push(WasmInst::I64Store(WasmMemArg { align_log2: 3, offset: off }));
                }
                self.insts.push(WasmInst::End);
            }
            NssaModStmt::Ite {
                dst,
                cond,
                then_stmts,
                then_yield,
                else_stmts,
                else_yield,
            } => {
                self.emit_i64_op(*cond);
                self.insts.push(WasmInst::I64Const(0));
                self.insts.push(WasmInst::I64Ne);
                self.insts.push(WasmInst::If(WasmBlockType::Val(WasmValType::I64)));
                self.emit_stmts(then_stmts);
                self.emit_i64_op(*then_yield);
                self.insts.push(WasmInst::Else);
                self.emit_stmts(else_stmts);
                self.emit_i64_op(*else_yield);
                self.insts.push(WasmInst::End);
                self.insts.push(WasmInst::LocalSet(self.local_idx[*dst]));
            }
            NssaModStmt::IfVoid {
                cond,
                then_stmts,
                else_stmts,
            } => {
                self.emit_i64_op(*cond);
                self.insts.push(WasmInst::I64Const(0));
                self.insts.push(WasmInst::I64Ne);
                self.insts.push(WasmInst::If(WasmBlockType::Empty));
                self.emit_stmts(then_stmts);
                if !else_stmts.is_empty() {
                    self.insts.push(WasmInst::Else);
                    self.emit_stmts(else_stmts);
                }
                self.insts.push(WasmInst::End);
            }
            NssaModStmt::ForLoop {
                iter_var,
                bound,
                acc_init,
                body,
                acc_yield,
                final_dst,
            } => {
                self.insts.push(WasmInst::I64Const(0));
                self.insts.push(WasmInst::LocalSet(self.local_idx[*iter_var]));
                if let Some((acc_id, init_op)) = *acc_init {
                    self.emit_i64_op(init_op);
                    self.insts.push(WasmInst::LocalSet(self.local_idx[acc_id]));
                }

                self.insts.push(WasmInst::Block(WasmBlockType::Empty));
                self.insts.push(WasmInst::Loop(WasmBlockType::Empty));

                self.insts.push(WasmInst::LocalGet(self.local_idx[*iter_var]));
                self.emit_i64_op(*bound);
                self.insts.push(WasmInst::I64GeS);
                self.insts.push(WasmInst::BrIf(1));

                self.emit_stmts(body);

                if let (Some((acc_id, _)), Some(yield_op)) = (*acc_init, *acc_yield) {
                    self.emit_i64_op(yield_op);
                    self.insts.push(WasmInst::LocalSet(self.local_idx[acc_id]));
                }

                self.insts.push(WasmInst::LocalGet(self.local_idx[*iter_var]));
                self.insts.push(WasmInst::I64Const(1));
                self.insts.push(WasmInst::I64Add);
                self.insts.push(WasmInst::LocalSet(self.local_idx[*iter_var]));
                self.insts.push(WasmInst::Br(0));

                self.insts.push(WasmInst::End);
                self.insts.push(WasmInst::End);

                if let (Some((acc_id, _)), Some(dst_id)) = (*acc_init, *final_dst) {
                    self.insts.push(WasmInst::LocalGet(self.local_idx[acc_id]));
                    self.insts.push(WasmInst::LocalSet(self.local_idx[dst_id]));
                }
            }
        }
    }
}

/// Compile a multi-function Noble-SSA `.nssa` source string into a validated WebAssembly 1.0
/// module binary with explicit import allowlist, guarded `i32.wrap_i64`, multi-function exports,
/// and honest `T2_PORTABLE_BYTECODE` + `HostWasmJitOutsideLeanTcb` metadata.
pub fn compile_nssa_module_to_wasm(
    src: &str,
    opts: &WasmEmitOptions,
) -> Result<WasmEmittedArtifact, WasmEmitError> {
    let policy = match &opts.memory_mode {
        WasmMemoryMode::Defined {
            limits: _,
            export_name: _,
        } => WasmImportPolicy::deny_all(),
        WasmMemoryMode::Imported {
            module,
            field,
            limits: _,
        } => {
            let mut p = WasmImportPolicy::deny_all();
            p.allow(module.clone(), field.clone(), WasmImportKind::Memory);
            p
        }
    };
    compile_nssa_module_with_policy(src, opts, &policy)
}

/// Compile a multi-function Noble-SSA `.nssa` source string under an explicit caller-supplied
/// [`WasmImportPolicy`] allowlist (fail-closed `E_WASM_UNDECLARED_IMPORT` if the memory mode
/// requires an import disallowed by `policy`).
pub fn compile_nssa_module_with_policy(
    src: &str,
    opts: &WasmEmitOptions,
    policy: &WasmImportPolicy,
) -> Result<WasmEmittedArtifact, WasmEmitError> {
    let toks = tokenize_nssa_module(src);
    if toks.is_empty() {
        return Err(WasmEmitError::new(
            "E_WASM_PARSE_NSSA",
            "empty Noble-SSA source",
        ));
    }
    let mut parser = NssaModParser::new(toks);
    let fns = parser.parse_module()?;

    let mut builder = WasmModuleBuilder::new(policy.clone());
    let mut export_names = Vec::new();
    let memory_limits = match &opts.memory_mode {
        WasmMemoryMode::Defined {
            limits,
            export_name,
        } => {
            let mem_idx = builder.add_memory(*limits)?;
            builder.add_export(export_name.clone(), WasmExportKind::Memory, mem_idx)?;
            export_names.push(export_name.clone());
            *limits
        }
        WasmMemoryMode::Imported {
            module,
            field,
            limits,
        } => {
            let _ = builder.add_import(WasmImportEntry {
                module: module.clone(),
                field: field.clone(),
                desc: WasmImportDesc::Memory(*limits),
            })?;
            *limits
        }
    };

    for f in &fns {
        let (func_type, body) = NssaModFuncCodegen::compile(f)?;
        let func_idx = builder.add_function(func_type, body)?;
        builder.add_export(f.name.clone(), WasmExportKind::Func, func_idx)?;
        export_names.push(f.name.clone());
    }

    let wasm_bytes = builder.build_bytes()?;
    let ssa_blake3 = blake3::hash(src.as_bytes()).to_hex().to_string();
    let wasm_raw_blake3 = blake3::hash(&wasm_bytes).to_hex().to_string();
    let wasm_artifact_blake3 = compute_wasm_artifact_blake3(
        &ssa_blake3,
        &wasm_bytes,
        VerificationTier::T2PortableBytecode,
    );

    let first_fn = &fns[0];
    let metadata = WasmArtifactMetadata {
        schema: "noble-wasm-t2-artifact/v1",
        verification_tier: VerificationTier::T2PortableBytecode,
        host_wasm_jit_outside_lean_tcb: true,
        residual_assumptions: WasmResidualAssumption::canonical_wasm_t2_set(),
        fn_name: first_fn.name.clone(),
        arity: first_fn.params.len(),
        exports: export_names,
        memory_limits,
        ssa_blake3,
        wasm_raw_blake3,
        wasm_artifact_blake3,
    };

    Ok(WasmEmittedArtifact {
        wasm_bytes,
        metadata,
    })
}

/// Concatenate multiple `.nssa` source modules into one multi-function WebAssembly 1.0 module
/// (e.g., bundling all 5 `tools/noble-wasm-unikernel/kernels/*.nssa` into `noble-kernels.wasm`).
pub fn compile_nssa_module_sources_to_wasm(
    sources: &[&str],
    opts: &WasmEmitOptions,
) -> Result<WasmEmittedArtifact, WasmEmitError> {
    let combined = sources.join("\n\n");
    compile_nssa_module_to_wasm(&combined, opts)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn uleb128_roundtrip_and_5th_byte_overflow_rejection() {
        for v in [
            0u32,
            1,
            127,
            128,
            16_383,
            16_384,
            2_097_151,
            2_097_152,
            268_435_455,
            268_435_456,
            u32::MAX,
        ] {
            let mut buf = Vec::new();
            encode_uleb128_u32(v, &mut buf);
            assert!(buf.len() <= 5);
            if buf.len() == 5 {
                assert!(buf[4] <= WASM_ULEB128_U32_MAX_FIFTH_BYTE);
            }
            let (decoded, used) = decode_uleb128_u32(&buf).expect("canonical uleb128 must decode");
            assert_eq!(decoded, v);
            assert_eq!(used, buf.len());
        }

        // 5th byte 0x10..=0xff MUST fail closed with E_WASM_ULEB128_OVERFLOW
        for bad_fifth in [0x10u8, 0x11, 0x7f, 0x80, 0xff] {
            let malformed = [0x80u8, 0x80, 0x80, 0x80, bad_fifth];
            let err = decode_uleb128_u32(&malformed)
                .expect_err("5th-byte overflow ULEB128 must fail closed");
            assert_eq!(err.code, "E_WASM_ULEB128_OVERFLOW");
        }
    }

    #[test]
    fn sleb128_roundtrip_i32_and_i64() {
        for v in [i32::MIN, -100_000, -65, -64, -1, 0, 1, 63, 64, 100_000, i32::MAX] {
            let mut buf = Vec::new();
            encode_sleb128_i32(v, &mut buf);
            let (dec, used) = decode_sleb128_i32(&buf).expect("sleb128 i32 roundtrip");
            assert_eq!(dec, v);
            assert_eq!(used, buf.len());
        }
        for v in [
            i64::MIN,
            -1_000_000_000_000,
            -65,
            -64,
            -1,
            0,
            1,
            63,
            64,
            1_000_000_000_000,
            i64::MAX,
        ] {
            let mut buf = Vec::new();
            encode_sleb128_i64(v, &mut buf);
            let (dec, used) = decode_sleb128_i64(&buf).expect("sleb128 i64 roundtrip");
            assert_eq!(dec, v);
            assert_eq!(used, buf.len());
        }
    }

    #[test]
    fn mem_limits_enforce_65536_page_ceiling() {
        let ok = WasmMemLimits::new(1, Some(WASM_MAX_PAGES)).expect("65536 pages valid");
        assert_eq!(ok.min_pages(), 1);
        assert_eq!(ok.max_pages(), Some(65_536));

        let err_min = WasmMemLimits::new(WASM_MAX_PAGES + 1, None)
            .expect_err("min > 65536 must fail closed");
        assert_eq!(err_min.code, "E_WASM_MEMORY_PAGES_EXCEEDED");

        let err_max = WasmMemLimits::new(1, Some(WASM_MAX_PAGES + 1))
            .expect_err("max > 65536 must fail closed");
        assert_eq!(err_max.code, "E_WASM_MEMORY_PAGES_EXCEEDED");

        let err_inv =
            WasmMemLimits::new(4, Some(2)).expect_err("min > max must fail closed");
        assert_eq!(err_inv.code, "E_WASM_INVALID_MEMORY_LIMITS");
    }

    #[test]
    fn guarded_vs_unguarded_i32_wrap_i64_enforced() {
        let mut guarded = Vec::new();
        emit_guarded_i32_wrap_i64(0, &mut guarded);
        guarded.push(WasmInst::End);
        check_guarded_i32_wrap_i64(&guarded).expect("canonical guarded wrap must pass");

        let unguarded = vec![WasmInst::LocalGet(0), WasmInst::I32WrapI64, WasmInst::End];
        let err = check_guarded_i32_wrap_i64(&unguarded)
            .expect_err("unguarded i32.wrap_i64 must fail closed");
        assert_eq!(err.code, "E_WASM_UNGUARDED_I32_WRAP_I64");

        // Mismatched guard local vs wrapped local MUST fail closed!
        let mut mismatched = Vec::new();
        emit_guarded_i32_wrap_i64(0, &mut mismatched);
        mismatched[8] = WasmInst::LocalGet(1);
        mismatched.push(WasmInst::End);
        let err2 = check_guarded_i32_wrap_i64(&mismatched)
            .expect_err("mismatched local guard must fail closed");
        assert_eq!(err2.code, "E_WASM_UNGUARDED_I32_WRAP_I64");
    }
}
