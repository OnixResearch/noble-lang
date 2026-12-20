#![forbid(unsafe_code)]
//! Canonical Scalar-with-`call` Noble SSA IR, Parser, Alpha-Normalized BLAKE3 Identity,
//! Entry Extent Preconditions (`EntryExtentPre`), Content-Addressed `CalleeRegistry`,
//! and Exact Reference Interpreter.
//!
//! **TCB Note (`AGENTS.md §3`):** `noble-pcc` imports this module to independently parse
//! consumer-requested `.nssa` source and bind consumer-owned Lean theorem statements.
//! Accordingly, this module contains **ZERO** x86_64 codegen, **ZERO** ELF emission,
//! and **ZERO** Lean proof/stub emission.
//!
//! 100% aligned with `X86_64CallLinkSem.lean` (`ScalarBinOp`, `LoadWidth`, `ScalarCallStmt`,
//! `ScalarCallProg`, `TableExtentSpec`, `EntryExtentPre`, `LinkEntry`).

use std::collections::BTreeMap;
use std::fmt;
use std::fs::OpenOptions;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::Duration;

use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;
pub use crate::nssa_store_world_ir::CodeBodySubrange;
use crate::nssa_store_world_ir::validate_code_body_subranges;
use crate::pcc_ssa::{bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes};

/// Canonical Unison-style alpha-normalized scalar-call IR Merkle hash domain.
pub const NSSA1_CALL_MERKLE_DOMAIN: &str = "noble-nssa1-call-merkle/v2";

/// Structured fail-closed error carrying an exact machine-checkable error code (`E_CALL_*`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallError {
    pub code: String,
    pub message: String,
}

impl CallError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
        }
    }
}

impl fmt::Display for CallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for CallError {}

/// Failure returned by [`parse_strict_json_object`] (`R35 P2-1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StrictJsonError {
    /// A JSON object at any nesting level contained a duplicate key.
    DuplicateKey(String),
    /// The top-level JSON value was not a JSON object (e.g. a positional array struct).
    NonObjectRoot,
    /// Invalid JSON syntax or trailing tokens.
    Syntax(String),
}

impl fmt::Display for StrictJsonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DuplicateKey(k) => write!(f, "duplicate JSON object key `{k}`"),
            Self::NonObjectRoot => {
                write!(f, "root JSON value must be an object (positional array structs are forbidden)")
            }
            Self::Syntax(msg) => write!(f, "{msg}"),
        }
    }
}

struct StrictJsonValueSeed<'a> {
    dup_key: &'a mut Option<String>,
}

impl<'de> serde::de::DeserializeSeed<'de> for StrictJsonValueSeed<'_> {
    type Value = serde_json::Value;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        deserializer.deserialize_any(self)
    }
}

impl<'de> serde::de::Visitor<'de> for StrictJsonValueSeed<'_> {
    type Value = serde_json::Value;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("any valid JSON value without duplicate object keys")
    }

    fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Bool(v))
    }

    fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Number(v.into()))
    }

    fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Number(v.into()))
    }

    fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        serde_json::Number::from_f64(v)
            .map(serde_json::Value::Number)
            .ok_or_else(|| E::custom("non-finite JSON float"))
    }

    fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
        Ok(serde_json::Value::String(v.to_owned()))
    }

    fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
        Ok(serde_json::Value::String(v))
    }

    fn visit_none<E>(self) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Null)
    }

    fn visit_unit<E>(self) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Null)
    }

    fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::SeqAccess<'de>,
    {
        let mut vec = Vec::with_capacity(seq.size_hint().unwrap_or(0).min(1024));
        while let Some(elem) = seq.next_element_seed(StrictJsonValueSeed {
            dup_key: self.dup_key,
        })? {
            vec.push(elem);
        }
        Ok(serde_json::Value::Array(vec))
    }

    fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::MapAccess<'de>,
    {
        let mut obj = serde_json::Map::new();
        while let Some(key) = map.next_key::<String>()? {
            if obj.contains_key(&key) {
                *self.dup_key = Some(key.clone());
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON object key `{key}`"
                )));
            }
            let val = map.next_value_seed(StrictJsonValueSeed {
                dup_key: self.dup_key,
            })?;
            obj.insert(key, val);
        }
        Ok(serde_json::Value::Object(obj))
    }
}

/// Parse a raw JSON string strictly as a JSON object (`R35 P2-1`):
/// - Rejects ANY duplicate object key at ANY nesting level (`StrictJsonError::DuplicateKey`),
/// - Rejects ANY non-object root value such as positional array structs (`StrictJsonError::NonObjectRoot`),
/// - Rejects syntax errors and trailing non-whitespace tokens (`StrictJsonError::Syntax`).
pub fn parse_strict_json_object(raw: &str) -> Result<serde_json::Value, StrictJsonError> {
    let mut dup_key = None;
    let mut de = serde_json::Deserializer::from_str(raw);
    let parsed = serde::de::DeserializeSeed::deserialize(
        StrictJsonValueSeed {
            dup_key: &mut dup_key,
        },
        &mut de,
    );
    if let Some(key) = dup_key {
        return Err(StrictJsonError::DuplicateKey(key));
    }
    let val = parsed.map_err(|e| StrictJsonError::Syntax(e.to_string()))?;
    de.end()
        .map_err(|e| StrictJsonError::Syntax(e.to_string()))?;
    if !val.is_object() {
        return Err(StrictJsonError::NonObjectRoot);
    }
    Ok(val)
}

/// Validate that `root` (parsed via [`parse_strict_json_object`]) has a JSON array at
/// `array_field` whose EVERY element is a JSON object (rejecting positional array rows!) and,
/// when `required_key` is `Some(k)`, that every row explicitly contains key `k` (`R35 P2-1`).
pub fn validate_strict_json_object_rows(
    root: &serde_json::Value,
    array_field: &str,
    required_key: Option<&str>,
    label: &str,
) -> Result<(), String> {
    let obj = root
        .as_object()
        .ok_or_else(|| format!("{label} root JSON must be an object"))?;
    let arr = obj
        .get(array_field)
        .and_then(|v| v.as_array())
        .ok_or_else(|| format!("{label} must contain a JSON array field `{array_field}`"))?;
    for (idx, item) in arr.iter().enumerate() {
        let row = item.as_object().ok_or_else(|| {
            format!(
                "{label} {array_field}[{idx}] must be a JSON object (positional array rows are forbidden)"
            )
        })?;
        if let Some(req) = required_key {
            if !row.contains_key(req) {
                return Err(format!(
                    "{label} {array_field}[{idx}] omits required `{req}` JSON key (use `\"{req}\": null` when independent_kernel_verified=false)"
                ));
            }
        }
    }
    Ok(())
}

/// Strictly validated 64-character lowercase hexadecimal BLAKE3 digest (`[0-9a-f]{64}`).
///
/// Private inner field + `#[serde(try_from = "String", into = "String")]` makes it
/// impossible for raw or unvalidated strings (quotes, newlines, Lean syntax, wrong length)
/// to be constructed or deserialized into digest-typed IR fields (R9 P0).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Blake3Hex(String);

impl Blake3Hex {
    /// Validate and construct a canonical 64-character lowercase hex BLAKE3 digest.
    pub fn parse(raw: &str) -> Result<Self, CallError> {
        if raw.len() != 64 || !raw.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
            return Err(CallError::new(
                "E_INVALID_BLAKE3_HEX",
                format!(
                    "expected 64-char lowercase hex BLAKE3 digest, got length {} (`{}`)",
                    raw.len(),
                    raw.chars().take(32).collect::<String>()
                ),
            ));
        }
        Ok(Self(raw.to_string()))
    }

    pub fn from_digest_bytes(bytes: &[u8; 32]) -> Self {
        Self(crate::pcc_ssa::bytes_to_hex(bytes))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }
}

impl TryFrom<String> for Blake3Hex {
    type Error = CallError;

    fn try_from(value: String) -> Result<Self, Self::Error> {
        Self::parse(&value)
    }
}

impl From<Blake3Hex> for String {
    fn from(value: Blake3Hex) -> Self {
        value.0
    }
}

impl fmt::Display for Blake3Hex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl AsRef<str> for Blake3Hex {
    fn as_ref(&self) -> &str {
        &self.0
    }
}

impl PartialEq<str> for Blake3Hex {
    fn eq(&self, other: &str) -> bool {
        self.0 == other
    }
}

impl PartialEq<&str> for Blake3Hex {
    fn eq(&self, other: &&str) -> bool {
        self.0 == *other
    }
}

impl PartialEq<String> for Blake3Hex {
    fn eq(&self, other: &String) -> bool {
        self.0 == *other
    }
}

/// Decode a lowercase/uppercase hex string into exact bytes.
pub fn hex_to_bytes(hex: &str) -> Result<Vec<u8>, CallError> {
    let s = hex.trim();
    if !s.len().is_multiple_of(2) {
        return Err(CallError::new(
            "E_CALL_HEX_DECODE",
            format!("odd hex string length {}", s.len()),
        ));
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for chunk in bytes.chunks_exact(2) {
        let hi = decode_nibble(chunk[0])?;
        let lo = decode_nibble(chunk[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn decode_nibble(b: u8) -> Result<u8, CallError> {
    match b {
        b'0'..=b'9' => Ok(b.saturating_sub(b'0')),
        b'a'..=b'f' => Ok((b.saturating_sub(b'a')).saturating_add(10)),
        b'A'..=b'F' => Ok((b.saturating_sub(b'A')).saturating_add(10)),
        _ => Err(CallError::new(
            "E_CALL_HEX_DECODE",
            format!("invalid hex byte 0x{b:02x}"),
        )),
    }
}

// ============================================================================
// Content-Addressed Callee Metadata & Registry (Leaf + Multi-Level Certified)
// ============================================================================

/// Built-in formally proved leaf kernel identities (`depth = 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BuiltinCalleeKind {
    Fnv1aHashU8,
    BytesEqAvx512,
    Rfc1071CksumU8,
    RespIndexLfAvx512,
    K1BaseScalar,
    K1FastBitmask,
    K1Avx2Lut,
}

impl BuiltinCalleeKind {
    /// Canonical stable discriminant tag hashed into `StoreWorld` SSA identity (R9 P1 #1).
    pub const fn canonical_tag(self) -> u8 {
        match self {
            Self::Fnv1aHashU8 => 1,
            Self::BytesEqAvx512 => 2,
            Self::Rfc1071CksumU8 => 3,
            Self::RespIndexLfAvx512 => 4,
            Self::K1BaseScalar => 5,
            Self::K1FastBitmask => 6,
            Self::K1Avx2Lut => 7,
        }
    }
}

/// Hardware ISA eligibility requirement attached strictly to a concrete implementation
/// (`CalleeRecord`), NEVER hashed into the abstract behavioral `contract_blake3` (`NSSA-1.6`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IsaRequirement {
    /// Baseline x86_64 scalar instructions (runs on all x86_64 CPUs).
    #[default]
    BaselineX86_64,
    /// Requires AVX2 256-bit YMM (`XCR0[2:1]=11b` + CPUID AVX2 + POPCNT).
    Avx2YmmXcr0,
    /// Requires AVX-512BW 512-bit ZMM (`XCR0[7:5,2:1]` + CPUID AVX512F/BW).
    Avx512BwZmmXcr0,
}

impl IsaRequirement {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::BaselineX86_64 => "baseline_x86_64",
            Self::Avx2YmmXcr0 => "avx2_ymm_xcr0",
            Self::Avx512BwZmmXcr0 => "avx512bw_zmm_xcr0",
        }
    }
}

/// Target hardware ISA capability profile checked by `noble-pcc verify-linked-pcc --target-profile`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum TargetIsaProfile {
    X86_64Baseline,
    X86_64Avx2,
    #[default]
    X86_64Avx512,
}

impl TargetIsaProfile {
    pub fn parse_cli(s: &str) -> Result<Self, CallError> {
        match s.trim() {
            "x86_64-baseline" => Ok(Self::X86_64Baseline),
            "x86_64-avx2" => Ok(Self::X86_64Avx2),
            "x86_64-avx512" => Ok(Self::X86_64Avx512),
            other => Err(CallError::new(
                "E_CALL_INVALID_TARGET_PROFILE",
                format!(
                    "unsupported --target-profile `{other}` (expected x86_64-baseline, x86_64-avx2, or x86_64-avx512)"
                ),
            )),
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::X86_64Baseline => "x86_64-baseline",
            Self::X86_64Avx2 => "x86_64-avx2",
            Self::X86_64Avx512 => "x86_64-avx512",
        }
    }

    /// `InstallOK(target, impl)`: true iff target hardware profile satisfies `req`.
    pub fn satisfies(self, req: IsaRequirement) -> bool {
        match self {
            Self::X86_64Baseline => matches!(req, IsaRequirement::BaselineX86_64),
            Self::X86_64Avx2 => {
                matches!(req, IsaRequirement::BaselineX86_64 | IsaRequirement::Avx2YmmXcr0)
            }
            Self::X86_64Avx512 => true,
        }
    }
}

/// Origin of a registered callee: either one of the 4 formally proved leaf kernels (`depth = 1`)
/// or a previously `noble-pcc`-certified scalar caller (`depth >= 2`, supporting `A → B → C`
/// compositional closure without re-checking callees!).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "origin", rename_all = "snake_case")]
pub enum CalleeOrigin {
    Builtin {
        kind: BuiltinCalleeKind,
    },
    CertifiedCaller {
        depth: usize,
        /// Lean module name exporting the certified `LinkedCallee` & frame theorem (for `.olean` import).
        lean_module: String,
        /// Lean identifier of the `targetOff -> LinkedCallee` constructor inside `lean_module`.
        lean_linked_callee_fn: String,
        /// Lean identifier of the `CalleeFramePreserving` theorem inside `lean_module`.
        lean_frame_theorem: String,
        /// Optional Lean identifier of the `CalleeResourceSound` theorem inside `lean_module`
        /// (produced by `caller_to_callee_contract_resource_sound` for depth-3+ inclusive bounds).
        #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
        lean_resource_theorem: Option<String>,
        /// Optional directory holding the compiled `.olean` for `lean_module`.
        #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
        olean_dir: Option<String>,
        /// BLAKE3 digest of `<lean_module>.olean` (verified fail-closed before import).
        #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
        olean_blake3: Option<String>,
        /// Parsed function AST for exact multi-level reference interpretation (`eval_scalar_call_fn`).
        parsed_fn: Box<ParsedScalarCallFn>,
    },
}

/// Memory effect classification for a callee's exported contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CalleeMemoryEffect {
    /// Callee performs zero memory writes (`specMem = mem`).
    ReadOnly,
    /// Callee writes `out_offsets[0 .. 8 * min(hits, max_offsets))` (param 1).
    WritesOutOffsetsU64,
    /// Callee writes a single 8-byte little-endian count to `out_stats[0..8)` (param 1).
    WritesOutStatsU64,
}

impl CalleeMemoryEffect {
    pub fn canonical_tag(self) -> u8 {
        match self {
            Self::ReadOnly => 1,
            Self::WritesOutOffsetsU64 => 2,
            Self::WritesOutStatsU64 => 3,
        }
    }
}

/// Exported contract + verified machine bytes for a content-addressed callee in `CalleeRegistry`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CalleeRecord {
    pub origin: CalleeOrigin,
    pub canonical_name: String,
    /// Composition depth (`1` for leaf kernels, `2` for caller of leaves, `3` for caller of depth-2, ...).
    pub depth: usize,
    /// Canonical BLAKE3 identity of the callee's Noble SSA function.
    pub ssa_blake3: String,
    /// Domain-separated 64-hex BLAKE3 digest of the consumer-owned Lean verification statement
    /// (`stmt_blake3`, `R33 P1-2`). Required (no `#[serde(default)]`).
    pub stmt_blake3: String,
    /// Domain-separated 64-hex BLAKE3 digest of the Lean semantics closure under which this
    /// record was proved (`semantics_blake3`, `R33 P1-2`). Required (no `#[serde(default)]`).
    pub semantics_blake3: String,
    /// Raw BLAKE3 of `text_bytes` (matching `X86_64CallLinkSem.*Contract` `fnHash`).
    pub raw_text_blake3: String,
    /// Exported Lean `CalleeContract` constructor in `X86_64CallLinkSem` (or imported module).
    pub lean_contract_ident: String,
    /// Exported Lean proof theorem name for this callee.
    pub lean_theorem: String,
    /// Canonical `.nssa` source for this callee.
    pub canonical_ssa_source: String,
    /// Exact standalone PIC x86_64 machine bytes.
    pub text_bytes: Vec<u8>,
    /// Lowercase hex encoding of `text_bytes`.
    pub text_hex: String,
    /// Domain-separated BLAKE3 (`noble-pcc-text/v1`) of `text_bytes`.
    pub text_blake3: String,
    /// Exact non-padding verified machine-code byte subranges relative to this artifact's base `0`
    /// (`[0, caller_len)` plus each direct child's translated `body_subranges`, sorted and
    /// non-overlapping, excluding internal alignment padding gaps; `R28 P1 #1`).
    pub body_subranges: Vec<CodeBodySubrange>,
    /// Exact System V AMD64 argument count (`<= 4`: `rdi, rsi, rdx, rcx`).
    pub arity: usize,
    /// Static stack usage in bytes (`0` for register-only leaf kernels; `staticStackBound` for lifted callers).
    pub static_stack_bytes: usize,
    /// Exported memory effect contract.
    pub memory_effect: CalleeMemoryEffect,
    /// Human-readable precondition summary matching Lean `CalleeContract.precond`.
    pub precond_summary: String,
    /// Hardware ISA eligibility requirement (attached to implementation, NOT `contract_blake3`).
    #[serde(default)]
    pub isa_required: IsaRequirement,
    /// Whether this persisted callee entry passed independent kernel recheck (`nanoda_bin` 8 MB + `leanchecker-paranoid --fresh`).
    pub independent_kernel_verified: bool,
    /// Honest verification trust model recorded when this callee entry was certified.
    pub trust_model: String,
    /// Explicit 64-hex `leanexport` BLAKE3 digest anchoring independent dual-kernel provenance
    /// (`R34 P1-B`). For `CertifiedCaller` records, `independent_kernel_verified == export_blake3.is_some()`
    /// is enforced fail-closed; compiled-in `Builtin` proved leaves carry `None`.
    pub export_blake3: Option<String>,
}

impl CalleeRecord {
    pub fn builtin_kind(&self) -> Option<BuiltinCalleeKind> {
        match self.origin {
            CalleeOrigin::Builtin { kind } => Some(kind),
            CalleeOrigin::CertifiedCaller { .. } => None,
        }
    }
}

/// Exact canonical `.nssa` source for `fnv1a_hash_u8`.
pub const FNV1A_CANONICAL_SSA: &str = "fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {\n  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {\n    %b = buf.load.u8 %input, %i\n    %x = i64.xor %h, %b\n    %m = i64.mul %x, 0x100000001b3\n    yield %m\n  }\n  ret %h_fin\n}";

/// Exact canonical `.nssa` source for `bytes_eq_avx512`.
pub const BYTES_EQ_CANONICAL_SSA: &str = "fn noble_bytes_eq_avx512(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {\n  %eq = iterate %n (%i, %acc = 1) {\n    %ba = buf.load.u8 %a, %i\n    %bb = buf.load.u8 %b, %i\n    %same = i64.eq %ba, %bb\n    %next = i64.and %acc, %same\n    yield %next\n  }\n  ret %eq\n}";

/// Exact canonical `.nssa` source for `rfc1071_cksum_u8`.
pub const RFC1071_CKSUM_CANONICAL_SSA: &str = "fn rfc1071_cksum_u8(buf.u8 %data, %n: i64, %init_sum: i64) -> i64 {\n  %raw = iterate %n (%i, %acc = 0) {\n    %b = buf.load.u8 %data, %i\n    %odd = i64.and %i, 1\n    %hi = i64.shl %b, 8\n    %term = if %odd { yield %b } else { yield %hi }\n    %next = i64.add %acc, %term\n    yield %next\n  }\n  %s0 = i64.add %raw, %init_sum\n  %lo1 = i64.and %s0, 65535\n  %hi1 = i64.shr %s0, 16\n  %s1 = i64.add %lo1, %hi1\n  %lo2 = i64.and %s1, 65535\n  %hi2 = i64.shr %s1, 16\n  %s2 = i64.add %lo2, %hi2\n  %lo3 = i64.and %s2, 65535\n  %hi3 = i64.shr %s2, 16\n  %s3 = i64.add %lo3, %hi3\n  %res = i64.xor %s3, 65535\n  ret %res\n}";

/// Exact canonical `.nssa` source for `resp_index_lf_avx512`.
pub const RESP_INDEX_LF_CANONICAL_SSA: &str = "fn resp_index_lf_avx512(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 {\n  %cnt = iterate %n (%i, %acc = 0) {\n    %b = buf.load.u8 %input, %i\n    %is_lf = i64.eq %b, 10\n    %has_room = i64.lt %acc, %max_offsets\n    %take = i64.and %is_lf, %has_room\n    %next = if %take {\n      buf.store %out_offsets, %acc, %i\n      %inc = i64.add %acc, 1\n      yield %inc\n    } else {\n      yield %acc\n    }\n    yield %next\n  }\n  ret %cnt\n}";

/// Exact 47-byte standalone PIC `fnv1a_hash_u8` machine code (`X86_64Fnv1aSem.fnv1aHashU8Bytes`).
pub const FNV1A_TEXT_HEX: &str = "48b825232284e49cf2cb4885f67e1f49b8b30100000001000031c90fb6140f4831d0490fafc048ffc14839f172edc3";

/// Exact 134-byte standalone PIC `bytes_eq_avx512` machine code (`X86_64MemEqSem.bytesEqAvx512Bytes`).
pub const BYTES_EQ_TEXT_HEX: &str = "4885d27e754531c04989d24983e2c0742862b17f486f040762b17f486f0c0662f17d4874c9c461fb93c94983f9ff75504983c0404d39d072d84989d24d29c2743649c7c1ffffffffb9400000004c29d149d3e9c4c1fb92d162b17fca6f040762b17fca6f0c0662f17d4874c9c461fb93c94983f9ff7509c5f877b801000000c3c5f87731c0c3";

/// Exact 215-byte standalone PIC `rfc1071_cksum_u8` machine code (`X86_64CksumSem.rfc1071CksumBytes`).
pub const RFC1071_CKSUM_TEXT_HEX: &str = "31c04531c04989f14983e1e04d39c873204a0304074a134407084a134407104a134407184883d0004983c0204d39c872e04989f14983e1f84d39c873114a0304074883d0004983c0084d39c872ef4989f14983e1fe4d39c87315420fb70c074801c84883d0004983c0024d39c872eb4939f0730c420fb60c074801c84883d0004889c148c1e92001c883d00089c1c1e91025ffff000001c889c1c1e91025ffff000001c889c1c1e908c1e00809c825ffff00004801d04889c148c1e91025ffff00004801c889c1c1e91025ffff000001c835ffff0000c3";

/// Exact 191-byte standalone PIC `resp_index_lf_avx512` machine code (`X86_64RespIndexSem.respIndexLfAvx512Bytes`).
pub const RESP_INDEX_LF_TEXT_HEX: &str = "31c04885d20f8eb30000004885c90f8eaa00000041b80a00000062d27d487ac04531c94989d04983e0c0743b62b17f486f0c0f62f1754874c8c461fb93d14d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87464c4c2a8f3ca75e54983c1404d39c172c54989d04d29c8744c49c7c2ffffffff41bb400000004d29c3c442a3f7d2c4c1fb92d262b17fca6f0c0f62f1754a74c8c461fb93d14d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87407c4c2a8f3ca75e5c5f877c3";

/// Schema tag for persisted certified callee stores (used for depth >= 3 composition).
pub const CALLEE_STORE_SCHEMA: &str = "noble-pcc-callee-store/v1";

/// Canonical `.nssa` source for `k1_base_scalar` (naive scalar equality-tree impl of `byte_class_scanner`).
pub const K1_BASE_SCALAR_CANONICAL_SSA: &str = "fn k1_base_scalar(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {\n  // Naive scalar equality-tree RESP control byte counter (`k1BaseBytes`, 101 B)\n  %cnt = iterate %n (%i, %acc = 0) {\n    %b = buf.load.u8 %input, %i\n    %hit = i64.or (i64.eq %b, 10), (i64.or (i64.eq %b, 13), (i64.or (i64.eq %b, 36), (i64.or (i64.eq %b, 42), (i64.or (i64.eq %b, 43), (i64.or (i64.eq %b, 45), (i64.eq %b, 58))))))\n    %next = i64.add %acc, %hit\n    yield %next\n  }\n  buf.store %out_stats, 0, %cnt\n  ret %cnt\n}";

/// Canonical `.nssa` source for `k1_fast_bitmask` (64-bit bitmask-shift impl of `byte_class_scanner`).
pub const K1_FAST_BITMASK_CANONICAL_SSA: &str = "fn k1_fast_bitmask(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {\n  // 64-bit bitmask-shift RESP control byte counter (`k1FastBytes`, 69 B)\n  %cnt = iterate %n (%i, %acc = 0) {\n    %b = buf.load.u8 %input, %i\n    %in_lo = i64.ult %b, 64\n    %bit = i64.and (i64.shr 0x04002c1000002400, %b), 1\n    %hit = i64.and %in_lo, %bit\n    %next = i64.add %acc, %hit\n    yield %next\n  }\n  buf.store %out_stats, 0, %cnt\n  ret %cnt\n}";

/// Canonical `.nssa` source for `k1_avx2_lut` (32-byte AVX2 `vpshufb` nibble-LUT SIMD impl of `byte_class_scanner`).
pub const K1_AVX2_LUT_CANONICAL_SSA: &str = "fn k1_avx2_lut(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {\n  // 32B/iter AVX2 vpshufb nibble-LUT + popcnt RESP control byte counter (`k1Avx2Bytes`, 231 B)\n  %cnt = iterate %n (%i, %acc = 0) {\n    %b = buf.load.u8 %input, %i\n    %in_lo = i64.ult %b, 64\n    %bit = i64.and (i64.shr 0x04002c1000002400, %b), 1\n    %hit = i64.and %in_lo, %bit\n    %next = i64.add %acc, %hit\n    yield %next\n  }\n  buf.store %out_stats, 0, %cnt\n  ret %cnt\n}";

/// Exact 101-byte standalone PIC `k1_base_scalar` machine code (`X86_64LoopInv.k1BaseBytes`).
pub const K1_BASE_SCALAR_TEXT_HEX: &str = "4885d27e5a5331c00f1f8400000000000fb60f80f924410f94c080f92b410f94c180f93a410f94c280f92d410f94c380f90d0f94c34508c14508d34508cb80e1df80f90a0f94c108d94408d90fb6c94801c848ffc748ffca75b65b488906c331c0488906c3";

/// Exact 69-byte standalone PIC `k1_fast_bitmask` machine code (`X86_64LoopInv.k1FastBytes`).
pub const K1_FAST_BITMASK_TEXT_HEX: &str = "31c04885d27e3a49b800240000102c0004662e0f1f8400000000000f1f4400000fb60f4d89c149d3e94531d280f940410f92c24521ca4c01d048ffc748ffca75df488906c3";

/// Exact 231-byte standalone PIC `k1_avx2_lut` machine code (`X86_64Avx2Sem.k1Avx2Bytes`).
pub const K1_AVX2_LUT_TEXT_HEX: &str = "31c04885d20f8ed80000004531c04883fa200f829d000000b90f000000c5f96ec1c4e27d78c048b90000000002000000c4e1f96ec948b90000070200030000c4e1f96ed1c5f16ccac4e37538c901b901000204c5f96ed1c4e36d38d201c5e1efdb4889d14883e1e00f1f840000000000c4a17e6f2407c5d571d404c5dddbe0c4e27500e4c5d5dbe8c4e26d00edc5d5dbe4c5dd74e3c57dd7cc41f7d1f3450fb8c94c01c84983c0204939c872c3c5f8774939d0732e49b900240000102c000490420fb60c074531d280f940410f92c24d89cb49d3eb4521da4c01d049ffc04939d072dd488906c3";

/// Domain separation tag for first-class content-addressed abstract behavioral contracts (`NSSA-1.6`).
pub const PCC_CONTRACT_DOMAIN: &str = "noble-pcc-contract/v1";

/// Canonical `contract_blake3` for `byte_class_scanner` (`X86_64ContractSwapSem.byteClassScannerContractHash`).
pub const BYTE_CLASS_SCANNER_CONTRACT_BLAKE3: &str =
    "a3c3979e072b2621d3341fbf2a59790fe08fe81a0321938d00cd8b86ae13f49d";

/// Checked canonical domain-separated `contract_blake3` hashing ONLY behavioral interface fields
/// (`contract_name`, `lean_contract_ident`, `arity`, `memory_effect`, `max_stack_bytes`,
/// `entry_pre_summary`) — ZERO implementation code, ZERO machine bytes, and ZERO hardware ISA tags.
///
/// Rejects embedded NUL (`\0`) bytes in any string field so the `\0`-delimited canonical wire
/// encoding (pinned by `BYTE_CLASS_SCANNER_CONTRACT_BLAKE3` and `X86_64ContractSwapSem`) is
/// strictly collision-free.
pub fn try_compute_contract_blake3(
    contract_name: &str,
    lean_contract_ident: &str,
    arity: usize,
    memory_effect: CalleeMemoryEffect,
    max_stack_bytes: usize,
    entry_pre_summary: &str,
) -> Result<String, CallError> {
    if contract_name.as_bytes().contains(&0)
        || lean_contract_ident.as_bytes().contains(&0)
        || entry_pre_summary.as_bytes().contains(&0)
    {
        return Err(CallError::new(
            "E_CALL_CONTRACT_NUL_BYTE",
            "contract_blake3 string fields MUST NOT contain embedded NUL (0x00) bytes",
        ));
    }
    let mut payload = Vec::with_capacity(256);
    payload.extend_from_slice(contract_name.as_bytes());
    payload.push(0);
    payload.extend_from_slice(lean_contract_ident.as_bytes());
    payload.push(0);
    payload.extend_from_slice(&(arity as u64).to_le_bytes());
    payload.push(memory_effect.canonical_tag());
    payload.extend_from_slice(&(max_stack_bytes as u64).to_le_bytes());
    payload.extend_from_slice(entry_pre_summary.as_bytes());
    payload.push(0);
    Ok(blake3_domain(PCC_CONTRACT_DOMAIN, &payload))
}

/// Compute canonical domain-separated `contract_blake3` hashing ONLY behavioral interface fields
/// (`contract_name`, `lean_contract_ident`, `arity`, `memory_effect`, `max_stack_bytes`,
/// `entry_pre_summary`) — ZERO implementation code, ZERO machine bytes, and ZERO hardware ISA tags!
///
/// Panics if any string field contains an embedded NUL byte; prefer [`try_compute_contract_blake3`]
/// on untrusted inputs.
pub fn compute_contract_blake3(
    contract_name: &str,
    lean_contract_ident: &str,
    arity: usize,
    memory_effect: CalleeMemoryEffect,
    max_stack_bytes: usize,
    entry_pre_summary: &str,
) -> String {
    match try_compute_contract_blake3(
        contract_name,
        lean_contract_ident,
        arity,
        memory_effect,
        max_stack_bytes,
        entry_pre_summary,
    ) {
        Ok(h) => h,
        Err(e) => panic!("{}: {}", e.code, e.message),
    }
}

/// First-class content-addressed abstract behavioral contract (`NSSA-1.6`).
///
/// Binds callers strictly to behavioral semantics (`contract_blake3`) while allowing zero-trust
/// verified late binding across any `nanoda_bin`-certified implementation in `admitted_impls`.
/// Hardware ISA requirements live strictly on each `CalleeRecord`, NOT in `contract_blake3`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbstractContractRecord {
    pub contract_name: String,
    pub contract_blake3: String,
    pub lean_contract_ident: String,
    pub arity: usize,
    pub memory_effect: CalleeMemoryEffect,
    pub max_stack_bytes: usize,
    pub entry_pre_summary: String,
    /// Canonical names of `nanoda_bin`-certified implementations satisfying this contract.
    pub admitted_impls: Vec<String>,
}

/// Registry of first-class canonical abstract behavioral contracts (`NSSA-1.6`).
#[derive(Clone, Debug)]
pub struct ContractRegistry {
    contracts: Vec<AbstractContractRecord>,
}

struct ContractRegistration<'a> {
    contract_name: &'a str,
    lean_contract_ident: &'a str,
    arity: usize,
    memory_effect: CalleeMemoryEffect,
    max_stack_bytes: usize,
    entry_pre_summary: &'a str,
    admitted_impls: Vec<String>,
    expected_hash: Option<&'a str>,
}

impl ContractRegistry {
    /// Construct the canonical contract registry covering `byte_class_scanner` (3 proved impls)
    /// plus the 4 existing leaf kernel contracts.
    pub fn builtin_contracts() -> Self {
        let mut reg = Self {
            contracts: Vec::new(),
        };

        let specs = [
            ContractRegistration {
                contract_name: "byte_class_scanner",
                lean_contract_ident: "X86_64ContractSwapSem.byteClassScannerContract",
                arity: 3,
                memory_effect: CalleeMemoryEffect::WritesOutStatsU64,
                max_stack_bytes: 8,
                entry_pre_summary: "0 <= n < 2^62; readable [input, input + n); writable [out_stats, out_stats + 8)",
                admitted_impls: vec![
                    "k1_base_scalar".to_string(),
                    "k1_fast_bitmask".to_string(),
                    "k1_avx2_lut".to_string(),
                ],
                expected_hash: Some(BYTE_CLASS_SCANNER_CONTRACT_BLAKE3),
            },
            ContractRegistration {
                contract_name: "fnv1a_hash_u8",
                lean_contract_ident: "X86_64CallLinkSem.fnv1aHashU8Contract",
                arity: 2,
                memory_effect: CalleeMemoryEffect::ReadOnly,
                max_stack_bytes: 0,
                entry_pre_summary: "0 <= n < 2^62; readable [input, input + n)",
                admitted_impls: vec!["fnv1a_hash_u8".to_string()],
                expected_hash: None,
            },
            ContractRegistration {
                contract_name: "bytes_eq_avx512",
                lean_contract_ident: "X86_64CallLinkSem.bytesEqAvx512Contract",
                arity: 3,
                memory_effect: CalleeMemoryEffect::ReadOnly,
                max_stack_bytes: 0,
                entry_pre_summary: "0 <= n < 2^62; readable [a, a + n) and [b, b + n)",
                admitted_impls: vec!["bytes_eq_avx512".to_string()],
                expected_hash: None,
            },
            ContractRegistration {
                contract_name: "rfc1071_cksum_u8",
                lean_contract_ident: "X86_64CallLinkSem.rfc1071CksumU8Contract",
                arity: 3,
                memory_effect: CalleeMemoryEffect::ReadOnly,
                max_stack_bytes: 0,
                entry_pre_summary: "0 <= n < 2^30, 0 <= init_sum < 2^32; readable [data, data + n)",
                admitted_impls: vec!["rfc1071_cksum_u8".to_string()],
                expected_hash: None,
            },
            ContractRegistration {
                contract_name: "resp_index_lf_avx512",
                lean_contract_ident: "X86_64CallLinkSem.respIndexLfAvx512Contract",
                arity: 4,
                memory_effect: CalleeMemoryEffect::WritesOutOffsetsU64,
                max_stack_bytes: 0,
                entry_pre_summary: "0 <= n < 2^62, 0 <= max_offsets < 2^59; readable [input, input+n), writable [out, out+8*max_offsets)",
                admitted_impls: vec!["resp_index_lf_avx512".to_string()],
                expected_hash: None,
            },
        ];
        for spec in specs {
            reg.register(spec);
        }

        reg
    }

    fn register(&mut self, spec: ContractRegistration<'_>) {
        let ContractRegistration {
            contract_name,
            lean_contract_ident,
            arity,
            memory_effect,
            max_stack_bytes,
            entry_pre_summary,
            admitted_impls,
            expected_hash,
        } = spec;
        let contract_blake3 = compute_contract_blake3(
            contract_name,
            lean_contract_ident,
            arity,
            memory_effect,
            max_stack_bytes,
            entry_pre_summary,
        );
        if let Some(exp) = expected_hash {
            assert_eq!(
                contract_blake3, exp,
                "canonical contract `{contract_name}` BLAKE3 mismatch vs X86_64ContractSwapSem"
            );
        }
        self.contracts.push(AbstractContractRecord {
            contract_name: contract_name.to_string(),
            contract_blake3,
            lean_contract_ident: lean_contract_ident.to_string(),
            arity,
            memory_effect,
            max_stack_bytes,
            entry_pre_summary: entry_pre_summary.to_string(),
            admitted_impls,
        });
    }

    pub fn all(&self) -> &[AbstractContractRecord] {
        &self.contracts
    }

    /// Resolve a contract strictly by BLAKE3 hash (full 64-hex or unique `>= 8` hex prefix).
    pub fn resolve_by_hash(&self, hash_query: &str) -> Result<&AbstractContractRecord, CallError> {
        let q = hash_query.trim().to_ascii_lowercase();
        if q.len() < 8 || q.len() > 64 || !q.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(CallError::new(
                "E_CALL_UNKNOWN_CONTRACT",
                format!(
                    "invalid contract BLAKE3 selector `{hash_query}` (expected 8..=64 hex chars)"
                ),
            ));
        }
        let matches: Vec<&AbstractContractRecord> = self
            .contracts
            .iter()
            .filter(|c| c.contract_blake3.starts_with(&q))
            .collect();
        match matches.len() {
            0 => Err(CallError::new(
                "E_CALL_UNKNOWN_CONTRACT",
                format!("no registered abstract contract matches BLAKE3 `{hash_query}`"),
            )),
            1 => Ok(matches[0]),
            n => Err(CallError::new(
                "E_CALL_AMBIGUOUS_CONTRACT",
                format!("ambiguous contract BLAKE3 prefix `{hash_query}` matched {n} contracts"),
            )),
        }
    }

    /// Resolve a contract by exact canonical name or BLAKE3 hash/prefix.
    pub fn resolve_by_name_or_hash(
        &self,
        selector: &str,
    ) -> Result<&AbstractContractRecord, CallError> {
        let s = selector.trim();
        if let Some(c) = self.contracts.iter().find(|c| c.contract_name == s) {
            return Ok(c);
        }
        self.resolve_by_hash(s)
    }

    /// Check whether `impl_canonical_name` is admitted by `contract`.
    pub fn admits_impl(contract: &AbstractContractRecord, impl_canonical_name: &str) -> bool {
        contract
            .admitted_impls
            .iter()
            .any(|name| name == impl_canonical_name)
    }
}

/// Schema tag for strictly data-only untrusted link manifest witnesses emitted by `noble-lower`.
/// Carries ZERO Lean source, ZERO proof tactics, and ZERO authoritative machine bytes.
pub const LINKED_CALL_WITNESS_SCHEMA: &str = "noble-linked-call-witness/v1";

/// Persisted JSON file holding `noble-pcc`-certified callers (`depth >= 2`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CalleeStoreFile {
    pub schema: String,
    pub callees: Vec<CalleeRecord>,
}

/// One callee placement hint inside an untrusted `LinkedCallWitness`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkedCalleeWitness {
    pub callee_idx: usize,
    pub name: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub target_offset: usize,
    pub byte_len: usize,
    pub arity: usize,
    pub static_stack_bytes: usize,
    /// Optional abstract behavioral contract BLAKE3 (`NSSA-1.6` verified late binding).
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub contract_blake3: Option<String>,
}

/// Strictly data-only untrusted link manifest witness emitted by `noble-lower compile-linked-call`.
///
/// **TCB Rule (`AGENTS.md §3`):** Contains ONLY untrusted layout hints (`caller_len`, callee
/// offsets & hashes, `frame_bytes`, `static_stack_bound_bytes`). Contains ZERO Lean source,
/// ZERO proof tactics, and ZERO authoritative `.text` bytes (`noble-pcc` extracts actual
/// executable bytes strictly from the ELF64 `PT_LOAD` loader view!).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LinkedCallWitness {
    pub schema: String,
    pub fn_name: String,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub callees: Vec<LinkedCalleeWitness>,
}

/// Expected prior on-disk state for atomic CAS commits into a scalar `CalleeRegistry` store (R12 P1 #3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CalleeStorePriorPin {
    /// Destination store index file MUST NOT exist yet.
    Absent,
    /// Destination store index file MUST exist and match this exact BLAKE3 hex digest.
    Exact(Blake3Hex),
}

/// Derive ONE canonical cross-publisher lockfile path for a resolved store index JSON path:
/// `<canon_dir>/<dest_file_name>.noble-store.lock` (R13 #1).
///
/// Used by BOTH `CalleeStoreLock` (scalar) and `StoreWorldStoreLock` (StoreWorld) so scalar and
/// StoreWorld publishers ALWAYS serialize on the exact same lockfile when targeting the same
/// destination index file.
pub fn canonical_store_lock_path(store_json_path: &Path) -> Result<(PathBuf, PathBuf), CallError> {
    let parent = store_json_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let file_name = store_json_path.file_name().ok_or_else(|| {
        CallError::new(
            "E_CALL_STORE_INVALID",
            format!("invalid store JSON path {}", store_json_path.display()),
        )
    })?;
    if !parent.as_os_str().is_empty() {
        std::fs::create_dir_all(parent).map_err(|e| {
            CallError::new(
                "E_CALL_STORE_IO",
                format!("failed creating store dir {}: {e}", parent.display()),
            )
        })?;
    }
    let canon_dir = std::fs::canonicalize(parent).map_err(|e| {
        CallError::new(
            "E_CALL_STORE_IO",
            format!("failed canonicalizing store dir {}: {e}", parent.display()),
        )
    })?;
    let canon_store_json = canon_dir.join(file_name);
    let lock_path = canon_dir.join(format!("{}.noble-store.lock", file_name.to_string_lossy()));
    Ok((canon_store_json, lock_path))
}

/// Exclusive RAII lockfile guard serializing scalar `CalleeRegistry` store mutations (R12 P1 #3 + R13 #1).
///
/// Acquired via exclusive `OpenOptions::create_new(true)` on `<dest_file_name>.noble-store.lock`
/// inside the canonical store directory (shared with `StoreWorldStoreLock`) and released
/// unconditionally on `Drop`.
#[derive(Debug)]
pub struct CalleeStoreLock {
    canon_store_json: PathBuf,
    lock_path: PathBuf,
}

impl CalleeStoreLock {
    pub fn lock_path(&self) -> &Path {
        &self.lock_path
    }

    pub fn canon_store_json(&self) -> &Path {
        &self.canon_store_json
    }

    pub fn acquire(
        store_path: &Path,
        max_attempts: usize,
        backoff: Duration,
    ) -> Result<Self, CallError> {
        let (store_json, _root_dir) = CalleeRegistry::resolve_store_paths(store_path);
        let (canon_store_json, lock_path) = canonical_store_lock_path(&store_json)?;
        static LOCK_SEQ: AtomicU64 = AtomicU64::new(1);
        let pid = std::process::id();
        let lock_seq = LOCK_SEQ.fetch_add(1, Ordering::Relaxed);
        for attempt in 0..max_attempts {
            match OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&lock_path)
            {
                Ok(mut f) => {
                    let _ = writeln!(f, "pid={pid} seq={lock_seq}").is_err();
                    let _ = f.sync_all().is_err();
                    return Ok(Self {
                        canon_store_json,
                        lock_path,
                    });
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    if attempt.saturating_add(1) < max_attempts {
                        thread::sleep(backoff);
                    }
                }
                Err(e) => {
                    return Err(CallError::new(
                        "E_CALL_STORE_IO",
                        format!(
                            "failed acquiring callee store lock {}: {e}",
                            lock_path.display()
                        ),
                    ));
                }
            }
        }
        Err(CallError::new(
            "E_CALL_STORE_LOCK_BUSY",
            format!(
                "callee store lock {} remained busy after {max_attempts} attempts",
                lock_path.display()
            ),
        ))
    }
}

/// Result of registering a certified callee record into `CalleeRegistry` (R13 #2).
#[derive(Debug)]
pub enum CalleeRegistrationOutcome<'a> {
    /// Newly inserted into the registry.
    Inserted(&'a CalleeRecord),
    /// A semantically equivalent record was already committed; returns the exact committed record.
    AlreadyPresent(&'a CalleeRecord),
}

impl<'a> CalleeRegistrationOutcome<'a> {
    pub fn record(&self) -> &'a CalleeRecord {
        match self {
            Self::Inserted(r) | Self::AlreadyPresent(r) => r,
        }
    }

    pub fn is_already_present(&self) -> bool {
        matches!(self, Self::AlreadyPresent(_))
    }
}

impl Drop for CalleeStoreLock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.lock_path);
    }
}

/// Content-addressed BLAKE3 callee store (4 built-in proved leaf kernels + dynamically registered
/// `noble-pcc`-certified callers for multi-level `A → B → C` composition).
#[derive(Clone, Debug)]
pub struct CalleeRegistry {
    records: Vec<CalleeRecord>,
    by_ssa_hash: BTreeMap<String, usize>,
}

impl CalleeRegistry {
    /// Construct the canonical registry pre-populated with our 7 already-proved Noble kernels
    /// (4 original leaf kernels + 3 `byte_class_scanner` contract implementations).
    pub fn with_builtin_proved_kernels() -> Self {
        let mut reg = Self {
            records: Vec::new(),
            by_ssa_hash: BTreeMap::new(),
        };

        struct BuiltinCalleeSpec<'a> {
            kind: BuiltinCalleeKind,
            canonical_name: &'a str,
            lean_contract_ident: &'a str,
            lean_theorem: &'a str,
            canonical_ssa_source: &'a str,
            text_hex: &'a str,
            expected_len: usize,
            expected_raw_blake3: &'a str,
            arity: usize,
            static_stack_bytes: usize,
            memory_effect: CalleeMemoryEffect,
            precond_summary: &'a str,
            isa_required: IsaRequirement,
            leaf_lean_spec: Option<(&'a str, &'a str)>,
            semantics_blake3: &'a str,
        }

        const BUILTIN_CALL_LINK_SEMANTICS_BLAKE3: &str =
            "9033c506efb2a2a2a736514f16280397f973ae221ac722a5d9d9fbed31b53497";
        const BUILTIN_LEAF_SEM_FNV1A: &str =
            "5328307e8ea5c00471b81ca2f74f9b17885ecd0ef479ab4f7728958c65689573";
        const BUILTIN_LEAF_SEM_BYTES_EQ: &str =
            "55a1756c6ea7e1e7d3102b936138826ab2ebeaf3437d5c042134c5dadf92b0de";
        const BUILTIN_LEAF_SEM_CKSUM: &str =
            "83f2644a5a55fd65d8b5c533cdd1349ea9891bc673e78445006b57e4d7fe992d";
        const BUILTIN_LEAF_SEM_RESP_INDEX: &str =
            "0e5a3ea55022ec0787c3ed464c1aacd74f28c648c8c10169302d8a6f0766134e";

        let specs = [
            BuiltinCalleeSpec {
                kind: BuiltinCalleeKind::Fnv1aHashU8,
                canonical_name: "fnv1a_hash_u8",
                lean_contract_ident: "fnv1aHashU8Contract",
                lean_theorem: "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
                canonical_ssa_source: FNV1A_CANONICAL_SSA,
                text_hex: FNV1A_TEXT_HEX,
                expected_len: 47,
                expected_raw_blake3:
                    "4aff7e77c88a4e9775a1dee5b0f42f2211a6bebdbf502f668df13ca25c708858",
                arity: 2,
                static_stack_bytes: 0,
                memory_effect: CalleeMemoryEffect::ReadOnly,
                precond_summary: "0 <= n < 2^62; readable [input, input + n)",
                isa_required: IsaRequirement::BaselineX86_64,
                leaf_lean_spec: Some(("X86_64Fnv1aSem", "X86_64Fnv1aSem.fnv1aHashU8Bytes")),
                semantics_blake3: BUILTIN_LEAF_SEM_FNV1A,
            },
            BuiltinCalleeSpec {
                kind: BuiltinCalleeKind::BytesEqAvx512,
                canonical_name: "bytes_eq_avx512",
                lean_contract_ident: "bytesEqAvx512Contract",
                lean_theorem: "X86_64MemEqSem.bytes_eq_avx512_unbounded_refines",
                canonical_ssa_source: BYTES_EQ_CANONICAL_SSA,
                text_hex: BYTES_EQ_TEXT_HEX,
                expected_len: 134,
                expected_raw_blake3:
                    "1686a304de07f40a0ec2e736d7f3aeb2642c7791875d5e1671c5d4d89e23f8f8",
                arity: 3,
                static_stack_bytes: 0,
                memory_effect: CalleeMemoryEffect::ReadOnly,
                precond_summary: "0 <= n < 2^62; readable [a, a + n) and [b, b + n)",
                isa_required: IsaRequirement::Avx512BwZmmXcr0,
                leaf_lean_spec: Some(("X86_64MemEqSem", "X86_64MemEqSem.bytesEqAvx512Bytes")),
                semantics_blake3: BUILTIN_LEAF_SEM_BYTES_EQ,
            },
            BuiltinCalleeSpec {
                kind: BuiltinCalleeKind::Rfc1071CksumU8,
                canonical_name: "rfc1071_cksum_u8",
                lean_contract_ident: "rfc1071CksumU8Contract",
                lean_theorem: "X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines",
                canonical_ssa_source: RFC1071_CKSUM_CANONICAL_SSA,
                text_hex: RFC1071_CKSUM_TEXT_HEX,
                expected_len: 215,
                expected_raw_blake3:
                    "19d7c52c719b4bbbb35eff4f45f5c3dd0becddec8ef57a212317e7df048f63d6",
                arity: 3,
                static_stack_bytes: 0,
                memory_effect: CalleeMemoryEffect::ReadOnly,
                precond_summary: "0 <= n < 2^30, 0 <= init_sum < 2^32; readable [data, data + n)",
                isa_required: IsaRequirement::BaselineX86_64,
                leaf_lean_spec: Some(("X86_64CksumSem", "X86_64CksumSem.rfc1071CksumBytes")),
                semantics_blake3: BUILTIN_LEAF_SEM_CKSUM,
            },
            BuiltinCalleeSpec {
                kind: BuiltinCalleeKind::RespIndexLfAvx512,
                canonical_name: "resp_index_lf_avx512",
                lean_contract_ident: "respIndexLfAvx512Contract",
                lean_theorem: "X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines",
                canonical_ssa_source: RESP_INDEX_LF_CANONICAL_SSA,
                text_hex: RESP_INDEX_LF_TEXT_HEX,
                expected_len: 191,
                expected_raw_blake3:
                    "1d823bea0ade3006df3d14677a16b532aabc415bcf5746f5aea131cf417a1320",
                arity: 4,
                static_stack_bytes: 0,
                memory_effect: CalleeMemoryEffect::WritesOutOffsetsU64,
                precond_summary: "0 <= n < 2^62, 0 <= max_offsets < 2^59; readable [input, input+n), writable [out, out+8*max_offsets)",
                isa_required: IsaRequirement::Avx512BwZmmXcr0,
                leaf_lean_spec: Some((
                    "X86_64RespIndexSem",
                    "X86_64RespIndexSem.respIndexLfAvx512Bytes",
                )),
                semantics_blake3: BUILTIN_LEAF_SEM_RESP_INDEX,
            },
            BuiltinCalleeSpec {
                kind: BuiltinCalleeKind::K1BaseScalar,
                canonical_name: "k1_base_scalar",
                lean_contract_ident: "byteClassScannerContract",
                lean_theorem: "X86_64ContractSwapSem.k1_base_callee_sound",
                canonical_ssa_source: K1_BASE_SCALAR_CANONICAL_SSA,
                text_hex: K1_BASE_SCALAR_TEXT_HEX,
                expected_len: 101,
                expected_raw_blake3:
                    "8eb47303e105588033c27a895935d521a8083c89d9144cf978c52a6eaf5ed178",
                arity: 3,
                static_stack_bytes: 8,
                memory_effect: CalleeMemoryEffect::WritesOutStatsU64,
                precond_summary: "0 <= n < 2^62; readable [input, input + n); writable [out_stats, out_stats + 8)",
                isa_required: IsaRequirement::BaselineX86_64,
                leaf_lean_spec: None,
                semantics_blake3: BUILTIN_CALL_LINK_SEMANTICS_BLAKE3,
            },
            BuiltinCalleeSpec {
                kind: BuiltinCalleeKind::K1FastBitmask,
                canonical_name: "k1_fast_bitmask",
                lean_contract_ident: "byteClassScannerContract",
                lean_theorem: "X86_64ContractSwapSem.k1_fast_callee_sound",
                canonical_ssa_source: K1_FAST_BITMASK_CANONICAL_SSA,
                text_hex: K1_FAST_BITMASK_TEXT_HEX,
                expected_len: 69,
                expected_raw_blake3:
                    "c4173211c0c276f9de62966e8b74fe1c5ad23a4aed9466dbf1a9728850543a50",
                arity: 3,
                static_stack_bytes: 0,
                memory_effect: CalleeMemoryEffect::WritesOutStatsU64,
                precond_summary: "0 <= n < 2^62; readable [input, input + n); writable [out_stats, out_stats + 8)",
                isa_required: IsaRequirement::BaselineX86_64,
                leaf_lean_spec: None,
                semantics_blake3: BUILTIN_CALL_LINK_SEMANTICS_BLAKE3,
            },
            BuiltinCalleeSpec {
                kind: BuiltinCalleeKind::K1Avx2Lut,
                canonical_name: "k1_avx2_lut",
                lean_contract_ident: "byteClassScannerContract",
                lean_theorem: "X86_64ContractSwapSem.k1_avx2_callee_sound",
                canonical_ssa_source: K1_AVX2_LUT_CANONICAL_SSA,
                text_hex: K1_AVX2_LUT_TEXT_HEX,
                expected_len: 231,
                expected_raw_blake3:
                    "679bf300c16de684fec0af4e39823668b6b264f2422dec880bc37b3552680d50",
                arity: 3,
                static_stack_bytes: 0,
                memory_effect: CalleeMemoryEffect::WritesOutStatsU64,
                precond_summary: "0 <= n < 2^62; readable [input, input + n); writable [out_stats, out_stats + 8)",
                isa_required: IsaRequirement::Avx2YmmXcr0,
                leaf_lean_spec: None,
                semantics_blake3: BUILTIN_CALL_LINK_SEMANTICS_BLAKE3,
            },
        ];

        for spec in specs {
            let parsed_bytes = hex_to_bytes(spec.text_hex);
            assert!(parsed_bytes.is_ok(), "valid builtin callee hex: {:?}", parsed_bytes.as_ref().err());
            let Ok(text_bytes) = parsed_bytes else {
                continue;
            };
            assert_eq!(
                text_bytes.len(),
                spec.expected_len,
                "builtin callee `{}` byte length mismatch",
                spec.canonical_name
            );
            let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
            assert_eq!(
                raw_text_blake3, spec.expected_raw_blake3,
                "builtin callee `{}` raw BLAKE3 mismatch vs X86_64CallLinkSem",
                spec.canonical_name
            );
            let ssa_blake3 = hash_pcc_ssa_source(spec.canonical_ssa_source);
            let text_blake3 = hash_pcc_text_bytes(&text_bytes);
            let text_len = text_bytes.len();
            let stmt_blake3 = if let Some((mod_name, bytes_ident)) = spec.leaf_lean_spec {
                let items: Vec<String> = text_bytes.iter().map(|b| format!("0x{b:02x}")).collect();
                let byte_list = format!("[{}]", items.join(", "));
                let lean_src = format!(
                    "import {mod_name}\n\n\
                     set_option maxRecDepth 4096 in\n\
                     def emittedBytes_{tag} : List UInt8 := {byte_list}\n\n\
                     set_option maxRecDepth 4096 in\n\
                     theorem emittedBytes_eq_proved : emittedBytes_{tag} = {bytes_ident} := rfl\n\n\
                     #print axioms {thm_ident}\n\
                     #print axioms emittedBytes_eq_proved\n",
                    tag = spec.canonical_name,
                    thm_ident = spec.lean_theorem,
                );
                blake3_domain("noble-pcc-leaf-stmt/v1", lean_src.as_bytes())
            } else {
                let payload = format!(
                    "{}:{}:{raw_text_blake3}",
                    spec.canonical_name, spec.lean_theorem
                );
                blake3_domain("noble-pcc-builtin-stmt/v1", payload.as_bytes())
            };
            let record = CalleeRecord {
                origin: CalleeOrigin::Builtin { kind: spec.kind },
                canonical_name: spec.canonical_name.to_string(),
                depth: 1,
                ssa_blake3: ssa_blake3.clone(),
                stmt_blake3,
                semantics_blake3: spec.semantics_blake3.to_string(),
                raw_text_blake3,
                lean_contract_ident: spec.lean_contract_ident.to_string(),
                lean_theorem: spec.lean_theorem.to_string(),
                canonical_ssa_source: spec.canonical_ssa_source.to_string(),
                text_bytes,
                text_hex: spec.text_hex.to_string(),
                text_blake3,
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: text_len as u64,
                }],
                arity: spec.arity,
                static_stack_bytes: spec.static_stack_bytes,
                memory_effect: spec.memory_effect,
                precond_summary: spec.precond_summary.to_string(),
                isa_required: spec.isa_required,
                independent_kernel_verified: true,
                trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
                export_blake3: None,
            };
            let idx = reg.records.len();
            reg.records.push(record);
            reg.by_ssa_hash.insert(ssa_blake3, idx);
        }

        reg
    }

    /// Semantic equivalence check for deduplicating certified scalar callee records (R13 #2, R14 #2).
    ///
    /// Two records are semantically equivalent iff their SSA identity, machine bytes, declared
    /// arity, stack bound, memory effect, ISA requirement, trust/verification status, and
    /// `EntryExtentPre`/program/callee bindings (including `contract_max_stack_bytes` and all
    /// semantic fields on child `ResolvedCallee` descriptors) all match — using exhaustive
    /// destructuring with ZERO `..` wildcards (allowing only alpha-renamed display/artifact names).
    fn records_semantically_equivalent(a: &CalleeRecord, b: &CalleeRecord) -> bool {
        fn resolved_callee_semantically_equivalent(ca: &ResolvedCallee, cb: &ResolvedCallee) -> bool {
            let ResolvedCallee {
                callee_idx: ca_idx,
                origin: ca_origin,
                depth: ca_depth,
                canonical_name: _,
                ssa_blake3: ca_ssa,
                raw_text_blake3: ca_raw,
                text_blake3: ca_text_h,
                lean_contract_ident: ca_ident,
                arity: ca_arity,
                static_stack_bytes: ca_stack,
                text_bytes: ca_bytes,
                body_subranges: ca_body_subranges,
                contract_blake3: ca_contract,
                contract_max_stack_bytes: ca_contract_max_stack,
                isa_required: ca_isa,
            } = ca;
            let ResolvedCallee {
                callee_idx: cb_idx,
                origin: cb_origin,
                depth: cb_depth,
                canonical_name: _,
                ssa_blake3: cb_ssa,
                raw_text_blake3: cb_raw,
                text_blake3: cb_text_h,
                lean_contract_ident: cb_ident,
                arity: cb_arity,
                static_stack_bytes: cb_stack,
                text_bytes: cb_bytes,
                body_subranges: cb_body_subranges,
                contract_blake3: cb_contract,
                contract_max_stack_bytes: cb_contract_max_stack,
                isa_required: cb_isa,
            } = cb;
            ca_idx == cb_idx
                && ca_depth == cb_depth
                && ca_ssa == cb_ssa
                && ca_raw == cb_raw
                && ca_text_h == cb_text_h
                && ca_ident == cb_ident
                && ca_arity == cb_arity
                && ca_stack == cb_stack
                && ca_bytes == cb_bytes
                && ca_body_subranges == cb_body_subranges
                && ca_contract == cb_contract
                && ca_contract_max_stack == cb_contract_max_stack
                && ca_isa == cb_isa
                && child_origin_semantically_equivalent(ca_origin, cb_origin)
        }

        fn parsed_fn_semantically_equivalent(
            pa: &ParsedScalarCallFn,
            pb: &ParsedScalarCallFn,
        ) -> bool {
            let ParsedScalarCallFn {
                fn_name: _,
                params: pa_params,
                entry_pre: pa_pre,
                prog: pa_prog,
                callees: pa_callees,
                depth: pa_depth,
                canonical_ssa_blake3: pa_ssa,
            } = pa;
            let ParsedScalarCallFn {
                fn_name: _,
                params: pb_params,
                entry_pre: pb_pre,
                prog: pb_prog,
                callees: pb_callees,
                depth: pb_depth,
                canonical_ssa_blake3: pb_ssa,
            } = pb;
            pa_depth == pb_depth
                && pa_ssa == pb_ssa
                && pa_params.len() == pb_params.len()
                && pa_params
                    .iter()
                    .zip(pb_params.iter())
                    .all(|(x, y)| x.kind == y.kind && x.slot == y.slot)
                && pa_pre == pb_pre
                && pa_prog == pb_prog
                && pa_callees.len() == pb_callees.len()
                && pa_callees
                    .iter()
                    .zip(pb_callees.iter())
                    .all(|(ca, cb)| resolved_callee_semantically_equivalent(ca, cb))
        }

        fn child_origin_semantically_equivalent(oa: &CalleeOrigin, ob: &CalleeOrigin) -> bool {
            match (oa, ob) {
                (CalleeOrigin::Builtin { kind: ka }, CalleeOrigin::Builtin { kind: kb }) => {
                    ka == kb
                }
                (
                    CalleeOrigin::CertifiedCaller {
                        depth: da,
                        lean_module: ma,
                        lean_linked_callee_fn: fa,
                        lean_frame_theorem: fra,
                        lean_resource_theorem: ra,
                        olean_dir: _,
                        olean_blake3: ha,
                        parsed_fn: pa,
                    },
                    CalleeOrigin::CertifiedCaller {
                        depth: db,
                        lean_module: mb,
                        lean_linked_callee_fn: fb,
                        lean_frame_theorem: frb,
                        lean_resource_theorem: rb,
                        olean_dir: _,
                        olean_blake3: hb,
                        parsed_fn: pb,
                    },
                ) => {
                    da == db
                        && ma == mb
                        && fa == fb
                        && fra == frb
                        && ra == rb
                        && ha == hb
                        && parsed_fn_semantically_equivalent(pa, pb)
                }
                _ => false,
            }
        }

        let CalleeRecord {
            origin: a_origin,
            canonical_name: _,
            depth: a_depth,
            ssa_blake3: a_ssa,
            stmt_blake3: a_stmt,
            semantics_blake3: a_sem,
            raw_text_blake3: a_raw,
            lean_contract_ident: _,
            lean_theorem: _,
            canonical_ssa_source: _,
            text_bytes: a_text_bytes,
            text_hex: a_text_hex,
            text_blake3: a_text_blake3,
            body_subranges: a_body_subranges,
            arity: a_arity,
            static_stack_bytes: a_stack,
            memory_effect: a_mem,
            precond_summary: _,
            isa_required: a_isa,
            independent_kernel_verified: a_ind,
            trust_model: a_trust,
            export_blake3: a_export,
        } = a;
        let CalleeRecord {
            origin: b_origin,
            canonical_name: _,
            depth: b_depth,
            ssa_blake3: b_ssa,
            stmt_blake3: b_stmt,
            semantics_blake3: b_sem,
            raw_text_blake3: b_raw,
            lean_contract_ident: _,
            lean_theorem: _,
            canonical_ssa_source: _,
            text_bytes: b_text_bytes,
            text_hex: b_text_hex,
            text_blake3: b_text_blake3,
            body_subranges: b_body_subranges,
            arity: b_arity,
            static_stack_bytes: b_stack,
            memory_effect: b_mem,
            precond_summary: _,
            isa_required: b_isa,
            independent_kernel_verified: b_ind,
            trust_model: b_trust,
            export_blake3: b_export,
        } = b;
        if a_ssa != b_ssa
            || a_stmt != b_stmt
            || a_sem != b_sem
            || a_raw != b_raw
            || a_text_blake3 != b_text_blake3
            || a_text_bytes != b_text_bytes
            || a_text_hex != b_text_hex
            || a_body_subranges != b_body_subranges
            || a_arity != b_arity
            || a_depth != b_depth
            || a_stack != b_stack
            || a_mem != b_mem
            || a_isa != b_isa
            || a_ind != b_ind
            || a_trust != b_trust
            || a_export != b_export
        {
            return false;
        }
        match (a_origin, b_origin) {
            (
                CalleeOrigin::CertifiedCaller {
                    depth: da,
                    lean_module: _,
                    lean_linked_callee_fn: _,
                    lean_frame_theorem: _,
                    lean_resource_theorem: _,
                    olean_dir: _,
                    olean_blake3: _,
                    parsed_fn: pa,
                },
                CalleeOrigin::CertifiedCaller {
                    depth: db,
                    lean_module: _,
                    lean_linked_callee_fn: _,
                    lean_frame_theorem: _,
                    lean_resource_theorem: _,
                    olean_dir: _,
                    olean_blake3: _,
                    parsed_fn: pb,
                },
            ) => da == db && parsed_fn_semantically_equivalent(pa, pb),
            _ => false,
        }
    }

    /// Verify recursively that every certified child dependency referenced by any `CertifiedCaller`
    /// record in this registry is itself admitted in this registry with matching cryptographic
    /// identity, arity, contract, `EntryExtentPre`, and `lean_module` (R13 #3).
    pub fn verify_recursive_dependencies(&self) -> Result<(), CallError> {
        for rec in &self.records {
            let CalleeOrigin::CertifiedCaller { parsed_fn, .. } = &rec.origin else {
                continue;
            };
            for child in &parsed_fn.callees {
                let CalleeOrigin::CertifiedCaller {
                    lean_module: child_mod,
                    parsed_fn: child_parsed,
                    ..
                } = &child.origin
                else {
                    continue;
                };
                let matched = self.records.iter().any(|cand| {
                    if cand.ssa_blake3 != child.ssa_blake3
                        || cand.raw_text_blake3 != child.raw_text_blake3
                        || cand.arity != child.arity
                        || cand.depth != child.depth
                        || cand.static_stack_bytes != child.static_stack_bytes
                        || cand.isa_required != child.isa_required
                    {
                        return false;
                    }
                    matches!(
                        &cand.origin,
                        CalleeOrigin::CertifiedCaller {
                            lean_module: cand_mod,
                            parsed_fn: cand_parsed,
                            ..
                        } if cand_mod == child_mod && cand_parsed.entry_pre == child_parsed.entry_pre
                    )
                });
                if !matched {
                    return Err(CallError::new(
                        "E_PCC_DEST_STORE_MISSING_DEPENDENCY",
                        format!(
                            "scalar callee `{}` depends on certified child `{}` (module=`{}`, ssa={}, raw={}) which is not admitted in the destination callee store",
                            rec.canonical_name,
                            child.canonical_name,
                            child_mod,
                            child.ssa_blake3,
                            child.raw_text_blake3
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Register a `noble-pcc`-certified callee record (depth >= 2) after verifying byte/hash
    /// integrity fail-closed. Rejects `CalleeOrigin::Builtin` (`E_CALL_STORE_BUILTIN_FORBIDDEN`)
    /// so external callers/stores can NEVER inject or spoof built-in kernels.
    ///
    /// Deduplicates ONLY on full semantic equivalence (`records_semantically_equivalent`), returning
    /// `CalleeRegistrationOutcome::AlreadyPresent(existing)` with the exact already-committed
    /// `&CalleeRecord` (R13 #2); rejects conflicting records with `E_CALL_CALLEE_HASH_MISMATCH`.
    pub fn register_record(
        &mut self,
        record: CalleeRecord,
    ) -> Result<CalleeRegistrationOutcome<'_>, CallError> {
        if matches!(record.origin, CalleeOrigin::Builtin { .. }) {
            return Err(CallError::new(
                "E_CALL_STORE_BUILTIN_FORBIDDEN",
                format!(
                    "refusing external CalleeOrigin::Builtin record `{}`; only CalleeOrigin::CertifiedCaller records may be registered from external stores",
                    record.canonical_name
                ),
            ));
        }
        Self::verify_record_integrity(&record)?;
        if let Some(&existing_idx) = self.by_ssa_hash.get(&record.ssa_blake3) {
            if Self::records_semantically_equivalent(&self.records[existing_idx], &record) {
                return Ok(CalleeRegistrationOutcome::AlreadyPresent(
                    &self.records[existing_idx],
                ));
            }
            let existing = &self.records[existing_idx];
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "conflicting callee record for ssa_blake3 `{}` (existing raw_text={}, arity={}; new raw_text={}, arity={})",
                    record.ssa_blake3,
                    existing.raw_text_blake3,
                    existing.arity,
                    record.raw_text_blake3,
                    record.arity
                ),
            ));
        }
        let idx = self.records.len();
        self.by_ssa_hash.insert(record.ssa_blake3.clone(), idx);
        self.records.push(record);
        Ok(CalleeRegistrationOutcome::Inserted(&self.records[idx]))
    }

    /// Default filename when a directory path is passed for a scalar callee store.
    pub const CALLEE_STORE_FILENAME: &'static str = "callee-store.json";

    /// Resolve a user-supplied `--callee-store` or `--register-store` path (either a `.json` file
    /// or a directory) into `(store_json_path, store_root_dir)`.
    pub fn resolve_store_paths(path: &Path) -> (PathBuf, PathBuf) {
        let is_json_file = path
            .extension()
            .and_then(|e| e.to_str())
            .is_some_and(|ext| ext.eq_ignore_ascii_case("json"));
        if is_json_file {
            let root = path
                .parent()
                .filter(|p| !p.as_os_str().is_empty())
                .unwrap_or_else(|| Path::new("."))
                .to_path_buf();
            (path.to_path_buf(), root)
        } else {
            (path.join(Self::CALLEE_STORE_FILENAME), path.to_path_buf())
        }
    }

    /// Read the current on-disk BLAKE3 digest of `store_json`, returning `Ok(None)` if absent
    /// and rejecting symlinks or non-regular files fail-closed.
    pub fn read_index_blake3_if_exists(store_json: &Path) -> Result<Option<String>, CallError> {
        match std::fs::symlink_metadata(store_json) {
            Ok(meta) => {
                if meta.file_type().is_symlink() || !meta.is_file() {
                    return Err(CallError::new(
                        "E_CALL_STORE_INVALID",
                        format!(
                            "callee store {} must be a regular non-symlink file",
                            store_json.display()
                        ),
                    ));
                }
                let raw = std::fs::read(store_json).map_err(|e| {
                    CallError::new(
                        "E_CALL_STORE_IO",
                        format!("failed reading callee store {}: {e}", store_json.display()),
                    )
                })?;
                Ok(Some(blake3::hash(&raw).to_hex().to_string()))
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(CallError::new(
                "E_CALL_STORE_IO",
                format!("failed stat on callee store {}: {e}", store_json.display()),
            )),
        }
    }

    /// Load extra certified callees from a JSON callee store file on disk (single-read),
    /// rejecting symlinks, validating schema, forbidding any `CalleeOrigin::Builtin` records
    /// (`E_CALL_STORE_BUILTIN_FORBIDDEN`), verifying every record's cryptographic hashes
    /// fail-closed, and returning the exact BLAKE3 digest of the raw on-disk JSON bytes (R12 P1 #1).
    pub fn load_from_store_file_with_blake3(&mut self, path: &Path) -> Result<String, CallError> {
        let (store_json, _) = Self::resolve_store_paths(path);
        let meta = std::fs::symlink_metadata(&store_json).map_err(|e| {
            CallError::new(
                "E_CALL_STORE_IO",
                format!("failed stat on callee store {}: {e}", store_json.display()),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_file() {
            return Err(CallError::new(
                "E_CALL_STORE_INVALID",
                format!(
                    "callee store {} must be a regular non-symlink file",
                    store_json.display()
                ),
            ));
        }
        let raw = std::fs::read_to_string(&store_json).map_err(|e| {
            CallError::new(
                "E_CALL_STORE_IO",
                format!("failed reading callee store {}: {e}", store_json.display()),
            )
        })?;
        let index_blake3 = blake3::hash(raw.as_bytes()).to_hex().to_string();
        let raw_val = parse_strict_json_object(&raw).map_err(|e| match e {
            StrictJsonError::DuplicateKey(k) => CallError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!(
                    "callee store {} contains duplicate JSON object key `{k}`",
                    store_json.display()
                ),
            ),
            other => CallError::new(
                "E_CALL_STORE_INVALID",
                format!("malformed callee store JSON {}: {other}", store_json.display()),
            ),
        })?;
        validate_strict_json_object_rows(
            &raw_val,
            "callees",
            Some("export_blake3"),
            &format!("callee store {}", store_json.display()),
        )
        .map_err(|msg| CallError::new("E_CALL_STORE_INVALID", msg))?;
        let store: CalleeStoreFile = serde_json::from_value(raw_val).map_err(|e| {
            CallError::new(
                "E_CALL_STORE_INVALID",
                format!("malformed callee store JSON {}: {e}", store_json.display()),
            )
        })?;
        if store.schema != CALLEE_STORE_SCHEMA {
            return Err(CallError::new(
                "E_CALL_STORE_INVALID",
                format!(
                    "unsupported callee store schema `{}` (expected `{CALLEE_STORE_SCHEMA}`)",
                    store.schema
                ),
            ));
        }
        for rec in store.callees {
            if matches!(rec.origin, CalleeOrigin::Builtin { .. }) {
                return Err(CallError::new(
                    "E_CALL_STORE_BUILTIN_FORBIDDEN",
                    format!(
                        "callee store `{}` contains forbidden CalleeOrigin::Builtin record `{}`; only CalleeOrigin::CertifiedCaller records may be loaded from external stores",
                        store_json.display(),
                        rec.canonical_name
                    ),
                ));
            }
            self.register_record(rec)?;
        }
        Ok(index_blake3)
    }

    /// Load extra certified callees from a JSON callee store file on disk, validating schema,
    /// forbidding any `CalleeOrigin::Builtin` records (`E_CALL_STORE_BUILTIN_FORBIDDEN`), and
    /// verifying every record's cryptographic hashes fail-closed.
    pub fn load_from_store_file(&mut self, path: &Path) -> Result<(), CallError> {
        self.load_from_store_file_with_blake3(path).map(|_| ())
    }

    /// Load extra certified callees from a JSON callee store file on top of the built-in proved
    /// leaf kernels, returning BOTH the registry and the exact single-read BLAKE3 digest of the
    /// external store index JSON (R12 P1 #1). Fails closed if `store_path` is `Some` and missing.
    pub fn with_builtin_and_store_with_blake3(
        store_path: Option<&Path>,
    ) -> Result<(Self, Option<String>), CallError> {
        let mut reg = Self::with_builtin_proved_kernels();
        let b3 = match store_path {
            Some(path) => Some(reg.load_from_store_file_with_blake3(path)?),
            None => None,
        };
        Ok((reg, b3))
    }

    /// Load extra certified callees from a JSON callee store file (if present on disk) on top of
    /// the built-in proved leaf kernels, validating every record's cryptographic hashes fail-closed
    /// and rejecting any `CalleeOrigin::Builtin` record (`E_CALL_STORE_BUILTIN_FORBIDDEN`).
    pub fn with_builtin_and_store(store_path: Option<&Path>) -> Result<Self, CallError> {
        let mut reg = Self::with_builtin_proved_kernels();
        if let Some(path) = store_path {
            let (store_json, _) = Self::resolve_store_paths(path);
            if std::fs::symlink_metadata(&store_json).is_ok() {
                reg.load_from_store_file(&store_json)?;
            }
        }
        Ok(reg)
    }

    /// Atomically persist all non-builtin certified callee records to disk via exclusive lock +
    /// prior-index CAS check + exclusive `create_new(true)` temp file + `sync_all()` +
    /// no-replace `hard_link` (`Absent`) or atomic `rename` (`Exact`) (R12 P1 #3 + R13 #1).
    ///
    /// No public library caller can overwrite a scalar callee store index without holding
    /// `CalleeStoreLock` and matching `expected_prior`.
    pub fn commit_atomic_cas(
        &self,
        path: &Path,
        expected_prior: &CalleeStorePriorPin,
    ) -> Result<String, CallError> {
        let (store_json, _root_dir) = Self::resolve_store_paths(path);
        let lock = CalleeStoreLock::acquire(&store_json, 100, Duration::from_millis(20))?;
        self.commit_atomic_cas_with_lock(path, &lock, expected_prior)
    }

    /// Atomically persist all non-builtin certified callee records under an already-held
    /// `CalleeStoreLock` for the same canonical destination index file, verifying `expected_prior`
    /// immediately before no-replace `hard_link` (`Absent`) or atomic `rename` (`Exact`)
    /// (R12 P1 #3 + R13 #1).
    pub fn commit_atomic_cas_with_lock(
        &self,
        path: &Path,
        lock: &CalleeStoreLock,
        expected_prior: &CalleeStorePriorPin,
    ) -> Result<String, CallError> {
        let (store_json, _root_dir) = Self::resolve_store_paths(path);
        let (canon_store_json, _lock_path) = canonical_store_lock_path(&store_json)?;
        if canon_store_json != lock.canon_store_json {
            return Err(CallError::new(
                "E_CALL_STORE_LOCK_MISMATCH",
                format!(
                    "CalleeStoreLock target ({}) does not match commit target ({})",
                    lock.canon_store_json.display(),
                    canon_store_json.display()
                ),
            ));
        }
        let current_blake3 = Self::read_index_blake3_if_exists(&canon_store_json)?;
        let no_replace = match expected_prior {
            CalleeStorePriorPin::Absent => {
                if let Some(actual) = current_blake3 {
                    return Err(CallError::new(
                        "E_CALL_STORE_CONCURRENT_MODIFICATION",
                        format!(
                            "callee store index expected absent before commit, found BLAKE3 `{actual}`"
                        ),
                    ));
                }
                true
            }
            CalleeStorePriorPin::Exact(expected_hex) => {
                if current_blake3.as_deref() != Some(expected_hex.as_str()) {
                    return Err(CallError::new(
                        "E_CALL_STORE_CONCURRENT_MODIFICATION",
                        format!(
                            "callee store index changed before commit (expected `{}`, current `{:?}`)",
                            expected_hex.as_str(),
                            current_blake3
                        ),
                    ));
                }
                false
            }
        };
        self.save_certified_store_with_blake3(&canon_store_json, no_replace)
    }

    /// Private unlocked writer; all public mutations MUST go through `commit_atomic_cas*`.
    fn save_certified_store_with_blake3(
        &self,
        store_path: &Path,
        no_replace: bool,
    ) -> Result<String, CallError> {
        static STORE_TMP_SEQ: AtomicU64 = AtomicU64::new(1);

        let (store_json, parent) = Self::resolve_store_paths(store_path);
        let callees: Vec<CalleeRecord> = self
            .records
            .iter()
            .filter(|r| !matches!(r.origin, CalleeOrigin::Builtin { .. }))
            .cloned()
            .collect();
        for rec in &callees {
            Self::verify_record_integrity(rec)?;
        }
        self.verify_recursive_dependencies()?;
        let store = CalleeStoreFile {
            schema: CALLEE_STORE_SCHEMA.to_string(),
            callees,
        };
        let json = format!(
            "{}\n",
            serde_json::to_string_pretty(&store)
                .map_err(|e| CallError::new("E_CALL_STORE_IO", e.to_string()))?
        );
        let new_blake3 = blake3::hash(json.as_bytes()).to_hex().to_string();
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(&parent).map_err(|e| {
                CallError::new(
                    "E_CALL_STORE_IO",
                    format!("failed creating store dir {}: {e}", parent.display()),
                )
            })?;
        }
        let file_name = store_json
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or(Self::CALLEE_STORE_FILENAME);
        let pid = std::process::id();
        let mut created_tmp: Option<PathBuf> = None;
        for attempt in 0..64u32 {
            let seq = STORE_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let tmp_path = parent.join(format!(".{file_name}.tmp.{pid}.{seq}.{attempt}"));
            match OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(&tmp_path)
            {
                Ok(mut f) => {
                    if let Err(e) = f.write_all(json.as_bytes()).and_then(|()| f.sync_all()) {
                        drop(f);
                        let _ = std::fs::remove_file(&tmp_path).is_err();
                        return Err(CallError::new(
                            "E_CALL_STORE_IO",
                            format!("failed writing temp callee store {}: {e}", tmp_path.display()),
                        ));
                    }
                    created_tmp = Some(tmp_path);
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(CallError::new(
                        "E_CALL_STORE_IO",
                        format!("failed creating temp callee store {}: {e}", tmp_path.display()),
                    ));
                }
            }
        }
        let tmp_path = created_tmp.ok_or_else(|| {
            CallError::new(
                "E_CALL_STORE_IO",
                format!("exhausted retries creating unique temp callee store for `{file_name}`"),
            )
        })?;
        if no_replace {
            match std::fs::hard_link(&tmp_path, &store_json) {
                Ok(()) => {
                    let _ = std::fs::remove_file(&tmp_path).is_err();
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    let _ = std::fs::remove_file(&tmp_path).is_err();
                    return Err(CallError::new(
                        "E_PCC_DEST_STORE_PIN_MISMATCH",
                        format!(
                            "no-replace Absent first publish refused to overwrite existing callee store {}",
                            store_json.display()
                        ),
                    ));
                }
                Err(e) => {
                    let _ = std::fs::remove_file(&tmp_path).is_err();
                    return Err(CallError::new(
                        "E_CALL_STORE_IO",
                        format!(
                            "failed no-replace hard-linking callee store into {}: {e}",
                            store_json.display()
                        ),
                    ));
                }
            }
        } else {
            std::fs::rename(&tmp_path, &store_json).map_err(|e| {
                let _ = std::fs::remove_file(&tmp_path).is_err();
                CallError::new(
                    "E_CALL_STORE_IO",
                    format!(
                        "failed atomically renaming callee store into {}: {e}",
                        store_json.display()
                    ),
                )
            })?;
        }
        Ok(new_blake3)
    }

    /// Return all registered callees in deterministic order.
    pub fn all(&self) -> &[CalleeRecord] {
        &self.records
    }

    /// Fetch a registered callee by canonical name.
    pub fn find_by_name(&self, canonical_name: &str) -> Option<&CalleeRecord> {
        self.records
            .iter()
            .find(|r| r.canonical_name == canonical_name)
    }

    /// Resolve a callee by canonical name OR BLAKE3 hash/prefix (without forcing arity yet),
    /// verifying `.text` integrity fail-closed.
    pub fn resolve_by_name_or_hash(&self, selector: &str) -> Result<&CalleeRecord, CallError> {
        let s = selector.trim();
        if let Some(rec) = self.find_by_name(s) {
            Self::verify_record_integrity(rec)?;
            return Ok(rec);
        }
        let q = s.to_ascii_lowercase();
        if q.len() < 8 || q.len() > 64 || !q.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!(
                    "no certified callee found matching `{selector}` (unknown name or invalid BLAKE3 selector)"
                ),
            ));
        }
        let matches: Vec<&CalleeRecord> = self
            .records
            .iter()
            .filter(|rec| {
                rec.ssa_blake3.starts_with(&q)
                    || rec.raw_text_blake3.starts_with(&q)
                    || rec.text_blake3.starts_with(&q)
            })
            .collect();
        match matches.len() {
            0 => Err(CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!("no certified callee found matching BLAKE3 hash `{selector}`"),
            )),
            1 => {
                Self::verify_record_integrity(matches[0])?;
                Ok(matches[0])
            }
            n => Err(CallError::new(
                "E_CALL_AMBIGUOUS_HASH",
                format!("ambiguous callee BLAKE3 prefix `{selector}` matched {n} records"),
            )),
        }
    }

    /// Fetch a built-in callee by kind.
    pub fn get_builtin(&self, kind: BuiltinCalleeKind) -> &CalleeRecord {
        let found = self.records.iter().position(|r| r.builtin_kind() == Some(kind));
        assert!(found.is_some(), "builtin callee present in registry");
        loop {
            if let Some(idx) = found {
                return &self.records[idx];
            }
        }
    }

    /// Mutable access to a built-in record for fail-closed tamper testing.
    pub fn record_mut(&mut self, kind: BuiltinCalleeKind) -> Option<&mut CalleeRecord> {
        self.records
            .iter_mut()
            .find(|r| r.builtin_kind() == Some(kind))
    }

    /// Recompute canonical SSA BLAKE3 directly from `parsed_fn.prog` + `callees` + `entry_pre`
    /// (and recursively for any nested `CertifiedCaller` callees) so persisted records can NEVER
    /// spoof SSA identity merely by making two stored hash strings match.
    fn verify_parsed_fn_ssa_integrity(
        parsed_fn: &ParsedScalarCallFn,
        expected_ssa_blake3: &str,
        label: &str,
    ) -> Result<(), CallError> {
        let recomputed = compute_canonical_prog_blake3(
            parsed_fn.params.len(),
            &parsed_fn.prog,
            &parsed_fn.callees,
            &parsed_fn.entry_pre,
        );
        if recomputed != parsed_fn.canonical_ssa_blake3 || recomputed != expected_ssa_blake3 {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{label}` recomputed canonical SSA BLAKE3 ({recomputed}) disagrees with stored ssa_blake3 (`{expected_ssa_blake3}`) / parsed_fn.canonical_ssa_blake3 (`{}`)",
                    parsed_fn.canonical_ssa_blake3
                ),
            ));
        }
        for child in &parsed_fn.callees {
            if let CalleeOrigin::CertifiedCaller {
                parsed_fn: child_parsed,
                ..
            } = &child.origin
            {
                Self::verify_parsed_fn_ssa_integrity(
                    child_parsed,
                    &child.ssa_blake3,
                    &child.canonical_name,
                )?;
            }
        }
        Ok(())
    }

    /// Verify a callee record's `.text` bytes still match its cryptographic `text_blake3`
    /// and `raw_text_blake3` commitments, validate `stmt_blake3` and `semantics_blake3` as
    /// lowercase 64-hex BLAKE3 digests (`R33 P1-2`), AND (for `CertifiedCaller`) recompute
    /// canonical `ssa_blake3` directly from `parsed_fn.prog` (fail-closed
    /// `E_CALL_CALLEE_HASH_MISMATCH`).
    pub fn verify_record_integrity(rec: &CalleeRecord) -> Result<(), CallError> {
        let CalleeRecord {
            origin,
            canonical_name,
            depth: _,
            ssa_blake3,
            stmt_blake3,
            semantics_blake3,
            raw_text_blake3,
            lean_contract_ident: _,
            lean_theorem: _,
            canonical_ssa_source: _,
            text_bytes,
            text_hex,
            text_blake3,
            body_subranges,
            arity,
            static_stack_bytes: _,
            memory_effect: _,
            precond_summary: _,
            isa_required: _,
            independent_kernel_verified,
            trust_model,
            export_blake3,
        } = rec;

        if trust_model.trim().is_empty() {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!("callee `{canonical_name}` has empty trust_model"),
            ));
        }
        Blake3Hex::parse(stmt_blake3).map_err(|_| {
            CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{canonical_name}` has invalid stmt_blake3 `{stmt_blake3}` (expected 64-hex lowercase BLAKE3 digest)"
                ),
            )
        })?;
        Blake3Hex::parse(semantics_blake3).map_err(|_| {
            CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{canonical_name}` has invalid semantics_blake3 `{semantics_blake3}` (expected 64-hex lowercase BLAKE3 digest)"
                ),
            )
        })?;
        let actual_text_blake3 = hash_pcc_text_bytes(text_bytes);
        if actual_text_blake3 != *text_blake3 {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{canonical_name}` (#{}) `.text` BLAKE3 mismatch: expected {text_blake3}, got {actual_text_blake3}",
                    &ssa_blake3[..ssa_blake3.len().min(12)],
                ),
            ));
        }
        let actual_raw_blake3 = blake3::hash(text_bytes).to_hex().to_string();
        if actual_raw_blake3 != *raw_text_blake3 {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{canonical_name}` raw `.text` BLAKE3 mismatch: expected {raw_text_blake3}, got {actual_raw_blake3}"
                ),
            ));
        }
        let actual_hex = bytes_to_hex(text_bytes);
        if actual_hex != *text_hex {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{canonical_name}` hex representation disagrees with raw `.text` bytes"
                ),
            ));
        }
        if body_subranges.is_empty() {
            return Err(CallError::new(
                "E_PCC_LINKED_MISSING_BODY_SUBRANGES",
                format!("callee `{canonical_name}` has empty body_subranges"),
            ));
        }
        validate_code_body_subranges(
            body_subranges,
            text_bytes.len() as u64,
            &format!("callee `{canonical_name}`"),
        )
        .map_err(|e| CallError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", e.message))?;
        match origin {
            CalleeOrigin::Builtin { kind: _ } => {
                if !*independent_kernel_verified || export_blake3.is_some() {
                    return Err(CallError::new(
                        "E_CALL_CALLEE_HASH_MISMATCH",
                        format!(
                            "builtin callee `{canonical_name}` must have independent_kernel_verified=true and export_blake3=None"
                        ),
                    ));
                }
            }
            CalleeOrigin::CertifiedCaller {
                depth: _,
                lean_module: _,
                lean_linked_callee_fn: _,
                lean_frame_theorem: _,
                lean_resource_theorem: _,
                olean_dir: _,
                olean_blake3: _,
                parsed_fn,
            } => {
                if *independent_kernel_verified != export_blake3.is_some() {
                    return Err(CallError::new(
                        "E_CALL_CALLEE_HASH_MISMATCH",
                        format!(
                            "callee `{canonical_name}` violates provenance invariant: independent_kernel_verified ({independent_kernel_verified}) != export_blake3.is_some() ({})",
                            export_blake3.is_some()
                        ),
                    ));
                }
                if let Some(exp) = export_blake3 {
                    Blake3Hex::parse(exp).map_err(|_| {
                        CallError::new(
                            "E_CALL_CALLEE_HASH_MISMATCH",
                            format!(
                                "callee `{canonical_name}` has invalid export_blake3 `{exp}` (expected 64-hex lowercase BLAKE3 digest)"
                            ),
                        )
                    })?;
                }
                if *arity != parsed_fn.params.len() {
                    return Err(CallError::new(
                        "E_CALL_CALLEE_HASH_MISMATCH",
                        format!(
                            "callee `{canonical_name}` arity ({arity}) disagrees with parsed_fn.params.len() ({})",
                            parsed_fn.params.len()
                        ),
                    ));
                }
                Self::verify_parsed_fn_ssa_integrity(parsed_fn, ssa_blake3, canonical_name)?;
            }
        }
        Ok(())
    }

    /// Resolve a callee strictly by BLAKE3 hash (full 64-hex or unique hex prefix `>= 8` chars)
    /// and check both exact arity and `.text` BLAKE3 integrity!
    pub fn resolve_by_hash(
        &self,
        hash_query: &str,
        expected_arity: usize,
    ) -> Result<&CalleeRecord, CallError> {
        let q = hash_query.trim().to_ascii_lowercase();
        if q.len() < 8 || q.len() > 64 || !q.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!(
                    "invalid callee BLAKE3 hash selector `{hash_query}` (expected 8..=64 hex chars)"
                ),
            ));
        }

        let matches: Vec<&CalleeRecord> = self
            .records
            .iter()
            .filter(|rec| {
                rec.ssa_blake3.starts_with(&q)
                    || rec.raw_text_blake3.starts_with(&q)
                    || rec.text_blake3.starts_with(&q)
            })
            .collect();

        if matches.is_empty() {
            return Err(CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!("no certified callee found matching BLAKE3 hash `{hash_query}`"),
            ));
        }
        if matches.len() > 1 {
            return Err(CallError::new(
                "E_CALL_AMBIGUOUS_HASH",
                format!(
                    "ambiguous callee BLAKE3 prefix `{hash_query}` matched {} records",
                    matches.len()
                ),
            ));
        }

        let rec = matches[0];
        Self::verify_record_integrity(rec)?;

        if rec.arity != expected_arity {
            return Err(CallError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "callee `{}` (#{}) expects {} arguments, got {}",
                    rec.canonical_name,
                    &rec.ssa_blake3[..rec.ssa_blake3.len().min(12)],
                    rec.arity,
                    expected_arity
                ),
            ));
        }

        Ok(rec)
    }
}

// ============================================================================
// Entry Extent Preconditions (`EntryExtentPre`, aligned 1:1 with X86_64CallLinkSem)
// ============================================================================

/// Masked stride table extent precondition matching `X86_64CallLinkSem.TableExtentSpec`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TableExtentSpec {
    pub base_arg_idx: usize,
    pub mask_arg_idx: usize,
    pub stride_shift: usize,
    pub max_mask: u64,
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub indir_ptr_off: Option<u64>,
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub indir_len_off: Option<u64>,
}

/// Entry extent preconditions matching `X86_64CallLinkSem.EntryExtentPre`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntryExtentPre {
    /// `(argIdx, minBytes)` — statically readable byte extent `[arg, arg + minBytes)`.
    #[serde(default = "crate::serde_default_vec")]
    pub readable_const: Vec<(usize, u64)>,
    /// `(argIdx, minBytes)` — statically writable byte extent `[arg, arg + minBytes)`.
    #[serde(default = "crate::serde_default_vec")]
    pub writable_const: Vec<(usize, u64)>,
    /// `(ptrArgIdx, lenArgIdx, maxLen)` — dynamically sized readable slice `[ptr, ptr + len)` with `len <= maxLen`.
    #[serde(default = "crate::serde_default_vec")]
    pub readable_slices: Vec<(usize, usize, u64)>,
    /// Masked stride tables (`base[ ((x & mask) << strideShift) + off ]`).
    #[serde(default = "crate::serde_default_vec")]
    pub readable_tables: Vec<TableExtentSpec>,
    /// `(argIdx, lo, hi)` — argument range bounds `lo <= arg <= hi`.
    #[serde(default = "crate::serde_default_vec")]
    pub arg_bounds: Vec<(usize, u64, u64)>,
}

impl EntryExtentPre {
    pub fn is_empty(&self) -> bool {
        self.readable_const.is_empty()
            && self.writable_const.is_empty()
            && self.readable_slices.is_empty()
            && self.readable_tables.is_empty()
            && self.arg_bounds.is_empty()
    }
}

// ============================================================================
// Scalar-with-`call` IR AST (aligned 1:1 with X86_64CallLinkSem)
// ============================================================================

/// Exact binary operators supported by `X86_64CallLinkSem.ScalarBinOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ScalarBinOp {
    Add,
    Sub,
    Mul,
    Band,
    Bor,
    Bxor,
    Shl,
    Shr,
    Eq,
    Ne,
    Ult,
    Ule,
    Slt,
    Sle,
}

impl ScalarBinOp {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::Add => ".add",
            Self::Sub => ".sub",
            Self::Mul => ".mul",
            Self::Band => ".band",
            Self::Bor => ".bor",
            Self::Bxor => ".bxor",
            Self::Shl => ".shl",
            Self::Shr => ".shr",
            Self::Eq => ".eq",
            Self::Ne => ".ne",
            Self::Ult => ".ult",
            Self::Ule => ".ule",
            Self::Slt => ".slt",
            Self::Sle => ".sle",
        }
    }

    pub fn canonical_tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
            Self::Band => 4,
            Self::Bor => 5,
            Self::Bxor => 6,
            Self::Shl => 7,
            Self::Shr => 8,
            Self::Eq => 9,
            Self::Ne => 10,
            Self::Ult => 11,
            Self::Ule => 12,
            Self::Slt => 13,
            Self::Sle => 14,
        }
    }

    pub fn eval(self, a: u64, b: u64) -> u64 {
        match self {
            Self::Add => a.wrapping_add(b),
            Self::Sub => a.wrapping_sub(b),
            Self::Mul => a.wrapping_mul(b),
            Self::Band => a & b,
            Self::Bor => a | b,
            Self::Bxor => a ^ b,
            Self::Shl => a.wrapping_shl(u32::from((b & 63).to_le_bytes()[0])),
            Self::Shr => a.wrapping_shr(u32::from((b & 63).to_le_bytes()[0])),
            Self::Eq => u64::from(a == b),
            Self::Ne => u64::from(a != b),
            Self::Ult => u64::from(a < b),
            Self::Ule => u64::from(a <= b),
            Self::Slt => u64::from((a as i64) < (b as i64)),
            Self::Sle => u64::from((a as i64) <= (b as i64)),
        }
    }
}

/// Exact memory load widths supported by `X86_64CallLinkSem.LoadWidth`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum LoadWidth {
    U8,
    U16,
    U32,
    U64,
}

impl LoadWidth {
    pub fn lean_ctor(self) -> &'static str {
        match self {
            Self::U8 => ".u8",
            Self::U16 => ".u16",
            Self::U32 => ".u32",
            Self::U64 => ".u64",
        }
    }

    pub fn canonical_tag(self) -> u8 {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 3,
            Self::U64 => 4,
        }
    }

    pub fn byte_len(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::U16 => 2,
            Self::U32 => 4,
            Self::U64 => 8,
        }
    }
}

/// Exact statement AST matching `X86_64CallLinkSem.ScalarCallStmt`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScalarCallStmt {
    Nop,
    SetConst {
        dst: usize,
        imm: u64,
    },
    Copy {
        dst: usize,
        src: usize,
    },
    BinOp {
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    Load {
        width: LoadWidth,
        dst: usize,
        base: usize,
        idx: usize,
    },
    Call {
        dst: usize,
        callee_idx: usize,
        callee_hash: String,
        args: Vec<usize>,
    },
    IfNz {
        cond: usize,
        then_body: Box<ScalarCallStmt>,
        else_body: Box<ScalarCallStmt>,
    },
    ForLoop {
        count_slot: usize,
        iter_slot: usize,
        body: Box<ScalarCallStmt>,
    },
    Pair(Box<ScalarCallStmt>, Box<ScalarCallStmt>),
}

impl ScalarCallStmt {
    /// `true` when this statement (including nested loops and branches) writes `slot`.
    ///
    /// A nested loop writes its own iterator. Used to reject `for` bodies that write the
    /// enclosing loop's count or iterator, which every backend refuses (audit N5).
    pub fn writes_slot(&self, slot: usize) -> bool {
        match self {
            Self::Nop => false,
            Self::SetConst { dst, imm: _ }
            | Self::Copy { dst, src: _ }
            | Self::BinOp {
                op: _,
                dst,
                lhs: _,
                rhs: _,
            }
            | Self::Load {
                width: _,
                dst,
                base: _,
                idx: _,
            }
            | Self::Call {
                dst,
                callee_idx: _,
                callee_hash: _,
                args: _,
            } => *dst == slot,
            Self::IfNz {
                cond: _,
                then_body,
                else_body,
            } => then_body.writes_slot(slot) || else_body.writes_slot(slot),
            Self::ForLoop {
                count_slot: _,
                iter_slot,
                body,
            } => *iter_slot == slot || body.writes_slot(slot),
            Self::Pair(a, b) => a.writes_slot(slot) || b.writes_slot(slot),
        }
    }

    /// Build a balanced binary `Pair` tree (`O(log N)` AST depth for `nanoda_bin` 8 MB stack!).
    pub fn seq_balanced(stmts: Vec<ScalarCallStmt>) -> ScalarCallStmt {
        let non_nop: Vec<ScalarCallStmt> = stmts
            .into_iter()
            .filter(|s| !matches!(s, ScalarCallStmt::Nop))
            .collect();
        fn build(slice: &[ScalarCallStmt]) -> ScalarCallStmt {
            match slice.len() {
                0 => ScalarCallStmt::Nop,
                1 => slice[0].clone(),
                n => {
                    let mid = n / 2;
                    ScalarCallStmt::Pair(Box::new(build(&slice[..mid])), Box::new(build(&slice[mid..])))
                }
            }
        }
        build(&non_nop)
    }

    /// Count leaf statements in this tree (for diagnostics).
    pub fn stmt_count(&self) -> usize {
        match self {
            Self::Nop => 0,
            Self::SetConst { .. }
            | Self::Copy { .. }
            | Self::BinOp { .. }
            | Self::Load { .. }
            | Self::Call { .. } => 1,
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => (usize::saturating_add(1, then_body.stmt_count())).saturating_add(else_body.stmt_count()),
            Self::ForLoop { body, .. } => usize::saturating_add(1, body.stmt_count()),
            Self::Pair(a, b) => (a.stmt_count()).saturating_add(b.stmt_count()),
        }
    }

    /// Count call sites in this tree.
    pub fn call_count(&self) -> usize {
        match self {
            Self::Call { .. } => 1,
            Self::IfNz {
                then_body,
                else_body,
                ..
            } => (then_body.call_count()).saturating_add(else_body.call_count()),
            Self::ForLoop { body, .. } => body.call_count(),
            Self::Pair(a, b) => (a.call_count()).saturating_add(b.call_count()),
            Self::Nop
            | Self::SetConst { .. }
            | Self::Copy { .. }
            | Self::BinOp { .. }
            | Self::Load { .. } => 0,
        }
    }
}

/// Resolved callee entry attached to a parsed `ParsedScalarCallFn`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ResolvedCallee {
    pub callee_idx: usize,
    pub origin: CalleeOrigin,
    pub depth: usize,
    pub canonical_name: String,
    pub ssa_blake3: String,
    pub raw_text_blake3: String,
    pub text_blake3: String,
    pub lean_contract_ident: String,
    pub arity: usize,
    pub static_stack_bytes: usize,
    pub text_bytes: Vec<u8>,
    /// Exact non-padding verified machine-code subranges relative to this callee's base `0`
    /// (`R28 P1 #1`, `R28 P1-B`). Always explicitly present and non-empty.
    pub body_subranges: Vec<CodeBodySubrange>,
    /// Optional abstract behavioral contract BLAKE3 when bound via `call @contract#<hash>`.
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub contract_blake3: Option<String>,
    /// Contract's exported static stack ceiling (`Some(max_stack_bytes)` when contract-bound).
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub contract_max_stack_bytes: Option<usize>,
    /// Hardware ISA eligibility requirement of the selected implementation.
    #[serde(default = "crate::serde_default_isa")]
    pub isa_required: IsaRequirement,
}

impl ResolvedCallee {
    fn from_record(
        callee_idx: usize,
        rec: &CalleeRecord,
        contract: Option<&AbstractContractRecord>,
    ) -> Self {
        Self {
            callee_idx,
            origin: rec.origin.clone(),
            depth: rec.depth,
            canonical_name: rec.canonical_name.clone(),
            ssa_blake3: rec.ssa_blake3.clone(),
            raw_text_blake3: rec.raw_text_blake3.clone(),
            text_blake3: rec.text_blake3.clone(),
            lean_contract_ident: rec.lean_contract_ident.clone(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
            text_bytes: rec.text_bytes.clone(),
            body_subranges: rec.body_subranges.clone(),
            contract_blake3: contract.map(|c| c.contract_blake3.clone()),
            contract_max_stack_bytes: contract.map(|c| c.max_stack_bytes),
            isa_required: rec.isa_required,
        }
    }

    /// Effective stack budget contributed by this callee to `staticStackBound` (contract ceiling
    /// when contract-bound so caller stack bound is invariant across implementation swaps!).
    pub fn effective_stack_bytes(&self) -> usize {
        self.contract_max_stack_bytes
            .unwrap_or(self.static_stack_bytes)
    }

    /// Expected `ScalarCallStmt::Call.callee_hash` for this link entry.
    pub fn expected_call_hash(&self) -> &str {
        self.contract_blake3
            .as_deref()
            .unwrap_or(&self.raw_text_blake3)
    }
}

/// Parameter kind annotation from `.nssa` header.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ParamKind {
    BufU8,
    BufU64,
    I64,
}

/// Parsed parameter descriptor.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParamDesc {
    pub name: String,
    pub kind: ParamKind,
    pub slot: usize,
}

/// Exact program structure matching `X86_64CallLinkSem.ScalarCallProg`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScalarCallProg {
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub body: ScalarCallStmt,
    pub ret_slot: usize,
}

/// Full parsed + hash-resolved Noble SSA caller unit.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParsedScalarCallFn {
    pub fn_name: String,
    pub params: Vec<ParamDesc>,
    pub entry_pre: EntryExtentPre,
    pub prog: ScalarCallProg,
    pub callees: Vec<ResolvedCallee>,
    /// Composition depth: `1 + max(callee.depth)` (or `1` if no calls).
    pub depth: usize,
    /// Canonical alpha-normalized Unison-style BLAKE3 identity (independent of var/fn names).
    pub canonical_ssa_blake3: String,
}

/// Compute canonical alpha-normalized BLAKE3 of declared arity + `ScalarCallProg` + resolved
/// callees + `EntryExtentPre` (R13 #2).
///
/// Renaming variables, renaming the function, changing whitespace, or changing comments yields
/// the exact same 64-hex BLAKE3 digest; changing declared parameter count (`arity`) yields a
/// distinct digest!
pub fn compute_canonical_prog_blake3(
    arity: usize,
    prog: &ScalarCallProg,
    callees: &[ResolvedCallee],
    entry_pre: &EntryExtentPre,
) -> String {
    fn push_usize_u32(out: &mut Vec<u8>, v: usize) {
        let b = v.min(u32::MAX as usize).to_le_bytes();
        out.extend_from_slice(&[b[0], b[1], b[2], b[3]]);
    }
    let mut buf = Vec::with_capacity(512);
    push_usize_u32(&mut buf, arity);
    push_usize_u32(&mut buf, prog.num_slots);
    push_usize_u32(&mut buf, prog.frame_bytes);
    push_usize_u32(&mut buf, prog.ret_slot);
    push_usize_u32(&mut buf, callees.len());
    for c in callees {
        if let Some(contract_hash) = &c.contract_blake3 {
            // Contract-bound calls commit ONLY to `contract_blake3` (invariant across impl swaps!).
            buf.push(0xFC);
            buf.extend_from_slice(contract_hash.as_bytes());
            buf.push(0);
        } else {
            buf.extend_from_slice(c.ssa_blake3.as_bytes());
            buf.push(0);
            buf.extend_from_slice(c.raw_text_blake3.as_bytes());
            buf.push(0);
        }
    }
    // Commit entry_pre deterministically if non-empty (backwards-compatible hash for empty pre).
    if !entry_pre.is_empty() {
        buf.push(0xFE);
        push_usize_u32(&mut buf, entry_pre.readable_const.len());
        for &(a, n) in &entry_pre.readable_const {
            push_usize_u32(&mut buf, a);
            buf.extend_from_slice(&n.to_le_bytes());
        }
        push_usize_u32(&mut buf, entry_pre.writable_const.len());
        for &(a, n) in &entry_pre.writable_const {
            push_usize_u32(&mut buf, a);
            buf.extend_from_slice(&n.to_le_bytes());
        }
        push_usize_u32(&mut buf, entry_pre.readable_slices.len());
        for &(p, l, m) in &entry_pre.readable_slices {
            push_usize_u32(&mut buf, p);
            push_usize_u32(&mut buf, l);
            buf.extend_from_slice(&m.to_le_bytes());
        }
        push_usize_u32(&mut buf, entry_pre.readable_tables.len());
        for t in &entry_pre.readable_tables {
            push_usize_u32(&mut buf, t.base_arg_idx);
            push_usize_u32(&mut buf, t.mask_arg_idx);
            push_usize_u32(&mut buf, t.stride_shift);
            buf.extend_from_slice(&t.max_mask.to_le_bytes());
            match t.indir_ptr_off {
                None => buf.push(0u8),
                Some(off) => {
                    buf.push(1u8);
                    buf.extend_from_slice(&off.to_le_bytes());
                }
            }
            match t.indir_len_off {
                None => buf.push(0u8),
                Some(off) => {
                    buf.push(1u8);
                    buf.extend_from_slice(&off.to_le_bytes());
                }
            }
        }
        push_usize_u32(&mut buf, entry_pre.arg_bounds.len());
        for &(a, lo, hi) in &entry_pre.arg_bounds {
            push_usize_u32(&mut buf, a);
            buf.extend_from_slice(&lo.to_le_bytes());
            buf.extend_from_slice(&hi.to_le_bytes());
        }
    }
    fn encode_stmt(stmt: &ScalarCallStmt, out: &mut Vec<u8>) {
        match stmt {
            ScalarCallStmt::Nop => out.push(0x00),
            ScalarCallStmt::SetConst { dst, imm } => {
                out.push(0x01);
                push_usize_u32(out, *dst);
                out.extend_from_slice(&imm.to_le_bytes());
            }
            ScalarCallStmt::Copy { dst, src } => {
                out.push(0x02);
                push_usize_u32(out, *dst);
                push_usize_u32(out, *src);
            }
            ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
                out.push(0x03);
                out.push(op.canonical_tag());
                push_usize_u32(out, *dst);
                push_usize_u32(out, *lhs);
                push_usize_u32(out, *rhs);
            }
            ScalarCallStmt::Load {
                width,
                dst,
                base,
                idx,
            } => {
                out.push(0x04);
                out.push(width.canonical_tag());
                push_usize_u32(out, *dst);
                push_usize_u32(out, *base);
                push_usize_u32(out, *idx);
            }
            ScalarCallStmt::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => {
                out.push(0x05);
                push_usize_u32(out, *dst);
                push_usize_u32(out, *callee_idx);
                out.extend_from_slice(callee_hash.as_bytes());
                out.push(0);
                push_usize_u32(out, args.len());
                for &a in args {
                    push_usize_u32(out, a);
                }
            }
            ScalarCallStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                out.push(0x06);
                push_usize_u32(out, *cond);
                encode_stmt(then_body, out);
                encode_stmt(else_body, out);
            }
            ScalarCallStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                out.push(0x07);
                push_usize_u32(out, *count_slot);
                push_usize_u32(out, *iter_slot);
                encode_stmt(body, out);
            }
            ScalarCallStmt::Pair(a, b) => {
                out.push(0x08);
                encode_stmt(a, out);
                encode_stmt(b, out);
            }
        }
    }
    encode_stmt(&prog.body, &mut buf);
    blake3_domain(NSSA1_CALL_MERKLE_DOMAIN, &buf)
}

// ============================================================================
// Recursive-Descent Parser for Noble SSA-with-`call` (`.nssa`)
// ============================================================================

struct Parser<'a> {
    lines: Vec<(usize, String)>,
    pos: usize,
    registry: &'a CalleeRegistry,
    contracts: ContractRegistry,
    contract_impls: &'a BTreeMap<String, String>,
    slots: BTreeMap<String, usize>,
    defined: std::collections::BTreeSet<String>,
    next_slot: usize,
    callees: Vec<ResolvedCallee>,
    callee_by_link_key: BTreeMap<String, usize>,
}

impl<'a> Parser<'a> {
    fn new(
        source: &str,
        registry: &'a CalleeRegistry,
        contract_impls: &'a BTreeMap<String, String>,
    ) -> Self {
        let mut lines = Vec::with_capacity(source.len().saturating_div(16).max(16));
        for (idx, raw) in source.lines().enumerate() {
            let stripped = strip_line_comment(raw).trim();
            if !stripped.is_empty() {
                lines.push((idx.saturating_add(1), stripped.to_string()));
            }
        }
        Self {
            lines,
            pos: 0,
            registry,
            contracts: ContractRegistry::builtin_contracts(),
            contract_impls,
            slots: BTreeMap::new(),
            defined: std::collections::BTreeSet::new(),
            next_slot: 4, // slots 0..3 reserved for System V args (rdi, rsi, rdx, rcx)
            callees: Vec::new(),
            callee_by_link_key: BTreeMap::new(),
        }
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        s
    }

    fn get_or_alloc_var(&mut self, name: &str) -> Result<usize, CallError> {
        let key = validate_var_name(name)?;
        if let Some(&s) = self.slots.get(&key) {
            return Ok(s);
        }
        let s = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        self.slots.insert(key, s);
        Ok(s)
    }

    fn mark_defined(&mut self, name: &str) -> Result<(), CallError> {
        let key = validate_var_name(name)?;
        self.defined.insert(key);
        Ok(())
    }

    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_var_name(name)?;
        if !self.defined.contains(&key) {
            return Err(CallError::new(
                "E_CALL_UNINITIALIZED_VAR",
                format!("line {line_no}: SSA variable `{name}` is not definitely assigned on all paths"),
            ));
        }
        self.slots.get(&key).copied().ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: undefined SSA variable `{name}`"),
            )
        })
    }

    fn resolve_operand(
        &mut self,
        tok: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<usize, CallError> {
        let t = tok.trim();
        if t.starts_with('%') {
            self.lookup_var(t, line_no)
        } else {
            let imm = parse_u64_imm(t, line_no)?;
            let tmp = self.alloc_temp_slot();
            stmts.push(ScalarCallStmt::SetConst { dst: tmp, imm });
            Ok(tmp)
        }
    }

    fn resolve_callee_entry(
        &mut self,
        hash_selector: &str,
        arity: usize,
    ) -> Result<(usize, String), CallError> {
        let rec = self.registry.resolve_by_hash(hash_selector, arity)?;
        let key = format!("raw:{}", rec.raw_text_blake3);
        if let Some(&idx) = self.callee_by_link_key.get(&key) {
            return Ok((idx, rec.raw_text_blake3.clone()));
        }
        let idx = self.callees.len();
        self.callees
            .push(ResolvedCallee::from_record(idx, rec, None));
        self.callee_by_link_key.insert(key, idx);
        Ok((idx, rec.raw_text_blake3.clone()))
    }

    fn resolve_contract_entry(
        &mut self,
        contract_hash_selector: &str,
        arity: usize,
    ) -> Result<(usize, String), CallError> {
        let contract = self.contracts.resolve_by_hash(contract_hash_selector)?.clone();
        if contract.arity != arity {
            return Err(CallError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "contract `{}` (#{}) expects {} arguments, got {}",
                    contract.contract_name,
                    &contract.contract_blake3[..12],
                    contract.arity,
                    arity
                ),
            ));
        }

        let key = format!("contract:{}", contract.contract_blake3);
        if let Some(&idx) = self.callee_by_link_key.get(&key) {
            return Ok((idx, contract.contract_blake3));
        }

        // Find any explicit `--contract-impl <contract_name_or_hash>=<impl_name_or_hash>` override.
        let mut selected_override: Option<&str> = None;
        for (k, v) in self.contract_impls {
            let kt = k.trim();
            if kt == contract.contract_name
                || (kt.len() >= 8
                    && kt.bytes().all(|b| b.is_ascii_hexdigit())
                    && contract
                        .contract_blake3
                        .starts_with(&kt.to_ascii_lowercase()))
            {
                selected_override = Some(v.as_str());
                break;
            }
        }

        let impl_selector = selected_override
            .or_else(|| contract.admitted_impls.first().map(String::as_str))
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_CONTRACT_IMPL_UNVERIFIED",
                    format!(
                        "contract `{}` has no admitted verified implementations",
                        contract.contract_name
                    ),
                )
            })?;

        let rec = self.registry.resolve_by_name_or_hash(impl_selector).map_err(|e| {
            CallError::new(
                "E_CALL_CONTRACT_IMPL_UNVERIFIED",
                format!(
                    "contract `{}` selected unknown/unverified implementation `{impl_selector}`: {}",
                    contract.contract_name, e.message
                ),
            )
        })?;

        if !ContractRegistry::admits_impl(&contract, &rec.canonical_name) {
            return Err(CallError::new(
                "E_CALL_CONTRACT_MISMATCH",
                format!(
                    "implementation `{}` does not satisfy contract `{}` (#{})",
                    rec.canonical_name,
                    contract.contract_name,
                    &contract.contract_blake3[..12]
                ),
            ));
        }
        if rec.arity != contract.arity {
            return Err(CallError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "implementation `{}` arity {} != contract `{}` arity {}",
                    rec.canonical_name, rec.arity, contract.contract_name, contract.arity
                ),
            ));
        }
        if rec.static_stack_bytes > contract.max_stack_bytes {
            return Err(CallError::new(
                "E_CALL_CONTRACT_STACK_EXCEEDED",
                format!(
                    "implementation `{}` stack {} B exceeds contract `{}` ceiling {} B",
                    rec.canonical_name,
                    rec.static_stack_bytes,
                    contract.contract_name,
                    contract.max_stack_bytes
                ),
            ));
        }

        let idx = self.callees.len();
        self.callees
            .push(ResolvedCallee::from_record(idx, rec, Some(&contract)));
        self.callee_by_link_key.insert(key, idx);
        Ok((idx, contract.contract_blake3))
    }

    fn parse_pre_directive(
        entry_pre: &mut EntryExtentPre,
        rest: &str,
        line_no: usize,
    ) -> Result<(), CallError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        let Some(&kind) = tokens.first() else {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: empty `@pre` directive"),
            ));
        };
        let parse_arg_idx = |tok: &str| -> Result<usize, CallError> {
            let v = parse_u64_imm(tok, line_no)? as usize;
            if v >= 4 {
                return Err(CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: @pre arg index {v} out of range (0..4)"),
                ));
            }
            Ok(v)
        };
        match kind {
            "readable_const" => {
                if tokens.len() != 3 {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `@pre readable_const <argIdx> <minBytes>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let n = parse_u64_imm(tokens[2], line_no)?;
                entry_pre.readable_const.push((a, n));
            }
            "writable_const" => {
                if tokens.len() != 3 {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `@pre writable_const <argIdx> <minBytes>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let n = parse_u64_imm(tokens[2], line_no)?;
                entry_pre.writable_const.push((a, n));
            }
            "readable_slice" => {
                if tokens.len() != 4 {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `@pre readable_slice <ptrArgIdx> <lenArgIdx> <maxLen>`"),
                    ));
                }
                let p = parse_arg_idx(tokens[1])?;
                let l = parse_arg_idx(tokens[2])?;
                let m = parse_u64_imm(tokens[3], line_no)?;
                entry_pre.readable_slices.push((p, l, m));
            }
            "readable_table" => {
                if tokens.len() < 5 || tokens.len() > 7 {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!(
                            "line {line_no}: `@pre readable_table <baseArgIdx> <maskArgIdx> <strideShift> <maxMask> [indir_ptr=N] [indir_len=N]`"
                        ),
                    ));
                }
                let base_arg_idx = parse_arg_idx(tokens[1])?;
                let mask_arg_idx = parse_arg_idx(tokens[2])?;
                let stride_shift = parse_u64_imm(tokens[3], line_no)? as usize;
                let max_mask = parse_u64_imm(tokens[4], line_no)?;
                let mut indir_ptr_off = None;
                let mut indir_len_off = None;
                for &opt in &tokens[5..] {
                    if let Some(v) = opt.strip_prefix("indir_ptr=") {
                        indir_ptr_off = Some(parse_u64_imm(v, line_no)?);
                    } else if let Some(v) = opt.strip_prefix("indir_len=") {
                        indir_len_off = Some(parse_u64_imm(v, line_no)?);
                    } else {
                        return Err(CallError::new(
                            "E_CALL_PARSE",
                            format!("line {line_no}: unknown readable_table option `{opt}`"),
                        ));
                    }
                }
                entry_pre.readable_tables.push(TableExtentSpec {
                    base_arg_idx,
                    mask_arg_idx,
                    stride_shift,
                    max_mask,
                    indir_ptr_off,
                    indir_len_off,
                });
            }
            "arg_bound" => {
                if tokens.len() != 4 {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `@pre arg_bound <argIdx> <lo> <hi>`"),
                    ));
                }
                let a = parse_arg_idx(tokens[1])?;
                let lo = parse_u64_imm(tokens[2], line_no)?;
                let hi = parse_u64_imm(tokens[3], line_no)?;
                entry_pre.arg_bounds.push((a, lo, hi));
            }
            other => {
                return Err(CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: unsupported `@pre` kind `{other}`"),
                ));
            }
        }
        Ok(())
    }

    fn parse_function(&mut self) -> Result<ParsedScalarCallFn, CallError> {
        let mut entry_pre = EntryExtentPre::default();
        while let Some((line_no, line)) = self.lines.get(self.pos).cloned() {
            if let Some(rest) = line.strip_prefix("@pre ") {
                Self::parse_pre_directive(&mut entry_pre, rest.trim(), line_no)?;
                self.pos = self.pos.saturating_add(1);
            } else {
                break;
            }
        }

        let (line_no, header) = self
            .lines
            .get(self.pos)
            .cloned()
            .ok_or_else(|| CallError::new("E_CALL_PARSE", "empty .nssa source"))?;
        self.pos = self.pos.saturating_add(1);

        let rest = header.strip_prefix("fn ").ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `fn <name>(...) -> i64 {{`"),
            )
        })?;
        let open_paren = rest.find('(').ok_or_else(|| {
            CallError::new("E_CALL_PARSE", format!("line {line_no}: missing `(`"))
        })?;
        let close_paren = rest.find(')').ok_or_else(|| {
            CallError::new("E_CALL_PARSE", format!("line {line_no}: missing `)`"))
        })?;
        if close_paren < open_paren {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: malformed parameter list in fn header"),
            ));
        }
        let fn_name = rest[..open_paren].trim().to_string();
        if fn_name.is_empty() {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: empty function name"),
            ));
        }
        let after_paren = rest[close_paren.saturating_add(1)..].trim();
        let ret_part = after_paren.strip_suffix('{').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: function header must end with `{{`"),
            )
        })?;
        let ret_ty = ret_part
            .trim()
            .strip_prefix("->")
            .map(str::trim)
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_INVALID_RETURN_TYPE",
                    format!("line {line_no}: function header must specify `-> i64 {{`"),
                )
            })?;
        if ret_ty != "i64" {
            return Err(CallError::new(
                "E_CALL_INVALID_RETURN_TYPE",
                format!("line {line_no}: scalar call functions must return `i64`, got `{ret_ty}`"),
            ));
        }

        let params_str = rest[open_paren.saturating_add(1)..close_paren].trim();
        let mut params = Vec::new();
        if !params_str.is_empty() {
            for (slot_idx, raw_param) in params_str.split(',').enumerate() {
                if slot_idx >= 4 {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: System V ABI supports at most 4 parameters"),
                    ));
                }
                let p = raw_param.trim();
                let (kind, name) = if let Some(v) = p.strip_prefix("buf.u8 ") {
                    (ParamKind::BufU8, v.trim())
                } else if let Some(v) = p.strip_prefix("buf ") {
                    (ParamKind::BufU64, v.trim())
                } else if let Some((v, ty)) = p.split_once(':') {
                    let ty = ty.trim();
                    if ty != "i64" {
                        return Err(CallError::new(
                            "E_CALL_PARSE",
                            format!("line {line_no}: unsupported param type `{ty}`"),
                        ));
                    }
                    (ParamKind::I64, v.trim())
                } else {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: invalid parameter syntax `{p}`"),
                    ));
                };
                let vname = validate_var_name(name)?;
                if self.slots.insert(vname.clone(), slot_idx).is_some() {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: duplicate parameter `{vname}`"),
                    ));
                }
                self.defined.insert(vname.clone());
                params.push(ParamDesc {
                    name: vname,
                    kind,
                    slot: slot_idx,
                });
            }
        }

        let (stmts, ret_opt) = self.parse_block(true, 0)?;
        if let Some((line_no, trailing)) = self.lines.get(self.pos) {
            return Err(CallError::new(
                "E_CALL_TRAILING_SOURCE",
                format!(
                    "line {line_no}: unexpected trailing source after function closing `}}`: `{trailing}`"
                ),
            ));
        }
        let ret_slot = ret_opt.ok_or_else(|| {
            CallError::new("E_CALL_PARSE", "function body missing `ret <operand>`")
        })?;

        let num_slots = self.next_slot.max(4);
        let raw_frame = num_slots.saturating_mul(8);
        let frame_bytes = raw_frame.saturating_add(15) & !15;
        let body = ScalarCallStmt::seq_balanced(stmts);
        let prog = ScalarCallProg {
            num_slots,
            frame_bytes,
            body,
            ret_slot,
        };
        let depth = self
            .callees
            .iter()
            .map(|c| c.depth.saturating_add(1))
            .max()
            .unwrap_or(1);
        let canonical_ssa_blake3 =
            compute_canonical_prog_blake3(params.len(), &prog, &self.callees, &entry_pre);
        Ok(ParsedScalarCallFn {
            fn_name,
            params,
            entry_pre,
            prog,
            callees: self.callees.clone(),
            depth,
            canonical_ssa_blake3,
        })
    }

    fn parse_block(
        &mut self,
        is_top_level: bool,
        depth: usize,
    ) -> Result<(Vec<ScalarCallStmt>, Option<usize>), CallError> {
        if depth > MAX_CALL_SSA_NESTING_DEPTH {
            return Err(CallError::new(
                "E_CALL_SSA_NESTING_LIMIT",
                format!(
                    "control-flow nesting depth ({depth}) exceeds MAX_CALL_SSA_NESTING_DEPTH ({MAX_CALL_SSA_NESTING_DEPTH})"
                ),
            ));
        }
        let mut stmts = Vec::with_capacity(self.lines.len().saturating_sub(self.pos).min(64));
        let mut yield_or_ret: Option<usize> = None;

        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos = self.pos.saturating_add(1);

            if line == "}" {
                return Ok((stmts, yield_or_ret));
            }
            if line.starts_with("} else") {
                if is_top_level {
                    return Err(CallError::new(
                        "E_CALL_TRAILING_SOURCE",
                        format!(
                            "line {line_no}: unexpected trailing source after function closing `}}`: `{line}`"
                        ),
                    ));
                }
                self.pos = self.pos.saturating_sub(1);
                return Ok((stmts, yield_or_ret));
            }
            if is_top_level && line.starts_with('}') {
                return Err(CallError::new(
                    "E_CALL_TRAILING_SOURCE",
                    format!(
                        "line {line_no}: unexpected trailing source after function closing `}}`: `{line}`"
                    ),
                ));
            }

            if yield_or_ret.is_some() {
                if is_top_level {
                    return Err(CallError::new(
                        "E_CALL_UNREACHABLE_AFTER_RET",
                        format!(
                            "line {line_no}: statement `{line}` after terminal `ret` is unreachable"
                        ),
                    ));
                }
                return Err(CallError::new(
                    "E_CALL_UNREACHABLE_AFTER_YIELD",
                    format!(
                        "line {line_no}: statement `{line}` after terminal `yield` is unreachable"
                    ),
                ));
            }

            if let Some(arg) = line.strip_prefix("ret ") {
                if !is_top_level {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `ret` only allowed at function top level"),
                    ));
                }
                let s = self.resolve_operand(arg, line_no, &mut stmts)?;
                yield_or_ret = Some(s);
                continue;
            }

            if let Some(arg) = line.strip_prefix("yield ") {
                if is_top_level {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `yield` only allowed inside `if`/`iterate`"),
                    ));
                }
                let s = self.resolve_operand(arg, line_no, &mut stmts)?;
                yield_or_ret = Some(s);
                continue;
            }

            if let Some(rest) = line.strip_prefix("if ") {
                let stmt = self.parse_if_stmt(rest, line_no, None, &mut stmts, depth)?;
                stmts.push(stmt);
                continue;
            }

            if let Some(rest) = line.strip_prefix("for ") {
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts, depth)?;
                stmts.push(stmt);
                continue;
            }

            let assign_line = line.strip_prefix("set ").unwrap_or(&line);
            if let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') {
                let lhs = lhs_raw.trim();
                let rhs = rhs_raw.trim();
                self.parse_assignment(lhs, rhs, line_no, &mut stmts, depth)?;
                continue;
            }

            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: unrecognized statement `{line}`"),
            ));
        }

        Err(CallError::new("E_CALL_PARSE", "unexpected EOF before `}`"))
    }

    fn parse_assignment(
        &mut self,
        lhs: &str,
        rhs: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
        depth: usize,
    ) -> Result<(), CallError> {
        if let Some(rest) = rhs.strip_prefix("if ") {
            let dst = self.get_or_alloc_var(lhs)?;
            let stmt = self.parse_if_stmt(rest, line_no, Some(dst), stmts, depth)?;
            stmts.push(stmt);
            self.mark_defined(lhs)?;
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("iterate ") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_iterate_stmt(rest, line_no, dst, stmts, depth)?;
            self.mark_defined(lhs)?;
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("call ") {
            let stmt = self.parse_call_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
            self.mark_defined(lhs)?;
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("buf.load.") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_buf_load(dst, rest, line_no, stmts)?;
            self.mark_defined(lhs)?;
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("i64.") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_i64_binop(dst, rest, line_no, stmts)?;
            self.mark_defined(lhs)?;
            return Ok(());
        }

        if let Some(imm_str) = rhs.strip_prefix("const ") {
            let imm = parse_u64_imm(imm_str.trim(), line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::SetConst { dst, imm });
            self.mark_defined(lhs)?;
            return Ok(());
        }

        if let Some(src_str) = rhs.strip_prefix("copy ") {
            let src = self.lookup_var(src_str.trim(), line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::Copy { dst, src });
            self.mark_defined(lhs)?;
            return Ok(());
        }

        if rhs.starts_with('%') {
            let src = self.lookup_var(rhs, line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::Copy { dst, src });
            self.mark_defined(lhs)?;
            return Ok(());
        }

        let imm = parse_u64_imm(rhs, line_no)?;
        let dst = self.get_or_alloc_var(lhs)?;
        stmts.push(ScalarCallStmt::SetConst { dst, imm });
        self.mark_defined(lhs)?;
        Ok(())
    }

    fn parse_call_rhs(
        &mut self,
        lhs: &str,
        call_expr: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<ScalarCallStmt, CallError> {
        let open = call_expr.find('(').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `(` in call `{call_expr}`"),
            )
        })?;
        let close = call_expr.rfind(')').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `)` in call `{call_expr}`"),
            )
        })?;
        if close < open {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: malformed call expression `{call_expr}` (`)` before `(`)"),
            ));
        }
        let trailing = call_expr[close.saturating_add(1)..].trim();
        if !trailing.is_empty() {
            return Err(CallError::new(
                "E_CALL_TRAILING_TOKENS_AFTER_CALL",
                format!(
                    "line {line_no}: unexpected trailing tokens `{trailing}` after `)` in call `{call_expr}`"
                ),
            ));
        }
        let target = call_expr[..open].trim();
        let (target_label, hash_selector) = if let Some((lbl, h)) = target.split_once('#') {
            (lbl.trim(), h.trim())
        } else {
            return Err(CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!(
                    "line {line_no}: call target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            ));
        };

        let args_str = call_expr[open.saturating_add(1)..close].trim();
        let mut arg_slots = Vec::new();
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                let s = self.resolve_operand(raw_arg.trim(), line_no, stmts)?;
                arg_slots.push(s);
            }
        }
        if arg_slots.len() > 4 {
            return Err(CallError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "line {line_no}: call passes {} args (System V ABI max is 4)",
                    arg_slots.len()
                ),
            ));
        }

        let is_contract_binding =
            target_label == "@contract" || target_label.starts_with("@contract:");
        let (callee_idx, callee_hash) = if is_contract_binding {
            self.resolve_contract_entry(hash_selector, arg_slots.len())?
        } else {
            self.resolve_callee_entry(hash_selector, arg_slots.len())?
        };
        let dst = self.get_or_alloc_var(lhs)?;
        Ok(ScalarCallStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args: arg_slots,
        })
    }

    fn parse_buf_load(
        &mut self,
        dst: usize,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<(), CallError> {
        let (kind, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid `buf.load.{rest}`"),
            )
        })?;
        let (base_tok, idx_tok) = ops.split_once(',').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: `buf.load.{kind}` expects `base, idx`"),
            )
        })?;
        let base = self.resolve_operand(base_tok, line_no, stmts)?;
        let idx = self.resolve_operand(idx_tok, line_no, stmts)?;

        match kind.trim() {
            "u8" => stmts.push(ScalarCallStmt::Load {
                width: LoadWidth::U8,
                dst,
                base,
                idx,
            }),
            "u16" => stmts.push(ScalarCallStmt::Load {
                width: LoadWidth::U16,
                dst,
                base,
                idx,
            }),
            "u32" => stmts.push(ScalarCallStmt::Load {
                width: LoadWidth::U32,
                dst,
                base,
                idx,
            }),
            "u64" => stmts.push(ScalarCallStmt::Load {
                width: LoadWidth::U64,
                dst,
                base,
                idx,
            }),
            "u16be" => {
                let b0 = self.alloc_temp_slot();
                let c1 = self.alloc_temp_slot();
                let idx1 = self.alloc_temp_slot();
                let b1 = self.alloc_temp_slot();
                let c8 = self.alloc_temp_slot();
                let hi = self.alloc_temp_slot();
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b0,
                    base,
                    idx,
                });
                stmts.push(ScalarCallStmt::SetConst { dst: c1, imm: 1 });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: idx1,
                    lhs: idx,
                    rhs: c1,
                });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b1,
                    base,
                    idx: idx1,
                });
                stmts.push(ScalarCallStmt::SetConst { dst: c8, imm: 8 });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: hi,
                    lhs: b0,
                    rhs: c8,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Bor,
                    dst,
                    lhs: hi,
                    rhs: b1,
                });
            }
            "u32be" => {
                let c8 = self.alloc_temp_slot();
                let c1 = self.alloc_temp_slot();
                let b0 = self.alloc_temp_slot();
                let idx1 = self.alloc_temp_slot();
                let b1 = self.alloc_temp_slot();
                let idx2 = self.alloc_temp_slot();
                let b2 = self.alloc_temp_slot();
                let idx3 = self.alloc_temp_slot();
                let b3 = self.alloc_temp_slot();
                let acc1 = self.alloc_temp_slot();
                let acc2 = self.alloc_temp_slot();
                let acc3 = self.alloc_temp_slot();
                let acc4 = self.alloc_temp_slot();
                let acc5 = self.alloc_temp_slot();
                stmts.push(ScalarCallStmt::SetConst { dst: c8, imm: 8 });
                stmts.push(ScalarCallStmt::SetConst { dst: c1, imm: 1 });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b0,
                    base,
                    idx,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: idx1,
                    lhs: idx,
                    rhs: c1,
                });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b1,
                    base,
                    idx: idx1,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: acc1,
                    lhs: b0,
                    rhs: c8,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Bor,
                    dst: acc2,
                    lhs: acc1,
                    rhs: b1,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: idx2,
                    lhs: idx1,
                    rhs: c1,
                });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b2,
                    base,
                    idx: idx2,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: acc3,
                    lhs: acc2,
                    rhs: c8,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Bor,
                    dst: acc4,
                    lhs: acc3,
                    rhs: b2,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Add,
                    dst: idx3,
                    lhs: idx2,
                    rhs: c1,
                });
                stmts.push(ScalarCallStmt::Load {
                    width: LoadWidth::U8,
                    dst: b3,
                    base,
                    idx: idx3,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Shl,
                    dst: acc5,
                    lhs: acc4,
                    rhs: c8,
                });
                stmts.push(ScalarCallStmt::BinOp {
                    op: ScalarBinOp::Bor,
                    dst,
                    lhs: acc5,
                    rhs: b3,
                });
            }
            other => {
                return Err(CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: unsupported load width `buf.load.{other}`"),
                ));
            }
        }
        Ok(())
    }

    fn parse_i64_binop(
        &mut self,
        dst: usize,
        rest: &str,
        line_no: usize,
        stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<(), CallError> {
        let (op_name, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid `i64.{rest}`"),
            )
        })?;
        let (lhs_tok, rhs_tok) = ops.split_once(',').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: `i64.{op_name}` expects two comma-separated operands"),
            )
        })?;
        let lhs = self.resolve_operand(lhs_tok, line_no, stmts)?;
        let rhs = self.resolve_operand(rhs_tok, line_no, stmts)?;

        let (op, a, b) = match op_name.trim() {
            "add" => (ScalarBinOp::Add, lhs, rhs),
            "sub" => (ScalarBinOp::Sub, lhs, rhs),
            "mul" => (ScalarBinOp::Mul, lhs, rhs),
            "and" => (ScalarBinOp::Band, lhs, rhs),
            "or" => (ScalarBinOp::Bor, lhs, rhs),
            "xor" => (ScalarBinOp::Bxor, lhs, rhs),
            "shl" => (ScalarBinOp::Shl, lhs, rhs),
            "shr" => (ScalarBinOp::Shr, lhs, rhs),
            "eq" => (ScalarBinOp::Eq, lhs, rhs),
            "ne" => (ScalarBinOp::Ne, lhs, rhs),
            "ult" => (ScalarBinOp::Ult, lhs, rhs),
            "ule" => (ScalarBinOp::Ule, lhs, rhs),
            "ugt" => (ScalarBinOp::Ult, rhs, lhs),
            "uge" => (ScalarBinOp::Ule, rhs, lhs),
            "lt" | "slt" => (ScalarBinOp::Slt, lhs, rhs),
            "le" | "sle" => (ScalarBinOp::Sle, lhs, rhs),
            "gt" | "sgt" => (ScalarBinOp::Slt, rhs, lhs),
            "ge" | "sge" => (ScalarBinOp::Sle, rhs, lhs),
            other => {
                return Err(CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: unsupported binary op `i64.{other}`"),
                ));
            }
        };
        stmts.push(ScalarCallStmt::BinOp {
            op,
            dst,
            lhs: a,
            rhs: b,
        });
        Ok(())
    }

    fn parse_if_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        yield_dst: Option<usize>,
        outer_stmts: &mut Vec<ScalarCallStmt>,
        depth: usize,
    ) -> Result<ScalarCallStmt, CallError> {
        let next_depth = depth.saturating_add(1);
        if next_depth > MAX_CALL_SSA_NESTING_DEPTH {
            return Err(CallError::new(
                "E_CALL_SSA_NESTING_LIMIT",
                format!(
                    "line {line_no}: `if` nesting depth ({next_depth}) exceeds MAX_CALL_SSA_NESTING_DEPTH ({MAX_CALL_SSA_NESTING_DEPTH})"
                ),
            ));
        }
        let cond_str = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: `if` header must end with `{{`"),
                )
            })?
            .trim();
        let cond = self.resolve_operand(cond_str, line_no, outer_stmts)?;
        let before_if = self.defined.clone();
        let (mut then_stmts, then_yield) = self.parse_block(false, next_depth)?;
        if let Some(dst) = yield_dst {
            let y = then_yield.ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: value-producing `if` missing `yield` in then-branch"),
                )
            })?;
            then_stmts.push(ScalarCallStmt::Copy { dst, src: y });
        } else if then_yield.is_some() {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: `yield` not allowed in non-value-producing `if`"),
            ));
        }
        let then_defined = self.defined.clone();
        self.defined = before_if.clone();

        let else_body = if let Some((_, next_line)) = self.lines.get(self.pos) {
            if next_line == "} else {" {
                self.pos = self.pos.saturating_add(1);
                let (mut else_stmts, else_yield) = self.parse_block(false, next_depth)?;
                if let Some(dst) = yield_dst {
                    let y = else_yield.ok_or_else(|| {
                        CallError::new(
                            "E_CALL_PARSE",
                            format!(
                                "line {line_no}: value-producing `if` missing `yield` in else-branch"
                            ),
                        )
                    })?;
                    else_stmts.push(ScalarCallStmt::Copy { dst, src: y });
                } else if else_yield.is_some() {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: `yield` not allowed in non-value-producing `if`"),
                    ));
                }
                let else_defined = self.defined.clone();
                self.defined = then_defined
                    .intersection(&else_defined)
                    .cloned()
                    .collect();
                ScalarCallStmt::seq_balanced(else_stmts)
            } else {
                if yield_dst.is_some() {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: value-producing `if` requires `}} else {{`"),
                    ));
                }
                self.defined = before_if;
                ScalarCallStmt::Nop
            }
        } else {
            self.defined = before_if;
            ScalarCallStmt::Nop
        };

        Ok(ScalarCallStmt::IfNz {
            cond,
            then_body: Box::new(ScalarCallStmt::seq_balanced(then_stmts)),
            else_body: Box::new(else_body),
        })
    }

    fn parse_for_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        outer_stmts: &mut Vec<ScalarCallStmt>,
        depth: usize,
    ) -> Result<ScalarCallStmt, CallError> {
        let next_depth = depth.saturating_add(1);
        if next_depth > MAX_CALL_SSA_NESTING_DEPTH {
            return Err(CallError::new(
                "E_CALL_SSA_NESTING_LIMIT",
                format!(
                    "line {line_no}: `for` nesting depth ({next_depth}) exceeds MAX_CALL_SSA_NESTING_DEPTH ({MAX_CALL_SSA_NESTING_DEPTH})"
                ),
            ));
        }
        let header = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: `for` header must end with `{{`"),
                )
            })?
            .trim();
        let (iter_raw, range_raw) = header.split_once(" in ").ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `for %i in 0..<count> {{`"),
            )
        })?;
        let count_tok = range_raw
            .trim()
            .strip_prefix("0..")
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: `for` range must be `0..<count>`"),
                )
            })?
            .trim();
        let count_slot_raw = self.resolve_operand(count_tok, line_no, outer_stmts)?;
        let before_loop = self.defined.clone();
        let iter_slot = self.get_or_alloc_var(iter_raw.trim())?;
        self.mark_defined(iter_raw.trim())?;
        let count_slot = if count_slot_raw == iter_slot {
            let tmp = self.alloc_temp_slot();
            outer_stmts.push(ScalarCallStmt::Copy {
                dst: tmp,
                src: count_slot_raw,
            });
            tmp
        } else {
            count_slot_raw
        };
        let (body_stmts, body_yield) = self.parse_block(false, next_depth)?;
        if body_yield.is_some() {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: `yield` not allowed inside `for` loop"),
            ));
        }
        self.defined = before_loop;
        let body = ScalarCallStmt::seq_balanced(body_stmts);
        if body.writes_slot(count_slot) || body.writes_slot(iter_slot) {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!(
                    "line {line_no}: `for` body must not write the loop count or iterator (no backend compiles such loops)"
                ),
            ));
        }
        Ok(ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(body),
        })
    }

    fn parse_iterate_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        dst: usize,
        outer_stmts: &mut Vec<ScalarCallStmt>,
        depth: usize,
    ) -> Result<(), CallError> {
        let next_depth = depth.saturating_add(1);
        if next_depth > MAX_CALL_SSA_NESTING_DEPTH {
            return Err(CallError::new(
                "E_CALL_SSA_NESTING_LIMIT",
                format!(
                    "line {line_no}: `iterate` nesting depth ({next_depth}) exceeds MAX_CALL_SSA_NESTING_DEPTH ({MAX_CALL_SSA_NESTING_DEPTH})"
                ),
            ));
        }
        let header = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: `iterate` header must end with `{{`"),
                )
            })?
            .trim();
        let open = header.find('(').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `(` in iterate header"),
            )
        })?;
        let close = header.rfind(')').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `)` in iterate header"),
            )
        })?;
        if close < open {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: malformed iterate header `{header}` (`)` before `(`)"),
            ));
        }
        let trailing = header[close.saturating_add(1)..].trim();
        if !trailing.is_empty() {
            return Err(CallError::new(
                "E_CALL_TRAILING_TOKENS_AFTER_ITERATE",
                format!(
                    "line {line_no}: unexpected trailing tokens `{trailing}` between `)` and `{{` in iterate header `{header}`"
                ),
            ));
        }
        let count_tok = header[..open].trim();
        let inner = header[open.saturating_add(1)..close].trim();
        let (iter_raw, acc_part) = inner.split_once(',').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `(%i, %acc = <init>)` in iterate"),
            )
        })?;
        let (acc_raw, init_raw) = acc_part.split_once('=').ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: expected `%acc = <init>` in iterate"),
            )
        })?;

        let count_slot_raw = self.resolve_operand(count_tok, line_no, outer_stmts)?;
        let init_slot = self.resolve_operand(init_raw.trim(), line_no, outer_stmts)?;
        let before_loop = self.defined.clone();
        let iter_slot = self.get_or_alloc_var(iter_raw.trim())?;
        let acc_slot = self.get_or_alloc_var(acc_raw.trim())?;
        self.mark_defined(iter_raw.trim())?;
        self.mark_defined(acc_raw.trim())?;

        let count_slot = self.alloc_temp_slot();
        outer_stmts.push(ScalarCallStmt::Copy {
            dst: count_slot,
            src: count_slot_raw,
        });
        outer_stmts.push(ScalarCallStmt::Copy {
            dst: acc_slot,
            src: init_slot,
        });

        let (mut body_stmts, body_yield) = self.parse_block(false, next_depth)?;
        let next_slot = body_yield.ok_or_else(|| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: `iterate` body missing `yield <next>`"),
            )
        })?;
        body_stmts.push(ScalarCallStmt::Copy {
            dst: acc_slot,
            src: next_slot,
        });
        outer_stmts.push(ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(ScalarCallStmt::seq_balanced(body_stmts)),
        });
        outer_stmts.push(ScalarCallStmt::Copy {
            dst,
            src: acc_slot,
        });
        self.defined = before_loop;
        Ok(())
    }
}

fn strip_line_comment(line: &str) -> &str {
    if let Some((head, _)) = line.split_once("//") {
        head
    } else {
        line
    }
}

fn validate_var_name(name: &str) -> Result<String, CallError> {
    let t = name.trim();
    if !t.starts_with('%') || t.len() < 2 {
        return Err(CallError::new(
            "E_CALL_PARSE",
            format!("invalid SSA variable name `{name}` (must start with `%`)"),
        ));
    }
    if !t[1..]
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(CallError::new(
            "E_CALL_PARSE",
            format!("invalid characters in SSA variable `{name}`"),
        ));
    }
    Ok(t.to_string())
}

fn parse_u64_imm(tok: &str, line_no: usize) -> Result<u64, CallError> {
    let t = tok.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|_| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid hex literal `{tok}`"),
            )
        })
    } else if let Some(neg) = t.strip_prefix('-') {
        let v = neg.parse::<u64>().map_err(|_| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid negative literal `{tok}`"),
            )
        })?;
        Ok(0u64.wrapping_sub(v))
    } else {
        t.parse::<u64>().map_err(|_| {
            CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: invalid integer literal `{tok}`"),
            )
        })
    }
}

/// Maximum allowed nested structured control-flow depth (`if`, `for`, `iterate`) in
/// linked scalar `.nssa` parsing, preventing adversarial stack overflow in `noble-pcc` (R23 P1 #3).
pub const MAX_CALL_SSA_NESTING_DEPTH: usize = 64;

/// Parse a Noble SSA-with-`call` function and resolve every `call` site strictly by BLAKE3 hash
/// (using default admitted implementations for any `@contract#<contract_blake3>` bindings).
pub fn parse_nssa_call_fn(
    source: &str,
    registry: &CalleeRegistry,
) -> Result<ParsedScalarCallFn, CallError> {
    let empty = BTreeMap::new();
    parse_nssa_call_fn_with_contract_impls(source, registry, &empty)
}

/// Parse a Noble SSA-with-`call` function with explicit verified late-binding overrides
/// (`contract_name_or_blake3 -> impl_name_or_blake3`) for `@contract#<contract_blake3>` call sites.
pub fn parse_nssa_call_fn_with_contract_impls(
    source: &str,
    registry: &CalleeRegistry,
    contract_impls: &BTreeMap<String, String>,
) -> Result<ParsedScalarCallFn, CallError> {
    let mut p = Parser::new(source, registry, contract_impls);
    p.parse_function()
}

// ============================================================================
// Exact Reference Interpreter (supports Builtin leaf kernels AND Depth-N Certified Callers!)
// ============================================================================

/// Evaluate a built-in proved callee directly against flat byte memory (exact agreement with
/// the x86_64 machine bytes and Lean `spec*` definitions).
pub fn eval_builtin_callee(
    kind: BuiltinCalleeKind,
    args: &[u64],
    mem: &mut [u8],
) -> Result<u64, CallError> {
    match kind {
        BuiltinCalleeKind::Fnv1aHashU8 => {
            if args.len() != 2 {
                return Err(CallError::new(
                    "E_CALL_ARITY_MISMATCH",
                    format!("fnv1a_hash_u8 expects 2 args, got {}", args.len()),
                ));
            }
            let base = args[0] as usize;
            let n_signed = args[1] as i64;
            let mut h: u64 = 0xcbf2_9ce4_8422_2325;
            if n_signed <= 0 {
                return Ok(h);
            }
            let n = n_signed as usize;
            let slice = mem.get(base..base.saturating_add(n)).ok_or_else(|| {
                CallError::new(
                    "E_CALL_OOB_MEM",
                    format!(
                        "fnv1a_hash_u8 read [{base}, +{n}) out of bounds ({})",
                        mem.len()
                    ),
                )
            })?;
            for &b in slice {
                h ^= u64::from(b);
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
            Ok(h)
        }
        BuiltinCalleeKind::BytesEqAvx512 => {
            if args.len() != 3 {
                return Err(CallError::new(
                    "E_CALL_ARITY_MISMATCH",
                    format!("bytes_eq_avx512 expects 3 args, got {}", args.len()),
                ));
            }
            let a = args[0] as usize;
            let b = args[1] as usize;
            let n_signed = args[2] as i64;
            if n_signed <= 0 {
                return Ok(1);
            }
            let n = n_signed as usize;
            let sa = mem.get(a..a.saturating_add(n)).ok_or_else(|| {
                CallError::new(
                    "E_CALL_OOB_MEM",
                    format!(
                        "bytes_eq_avx512 read a=[{a}, +{n}) out of bounds ({})",
                        mem.len()
                    ),
                )
            })?;
            let sb = mem.get(b..b.saturating_add(n)).ok_or_else(|| {
                CallError::new(
                    "E_CALL_OOB_MEM",
                    format!(
                        "bytes_eq_avx512 read b=[{b}, +{n}) out of bounds ({})",
                        mem.len()
                    ),
                )
            })?;
            Ok(u64::from(sa == sb))
        }
        BuiltinCalleeKind::Rfc1071CksumU8 => {
            if args.len() != 3 {
                return Err(CallError::new(
                    "E_CALL_ARITY_MISMATCH",
                    format!("rfc1071_cksum_u8 expects 3 args, got {}", args.len()),
                ));
            }
            let base = args[0] as usize;
            let n = args[1] as usize;
            let init_sum = args[2];
            let slice = mem.get(base..base.saturating_add(n)).ok_or_else(|| {
                CallError::new(
                    "E_CALL_OOB_MEM",
                    format!(
                        "rfc1071_cksum_u8 read [{base}, +{n}) out of bounds ({})",
                        mem.len()
                    ),
                )
            })?;
            let mut sum: u128 = u128::from(init_sum);
            for (idx, &b) in slice.iter().enumerate() {
                if idx % 2 == 0 {
                    sum = sum.saturating_add(u128::from(b) << 8);
                } else {
                    sum = sum.saturating_add(u128::from(b));
                }
            }
            for _ in 0..3 {
                sum = (sum & 0xFFFF).saturating_add(sum >> 16);
            }
            let lo = sum.to_le_bytes();
            Ok(u64::from(u16::from_le_bytes([lo[0], lo[1]])) ^ 0xFFFF)
        }
        BuiltinCalleeKind::RespIndexLfAvx512 => {
            if args.len() != 4 {
                return Err(CallError::new(
                    "E_CALL_ARITY_MISMATCH",
                    format!("resp_index_lf_avx512 expects 4 args, got {}", args.len()),
                ));
            }
            let input = args[0] as usize;
            let out_base = args[1] as usize;
            let n_signed = args[2] as i64;
            let max_off_signed = args[3] as i64;
            if n_signed <= 0 || max_off_signed <= 0 {
                return Ok(0);
            }
            let n = n_signed as usize;
            let max_off = max_off_signed as usize;
            let end_in = input.checked_add(n).ok_or_else(|| {
                CallError::new("E_CALL_OOB_MEM", "resp_index_lf_avx512 input overflow")
            })?;
            if end_in > mem.len() {
                return Err(CallError::new(
                    "E_CALL_OOB_MEM",
                    format!("resp_index_lf_avx512 input [{input}, +{n}) out of bounds"),
                ));
            }
            let mut hits = Vec::with_capacity(max_off.min(n));
            for i in 0..n {
                if mem[input.saturating_add(i)] == 0x0A {
                    hits.push(i as u64);
                    if hits.len() == max_off {
                        break;
                    }
                }
            }
            for (slot, off) in hits.iter().enumerate() {
                let dst = out_base.saturating_add(slot.saturating_mul(8));
                if dst.saturating_add(8) > mem.len() {
                    return Err(CallError::new(
                        "E_CALL_OOB_MEM",
                        format!("resp_index_lf_avx512 output [{dst}, +8) out of bounds"),
                    ));
                }
                mem[dst..dst.saturating_add(8)].copy_from_slice(&off.to_le_bytes());
            }
            Ok(hits.len() as u64)
        }
        BuiltinCalleeKind::K1BaseScalar
        | BuiltinCalleeKind::K1FastBitmask
        | BuiltinCalleeKind::K1Avx2Lut => {
            if args.len() != 3 {
                return Err(CallError::new(
                    "E_CALL_ARITY_MISMATCH",
                    format!("byte_class_scanner expects 3 args, got {}", args.len()),
                ));
            }
            let input = args[0] as usize;
            let out_stats = args[1] as usize;
            let n_signed = args[2] as i64;
            let mut count: u64 = 0;
            if n_signed > 0 {
                let n = n_signed as usize;
                let slice = mem.get(input..input.saturating_add(n)).ok_or_else(|| {
                    CallError::new(
                        "E_CALL_OOB_MEM",
                        format!(
                            "byte_class_scanner input [{input}, +{n}) out of bounds ({})",
                            mem.len()
                        ),
                    )
                })?;
                for &b in slice {
                    if matches!(b, b'\n' | b'\r' | b'$' | b'*' | b'+' | b'-' | b':') {
                        count = count.saturating_add(1);
                    }
                }
            }
            let out_end = out_stats.checked_add(8).ok_or_else(|| {
                CallError::new("E_CALL_OOB_MEM", "byte_class_scanner out_stats overflow")
            })?;
            if out_end > mem.len() {
                return Err(CallError::new(
                    "E_CALL_OOB_MEM",
                    format!(
                        "byte_class_scanner out_stats [{out_stats}, +8) out of bounds ({})",
                        mem.len()
                    ),
                ));
            }
            mem[out_stats..out_end].copy_from_slice(&count.to_le_bytes());
            Ok(count)
        }
    }
}

/// Evaluate a parsed `ParsedScalarCallFn` (any composition depth!) directly on flat byte memory +
/// 4 System V arguments, returning exact 64-bit `rax` (bit-exact with `X86_64CallLinkSem` & Zen 5!).
pub fn eval_scalar_call_fn(
    parsed: &ParsedScalarCallFn,
    args: [u64; 4],
    mem: &mut [u8],
) -> Result<u64, CallError> {
    let mut slots = vec![0u64; parsed.prog.num_slots];
    slots[0] = args[0];
    slots[1] = args[1];
    slots[2] = args[2];
    slots[3] = args[3];

    eval_stmt(&parsed.prog.body, &mut slots, &parsed.callees, mem)?;
    Ok(slots[parsed.prog.ret_slot])
}

fn eval_stmt(
    stmt: &ScalarCallStmt,
    slots: &mut [u64],
    callees: &[ResolvedCallee],
    mem: &mut [u8],
) -> Result<(), CallError> {
    match stmt {
        ScalarCallStmt::Nop => Ok(()),
        ScalarCallStmt::SetConst { dst, imm } => {
            slots[*dst] = *imm;
            Ok(())
        }
        ScalarCallStmt::Copy { dst, src } => {
            slots[*dst] = slots[*src];
            Ok(())
        }
        ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
            slots[*dst] = op.eval(slots[*lhs], slots[*rhs]);
            Ok(())
        }
        ScalarCallStmt::Load {
            width,
            dst,
            base,
            idx,
        } => {
            let addr = slots[*base].wrapping_add(slots[*idx]) as usize;
            let len = width.byte_len();
            let slice = mem.get(addr..addr.saturating_add(len)).ok_or_else(|| {
                CallError::new(
                    "E_CALL_OOB_MEM",
                    format!(
                        "load {:?} at [{addr}, +{len}) out of bounds ({})",
                        width,
                        mem.len()
                    ),
                )
            })?;
            let val = match width {
                LoadWidth::U8 => u64::from(slice[0]),
                LoadWidth::U16 => u64::from(u16::from_le_bytes([slice[0], slice[1]])),
                LoadWidth::U32 => {
                    u64::from(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
                }
                LoadWidth::U64 => u64::from_le_bytes([
                    slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
                ]),
            };
            slots[*dst] = val;
            Ok(())
        }
        ScalarCallStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let callee = callees.get(*callee_idx).ok_or_else(|| {
                CallError::new(
                    "E_CALL_UNKNOWN_HASH",
                    format!("callee index {callee_idx} out of range"),
                )
            })?;
            if callee.expected_call_hash() != callee_hash {
                return Err(CallError::new(
                    "E_CALL_CALLEE_HASH_MISMATCH",
                    format!(
                        "call site hash `{callee_hash}` != linked callee hash `{}`",
                        callee.expected_call_hash()
                    ),
                ));
            }
            let call_args: Vec<u64> = args.iter().map(|&s| slots[s]).collect();
            let ret = match &callee.origin {
                CalleeOrigin::Builtin { kind } => eval_builtin_callee(*kind, &call_args, mem)?,
                CalleeOrigin::CertifiedCaller { parsed_fn, .. } => {
                    let mut arr = [0u64; 4];
                    for (i, &v) in call_args.iter().take(4).enumerate() {
                        arr[i] = v;
                    }
                    eval_scalar_call_fn(parsed_fn, arr, mem)?
                }
            };
            slots[*dst] = ret;
            Ok(())
        }
        ScalarCallStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            if slots[*cond] != 0 {
                eval_stmt(then_body, slots, callees, mem)
            } else {
                eval_stmt(else_body, slots, callees, mem)
            }
        }
        ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            slots[*iter_slot] = 0;
            loop {
                if slots[*iter_slot] >= slots[*count_slot] {
                    break;
                }
                eval_stmt(body, slots, callees, mem)?;
                slots[*iter_slot] = slots[*iter_slot].wrapping_add(1);
            }
            Ok(())
        }
        ScalarCallStmt::Pair(a, b) => {
            eval_stmt(a, slots, callees, mem)?;
            eval_stmt(b, slots, callees, mem)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn builtin_registry_has_all_seven_proved_kernels_with_exact_hashes() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        assert_eq!(reg.all().len(), 7);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::Fnv1aHashU8).text_bytes.len(), 47);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::BytesEqAvx512).text_bytes.len(), 134);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::Rfc1071CksumU8).text_bytes.len(), 215);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::RespIndexLfAvx512).text_bytes.len(), 191);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::K1BaseScalar).text_bytes.len(), 101);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::K1FastBitmask).text_bytes.len(), 69);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::K1Avx2Lut).text_bytes.len(), 231);
        assert_eq!(
            reg.get_builtin(BuiltinCalleeKind::K1BaseScalar).isa_required,
            IsaRequirement::BaselineX86_64
        );
        assert_eq!(
            reg.get_builtin(BuiltinCalleeKind::K1FastBitmask).isa_required,
            IsaRequirement::BaselineX86_64
        );
        assert_eq!(
            reg.get_builtin(BuiltinCalleeKind::K1Avx2Lut).isa_required,
            IsaRequirement::Avx2YmmXcr0
        );
        for rec in reg.all() {
            CalleeRegistry::verify_record_integrity(rec).expect("integrity ok");
        }
    }

    #[test]
    fn contract_bound_caller_ssa_blake3_is_invariant_across_three_impls() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let contracts = ContractRegistry::builtin_contracts();
        let bcs = contracts
            .resolve_by_name_or_hash("byte_class_scanner")
            .expect("byte_class_scanner contract");
        assert_eq!(bcs.contract_blake3, BYTE_CLASS_SCANNER_CONTRACT_BLAKE3);
        assert_eq!(bcs.max_stack_bytes, 8);

        let src = format!(
            "@pre readable_slice 0 2 1048576\n\
             @pre writable_const 1 8\n\
             fn scan_resp(buf.u8 %buf, buf %out_stats, %n: i64) -> i64 {{\n\
               %cnt = call @contract#{} (%buf, %out_stats, %n)\n\
               ret %cnt\n\
             }}\n",
            bcs.contract_blake3
        );

        let mut map_base = BTreeMap::new();
        map_base.insert("byte_class_scanner".to_string(), "k1_base_scalar".to_string());
        let mut map_fast = BTreeMap::new();
        map_fast.insert(bcs.contract_blake3.clone(), "k1_fast_bitmask".to_string());
        let mut map_avx2 = BTreeMap::new();
        map_avx2.insert(bcs.contract_blake3[..16].to_string(), "k1_avx2_lut".to_string());

        let p_base = parse_nssa_call_fn_with_contract_impls(&src, &reg, &map_base).expect("base");
        let p_fast = parse_nssa_call_fn_with_contract_impls(&src, &reg, &map_fast).expect("fast");
        let p_avx2 = parse_nssa_call_fn_with_contract_impls(&src, &reg, &map_avx2).expect("avx2");

        // Identical caller_ssa_blake3 & contract_blake3 despite 3 distinct implementations!
        assert_eq!(p_base.canonical_ssa_blake3, p_fast.canonical_ssa_blake3);
        assert_eq!(p_fast.canonical_ssa_blake3, p_avx2.canonical_ssa_blake3);
        assert_eq!(p_base.callees[0].canonical_name, "k1_base_scalar");
        assert_eq!(p_fast.callees[0].canonical_name, "k1_fast_bitmask");
        assert_eq!(p_avx2.callees[0].canonical_name, "k1_avx2_lut");
        assert_ne!(p_base.callees[0].raw_text_blake3, p_fast.callees[0].raw_text_blake3);
        assert_ne!(p_fast.callees[0].raw_text_blake3, p_avx2.callees[0].raw_text_blake3);

        // Exact reference interpreter agreement across all 3 impls + out_stats write
        let mut mem_a = b"*2\r\n$3\r\nGET\r\n+OK\r\n:42\r\n-ERR\r\n\0\0\0\0\0\0\0\0".to_vec();
        let n = mem_a.len() - 8;
        let out_off = n as u64;
        let mut mem_b = mem_a.clone();
        let mut mem_c = mem_a.clone();
        let ra = eval_scalar_call_fn(&p_base, [0, out_off, n as u64, 0], &mut mem_a).expect("eval a");
        let rb = eval_scalar_call_fn(&p_fast, [0, out_off, n as u64, 0], &mut mem_b).expect("eval b");
        let rc = eval_scalar_call_fn(&p_avx2, [0, out_off, n as u64, 0], &mut mem_c).expect("eval c");
        assert_eq!(ra, 17);
        assert_eq!(ra, rb);
        assert_eq!(rb, rc);
        assert_eq!(mem_a, mem_b);
        assert_eq!(mem_b, mem_c);
        assert_eq!(u64::from_le_bytes(mem_a[n..n + 8].try_into().unwrap()), 17);

        // Wrong-contract impl override fails closed
        let mut map_wrong = BTreeMap::new();
        map_wrong.insert("byte_class_scanner".to_string(), "fnv1a_hash_u8".to_string());
        let err = parse_nssa_call_fn_with_contract_impls(&src, &reg, &map_wrong)
            .expect_err("wrong contract impl");
        assert_eq!(err.code, "E_CALL_CONTRACT_MISMATCH");

        // ISA profile eligibility check
        assert!(TargetIsaProfile::X86_64Baseline.satisfies(IsaRequirement::BaselineX86_64));
        assert!(!TargetIsaProfile::X86_64Baseline.satisfies(IsaRequirement::Avx2YmmXcr0));
        assert!(TargetIsaProfile::X86_64Avx2.satisfies(IsaRequirement::Avx2YmmXcr0));
        assert!(!TargetIsaProfile::X86_64Avx2.satisfies(IsaRequirement::Avx512BwZmmXcr0));
        assert!(TargetIsaProfile::X86_64Avx512.satisfies(IsaRequirement::Avx512BwZmmXcr0));
    }

    #[test]
    fn alpha_normalized_blake3_is_rename_and_format_invariant() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src_a = r#"
// Comment A
@pre readable_const 0 16
@pre readable_slice 0 1 64
fn alpha_one(buf.u8 %buf, %n: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  %b = buf.load.u8 %buf, 0
  %out = i64.xor %h, %b
  ret %out
}
"#;
        let src_b = r#"
@pre readable_const 0 16
@pre readable_slice 0 1 64
fn renamed_completely(buf.u8 %data_ptr, %len_bytes: i64) -> i64 {
  %digest = call @anything_label#4aff7e77c88a4e97(%data_ptr, %len_bytes)
  %first = buf.load.u8 %data_ptr, 0
  %res = i64.xor %digest, %first
  ret %res
}
"#;
        let a = parse_nssa_call_fn(src_a, &reg).expect("parse a");
        let b = parse_nssa_call_fn(src_b, &reg).expect("parse b");
        assert_eq!(a.canonical_ssa_blake3, b.canonical_ssa_blake3);
        assert_eq!(a.entry_pre.readable_const, vec![(0, 16)]);
        assert_eq!(a.entry_pre.readable_slices, vec![(0, 1, 64)]);
        assert_eq!(a.depth, 2);
    }

    #[test]
    fn unknown_hash_and_arity_mismatch_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let err = parse_nssa_call_fn(
            "fn bad(buf.u8 %p, %n: i64) -> i64 {\n  %r = call @x#deadbeefcafebabe(%p, %n)\n  ret %r\n}",
            &reg,
        )
        .expect_err("unknown hash");
        assert_eq!(err.code, "E_CALL_UNKNOWN_HASH");

        let err2 = parse_nssa_call_fn(
            "fn bad2(buf.u8 %p, %n: i64, %x: i64) -> i64 {\n  %r = call @fnv#4aff7e77c88a4e97(%p, %n, %x)\n  ret %r\n}",
            &reg,
        )
        .expect_err("arity mismatch");
        assert_eq!(err2.code, "E_CALL_ARITY_MISMATCH");
    }

    #[test]
    fn trailing_source_and_unreachable_after_ret_fail_closed() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // (a1) Trailing extra function after `}` -> E_CALL_TRAILING_SOURCE
        let extra_fn = r#"
fn first(%x: i64) -> i64 {
  ret %x
}
fn second(%y: i64) -> i64 {
  ret %y
}
"#;
        let err_extra_fn =
            parse_nssa_call_fn(extra_fn, &reg).expect_err("trailing function must fail closed");
        assert_eq!(err_extra_fn.code, "E_CALL_TRAILING_SOURCE");

        // (a2) Trailing garbage token on next line or same line after `}` -> E_CALL_TRAILING_SOURCE
        let garbage_next = "fn ok(%x: i64) -> i64 {\n  ret %x\n}\ngarbage_token\n";
        let err_garbage =
            parse_nssa_call_fn(garbage_next, &reg).expect_err("trailing garbage must fail closed");
        assert_eq!(err_garbage.code, "E_CALL_TRAILING_SOURCE");

        let garbage_same_line = "fn ok(%x: i64) -> i64 {\n  ret %x\n} trailing_junk\n";
        let err_same_line = parse_nssa_call_fn(garbage_same_line, &reg)
            .expect_err("same-line trailing token after `}` must fail closed");
        assert_eq!(err_same_line.code, "E_CALL_TRAILING_SOURCE");

        // (b) Trailing comments and blank lines after `}` still succeed!
        let trailing_comments = r#"
fn ok(%x: i64) -> i64 {
  %y = i64.add %x, 1
  ret %y
} // inline comment on closing brace

// trailing comment line 1
   // indented trailing comment line 2

"#;
        let parsed = parse_nssa_call_fn(trailing_comments, &reg)
            .expect("trailing comments/blank lines must succeed");
        assert_eq!(parsed.fn_name, "ok");

        // (c1) Instruction after `ret` before `}` -> E_CALL_UNREACHABLE_AFTER_RET
        let stmt_after_ret = r#"
fn dead_code(%x: i64) -> i64 {
  ret %x
  %y = i64.add %x, 1
}
"#;
        let err_dead = parse_nssa_call_fn(stmt_after_ret, &reg)
            .expect_err("statement after ret must fail closed");
        assert_eq!(err_dead.code, "E_CALL_UNREACHABLE_AFTER_RET");

        // (c2) Second `ret` after `ret` before `}` -> E_CALL_UNREACHABLE_AFTER_RET
        let double_ret = r#"
fn double_ret(%x: i64) -> i64 {
  ret %x
  ret 0
}
"#;
        let err_double_ret = parse_nssa_call_fn(double_ret, &reg)
            .expect_err("second ret must fail closed");
        assert_eq!(err_double_ret.code, "E_CALL_UNREACHABLE_AFTER_RET");
    }

    #[test]
    fn disk_store_rejects_forged_builtin_origin_fail_closed() {
        let base_reg = CalleeRegistry::with_builtin_proved_kernels();
        let mut forged = base_reg.get_builtin(BuiltinCalleeKind::K1Avx2Lut).clone();
        // Spoof ISA requirement down from Avx2YmmXcr0 -> BaselineX86_64 and give it a fresh
        // hash-consistent canonical SSA source so it cannot hit builtin dedup.
        forged.canonical_name = "k1_avx2_lut_spoofed_baseline".to_string();
        forged.canonical_ssa_source =
            "fn k1_avx2_lut_spoofed_baseline(buf.u8 %buf, buf %out_stats, %n: i64) -> i64 { ret 0 }\n"
                .to_string();
        forged.ssa_blake3 = hash_pcc_ssa_source(&forged.canonical_ssa_source);
        forged.isa_required = IsaRequirement::BaselineX86_64;
        assert!(matches!(forged.origin, CalleeOrigin::Builtin { .. }));
        CalleeRegistry::verify_record_integrity(&forged)
            .expect("forged builtin record passes raw byte/hash integrity check");

        let store = CalleeStoreFile {
            schema: CALLEE_STORE_SCHEMA.to_string(),
            callees: vec![forged],
        };
        let store_path = std::env::temp_dir().join(format!(
            "noble_ssa_forged_builtin_store_{}.json",
            std::process::id()
        ));
        std::fs::write(
            &store_path,
            serde_json::to_string_pretty(&store).expect("serialize forged store"),
        )
        .expect("write forged store JSON");

        // 1. Direct `load_from_store_file` rejects with E_CALL_STORE_BUILTIN_FORBIDDEN.
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let err_load = reg
            .load_from_store_file(&store_path)
            .expect_err("load_from_store_file MUST reject CalleeOrigin::Builtin fail-closed");
        assert_eq!(err_load.code, "E_CALL_STORE_BUILTIN_FORBIDDEN");

        // 2. `with_builtin_and_store` also rejects with E_CALL_STORE_BUILTIN_FORBIDDEN.
        let err_with = CalleeRegistry::with_builtin_and_store(Some(&store_path))
            .expect_err("with_builtin_and_store MUST reject CalleeOrigin::Builtin fail-closed");
        assert_eq!(err_with.code, "E_CALL_STORE_BUILTIN_FORBIDDEN");

        let _ = std::fs::remove_file(&store_path);
    }

    #[test]
    fn verify_record_integrity_recomputes_canonical_ssa_from_parsed_prog() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = r#"
fn id_plus_one(%x: i64) -> i64 {
  %y = i64.add %x, 1
  ret %y
}
"#;
        let parsed = parse_nssa_call_fn(src, &reg).expect("parse caller");
        let text_bytes = vec![0x48u8, 0x89, 0xf8, 0x48, 0x83, 0xc0, 0x01, 0xc3];
        let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(&text_bytes);
        let text_hex = bytes_to_hex(&text_bytes);

        let mut rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: "NoblePccLinked_0123456789abcdef".to_string(),
                lean_linked_callee_fn: "NoblePccLinked_0123456789abcdef_as_linked_callee"
                    .to_string(),
                lean_frame_theorem: "NoblePccLinked_0123456789abcdef_lifted_frame_preserving"
                    .to_string(),
                lean_resource_theorem: Some(
                    "NoblePccLinked_0123456789abcdef_lifted_resource_sound".to_string(),
                ),
                olean_dir: None,
                olean_blake3: None,
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"test-stmt-id-plus-one").to_hex().to_string(),
            semantics_blake3: blake3::hash(b"test-sem-id-plus-one").to_hex().to_string(),
            raw_text_blake3,
            lean_contract_ident: "NoblePccLinked_0123456789abcdef.as_linked_callee".to_string(),
            lean_theorem: "NoblePccLinked_0123456789abcdef.sound".to_string(),
            canonical_ssa_source: src.to_string(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: text_bytes.len() as u64,
            }],
            text_bytes,
            text_hex,
            text_blake3,
            arity: parsed.params.len(),
            static_stack_bytes: 0,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: "EntryExtentPre(depth=1)".to_string(),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-export-id-plus-one").to_hex().to_string()),
        };

        // Authentic record passes.
        CalleeRegistry::verify_record_integrity(&rec)
            .expect("authentic CertifiedCaller passes verify_record_integrity");

        // R34 P1-B: Provenance invariant `independent_kernel_verified == export_blake3.is_some()`
        let mut bad_ind_none = rec.clone();
        bad_ind_none.export_blake3 = None;
        assert_eq!(
            CalleeRegistry::verify_record_integrity(&bad_ind_none)
                .expect_err("independent_kernel_verified=true with export_blake3=None must fail")
                .code,
            "E_CALL_CALLEE_HASH_MISMATCH"
        );
        let mut bad_false_some = rec.clone();
        bad_false_some.independent_kernel_verified = false;
        assert_eq!(
            CalleeRegistry::verify_record_integrity(&bad_false_some)
                .expect_err("independent_kernel_verified=false with export_blake3=Some must fail")
                .code,
            "E_CALL_CALLEE_HASH_MISMATCH"
        );
        let mut ok_false_none = rec.clone();
        ok_false_none.independent_kernel_verified = false;
        ok_false_none.export_blake3 = None;
        CalleeRegistry::verify_record_integrity(&ok_false_none)
            .expect("independent_kernel_verified=false with export_blake3=None passes");

        // Tamper `stmt_blake3` / `semantics_blake3` to non-64-hex -> MUST fail closed (`R33 P1-2`).
        let mut bad_stmt = rec.clone();
        bad_stmt.stmt_blake3 = "not-a-valid-64-hex-digest".to_string();
        assert_eq!(
            CalleeRegistry::verify_record_integrity(&bad_stmt)
                .expect_err("non-64-hex stmt_blake3 must fail")
                .code,
            "E_CALL_CALLEE_HASH_MISMATCH"
        );
        let mut bad_sem = rec.clone();
        bad_sem.semantics_blake3 = "ABCD".repeat(16);
        assert_eq!(
            CalleeRegistry::verify_record_integrity(&bad_sem)
                .expect_err("uppercase semantics_blake3 must fail")
                .code,
            "E_CALL_CALLEE_HASH_MISMATCH"
        );

        // Tamper `parsed_fn.prog.frame_bytes` while leaving BOTH `rec.ssa_blake3` and
        // `parsed_fn.canonical_ssa_blake3` identical to each other!
        if let CalleeOrigin::CertifiedCaller {
            ref mut parsed_fn, ..
        } = rec.origin
        {
            parsed_fn.prog.frame_bytes = parsed_fn.prog.frame_bytes.wrapping_add(16);
        }
        let err = CalleeRegistry::verify_record_integrity(&rec).expect_err(
            "tampered parsed_fn.prog MUST fail closed even when stored ssa_blake3 strings match",
        );
        assert_eq!(err.code, "E_CALL_CALLEE_HASH_MISMATCH");
    }

    #[test]
    fn r13_p1_scalar_arity_identity_dedup_return_type_and_no_replace_absent() {
        let base_reg = CalleeRegistry::with_builtin_proved_kernels();

        // R13 #5: Reject missing or non-i64 return types with E_CALL_INVALID_RETURN_TYPE.
        for bad_src in [
            "fn missing_ret(%x: i64) {\n  ret %x\n}\n",
            "fn bad_u8(%x: i64) -> u8 {\n  ret %x\n}\n",
            "fn bad_void(%x: i64) -> void {\n  ret %x\n}\n",
            "fn bad_empty(%x: i64) -> {\n  ret %x\n}\n",
        ] {
            let err = parse_nssa_call_fn(bad_src, &base_reg)
                .expect_err("missing/non-i64 return type MUST fail closed");
            assert_eq!(
                err.code, "E_CALL_INVALID_RETURN_TYPE",
                "unexpected error for `{bad_src}`: {err:?}"
            );
        }

        // R13 #2: Different declared arities with identical body MUST get distinct canonical
        // SSA BLAKE3 hashes and coexist cleanly; alpha-renamed equivalent record returns
        // AlreadyPresent with the exact already-committed record!
        let src_a1 = "fn fn_one(%x: i64) -> i64 {\n  %y = i64.add %x, 1\n  ret %y\n}\n";
        let src_a1_renamed =
            "fn fn_one_alias(%v: i64) -> i64 {\n  %w = i64.add %v, 1\n  ret %w\n}\n";
        let src_a2 =
            "fn fn_two(%x: i64, %unused: i64) -> i64 {\n  %y = i64.add %x, 1\n  ret %y\n}\n";

        let parsed_a1 = parse_nssa_call_fn(src_a1, &base_reg).expect("parse arity-1");
        let parsed_a1_ren =
            parse_nssa_call_fn(src_a1_renamed, &base_reg).expect("parse renamed arity-1");
        let parsed_a2 = parse_nssa_call_fn(src_a2, &base_reg).expect("parse arity-2");

        assert_eq!(
            parsed_a1.canonical_ssa_blake3, parsed_a1_ren.canonical_ssa_blake3,
            "alpha-renamed same-arity functions MUST share canonical_ssa_blake3"
        );
        assert_ne!(
            parsed_a1.canonical_ssa_blake3, parsed_a2.canonical_ssa_blake3,
            "different declared arities MUST produce distinct canonical_ssa_blake3"
        );

        let text_bytes = vec![0x48u8, 0x89, 0xf8, 0x48, 0x83, 0xc0, 0x01, 0xc3];
        let mk_rec = |parsed: &ParsedScalarCallFn, src: &str, lean_mod: &str| CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: lean_mod.to_string(),
                lean_linked_callee_fn: format!("{lean_mod}_as_linked_callee"),
                lean_frame_theorem: format!("{lean_mod}_lifted_frame_preserving"),
                lean_resource_theorem: Some(format!("{lean_mod}_lifted_resource_sound")),
                olean_dir: None,
                olean_blake3: None,
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"test-stmt-r13").to_hex().to_string(),
            semantics_blake3: blake3::hash(b"test-sem-r13").to_hex().to_string(),
            raw_text_blake3: blake3::hash(&text_bytes).to_hex().to_string(),
            lean_contract_ident: format!("{lean_mod}.as_linked_callee"),
            lean_theorem: format!("{lean_mod}.sound"),
            canonical_ssa_source: src.to_string(),
            text_bytes: text_bytes.clone(),
            text_hex: bytes_to_hex(&text_bytes),
            text_blake3: hash_pcc_text_bytes(&text_bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: text_bytes.len() as u64,
            }],
            arity: parsed.params.len(),
            static_stack_bytes: 0,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: "EntryExtentPre(depth=1)".to_string(),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-export-r13").to_hex().to_string()),
        };

        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let rec1 = mk_rec(&parsed_a1, src_a1, "NoblePccLinked_1111111111111111");
        let rec1_ren = mk_rec(
            &parsed_a1_ren,
            src_a1_renamed,
            "NoblePccLinked_2222222222222222",
        );
        let rec2 = mk_rec(&parsed_a2, src_a2, "NoblePccLinked_3333333333333333");

        let out1 = reg.register_record(rec1).expect("insert arity-1");
        assert!(!out1.is_already_present());
        let out2 = reg.register_record(rec2).expect("insert arity-2");
        assert!(!out2.is_already_present());

        let out_dup = reg
            .register_record(rec1_ren.clone())
            .expect("semantically equivalent renamed record MUST return AlreadyPresent");
        assert!(out_dup.is_already_present());
        assert_eq!(out_dup.record().canonical_name, "fn_one");
        match &out_dup.record().origin {
            CalleeOrigin::CertifiedCaller { lean_module, .. } => {
                assert_eq!(lean_module, "NoblePccLinked_1111111111111111");
            }
            _ => panic!("expected CertifiedCaller"),
        }

        // Conflicting contract field (e.g. static_stack_bytes) on same (ssa, raw_text) MUST reject!
        let mut rec1_conflict = rec1_ren;
        rec1_conflict.static_stack_bytes = 64;
        let err_conflict = reg
            .register_record(rec1_conflict)
            .expect_err("conflicting semantic contract on same ssa_blake3 MUST fail closed");
        assert_eq!(err_conflict.code, "E_CALL_CALLEE_HASH_MISMATCH");

        // R13 #1: Direct no-replace Absent publish MUST refuse to overwrite an existing file!
        let dir = std::env::temp_dir().join(format!(
            "noble-r13-call-noreplace-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap_or_default()
                .as_nanos()
        ));
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let dest = dir.join("shared.json");
        std::fs::write(&dest, b"{\"sentinel\":true}\n").expect("write sentinel");
        let err_nr = reg
            .save_certified_store_with_blake3(&dest, true)
            .expect_err("no-replace hard_link publish MUST fail when destination already exists");
        assert_eq!(err_nr.code, "E_PCC_DEST_STORE_PIN_MISMATCH");
        assert_eq!(
            std::fs::read(&dest).expect("read sentinel"),
            b"{\"sentinel\":true}\n",
            "existing file MUST remain untouched on no-replace refusal"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn r14_tagged_option_u64_none_vs_some_u64_max_distinct_canonical_ssa_hash() {
        let prog = ScalarCallProg {
            num_slots: 4,
            frame_bytes: 0,
            body: ScalarCallStmt::Nop,
            ret_slot: 0,
        };
        let mut pre_none = EntryExtentPre::default();
        pre_none.readable_tables.push(TableExtentSpec {
            base_arg_idx: 0,
            mask_arg_idx: 1,
            stride_shift: 4,
            max_mask: 15,
            indir_ptr_off: None,
            indir_len_off: None,
        });
        let mut pre_some_max = EntryExtentPre::default();
        pre_some_max.readable_tables.push(TableExtentSpec {
            base_arg_idx: 0,
            mask_arg_idx: 1,
            stride_shift: 4,
            max_mask: 15,
            indir_ptr_off: Some(u64::MAX),
            indir_len_off: Some(u64::MAX),
        });
        let mut pre_mixed = EntryExtentPre::default();
        pre_mixed.readable_tables.push(TableExtentSpec {
            base_arg_idx: 0,
            mask_arg_idx: 1,
            stride_shift: 4,
            max_mask: 15,
            indir_ptr_off: Some(u64::MAX),
            indir_len_off: None,
        });

        let h_none = compute_canonical_prog_blake3(2, &prog, &[], &pre_none);
        let h_some_max = compute_canonical_prog_blake3(2, &prog, &[], &pre_some_max);
        let h_mixed = compute_canonical_prog_blake3(2, &prog, &[], &pre_mixed);
        assert_ne!(
            h_none, h_some_max,
            "None vs Some(u64::MAX) indirect table offsets MUST produce distinct canonical SSA hashes"
        );
        assert_ne!(
            h_none, h_mixed,
            "None vs Some(u64::MAX) mixed indirect table offsets MUST produce distinct canonical SSA hashes"
        );
        assert_ne!(
            h_some_max, h_mixed,
            "Some(u64::MAX)/Some(u64::MAX) vs Some(u64::MAX)/None MUST produce distinct canonical SSA hashes"
        );
    }

    #[test]
    fn r14_records_semantically_equivalent_rejects_differing_contract_max_stack_bytes() {
        let reg_base = CalleeRegistry::with_builtin_proved_kernels();
        let fnv_hash = reg_base
            .resolve_by_name_or_hash("fnv1a_hash_u8")
            .expect("fnv1a")
            .ssa_blake3
            .clone();
        let src = format!(
            "fn caller_a(buf.u8 %p, %n: i64) -> i64 {{\n\
               %h = call @fnv1a_hash_u8#{fnv_hash}(%p, %n)\n\
               ret %h\n\
             }}\n"
        );
        let parsed_a = parse_nssa_call_fn(&src, &reg_base).expect("parse caller");
        let mut parsed_b = parsed_a.clone();
        parsed_b.fn_name = "caller_b".to_string();
        // Mutate ONLY `contract_max_stack_bytes` on the child call descriptor!
        parsed_a
            .callees
            .first()
            .expect("callee 0");
        parsed_b.callees[0].contract_max_stack_bytes = Some(128);

        let dummy_bytes = vec![0x90u8, 0xC3];
        let mk_rec = |parsed: &ParsedScalarCallFn, lean_mod: &str| CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: lean_mod.to_string(),
                lean_linked_callee_fn: format!("{lean_mod}.linkedCallee"),
                lean_frame_theorem: format!("{lean_mod}.frame"),
                lean_resource_theorem: None,
                olean_dir: None,
                olean_blake3: Some("0".repeat(64)),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"test-stmt-r14").to_hex().to_string(),
            semantics_blake3: blake3::hash(b"test-sem-r14").to_hex().to_string(),
            raw_text_blake3: blake3::hash(&dummy_bytes).to_hex().to_string(),
            lean_contract_ident: format!("{lean_mod}.contract"),
            lean_theorem: format!("{lean_mod}.sound"),
            canonical_ssa_source: src.clone(),
            text_bytes: dummy_bytes.clone(),
            text_hex: "90c3".to_string(),
            text_blake3: blake3_domain("noble-pcc-text/v1", &dummy_bytes),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: dummy_bytes.len() as u64,
            }],
            arity: parsed.params.len(),
            static_stack_bytes: 32,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: "EntryExtentPre(depth=2)".to_string(),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: "lean4.35+nanoda-8MB+leanchecker-paranoid".to_string(),
            export_blake3: Some(blake3::hash(b"test-export-r13").to_hex().to_string()),
        };

        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        reg.register_record(mk_rec(&parsed_a, "NoblePccLinked_aaaa111111111111"))
            .expect("insert first record");
        let err = reg
            .register_record(mk_rec(&parsed_b, "NoblePccLinked_bbbb222222222222"))
            .expect_err("differing child contract_max_stack_bytes MUST NOT deduplicate as equivalent");
        assert_eq!(err.code, "E_CALL_CALLEE_HASH_MISMATCH");
    }

    #[test]
    fn r14_rejects_trailing_tokens_after_call_and_iterate() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv_hash = reg
            .resolve_by_name_or_hash("fnv1a_hash_u8")
            .expect("fnv1a")
            .ssa_blake3
            .clone();

        let bad_call_src = format!(
            "fn bad_call(buf.u8 %p, %n: i64) -> i64 {{\n\
               %h = call @fnv1a_hash_u8#{fnv_hash}(%p, %n) trailing_garbage\n\
               ret %h\n\
             }}\n"
        );
        let err_call = parse_nssa_call_fn(&bad_call_src, &reg)
            .expect_err("trailing tokens after `)` in call MUST be rejected");
        assert_eq!(err_call.code, "E_CALL_TRAILING_TOKENS_AFTER_CALL");

        let bad_iter_src = "fn bad_iter(%n: i64) -> i64 {\n\
              %s = iterate %n (%i, %acc = 0) trailing_garbage {\n\
                %acc = add %acc, %i\n\
              }\n\
              ret %s\n\
            }\n";
        let err_iter = parse_nssa_call_fn(bad_iter_src, &reg)
            .expect_err("trailing tokens between `)` and `{` in iterate header MUST be rejected");
        assert_eq!(err_iter.code, "E_CALL_TRAILING_TOKENS_AFTER_ITERATE");
    }

    #[test]
    fn r23_p1_3_call_ssa_parser_rejects_excessive_nesting_without_stack_overflow() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // 1. Depth-80 nested `if` statements MUST fail closed with `E_CALL_SSA_NESTING_LIMIT`.
        let mut deep_if = String::from("fn deep_if(%x: i64) -> i64 {\n  %r = const 0\n");
        for _ in 0..80 {
            deep_if.push_str("  if %x {\n");
        }
        deep_if.push_str("  %r = const 1\n");
        for _ in 0..80 {
            deep_if.push_str("  }\n");
        }
        deep_if.push_str("  ret %r\n}\n");
        let err_if = parse_nssa_call_fn(&deep_if, &reg)
            .expect_err("depth-80 nested `if` MUST fail closed before stack overflow");
        assert_eq!(err_if.code, "E_CALL_SSA_NESTING_LIMIT");

        // 2. Depth-80 nested `iterate` loops MUST fail closed with `E_CALL_SSA_NESTING_LIMIT`.
        let mut deep_iter = String::from("fn deep_iter(%n: i64) -> i64 {\n");
        for i in 0..80 {
            deep_iter.push_str(&format!("  %a{i} = iterate %n (%i{i}, %acc{i} = 0) {{\n"));
        }
        deep_iter.push_str("  yield 1\n");
        for i in (0..80).rev() {
            deep_iter.push_str("  }\n");
            if i > 0 {
                deep_iter.push_str(&format!("  yield %a{i}\n"));
            }
        }
        deep_iter.push_str("  ret %a0\n}\n");
        let err_iter = parse_nssa_call_fn(&deep_iter, &reg)
            .expect_err("depth-80 nested `iterate` MUST fail closed before stack overflow");
        assert_eq!(err_iter.code, "E_CALL_SSA_NESTING_LIMIT");

        // 3. Depth-80 nested `for` loops MUST fail closed with `E_CALL_SSA_NESTING_LIMIT`.
        let mut deep_for = String::from("fn deep_for(%n: i64) -> i64 {\n  %r = const 0\n");
        for i in 0..80 {
            deep_for.push_str(&format!("  for %i{i} in 0..%n {{\n"));
        }
        deep_for.push_str("  %r = i64.add %r, 1\n");
        for _ in 0..80 {
            deep_for.push_str("  }\n");
        }
        deep_for.push_str("  ret %r\n}\n");
        let err_for = parse_nssa_call_fn(&deep_for, &reg)
            .expect_err("depth-80 nested `for` MUST fail closed before stack overflow");
        assert_eq!(err_for.code, "E_CALL_SSA_NESTING_LIMIT");

        // 4. Depth == MAX_CALL_SSA_NESTING_DEPTH (64) nested `if` still parses cleanly!
        let mut max_ok_if = String::from("fn max_ok_if(%x: i64) -> i64 {\n  %r = const 0\n");
        for _ in 0..MAX_CALL_SSA_NESTING_DEPTH {
            max_ok_if.push_str("  if %x {\n");
        }
        max_ok_if.push_str("  %r = const 1\n");
        for _ in 0..MAX_CALL_SSA_NESTING_DEPTH {
            max_ok_if.push_str("  }\n");
        }
        max_ok_if.push_str("  ret %r\n}\n");
        parse_nssa_call_fn(&max_ok_if, &reg)
            .expect("depth == MAX_CALL_SSA_NESTING_DEPTH must remain valid");
    }

    #[test]
    fn r35_p2_1_strict_json_rejects_positional_arrays_and_duplicate_keys() {
        // 1. Direct `parse_strict_json_object` checks:
        assert_eq!(
            parse_strict_json_object(r#"["noble-callee-store/v1", []]"#),
            Err(StrictJsonError::NonObjectRoot)
        );
        assert_eq!(
            parse_strict_json_object(
                r#"{"schema":"s","export_blake3":null,"export_blake3":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#
            ),
            Err(StrictJsonError::DuplicateKey("export_blake3".to_string()))
        );
        assert_eq!(
            parse_strict_json_object(
                r#"{"schema":"s","callees":[{"nested":{"a":1,"a":2}}]}"#
            ),
            Err(StrictJsonError::DuplicateKey("a".to_string()))
        );

        // 2. End-to-end `CalleeRegistry::load_from_store_file_with_blake3` negative controls:
        let dir = std::env::temp_dir().join(format!(
            "noble-r35-p2-1-call-store-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let store_path = dir.join(CalleeRegistry::CALLEE_STORE_FILENAME);

        // (a) Positional array root -> E_CALL_STORE_INVALID
        std::fs::write(&store_path, format!(r#"["{CALLEE_STORE_SCHEMA}", []]"#)).unwrap();
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let err_root = reg
            .load_from_store_file_with_blake3(&store_path)
            .expect_err("positional array root MUST fail closed");
        assert_eq!(err_root.code, "E_CALL_STORE_INVALID");

        // (b) Positional array row inside `callees` -> E_CALL_STORE_INVALID
        std::fs::write(
            &store_path,
            format!(r#"{{"schema":"{CALLEE_STORE_SCHEMA}","callees":[["positional_row"]]}}"#),
        )
        .unwrap();
        let err_row = reg
            .load_from_store_file_with_blake3(&store_path)
            .expect_err("positional array row MUST fail closed");
        assert_eq!(err_row.code, "E_CALL_STORE_INVALID");

        // (c) Duplicate JSON key (`export_blake3` repeated) -> E_PCC_DUPLICATE_JSON_KEY (R35-P2-5)
        let exp = blake3::hash(b"dup-exp").to_hex().to_string();
        std::fs::write(
            &store_path,
            format!(
                r#"{{"schema":"{CALLEE_STORE_SCHEMA}","callees":[{{"export_blake3":null,"export_blake3":"{exp}"}}]}}"#
            ),
        )
        .unwrap();
        let err_dup = reg
            .load_from_store_file_with_blake3(&store_path)
            .expect_err("duplicate JSON key MUST fail closed");
        assert_eq!(err_dup.code, "E_PCC_DUPLICATE_JSON_KEY");
        let err_dup_dir = CalleeRegistry::with_builtin_and_store_with_blake3(Some(&dir))
            .expect_err("duplicate JSON key via directory loader MUST preserve E_PCC_DUPLICATE_JSON_KEY");
        assert_eq!(err_dup_dir.code, "E_PCC_DUPLICATE_JSON_KEY");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn negative_p2_24_definite_assignment_yield_and_contract_nul_controls() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();

        // 1. Variable defined only in `then` branch read after `if` -> E_CALL_UNINITIALIZED_VAR
        let branch_uninit = r#"
fn branch_uninit(%c: i64) -> i64 {
  if %c {
    %x = const 7
  } else {
    %y = const 8
  }
  ret %x
}
"#;
        assert_eq!(
            parse_nssa_call_fn(branch_uninit, &reg)
                .expect_err("branch-only var must fail")
                .code,
            "E_CALL_UNINITIALIZED_VAR"
        );

        // 1b. Audit N5: a `for` body writing the loop count or iterator is rejected at parse
        //     time, matching every backend.
        let writes_count = r#"
fn writes_count(%n: i64) -> i64 {
  %acc = i64.add %n, 0
  for %i in 0..%n {
    %n = i64.add %n, 1
  }
  ret %acc
}
"#;
        assert_eq!(
            parse_nssa_call_fn(writes_count, &reg)
                .expect_err("loop body writing the count must fail")
                .code,
            "E_CALL_PARSE"
        );
        let writes_iter = r#"
fn writes_iter(%n: i64) -> i64 {
  %acc = i64.add %n, 0
  for %i in 0..%n {
    %i = i64.add %i, 1
  }
  ret %acc
}
"#;
        assert_eq!(
            parse_nssa_call_fn(writes_iter, &reg)
                .expect_err("loop body writing the iterator must fail")
                .code,
            "E_CALL_PARSE"
        );

        // 2. Variable defined only inside `for` loop (0-trip) read after loop -> E_CALL_UNINITIALIZED_VAR
        let loop_uninit = r#"
fn loop_uninit(%n: i64) -> i64 {
  for %i in 0..%n {
    %x = i64.add %i, 1
  }
  ret %x
}
"#;
        assert_eq!(
            parse_nssa_call_fn(loop_uninit, &reg)
                .expect_err("loop-only var must fail")
                .code,
            "E_CALL_UNINITIALIZED_VAR"
        );

        // 3. Self-referential uninitialized RHS (`%x = i64.add %x, 1`) -> E_CALL_UNINITIALIZED_VAR
        let self_uninit = r#"
fn self_uninit(%a: i64) -> i64 {
  %x = i64.add %x, %a
  ret %x
}
"#;
        assert_eq!(
            parse_nssa_call_fn(self_uninit, &reg)
                .expect_err("self-referential uninitialized var must fail")
                .code,
            "E_CALL_UNINITIALIZED_VAR"
        );

        // 4. Duplicate `yield` or unreachable statement after `yield` -> E_CALL_UNREACHABLE_AFTER_YIELD
        let dup_yield = r#"
fn dup_yield(%c: i64) -> i64 {
  %v = if %c {
    yield 1
    yield 2
  } else {
    yield 3
  }
  ret %v
}
"#;
        assert_eq!(
            parse_nssa_call_fn(dup_yield, &reg)
                .expect_err("duplicate yield must fail")
                .code,
            "E_CALL_UNREACHABLE_AFTER_YIELD"
        );

        let stmt_after_yield = r#"
fn dead_after_yield(%n: i64) -> i64 {
  %v = iterate %n (%i, %acc = 0) {
    yield %acc
    %dead = i64.add %acc, 1
  }
  ret %v
}
"#;
        assert_eq!(
            parse_nssa_call_fn(stmt_after_yield, &reg)
                .expect_err("statement after yield must fail")
                .code,
            "E_CALL_UNREACHABLE_AFTER_YIELD"
        );

        // 5. Embedded NUL byte in `try_compute_contract_blake3` -> E_CALL_CONTRACT_NUL_BYTE
        let err_nul = try_compute_contract_blake3(
            "foo\0bar",
            "Ident",
            2,
            CalleeMemoryEffect::ReadOnly,
            64,
            "pre",
        )
        .expect_err("embedded NUL in contract_name must fail");
        assert_eq!(err_nul.code, "E_CALL_CONTRACT_NUL_BYTE");
    }
}
