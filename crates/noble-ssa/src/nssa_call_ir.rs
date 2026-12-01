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

use serde::{Deserialize, Serialize};

use crate::ir::blake3_domain;
use crate::pcc_ssa::{bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes};

/// Canonical Unison-style alpha-normalized scalar-call IR Merkle hash domain.
pub const NSSA1_CALL_MERKLE_DOMAIN: &str = "noble-nssa1-call-merkle/v1";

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
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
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
        /// Optional directory holding the compiled `.olean` for `lean_module`.
        #[serde(default, skip_serializing_if = "Option::is_none")]
        olean_dir: Option<String>,
        /// BLAKE3 digest of `<lean_module>.olean` (verified fail-closed before import).
        #[serde(default, skip_serializing_if = "Option::is_none")]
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
    /// Exact System V AMD64 argument count (`<= 4`: `rdi, rsi, rdx, rcx`).
    pub arity: usize,
    /// Static stack usage in bytes (`0` for register-only leaf kernels; `staticStackBound` for lifted callers).
    pub static_stack_bytes: usize,
    /// Exported memory effect contract.
    pub memory_effect: CalleeMemoryEffect,
    /// Human-readable precondition summary matching Lean `CalleeContract.precond`.
    pub precond_summary: String,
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

/// Content-addressed BLAKE3 callee store (4 built-in proved leaf kernels + dynamically registered
/// `noble-pcc`-certified callers for multi-level `A → B → C` composition).
#[derive(Clone, Debug)]
pub struct CalleeRegistry {
    records: Vec<CalleeRecord>,
    by_ssa_hash: BTreeMap<String, usize>,
}

impl CalleeRegistry {
    /// Construct the canonical registry pre-populated with our 4 already-proved Noble kernels.
    pub fn with_builtin_proved_kernels() -> Self {
        let mut reg = Self {
            records: Vec::new(),
            by_ssa_hash: BTreeMap::new(),
        };

        reg.register_builtin(
            BuiltinCalleeKind::Fnv1aHashU8,
            "fnv1a_hash_u8",
            "fnv1aHashU8Contract",
            "X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines",
            FNV1A_CANONICAL_SSA,
            FNV1A_TEXT_HEX,
            47,
            "4aff7e77c88a4e9775a1dee5b0f42f2211a6bebdbf502f668df13ca25c708858",
            2,
            0,
            CalleeMemoryEffect::ReadOnly,
            "0 <= n < 2^62; readable [input, input + n)",
        );

        reg.register_builtin(
            BuiltinCalleeKind::BytesEqAvx512,
            "bytes_eq_avx512",
            "bytesEqAvx512Contract",
            "X86_64MemEqSem.bytes_eq_avx512_unbounded_refines",
            BYTES_EQ_CANONICAL_SSA,
            BYTES_EQ_TEXT_HEX,
            134,
            "1686a304de07f40a0ec2e736d7f3aeb2642c7791875d5e1671c5d4d89e23f8f8",
            3,
            0,
            CalleeMemoryEffect::ReadOnly,
            "0 <= n < 2^62; readable [a, a + n) and [b, b + n)",
        );

        reg.register_builtin(
            BuiltinCalleeKind::Rfc1071CksumU8,
            "rfc1071_cksum_u8",
            "rfc1071CksumU8Contract",
            "X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines",
            RFC1071_CKSUM_CANONICAL_SSA,
            RFC1071_CKSUM_TEXT_HEX,
            215,
            "19d7c52c719b4bbbb35eff4f45f5c3dd0becddec8ef57a212317e7df048f63d6",
            3,
            0,
            CalleeMemoryEffect::ReadOnly,
            "0 <= n < 2^30, 0 <= init_sum < 2^32; readable [data, data + n)",
        );

        reg.register_builtin(
            BuiltinCalleeKind::RespIndexLfAvx512,
            "resp_index_lf_avx512",
            "respIndexLfAvx512Contract",
            "X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines",
            RESP_INDEX_LF_CANONICAL_SSA,
            RESP_INDEX_LF_TEXT_HEX,
            191,
            "1d823bea0ade3006df3d14677a16b532aabc415bcf5746f5aea131cf417a1320",
            4,
            0,
            CalleeMemoryEffect::WritesOutOffsetsU64,
            "0 <= n < 2^62, 0 <= max_offsets < 2^59; readable [input, input+n), writable [out, out+8*max_offsets)",
        );

        reg
    }

    #[allow(clippy::too_many_arguments)]
    fn register_builtin(
        &mut self,
        kind: BuiltinCalleeKind,
        canonical_name: &str,
        lean_contract_ident: &str,
        lean_theorem: &str,
        canonical_ssa_source: &str,
        text_hex: &str,
        expected_len: usize,
        expected_raw_blake3: &str,
        arity: usize,
        static_stack_bytes: usize,
        memory_effect: CalleeMemoryEffect,
        precond_summary: &str,
    ) {
        let text_bytes = hex_to_bytes(text_hex).expect("valid builtin callee hex");
        assert_eq!(
            text_bytes.len(),
            expected_len,
            "builtin callee `{canonical_name}` byte length mismatch"
        );
        let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
        assert_eq!(
            raw_text_blake3, expected_raw_blake3,
            "builtin callee `{canonical_name}` raw BLAKE3 mismatch vs X86_64CallLinkSem"
        );
        let ssa_blake3 = hash_pcc_ssa_source(canonical_ssa_source);
        let text_blake3 = hash_pcc_text_bytes(&text_bytes);
        let record = CalleeRecord {
            origin: CalleeOrigin::Builtin { kind },
            canonical_name: canonical_name.to_string(),
            depth: 1,
            ssa_blake3: ssa_blake3.clone(),
            raw_text_blake3,
            lean_contract_ident: lean_contract_ident.to_string(),
            lean_theorem: lean_theorem.to_string(),
            canonical_ssa_source: canonical_ssa_source.to_string(),
            text_bytes,
            text_hex: text_hex.to_string(),
            text_blake3,
            arity,
            static_stack_bytes,
            memory_effect,
            precond_summary: precond_summary.to_string(),
        };
        let idx = self.records.len();
        self.records.push(record);
        self.by_ssa_hash.insert(ssa_blake3, idx);
    }

    /// Register a `noble-pcc`-certified callee record (depth >= 2) after verifying byte/hash
    /// integrity fail-closed. Deduplicates idempotently on identical `(ssa_blake3, raw_text_blake3)`.
    pub fn register_record(&mut self, record: CalleeRecord) -> Result<(), CallError> {
        Self::verify_record_integrity(&record)?;
        if let Some(&existing_idx) = self.by_ssa_hash.get(&record.ssa_blake3) {
            let existing = &self.records[existing_idx];
            if existing.raw_text_blake3 == record.raw_text_blake3 {
                return Ok(());
            }
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "conflicting callee record for ssa_blake3 `{}` (existing raw_text={}, new raw_text={})",
                    record.ssa_blake3, existing.raw_text_blake3, record.raw_text_blake3
                ),
            ));
        }
        let idx = self.records.len();
        self.by_ssa_hash.insert(record.ssa_blake3.clone(), idx);
        self.records.push(record);
        Ok(())
    }

    /// Load extra certified callees from a JSON callee store file (if present on disk) on top of
    /// the 4 built-in proved leaf kernels, validating every record's cryptographic hashes fail-closed.
    pub fn with_builtin_and_store(store_path: Option<&std::path::Path>) -> Result<Self, CallError> {
        let mut reg = Self::with_builtin_proved_kernels();
        if let Some(path) = store_path {
            if path.exists() {
                let raw = std::fs::read_to_string(path).map_err(|e| {
                    CallError::new(
                        "E_CALL_STORE_IO",
                        format!("failed reading callee store {}: {e}", path.display()),
                    )
                })?;
                let store: CalleeStoreFile = serde_json::from_str(&raw).map_err(|e| {
                    CallError::new(
                        "E_CALL_STORE_INVALID",
                        format!("malformed callee store JSON {}: {e}", path.display()),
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
                    reg.register_record(rec)?;
                }
            }
        }
        Ok(reg)
    }

    /// Persist all non-builtin certified callee records to a JSON store file.
    pub fn save_certified_store(&self, store_path: &std::path::Path) -> Result<(), CallError> {
        let callees: Vec<CalleeRecord> = self
            .records
            .iter()
            .filter(|r| !matches!(r.origin, CalleeOrigin::Builtin { .. }))
            .cloned()
            .collect();
        let store = CalleeStoreFile {
            schema: CALLEE_STORE_SCHEMA.to_string(),
            callees,
        };
        let json = serde_json::to_string_pretty(&store)
            .map_err(|e| CallError::new("E_CALL_STORE_IO", e.to_string()))?;
        if let Some(parent) = store_path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent).map_err(|e| {
                    CallError::new(
                        "E_CALL_STORE_IO",
                        format!("failed creating store dir {}: {e}", parent.display()),
                    )
                })?;
            }
        }
        std::fs::write(store_path, json).map_err(|e| {
            CallError::new(
                "E_CALL_STORE_IO",
                format!("failed writing callee store {}: {e}", store_path.display()),
            )
        })
    }

    /// Return all registered callees in deterministic order.
    pub fn all(&self) -> &[CalleeRecord] {
        &self.records
    }

    /// Fetch a built-in callee by kind.
    pub fn get_builtin(&self, kind: BuiltinCalleeKind) -> &CalleeRecord {
        self.records
            .iter()
            .find(|r| r.builtin_kind() == Some(kind))
            .expect("builtin callee present in registry")
    }

    /// Mutable access to a built-in record for fail-closed tamper testing.
    pub fn record_mut(&mut self, kind: BuiltinCalleeKind) -> Option<&mut CalleeRecord> {
        self.records
            .iter_mut()
            .find(|r| r.builtin_kind() == Some(kind))
    }

    /// Verify a callee record's `.text` bytes still match its cryptographic `text_blake3`
    /// and `raw_text_blake3` commitments (fail-closed `E_CALL_CALLEE_HASH_MISMATCH`).
    pub fn verify_record_integrity(rec: &CalleeRecord) -> Result<(), CallError> {
        let actual_text_blake3 = hash_pcc_text_bytes(&rec.text_bytes);
        if actual_text_blake3 != rec.text_blake3 {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{}` (#{}) `.text` BLAKE3 mismatch: expected {}, got {}",
                    rec.canonical_name,
                    &rec.ssa_blake3[..rec.ssa_blake3.len().min(12)],
                    rec.text_blake3,
                    actual_text_blake3
                ),
            ));
        }
        let actual_raw_blake3 = blake3::hash(&rec.text_bytes).to_hex().to_string();
        if actual_raw_blake3 != rec.raw_text_blake3 {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{}` raw `.text` BLAKE3 mismatch: expected {}, got {}",
                    rec.canonical_name, rec.raw_text_blake3, actual_raw_blake3
                ),
            ));
        }
        let actual_hex = bytes_to_hex(&rec.text_bytes);
        if actual_hex != rec.text_hex {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{}` hex representation disagrees with raw `.text` bytes",
                    rec.canonical_name
                ),
            ));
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

        let mut matches: Vec<&CalleeRecord> = Vec::new();
        for rec in &self.records {
            if rec.ssa_blake3.starts_with(&q)
                || rec.raw_text_blake3.starts_with(&q)
                || rec.text_blake3.starts_with(&q)
            {
                matches.push(rec);
            }
        }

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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub indir_ptr_off: Option<u64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub indir_len_off: Option<u64>,
}

/// Entry extent preconditions matching `X86_64CallLinkSem.EntryExtentPre`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntryExtentPre {
    /// `(argIdx, minBytes)` — statically readable byte extent `[arg, arg + minBytes)`.
    #[serde(default)]
    pub readable_const: Vec<(usize, u64)>,
    /// `(argIdx, minBytes)` — statically writable byte extent `[arg, arg + minBytes)`.
    #[serde(default)]
    pub writable_const: Vec<(usize, u64)>,
    /// `(ptrArgIdx, lenArgIdx, maxLen)` — dynamically sized readable slice `[ptr, ptr + len)` with `len <= maxLen`.
    #[serde(default)]
    pub readable_slices: Vec<(usize, usize, u64)>,
    /// Masked stride tables (`base[ ((x & mask) << strideShift) + off ]`).
    #[serde(default)]
    pub readable_tables: Vec<TableExtentSpec>,
    /// `(argIdx, lo, hi)` — argument range bounds `lo <= arg <= hi`.
    #[serde(default)]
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
            Self::Shl => a.wrapping_shl((b & 63) as u32),
            Self::Shr => a.wrapping_shr((b & 63) as u32),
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
            } => 1 + then_body.stmt_count() + else_body.stmt_count(),
            Self::ForLoop { body, .. } => 1 + body.stmt_count(),
            Self::Pair(a, b) => a.stmt_count() + b.stmt_count(),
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
            } => then_body.call_count() + else_body.call_count(),
            Self::ForLoop { body, .. } => body.call_count(),
            Self::Pair(a, b) => a.call_count() + b.call_count(),
            _ => 0,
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
}

impl ResolvedCallee {
    fn from_record(callee_idx: usize, rec: &CalleeRecord) -> Self {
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
        }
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

/// Compute canonical alpha-normalized BLAKE3 of a `ScalarCallProg` + resolved callees + `EntryExtentPre`.
///
/// Renaming variables, renaming the function, changing whitespace, or changing comments yields
/// the exact same 64-hex BLAKE3 digest!
pub fn compute_canonical_prog_blake3(
    prog: &ScalarCallProg,
    callees: &[ResolvedCallee],
    entry_pre: &EntryExtentPre,
) -> String {
    let mut buf = Vec::with_capacity(512);
    buf.extend_from_slice(&(prog.num_slots as u32).to_le_bytes());
    buf.extend_from_slice(&(prog.frame_bytes as u32).to_le_bytes());
    buf.extend_from_slice(&(prog.ret_slot as u32).to_le_bytes());
    buf.extend_from_slice(&(callees.len() as u32).to_le_bytes());
    for c in callees {
        buf.extend_from_slice(c.ssa_blake3.as_bytes());
        buf.push(0);
        buf.extend_from_slice(c.raw_text_blake3.as_bytes());
        buf.push(0);
    }
    // Commit entry_pre deterministically if non-empty (backwards-compatible hash for empty pre).
    if !entry_pre.is_empty() {
        buf.push(0xFE);
        buf.extend_from_slice(&(entry_pre.readable_const.len() as u32).to_le_bytes());
        for &(a, n) in &entry_pre.readable_const {
            buf.extend_from_slice(&(a as u32).to_le_bytes());
            buf.extend_from_slice(&n.to_le_bytes());
        }
        buf.extend_from_slice(&(entry_pre.writable_const.len() as u32).to_le_bytes());
        for &(a, n) in &entry_pre.writable_const {
            buf.extend_from_slice(&(a as u32).to_le_bytes());
            buf.extend_from_slice(&n.to_le_bytes());
        }
        buf.extend_from_slice(&(entry_pre.readable_slices.len() as u32).to_le_bytes());
        for &(p, l, m) in &entry_pre.readable_slices {
            buf.extend_from_slice(&(p as u32).to_le_bytes());
            buf.extend_from_slice(&(l as u32).to_le_bytes());
            buf.extend_from_slice(&m.to_le_bytes());
        }
        buf.extend_from_slice(&(entry_pre.readable_tables.len() as u32).to_le_bytes());
        for t in &entry_pre.readable_tables {
            buf.extend_from_slice(&(t.base_arg_idx as u32).to_le_bytes());
            buf.extend_from_slice(&(t.mask_arg_idx as u32).to_le_bytes());
            buf.extend_from_slice(&(t.stride_shift as u32).to_le_bytes());
            buf.extend_from_slice(&t.max_mask.to_le_bytes());
            buf.extend_from_slice(&t.indir_ptr_off.unwrap_or(u64::MAX).to_le_bytes());
            buf.extend_from_slice(&t.indir_len_off.unwrap_or(u64::MAX).to_le_bytes());
        }
        buf.extend_from_slice(&(entry_pre.arg_bounds.len() as u32).to_le_bytes());
        for &(a, lo, hi) in &entry_pre.arg_bounds {
            buf.extend_from_slice(&(a as u32).to_le_bytes());
            buf.extend_from_slice(&lo.to_le_bytes());
            buf.extend_from_slice(&hi.to_le_bytes());
        }
    }
    fn encode_stmt(stmt: &ScalarCallStmt, out: &mut Vec<u8>) {
        match stmt {
            ScalarCallStmt::Nop => out.push(0x00),
            ScalarCallStmt::SetConst { dst, imm } => {
                out.push(0x01);
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&imm.to_le_bytes());
            }
            ScalarCallStmt::Copy { dst, src } => {
                out.push(0x02);
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&(*src as u32).to_le_bytes());
            }
            ScalarCallStmt::BinOp { op, dst, lhs, rhs } => {
                out.push(0x03);
                out.push(op.canonical_tag());
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&(*lhs as u32).to_le_bytes());
                out.extend_from_slice(&(*rhs as u32).to_le_bytes());
            }
            ScalarCallStmt::Load {
                width,
                dst,
                base,
                idx,
            } => {
                out.push(0x04);
                out.push(width.canonical_tag());
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&(*base as u32).to_le_bytes());
                out.extend_from_slice(&(*idx as u32).to_le_bytes());
            }
            ScalarCallStmt::Call {
                dst,
                callee_idx,
                callee_hash,
                args,
            } => {
                out.push(0x05);
                out.extend_from_slice(&(*dst as u32).to_le_bytes());
                out.extend_from_slice(&(*callee_idx as u32).to_le_bytes());
                out.extend_from_slice(callee_hash.as_bytes());
                out.push(0);
                out.extend_from_slice(&(args.len() as u32).to_le_bytes());
                for &a in args {
                    out.extend_from_slice(&(a as u32).to_le_bytes());
                }
            }
            ScalarCallStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                out.push(0x06);
                out.extend_from_slice(&(*cond as u32).to_le_bytes());
                encode_stmt(then_body, out);
                encode_stmt(else_body, out);
            }
            ScalarCallStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                out.push(0x07);
                out.extend_from_slice(&(*count_slot as u32).to_le_bytes());
                out.extend_from_slice(&(*iter_slot as u32).to_le_bytes());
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
    slots: BTreeMap<String, usize>,
    next_slot: usize,
    callees: Vec<ResolvedCallee>,
    callee_by_raw_hash: BTreeMap<String, usize>,
}

impl<'a> Parser<'a> {
    fn new(source: &str, registry: &'a CalleeRegistry) -> Self {
        let mut lines = Vec::new();
        for (idx, raw) in source.lines().enumerate() {
            let stripped = strip_line_comment(raw).trim();
            if !stripped.is_empty() {
                lines.push((idx + 1, stripped.to_string()));
            }
        }
        Self {
            lines,
            pos: 0,
            registry,
            slots: BTreeMap::new(),
            next_slot: 4, // slots 0..3 reserved for System V args (rdi, rsi, rdx, rcx)
            callees: Vec::new(),
            callee_by_raw_hash: BTreeMap::new(),
        }
    }

    fn alloc_temp_slot(&mut self) -> usize {
        let s = self.next_slot;
        self.next_slot += 1;
        s
    }

    fn get_or_alloc_var(&mut self, name: &str) -> Result<usize, CallError> {
        let key = validate_var_name(name)?;
        if let Some(&s) = self.slots.get(&key) {
            return Ok(s);
        }
        let s = self.next_slot;
        self.next_slot += 1;
        self.slots.insert(key, s);
        Ok(s)
    }

    fn lookup_var(&self, name: &str, line_no: usize) -> Result<usize, CallError> {
        let key = validate_var_name(name)?;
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
        if let Some(&idx) = self.callee_by_raw_hash.get(&rec.raw_text_blake3) {
            return Ok((idx, rec.raw_text_blake3.clone()));
        }
        let idx = self.callees.len();
        self.callees.push(ResolvedCallee::from_record(idx, rec));
        self.callee_by_raw_hash
            .insert(rec.raw_text_blake3.clone(), idx);
        Ok((idx, rec.raw_text_blake3.clone()))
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
                self.pos += 1;
            } else {
                break;
            }
        }

        let (line_no, header) = self
            .lines
            .get(self.pos)
            .cloned()
            .ok_or_else(|| CallError::new("E_CALL_PARSE", "empty .nssa source"))?;
        self.pos += 1;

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
        let fn_name = rest[..open_paren].trim().to_string();
        if fn_name.is_empty() {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: empty function name"),
            ));
        }
        let after_paren = rest[close_paren + 1..].trim();
        if !after_paren.ends_with('{') {
            return Err(CallError::new(
                "E_CALL_PARSE",
                format!("line {line_no}: function header must end with `{{`"),
            ));
        }

        let params_str = rest[open_paren + 1..close_paren].trim();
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
                params.push(ParamDesc {
                    name: vname,
                    kind,
                    slot: slot_idx,
                });
            }
        }

        let (stmts, ret_opt) = self.parse_block(true)?;
        let ret_slot = ret_opt.ok_or_else(|| {
            CallError::new("E_CALL_PARSE", "function body missing `ret <operand>`")
        })?;

        let num_slots = self.next_slot.max(4);
        let raw_frame = num_slots * 8;
        let frame_bytes = (raw_frame + 15) & !15;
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
            .map(|c| c.depth + 1)
            .max()
            .unwrap_or(1);
        let canonical_ssa_blake3 = compute_canonical_prog_blake3(&prog, &self.callees, &entry_pre);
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
    ) -> Result<(Vec<ScalarCallStmt>, Option<usize>), CallError> {
        let mut stmts = Vec::new();
        let mut yield_or_ret: Option<usize> = None;

        while self.pos < self.lines.len() {
            let (line_no, line) = self.lines[self.pos].clone();
            self.pos += 1;

            if line == "}" {
                return Ok((stmts, yield_or_ret));
            }
            if line.starts_with("} else") {
                self.pos -= 1;
                return Ok((stmts, yield_or_ret));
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
                let stmt = self.parse_if_stmt(rest, line_no, None, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }

            if let Some(rest) = line.strip_prefix("for ") {
                let stmt = self.parse_for_stmt(rest, line_no, &mut stmts)?;
                stmts.push(stmt);
                continue;
            }

            let assign_line = line.strip_prefix("set ").unwrap_or(&line);
            if let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') {
                let lhs = lhs_raw.trim();
                let rhs = rhs_raw.trim();
                self.parse_assignment(lhs, rhs, line_no, &mut stmts)?;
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
    ) -> Result<(), CallError> {
        if let Some(rest) = rhs.strip_prefix("if ") {
            let dst = self.get_or_alloc_var(lhs)?;
            let stmt = self.parse_if_stmt(rest, line_no, Some(dst), stmts)?;
            stmts.push(stmt);
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("iterate ") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_iterate_stmt(rest, line_no, dst, stmts)?;
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("call ") {
            let stmt = self.parse_call_rhs(lhs, rest.trim(), line_no, stmts)?;
            stmts.push(stmt);
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("buf.load.") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_buf_load(dst, rest, line_no, stmts)?;
            return Ok(());
        }

        if let Some(rest) = rhs.strip_prefix("i64.") {
            let dst = self.get_or_alloc_var(lhs)?;
            self.parse_i64_binop(dst, rest, line_no, stmts)?;
            return Ok(());
        }

        if let Some(imm_str) = rhs.strip_prefix("const ") {
            let imm = parse_u64_imm(imm_str.trim(), line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::SetConst { dst, imm });
            return Ok(());
        }

        if let Some(src_str) = rhs.strip_prefix("copy ") {
            let src = self.lookup_var(src_str.trim(), line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::Copy { dst, src });
            return Ok(());
        }

        if rhs.starts_with('%') {
            let src = self.lookup_var(rhs, line_no)?;
            let dst = self.get_or_alloc_var(lhs)?;
            stmts.push(ScalarCallStmt::Copy { dst, src });
            return Ok(());
        }

        let imm = parse_u64_imm(rhs, line_no)?;
        let dst = self.get_or_alloc_var(lhs)?;
        stmts.push(ScalarCallStmt::SetConst { dst, imm });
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
        let target = call_expr[..open].trim();
        let hash_selector = if let Some((_, h)) = target.split_once('#') {
            h.trim()
        } else {
            return Err(CallError::new(
                "E_CALL_UNKNOWN_HASH",
                format!(
                    "line {line_no}: call target `{target}` missing mandatory `#<blake3>` hash binding"
                ),
            ));
        };

        let args_str = call_expr[open + 1..close].trim();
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

        let (callee_idx, callee_hash) = self.resolve_callee_entry(hash_selector, arg_slots.len())?;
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
    ) -> Result<ScalarCallStmt, CallError> {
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
        let (mut then_stmts, then_yield) = self.parse_block(false)?;
        if let Some(dst) = yield_dst {
            let y = then_yield.ok_or_else(|| {
                CallError::new(
                    "E_CALL_PARSE",
                    format!("line {line_no}: value-producing `if` missing `yield` in then-branch"),
                )
            })?;
            then_stmts.push(ScalarCallStmt::Copy { dst, src: y });
        }

        let else_body = if let Some((_, next_line)) = self.lines.get(self.pos) {
            if next_line == "} else {" {
                self.pos += 1;
                let (mut else_stmts, else_yield) = self.parse_block(false)?;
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
                }
                ScalarCallStmt::seq_balanced(else_stmts)
            } else {
                if yield_dst.is_some() {
                    return Err(CallError::new(
                        "E_CALL_PARSE",
                        format!("line {line_no}: value-producing `if` requires `}} else {{`"),
                    ));
                }
                ScalarCallStmt::Nop
            }
        } else {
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
    ) -> Result<ScalarCallStmt, CallError> {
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
        let iter_slot = self.get_or_alloc_var(iter_raw.trim())?;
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
        let (body_stmts, _) = self.parse_block(false)?;
        Ok(ScalarCallStmt::ForLoop {
            count_slot,
            iter_slot,
            body: Box::new(ScalarCallStmt::seq_balanced(body_stmts)),
        })
    }

    fn parse_iterate_stmt(
        &mut self,
        rest: &str,
        line_no: usize,
        dst: usize,
        outer_stmts: &mut Vec<ScalarCallStmt>,
    ) -> Result<(), CallError> {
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
        let count_tok = header[..open].trim();
        let inner = header[open + 1..close].trim();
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
        let iter_slot = self.get_or_alloc_var(iter_raw.trim())?;
        let acc_slot = self.get_or_alloc_var(acc_raw.trim())?;

        let count_slot = self.alloc_temp_slot();
        outer_stmts.push(ScalarCallStmt::Copy {
            dst: count_slot,
            src: count_slot_raw,
        });
        outer_stmts.push(ScalarCallStmt::Copy {
            dst: acc_slot,
            src: init_slot,
        });

        let (mut body_stmts, body_yield) = self.parse_block(false)?;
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

/// Parse a Noble SSA-with-`call` function and resolve every `call` site strictly by BLAKE3 hash.
pub fn parse_nssa_call_fn(
    source: &str,
    registry: &CalleeRegistry,
) -> Result<ParsedScalarCallFn, CallError> {
    let mut p = Parser::new(source, registry);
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
                    sum += u128::from(b) << 8;
                } else {
                    sum += u128::from(b);
                }
            }
            for _ in 0..3 {
                sum = (sum & 0xFFFF) + (sum >> 16);
            }
            Ok(((sum as u64) & 0xFFFF) ^ 0xFFFF)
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
            let mut hits = Vec::new();
            for i in 0..n {
                if mem[input + i] == 0x0A {
                    hits.push(i as u64);
                    if hits.len() == max_off {
                        break;
                    }
                }
            }
            for (slot, off) in hits.iter().enumerate() {
                let dst = out_base + slot * 8;
                if dst + 8 > mem.len() {
                    return Err(CallError::new(
                        "E_CALL_OOB_MEM",
                        format!("resp_index_lf_avx512 output [{dst}, +8) out of bounds"),
                    ));
                }
                mem[dst..dst + 8].copy_from_slice(&off.to_le_bytes());
            }
            Ok(hits.len() as u64)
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
            if callee.raw_text_blake3 != *callee_hash {
                return Err(CallError::new(
                    "E_CALL_CALLEE_HASH_MISMATCH",
                    format!(
                        "call site hash `{callee_hash}` != linked callee hash `{}`",
                        callee.raw_text_blake3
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
    fn builtin_registry_has_all_four_proved_kernels_with_exact_hashes() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        assert_eq!(reg.all().len(), 4);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::Fnv1aHashU8).text_bytes.len(), 47);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::BytesEqAvx512).text_bytes.len(), 134);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::Rfc1071CksumU8).text_bytes.len(), 215);
        assert_eq!(reg.get_builtin(BuiltinCalleeKind::RespIndexLfAvx512).text_bytes.len(), 191);
        for rec in reg.all() {
            CalleeRegistry::verify_record_integrity(rec).expect("integrity ok");
        }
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
}
