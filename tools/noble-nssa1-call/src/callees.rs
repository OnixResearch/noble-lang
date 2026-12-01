#![forbid(unsafe_code)]
//! Content-addressed Unison-style BLAKE3 `CalleeRegistry` for separately certified Noble kernels.
//!
//! Populated by default with the 4 already-proved standalone PIC x86_64/AVX-512 Noble kernels:
//! - `fnv1a_hash_u8` (`47 B`, `X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines`)
//! - `bytes_eq_avx512` (`134 B`, `X86_64MemEqSem.bytes_eq_avx512_unbounded_refines`)
//! - `rfc1071_cksum_u8` (`215 B`, `X86_64CksumSem.rfc1071_cksum_u8_unbounded_refines`)
//! - `resp_index_lf_avx512` (`191 B`, `X86_64RespIndexSem.resp_index_lf_avx512_unbounded_refines`)
//!
//! Every `call` site resolves its target strictly by BLAKE3 hash (full 64-hex or unique prefix
//! `>= 8` hex chars). Unknown hashes, ambiguous prefixes, arity mismatches, and tampered callee
//! `.text` bytes are rejected fail-closed (`E_CALL_UNKNOWN_HASH`, `E_CALL_AMBIGUOUS_HASH`,
//! `E_CALL_ARITY_MISMATCH`, `E_CALL_CALLEE_HASH_MISMATCH`).

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::error::{
    bytes_to_hex, hash_pcc_ssa_source, hash_pcc_text_bytes, hex_to_bytes, CallError,
};

/// Built-in formally proved leaf kernel identities.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BuiltinCalleeKind {
    Fnv1aHashU8,
    BytesEqAvx512,
    Rfc1071CksumU8,
    RespIndexLfAvx512,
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
    pub kind: BuiltinCalleeKind,
    pub canonical_name: String,
    /// Canonical BLAKE3 identity of the callee's Noble SSA function (`noble-pcc-ssa/v1`).
    pub ssa_blake3: String,
    /// Raw BLAKE3 of `text_bytes` (matching `X86_64CallLinkSem.*Contract` default `fnHash`).
    pub raw_text_blake3: String,
    /// Exported Lean `CalleeContract` constructor in `X86_64CallLinkSem`.
    pub lean_contract_ident: String,
    /// Exported Lean proof theorem name for this leaf kernel.
    pub lean_theorem: String,
    /// Canonical `.nssa` source for this leaf kernel.
    pub canonical_ssa_source: String,
    /// Exact standalone PIC x86_64 machine bytes.
    pub text_bytes: Vec<u8>,
    /// Lowercase hex encoding of `text_bytes`.
    pub text_hex: String,
    /// Domain-separated BLAKE3 (`noble-pcc-text/v1`) of `text_bytes`.
    pub text_blake3: String,
    /// Exact System V AMD64 argument count (`<= 4`: `rdi, rsi, rdx, rcx`).
    pub arity: usize,
    /// Static stack usage in bytes (`0` for register-only leaf kernels).
    pub static_stack_bytes: usize,
    /// Exported memory effect contract.
    pub memory_effect: CalleeMemoryEffect,
    /// Human-readable precondition summary matching Lean `CalleeContract.precond`.
    pub precond_summary: String,
}

/// Exact canonical `.nssa` source for `fnv1a_hash_u8` (from `hw55a-fnv1a-fuzz-receipt.json`).
pub const FNV1A_CANONICAL_SSA: &str = "fn fnv1a_hash_u8(buf.u8 %input, %n: i64) -> i64 {\n  %h_fin = iterate %n (%i, %h = 0xcbf29ce484222325) {\n    %b = buf.load.u8 %input, %i\n    %x = i64.xor %h, %b\n    %m = i64.mul %x, 0x100000001b3\n    yield %m\n  }\n  ret %h_fin\n}";

/// Exact canonical `.nssa` source for `bytes_eq_avx512` (from `hw55c-memeq-fuzz-receipt.json`).
pub const BYTES_EQ_CANONICAL_SSA: &str = "fn noble_bytes_eq_avx512(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {\n  %eq = iterate %n (%i, %acc = 1) {\n    %ba = buf.load.u8 %a, %i\n    %bb = buf.load.u8 %b, %i\n    %same = i64.eq %ba, %bb\n    %next = i64.and %acc, %same\n    yield %next\n  }\n  ret %eq\n}";

/// Exact canonical `.nssa` source for `rfc1071_cksum_u8` (matching `X86_64CksumSem.rfc1071NobleProg`).
pub const RFC1071_CKSUM_CANONICAL_SSA: &str = "fn rfc1071_cksum_u8(buf.u8 %data, %n: i64, %init_sum: i64) -> i64 {\n  %raw = iterate %n (%i, %acc = 0) {\n    %b = buf.load.u8 %data, %i\n    %odd = i64.and %i, 1\n    %hi = i64.shl %b, 8\n    %term = if %odd { yield %b } else { yield %hi }\n    %next = i64.add %acc, %term\n    yield %next\n  }\n  %s0 = i64.add %raw, %init_sum\n  %lo1 = i64.and %s0, 65535\n  %hi1 = i64.shr %s0, 16\n  %s1 = i64.add %lo1, %hi1\n  %lo2 = i64.and %s1, 65535\n  %hi2 = i64.shr %s1, 16\n  %s2 = i64.add %lo2, %hi2\n  %lo3 = i64.and %s2, 65535\n  %hi3 = i64.shr %s2, 16\n  %s3 = i64.add %lo3, %hi3\n  %res = i64.xor %s3, 65535\n  ret %res\n}";

/// Exact canonical `.nssa` source for `resp_index_lf_avx512` (matching `X86_64RespIndexSem.respIndexLfProg`).
pub const RESP_INDEX_LF_CANONICAL_SSA: &str = "fn resp_index_lf_avx512(buf.u8 %input, buf %out_offsets, %n: i64, %max_offsets: i64) -> i64 {\n  %cnt = iterate %n (%i, %acc = 0) {\n    %b = buf.load.u8 %input, %i\n    %is_lf = i64.eq %b, 10\n    %has_room = i64.lt %acc, %max_offsets\n    %take = i64.and %is_lf, %has_room\n    %next = if %take {\n      buf.store %out_offsets, %acc, %i\n      %inc = i64.add %acc, 1\n      yield %inc\n    } else {\n      yield %acc\n    }\n    yield %next\n  }\n  ret %cnt\n}";

/// Exact 47-byte standalone PIC `fnv1a_hash_u8` machine code (`X86_64Fnv1aSem.fnv1aHashU8Bytes`).
pub const FNV1A_TEXT_HEX: &str = "48b825232284e49cf2cb4885f67e1f49b8b30100000001000031c90fb6140f4831d0490fafc048ffc14839f172edc3";

/// Exact 134-byte standalone PIC `bytes_eq_avx512` machine code (`X86_64MemEqSem.bytesEqAvx512Bytes`).
pub const BYTES_EQ_TEXT_HEX: &str = "4885d27e754531c04989d24983e2c0742862b17f486f040762b17f486f0c0662f17d4874c9c461fb93c94983f9ff75504983c0404d39d072d84989d24d29c2743649c7c1ffffffffb9400000004c29d149d3e9c4c1fb92d162b17fca6f040762b17fca6f0c0662f17d4874c9c461fb93c94983f9ff7509c5f877b801000000c3c5f87731c0c3";

/// Exact 215-byte standalone PIC `rfc1071_cksum_u8` machine code (`X86_64CksumSem.rfc1071CksumBytes`).
pub const RFC1071_CKSUM_TEXT_HEX: &str = "31c04531c04989f14983e1e04d39c873204a0304074a134407084a134407104a134407184883d0004983c0204d39c872e04989f14983e1f84d39c873114a0304074883d0004983c0084d39c872ef4989f14983e1fe4d39c87315420fb70c074801c84883d0004983c0024d39c872eb4939f0730c420fb60c074801c84883d0004889c148c1e92001c883d00089c1c1e91025ffff000001c889c1c1e91025ffff000001c889c1c1e908c1e00809c825ffff00004801d04889c148c1e91025ffff00004801c889c1c1e91025ffff000001c835ffff0000c3";

/// Exact 191-byte standalone PIC `resp_index_lf_avx512` machine code (`X86_64RespIndexSem.respIndexLfAvx512Bytes`).
pub const RESP_INDEX_LF_TEXT_HEX: &str = "31c04885d20f8eb30000004885c90f8eaa00000041b80a00000062d27d487ac04531c94989d04983e0c0743b62b17f486f0c0f62f1754874c8c461fb93d14d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87464c4c2a8f3ca75e54983c1404d39c172c54989d04d29c8744c49c7c2ffffffff41bb400000004d29c3c442a3f7d2c4c1fb92d262b17fca6f0c0f62f1754a74c8c461fb93d14d85d2741bf34d0fbcda4d01cb4c891cc648ffc04839c87407c4c2a8f3ca75e5c5f877c3";

/// Content-addressed BLAKE3 callee store (`refinement_store` view for `NSSA-1`).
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
            kind,
            canonical_name: canonical_name.to_string(),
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

    /// Return all registered callees in deterministic order.
    pub fn all(&self) -> &[CalleeRecord] {
        &self.records
    }

    /// Fetch a built-in callee by kind.
    pub fn get_builtin(&self, kind: BuiltinCalleeKind) -> &CalleeRecord {
        self.records
            .iter()
            .find(|r| r.kind == kind)
            .expect("builtin callee present in registry")
    }

    /// Mutable access to a record for fail-closed tamper testing (e.g. mutating a callee byte
    /// after registration so resolution catches `E_CALL_CALLEE_HASH_MISMATCH`).
    pub fn record_mut(&mut self, kind: BuiltinCalleeKind) -> Option<&mut CalleeRecord> {
        self.records.iter_mut().find(|r| r.kind == kind)
    }

    /// Verify a callee record's `.text` bytes still match its cryptographic `text_blake3`
    /// commitment (fail-closed `E_CALL_CALLEE_HASH_MISMATCH`).
    pub fn verify_record_integrity(rec: &CalleeRecord) -> Result<(), CallError> {
        let actual_text_blake3 = hash_pcc_text_bytes(&rec.text_bytes);
        if actual_text_blake3 != rec.text_blake3 {
            return Err(CallError::new(
                "E_CALL_CALLEE_HASH_MISMATCH",
                format!(
                    "callee `{}` (#{}) `.text` BLAKE3 mismatch: expected {}, got {}",
                    rec.canonical_name,
                    &rec.ssa_blake3[..12],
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
    ///
    /// Note: The human label before `#` (`@fnv1a_hash_u8#<hash>`) is advisory metadata only;
    /// binding is strictly by cryptographic BLAKE3 hash (Unison-style content addressing).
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
                    &rec.ssa_blake3[..12],
                    rec.arity,
                    expected_arity
                ),
            ));
        }

        Ok(rec)
    }
}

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
                        "fnv1a_hash_u8 read [{base}, +{}) out of bounds ({})",
                        n,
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
                        "bytes_eq_avx512 read a=[{a}, +{}) out of bounds ({})",
                        n,
                        mem.len()
                    ),
                )
            })?;
            let sb = mem.get(b..b.saturating_add(n)).ok_or_else(|| {
                CallError::new(
                    "E_CALL_OOB_MEM",
                    format!(
                        "bytes_eq_avx512 read b=[{b}, +{}) out of bounds ({})",
                        n,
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
                        "rfc1071_cksum_u8 read [{base}, +{}) out of bounds ({})",
                        n,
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
