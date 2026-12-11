#![forbid(unsafe_code)]
//! Minimal zero-codegen metadata resolver for the 7 canonical built-in proved leaf kernels.
//!
//! Carries ONLY content-addressed hash selectors, arity, and static stack bounds needed by the
//! deterministic `.nssa` parser — ZERO machine bytes, ZERO Lean names, ZERO codegen.

use crate::ast::{
    AstError, Blake3Hex, BuiltinCalleeKind, CalleeLookup, ResolvedBuiltinCallee, ResolvedSwTarget,
};

struct BuiltinLeafMeta {
    kind: BuiltinCalleeKind,
    canonical_name: &'static str,
    arity: usize,
    static_stack_bytes: usize,
    ssa_blake3: &'static str,
    raw_text_blake3: &'static str,
    text_blake3: &'static str,
}

const BUILTIN_LEAVES: &[BuiltinLeafMeta] = &[
    BuiltinLeafMeta {
        kind: BuiltinCalleeKind::Fnv1aHashU8,
        canonical_name: "fnv1a_hash_u8",
        arity: 2,
        static_stack_bytes: 0,
        ssa_blake3: "8e0f023e72f46726fd3e153f74f383f6980c586b5ecddbaaa8544639d65de2fe",
        raw_text_blake3: "4aff7e77c88a4e9775a1dee5b0f42f2211a6bebdbf502f668df13ca25c708858",
        text_blake3: "7fbc66de9f69a261873c796289b198d13065a7e016d93b4c8f556eb6792ddf43",
    },
    BuiltinLeafMeta {
        kind: BuiltinCalleeKind::BytesEqAvx512,
        canonical_name: "bytes_eq_avx512",
        arity: 3,
        static_stack_bytes: 0,
        ssa_blake3: "b5048a4b7185e806de500d9d063831b38520c495114d5f4e056c3fa243befd7d",
        raw_text_blake3: "1686a304de07f40a0ec2e736d7f3aeb2642c7791875d5e1671c5d4d89e23f8f8",
        text_blake3: "a23d4a786ad006b36f0a10b8927b3c52da07de4f93e41f075e8abdb592ac8d6f",
    },
    BuiltinLeafMeta {
        kind: BuiltinCalleeKind::Rfc1071CksumU8,
        canonical_name: "rfc1071_cksum_u8",
        arity: 3,
        static_stack_bytes: 0,
        ssa_blake3: "765be172e566484bb9d833e10a2145e70d2aa4ff32e9375d2e78b7dc397660e0",
        raw_text_blake3: "19d7c52c719b4bbbb35eff4f45f5c3dd0becddec8ef57a212317e7df048f63d6",
        text_blake3: "944bc483b348e19cf23ce823e79ac3124cb1368c4ee6a11c62a69d66e168c0ca",
    },
    BuiltinLeafMeta {
        kind: BuiltinCalleeKind::RespIndexLfAvx512,
        canonical_name: "resp_index_lf_avx512",
        arity: 4,
        static_stack_bytes: 0,
        ssa_blake3: "d2272207ce5b36c5343b5dfcdb82451a9225331ba395bbca994167bfa84be8f3",
        raw_text_blake3: "1d823bea0ade3006df3d14677a16b532aabc415bcf5746f5aea131cf417a1320",
        text_blake3: "b9121db447ad32af9bcc1e9270ea30e7ebb9cb223795439cbe85b2a77c0cc920",
    },
    BuiltinLeafMeta {
        kind: BuiltinCalleeKind::K1BaseScalar,
        canonical_name: "k1_base_scalar",
        arity: 3,
        static_stack_bytes: 8,
        ssa_blake3: "2879d2a9f1b876118e661d72c44e69248b4b1df61739db4ca234c081d545de44",
        raw_text_blake3: "8eb47303e105588033c27a895935d521a8083c89d9144cf978c52a6eaf5ed178",
        text_blake3: "13fef928a060ab35cd1059bef22b5f1a9f28797933fd25ce4174be56d0d15732",
    },
    BuiltinLeafMeta {
        kind: BuiltinCalleeKind::K1FastBitmask,
        canonical_name: "k1_fast_bitmask",
        arity: 3,
        static_stack_bytes: 0,
        ssa_blake3: "82741841a277a911c5b6962acf9bac9ed4a1b50f1c0f6a089064d2279d1a1f2c",
        raw_text_blake3: "c4173211c0c276f9de62966e8b74fe1c5ad23a4aed9466dbf1a9728850543a50",
        text_blake3: "698acaec29274807fe09f11da41f10cb57214497451811715a068e4ed72e9ce7",
    },
    BuiltinLeafMeta {
        kind: BuiltinCalleeKind::K1Avx2Lut,
        canonical_name: "k1_avx2_lut",
        arity: 3,
        static_stack_bytes: 0,
        ssa_blake3: "80616f9b2cd540fd0fddf6177104cc887bad797f0a7a9d3a550f37c47f52ac23",
        raw_text_blake3: "679bf300c16de684fec0af4e39823668b6b264f2422dec880bc37b3552680d50",
        text_blake3: "81d1d6424771f671978913ee7ff012ca859d96cd809ade280bb2d92699fb8f56",
    },
];

/// Zero-codegen `CalleeLookup` implementation pre-populated with the 7 canonical built-in
/// proved leaf kernels (`call @name#<hash>(...)`). Rejects all `call_sw` selectors fail-closed.
#[derive(Clone, Copy, Debug, Default)]
pub struct BuiltinCalleeResolver;

impl BuiltinCalleeResolver {
    pub const fn with_builtin_proved_kernels() -> Self {
        Self
    }
}

impl CalleeLookup for BuiltinCalleeResolver {
    fn resolve_builtin(
        &self,
        hash_selector: &str,
        expected_arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        let q = hash_selector.trim().to_ascii_lowercase();
        if q.len() < 8 || q.len() > 64 || !q.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(AstError::new(
                "E_CALL_UNKNOWN_HASH",
                format!(
                    "invalid callee BLAKE3 hash selector `{hash_selector}` (expected 8..=64 hex chars)"
                ),
            ));
        }
        let matches: Vec<&BuiltinLeafMeta> = BUILTIN_LEAVES
            .iter()
            .filter(|m| {
                m.ssa_blake3.starts_with(&q)
                    || m.raw_text_blake3.starts_with(&q)
                    || m.text_blake3.starts_with(&q)
            })
            .collect();
        if matches.is_empty() {
            return Err(AstError::new(
                "E_CALL_UNKNOWN_HASH",
                format!("no certified built-in callee matches BLAKE3 hash `{hash_selector}`"),
            ));
        }
        if matches.len() > 1 {
            return Err(AstError::new(
                "E_CALL_AMBIGUOUS_HASH",
                format!(
                    "ambiguous built-in callee BLAKE3 prefix `{hash_selector}` matched {} records",
                    matches.len()
                ),
            ));
        }
        let rec = matches[0];
        if rec.arity != expected_arity {
            return Err(AstError::new(
                "E_CALL_ARITY_MISMATCH",
                format!(
                    "built-in callee `{}` expects {} args, got {}",
                    rec.canonical_name, rec.arity, expected_arity
                ),
            ));
        }
        Ok(ResolvedBuiltinCallee {
            callee_idx,
            builtin_kind: rec.kind,
            canonical_name: rec.canonical_name.to_string(),
            arity: rec.arity,
            static_stack_bytes: rec.static_stack_bytes,
            ssa_blake3: Blake3Hex::parse(rec.ssa_blake3)?,
            raw_text_blake3: Blake3Hex::parse(rec.raw_text_blake3)?,
        })
    }

    fn resolve_sw(
        &self,
        hash_selector: &str,
        _arity: usize,
        _callee_idx: usize,
    ) -> Result<ResolvedSwTarget, AstError> {
        Err(AstError::new(
            "E_SW_CALLEE_UNKNOWN_HASH",
            format!("no StoreWorld callee resolver configured for `#{hash_selector}`"),
        ))
    }
}
