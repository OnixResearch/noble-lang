#![forbid(unsafe_code)]
use crate::ast::{
    ensure, AstError, Blake3Hex, BuiltinCalleeKind as K, CalleeLookup, ResolvedBuiltinCallee,
};
use alloc::{format, string::ToString};
const BUILTIN_LEAVES: &[(K, &str, usize, usize, [&str; 3])] = &[
    (
        K::Fnv1aHashU8,
        "fnv1a_hash_u8",
        2,
        0,
        [
            "8e0f023e72f46726fd3e153f74f383f6980c586b5ecddbaaa8544639d65de2fe",
            "4aff7e77c88a4e9775a1dee5b0f42f2211a6bebdbf502f668df13ca25c708858",
            "7fbc66de9f69a261873c796289b198d13065a7e016d93b4c8f556eb6792ddf43",
        ],
    ),
    (
        K::BytesEqAvx512,
        "bytes_eq_avx512",
        3,
        0,
        [
            "b5048a4b7185e806de500d9d063831b38520c495114d5f4e056c3fa243befd7d",
            "1686a304de07f40a0ec2e736d7f3aeb2642c7791875d5e1671c5d4d89e23f8f8",
            "a23d4a786ad006b36f0a10b8927b3c52da07de4f93e41f075e8abdb592ac8d6f",
        ],
    ),
    (
        K::Rfc1071CksumU8,
        "rfc1071_cksum_u8",
        3,
        0,
        [
            "765be172e566484bb9d833e10a2145e70d2aa4ff32e9375d2e78b7dc397660e0",
            "19d7c52c719b4bbbb35eff4f45f5c3dd0becddec8ef57a212317e7df048f63d6",
            "944bc483b348e19cf23ce823e79ac3124cb1368c4ee6a11c62a69d66e168c0ca",
        ],
    ),
    (
        K::RespIndexLfAvx512,
        "resp_index_lf_avx512",
        4,
        0,
        [
            "d2272207ce5b36c5343b5dfcdb82451a9225331ba395bbca994167bfa84be8f3",
            "1d823bea0ade3006df3d14677a16b532aabc415bcf5746f5aea131cf417a1320",
            "b9121db447ad32af9bcc1e9270ea30e7ebb9cb223795439cbe85b2a77c0cc920",
        ],
    ),
    (
        K::K1BaseScalar,
        "k1_base_scalar",
        3,
        8,
        [
            "2879d2a9f1b876118e661d72c44e69248b4b1df61739db4ca234c081d545de44",
            "8eb47303e105588033c27a895935d521a8083c89d9144cf978c52a6eaf5ed178",
            "13fef928a060ab35cd1059bef22b5f1a9f28797933fd25ce4174be56d0d15732",
        ],
    ),
    (
        K::K1FastBitmask,
        "k1_fast_bitmask",
        3,
        0,
        [
            "82741841a277a911c5b6962acf9bac9ed4a1b50f1c0f6a089064d2279d1a1f2c",
            "c4173211c0c276f9de62966e8b74fe1c5ad23a4aed9466dbf1a9728850543a50",
            "698acaec29274807fe09f11da41f10cb57214497451811715a068e4ed72e9ce7",
        ],
    ),
    (
        K::K1Avx2Lut,
        "k1_avx2_lut",
        3,
        0,
        [
            "80616f9b2cd540fd0fddf6177104cc887bad797f0a7a9d3a550f37c47f52ac23",
            "679bf300c16de684fec0af4e39823668b6b264f2422dec880bc37b3552680d50",
            "81d1d6424771f671978913ee7ff012ca859d96cd809ade280bb2d92699fb8f56",
        ],
    ),
];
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
        sel: &str,
        expected_arity: usize,
        callee_idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        let q = sel.trim().to_ascii_lowercase();
        ensure!(
            (8..=64).contains(&q.len()) && q.bytes().all(|b| b.is_ascii_hexdigit()),
            AstError::new(
                "E_CALL_UNKNOWN_HASH",
                format!("invalid callee hash `{sel}`")
            )
        );
        let mut it = BUILTIN_LEAVES
            .iter()
            .filter(|m| m.4.iter().any(|h| h.starts_with(&q)));
        let &(builtin_kind, name, arity, static_stack_bytes, [ssa, raw, _]) =
            it.next().ok_or_else(|| {
                AstError::new("E_CALL_UNKNOWN_HASH", format!("unknown built-in `{sel}`"))
            })?;
        ensure!(
            it.next().is_none(),
            AstError::new(
                "E_CALL_AMBIGUOUS_HASH",
                format!("ambiguous built-in prefix `{sel}`")
            )
        );
        ensure!(
            arity == expected_arity,
            AstError::new(
                "E_CALL_ARITY_MISMATCH",
                format!("`{name}` expects {arity} args, got {expected_arity}")
            )
        );
        Ok(ResolvedBuiltinCallee {
            callee_idx,
            builtin_kind,
            canonical_name: name.to_string(),
            arity,
            static_stack_bytes,
            ssa_blake3: Blake3Hex::parse(ssa)?,
            raw_text_blake3: Blake3Hex::parse(raw)?,
        })
    }
}
