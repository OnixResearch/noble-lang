#![forbid(unsafe_code)]
//! NobleSQLite Verified Native Kernels & Reference Specifications (`noble-sqlite-kernels`).
//!
//! Provides:
//! - Pure Rust reference specifications for all 4 SQLite hot-path kernels (9-byte big-endian
//!   varint codec, sorted B-tree lower-bound binary search, WAL cumulative checksum, and
//!   columnar `WHERE lo <= x <= hi` `(count, sum)` filter-aggregate).
//! - Position-independent x86-64 / AVX-512F machine-code emitters (`avx512_sql`).
//! - Canonical `.nssa` parse & `noble-lower` compilation helpers for `kernels/sqlite/*.nssa`.

pub mod avx512_sql;

use std::path::Path;

use noble_lower::nssa_fast_codegen::{compile_store_world_ssa_fast, FastCompiledArtifact};
use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::{parse_store_world_ssa, StoreWorldSsaProgram};

pub use avx512_sql::{
    emit_all_sql_kernels, emit_sql_btree_bsearch_x86, emit_sql_filter_sum_avx512,
    emit_sql_varint_batch_x86, emit_sql_wal_checksum_x86, EmittedSqlKernel, SqlEmitError,
    SqlKernelIsa, SQL_BTREE_BSEARCH_X86_BLAKE3, SQL_BTREE_BSEARCH_X86_LEN,
    SQL_FILTER_SUM_AVX512_BLAKE3, SQL_FILTER_SUM_AVX512_LEN, SQL_VARINT_BATCH_X86_BLAKE3,
    SQL_VARINT_BATCH_X86_LEN, SQL_WAL_CHECKSUM_X86_BLAKE3, SQL_WAL_CHECKSUM_X86_LEN,
};

/// Canonical relative paths of all 4 `.nssa` SQLite kernels in the repository.
pub const SQLITE_NSSA_KERNEL_PATHS: [&str; 4] = [
    "kernels/sqlite/sql_varint_decode.nssa",
    "kernels/sqlite/sql_btree_search.nssa",
    "kernels/sqlite/sql_wal_checksum.nssa",
    "kernels/sqlite/sql_filter_agg.nssa",
];

/// SQLite3 WAL header magic for little-endian checksums.
pub const SQLITE_WAL_MAGIC_LE: u32 = 0x377f_0682;

/// SQLite3 WAL header magic for big-endian checksums.
pub const SQLITE_WAL_MAGIC_BE: u32 = 0x377f_0683;

/// Encode a `u64` into the exact SQLite3 1..=9-byte big-endian varint representation.
pub fn ref_varint_encode(val: u64) -> Vec<u8> {
    if val <= 0x7F {
        return vec![val as u8];
    }
    if val >= (1u64 << 56) {
        let mut out = [0u8; 9];
        out[8] = (val & 0xFF) as u8;
        let mut v = val >> 8;
        let mut i = 8usize;
        while i > 0 {
            i -= 1;
            out[i] = ((v & 0x7F) as u8) | 0x80;
            v >>= 7;
        }
        return out.to_vec();
    }
    let mut rev = Vec::with_capacity(8);
    let mut v = val;
    rev.push((v & 0x7F) as u8);
    v >>= 7;
    while v > 0 {
        rev.push(((v & 0x7F) as u8) | 0x80);
        v >>= 7;
    }
    rev.reverse();
    rev
}

/// Decode a single SQLite3 1..=9-byte big-endian varint from `src`.
/// Returns `Some((value, bytes_consumed))` on success, or `None` on empty/truncated input.
pub fn ref_varint_decode_one(src: &[u8]) -> Option<(u64, usize)> {
    let mut val: u64 = 0;
    for k in 0..8usize {
        let &b = src.get(k)?;
        val = (val << 7) | u64::from(b & 0x7F);
        if (b & 0x80) == 0 {
            return Some((val, k + 1));
        }
    }
    let &b8 = src.get(8)?;
    val = (val << 8) | u64::from(b8);
    Some((val, 9))
}

/// Reference batch SQLite3 varint decoder matching `sql_varint_batch_x86`.
pub fn ref_varint_decode_batch(src: &[u8], max_vals: usize) -> Vec<u64> {
    let mut out = Vec::new();
    let mut off = 0usize;
    while out.len() < max_vals && off < src.len() {
        let Some((val, consumed)) = ref_varint_decode_one(&src[off..]) else {
            break;
        };
        out.push(val);
        off += consumed;
    }
    out
}

/// Reference sorted `i64` B-tree lower-bound binary search matching `sql_btree_bsearch_x86`.
/// Returns `pos as i64` if `keys[pos] == target`, else `-(insert_pos as i64 + 1)`.
pub fn ref_btree_bsearch_i64(keys: &[i64], target: i64) -> i64 {
    let mut lo: usize = 0;
    let mut hi: usize = keys.len();
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        if keys[mid] < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo < keys.len() && keys[lo] == target {
        lo as i64
    } else {
        !(lo as i64)
    }
}

/// Reference sorted `u64` B-tree lower-bound binary search matching `sql_btree_search.nssa`.
pub fn ref_btree_bsearch_u64(keys: &[u64], target: u64) -> (u64, bool, i64) {
    let mut lo: usize = 0;
    let mut hi: usize = keys.len();
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        if keys[mid] < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let found = lo < keys.len() && keys[lo] == target;
    let rc = if found {
        lo as i64
    } else {
        0i64.wrapping_sub((lo as i64).wrapping_add(1))
    };
    (lo as u64, found, rc)
}

/// Reference SQLite3 WAL cumulative checksum over `(w0, w1)` `u32` word pairs.
pub fn ref_wal_checksum_words(words: &[u32], s0_in: u32, s1_in: u32) -> (u32, u32) {
    let mut s0 = s0_in;
    let mut s1 = s1_in;
    for pair in words.chunks_exact(2) {
        s0 = s0.wrapping_add(pair[0]).wrapping_add(s1);
        s1 = s1.wrapping_add(pair[1]).wrapping_add(s0);
    }
    (s0, s1)
}

/// Reference SQLite3 WAL cumulative checksum from raw bytes (little-endian or big-endian).
pub fn ref_wal_checksum_bytes(data: &[u8], s0_in: u32, s1_in: u32, big_endian: bool) -> (u32, u32) {
    let mut s0 = s0_in;
    let mut s1 = s1_in;
    for chunk in data.chunks_exact(8) {
        let b0 = [chunk[0], chunk[1], chunk[2], chunk[3]];
        let b1 = [chunk[4], chunk[5], chunk[6], chunk[7]];
        let w0 = if big_endian {
            u32::from_be_bytes(b0)
        } else {
            u32::from_le_bytes(b0)
        };
        let w1 = if big_endian {
            u32::from_be_bytes(b1)
        } else {
            u32::from_le_bytes(b1)
        };
        s0 = s0.wrapping_add(w0).wrapping_add(s1);
        s1 = s1.wrapping_add(w1).wrapping_add(s0);
    }
    (s0, s1)
}

/// Reference columnar `WHERE lo <= x <= hi` `(count, wrapping_sum)` matching `sql_filter_sum_avx512`.
pub fn ref_filter_sum_i64(data: &[i64], lo: i64, hi: i64) -> (u64, i64) {
    if lo > hi {
        return (0, 0);
    }
    let mut count: u64 = 0;
    let mut sum: i64 = 0;
    for &x in data {
        if lo <= x && x <= hi {
            count = count.wrapping_add(1);
            sum = sum.wrapping_add(x);
        }
    }
    (count, sum)
}

/// Parse a canonical `.nssa` SQLite kernel file via `noble-ssa`.
pub fn parse_sqlite_nssa_file(path: &Path) -> Result<StoreWorldSsaProgram, CallError> {
    let src = std::fs::read_to_string(path).map_err(|e| {
        CallError::new(
            "E_SQL_IO",
            format!("failed to read `{}`: {e}", path.display()),
        )
    })?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    parse_store_world_ssa(&src, &reg)
}

/// Compile a canonical `.nssa` SQLite kernel file via `noble-lower`'s optimizing compiler.
pub fn compile_sqlite_nssa_file(path: &Path) -> Result<FastCompiledArtifact, CallError> {
    let src = std::fs::read_to_string(path).map_err(|e| {
        CallError::new(
            "E_SQL_IO",
            format!("failed to read `{}`: {e}", path.display()),
        )
    })?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    compile_store_world_ssa_fast(&src, &reg)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn varint_roundtrip_edge_cases() {
        let edges = [
            0u64,
            1,
            127,
            128,
            16_383,
            16_384,
            2_097_151,
            2_097_152,
            (1u64 << 56) - 1,
            1u64 << 56,
            u64::MAX - 1,
            u64::MAX,
        ];
        for v in edges {
            let enc = ref_varint_encode(v);
            assert!((1..=9).contains(&enc.len()));
            assert_eq!(ref_varint_decode_one(&enc), Some((v, enc.len())));
            if enc.len() > 1 {
                assert_eq!(ref_varint_decode_one(&enc[..enc.len() - 1]), None);
            }
        }
        assert_eq!(ref_varint_encode(0), vec![0x00]);
        assert_eq!(ref_varint_encode(127), vec![0x7F]);
        assert_eq!(ref_varint_encode(128), vec![0x81, 0x00]);
        assert_eq!(ref_varint_encode(16_383), vec![0xFF, 0x7F]);
        assert_eq!(ref_varint_encode(u64::MAX), vec![0xFF; 9]);
    }

    #[test]
    fn emit_all_four_kernels_succeeds() {
        let [kf, kb, kv, kw] = emit_all_sql_kernels().expect("emit all 4 SQLite kernels");
        assert_eq!(kf.text_len, SQL_FILTER_SUM_AVX512_LEN);
        assert_eq!(kf.text_blake3, SQL_FILTER_SUM_AVX512_BLAKE3);
        assert_eq!(kb.text_len, SQL_BTREE_BSEARCH_X86_LEN);
        assert_eq!(kb.text_blake3, SQL_BTREE_BSEARCH_X86_BLAKE3);
        assert_eq!(kv.text_len, SQL_VARINT_BATCH_X86_LEN);
        assert_eq!(kv.text_blake3, SQL_VARINT_BATCH_X86_BLAKE3);
        assert_eq!(kw.text_len, SQL_WAL_CHECKSUM_X86_LEN);
        assert_eq!(kw.text_blake3, SQL_WAL_CHECKSUM_X86_BLAKE3);
        for k in [&kf, &kb, &kv, &kw] {
            assert_eq!(k.static_stack_bound_bytes, 0);
            assert_eq!(k.text_bytes.last().copied(), Some(0xC3));
        }
    }
}
