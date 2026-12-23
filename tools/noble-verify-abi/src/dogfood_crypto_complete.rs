//! Wave D7 Typed Safe Native Wrappers over 11 Admitted `.npkg` v3 Crypto, Search & SQLite Kernels
//! (completing 100% of `kernels/crypto/` (21/21) and 100% of `kernels/search/` (3/3)!):
//!
//!  1. `lms_verify_exec` (`kernels/crypto/lms_verify.nssa`) — Full SP 800-208 LMS/LM-OTS verify
//!  2. `mlkem1024_poly_exec` (`kernels/crypto/mlkem1024_poly.nssa`) — FIPS 203 Compress/Decompress/CBD
//!  3. `mlkem1024_ntt_fast_exec` (`kernels/crypto/mlkem1024_ntt_fast.nssa`) — FIPS 203 Fast Cached-Zeta NTT
//!  4. `mlkem1024_acvp_codec_exec` (`kernels/crypto/mlkem1024_acvp_codec.nssa`) — FIPS 203 ACVP Codec + SampleNTT
//!  5. `ml_dsa87_poly_exec` (`kernels/crypto/ml_dsa87_poly.nssa`) — FIPS 204 Power2Round/Decompose/Hints
//!  6. `ml_dsa87_ntt_fast_exec` (`kernels/crypto/ml_dsa87_ntt_fast.nssa`) — FIPS 204 Fast Cached-Zeta NTT
//!  7. `mldsa87_acvp_codec_exec` (`kernels/crypto/mldsa87_acvp_codec.nssa`) — FIPS 204 ACVP BitPack + ZNormGate
//!  8. `pq_tls13_record_exec` (`kernels/crypto/pq_tls13_record_handshake.nssa`) — Hybrid PQ TLS 1.3 Record Layer
//!  9. `noble_levenshtein_scalar` (`kernels/search/levenshtein_scalar.nssa`) — Wagner-Fischer Levenshtein
//! 10. `noble_levenshtein` (`kernels/search/levenshtein.nssa`) — Myers 64-bit bit-parallel Levenshtein
//! 11. `sql_filter_agg` (`kernels/sqlite/sql_filter_agg.nssa`) — SQLite columnar range filter + COUNT/SUM

use std::sync::Arc;

use crate::dogfood_runtime::{AdmittedStoreWorldRuntime, DogfoodRuntimeError};

pub const E_D7_INPUT_TOO_LARGE: &str = "E_D7_INPUT_TOO_LARGE";
pub const E_D7_RO_INPUT_MUTATED: &str = "E_D7_RO_INPUT_MUTATED";

const LMS_MAX_MSG_BYTES: usize = 1_024;
const SQL_FILTER_MAX_ROWS: usize = 8_192;
const LEVENSHTEIN_MAX_LEN: usize = 4_096;

fn read_i64_le_at(buf: &[u8], off: usize) -> i64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&buf[off..off + 8]);
    i64::from_le_bytes(b)
}

/// Safe typed facade executing 11 admitted `.npkg` v3 Crypto, Search, and SQLite kernels natively.
pub struct AdmittedCryptoCompleteRuntime {
    runtime: Arc<AdmittedStoreWorldRuntime>,
}

impl AdmittedCryptoCompleteRuntime {
    /// Validate that all 11 Wave D7 symbols exist inside the admitted OS-W^X runtime.
    pub fn new(runtime: Arc<AdmittedStoreWorldRuntime>) -> Result<Self, DogfoodRuntimeError> {
        for sym in [
            "lms_verify_exec",
            "mlkem1024_poly_exec",
            "mlkem1024_ntt_fast_exec",
            "mlkem1024_acvp_codec_exec",
            "ml_dsa87_poly_exec",
            "ml_dsa87_ntt_fast_exec",
            "mldsa87_acvp_codec_exec",
            "pq_tls13_record_exec",
            "noble_levenshtein_scalar",
            "noble_levenshtein",
            "sql_filter_agg",
        ] {
            if runtime.symbol_info(sym).is_none() {
                return Err(DogfoodRuntimeError::new(
                    crate::dogfood_runtime::E_DOGFOOD_UNKNOWN_SYMBOL,
                    format!("AdmittedCryptoCompleteRuntime missing required symbol `{sym}`"),
                ));
            }
        }
        Ok(Self { runtime })
    }

    pub fn runtime(&self) -> &AdmittedStoreWorldRuntime {
        &self.runtime
    }

    /// Execute full SP 800-208 `LMS_SHAKE_M32_H5` signature verification via native `lms_verify_exec`.
    pub fn lms_verify(
        &self,
        pubkey_56: &[u8; 56],
        sig_1292: &[u8; 1292],
        msg: &[u8],
        op: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        if msg.len() > LMS_MAX_MSG_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D7_INPUT_TOO_LARGE,
                format!("lms_verify msg {} > {LMS_MAX_MSG_BYTES}", msg.len()),
            ));
        }
        let mut ctx = vec![0u8; 4096];
        let mut io = vec![0u8; 4096];
        io[0..56].copy_from_slice(pubkey_56);
        io[64..1356].copy_from_slice(sig_1292);
        io[1536..1536 + msg.len()].copy_from_slice(msg);
        let io_orig = io.clone();
        // SAFETY: `@pre writable_const 0 4096`, `@pre writable_const 1 4096`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "lms_verify_exec",
                &mut ctx,
                &mut io,
                op,
                msg.len() as i64,
            )?
        };
        if io != io_orig {
            return Err(DogfoodRuntimeError::new(
                E_D7_RO_INPUT_MUTATED,
                "lms_verify_exec mutated read-only io buffer",
            ));
        }
        Ok(rc)
    }

    /// Execute FIPS 203 ML-KEM-1024 polynomial codec/sampling (`op = 1..=5`) natively.
    pub fn mlkem1024_poly_op(
        &self,
        io: &mut [u8; 1024],
        op: i64,
        arg: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        let mut ctx = [0u8; 64];
        // SAFETY: `@pre writable_const 0 64`, `@pre writable_const 1 1024`.
        unsafe {
            self.runtime
                .call_symbol_rw("mlkem1024_poly_exec", &mut ctx, io, op, arg)
        }
    }

    /// Execute FIPS 203 ML-KEM-1024 fast cached-zeta NTT (`op = 1..=5, 10..=13`) natively.
    pub fn mlkem1024_ntt_fast_op(
        &self,
        ctx: &mut [u8; 1024],
        io: &mut [u8; 2048],
        op: i64,
        arg: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        // SAFETY: `@pre writable_const 0 1024`, `@pre writable_const 1 2048`.
        unsafe {
            self.runtime
                .call_symbol_rw("mlkem1024_ntt_fast_exec", ctx, io, op, arg)
        }
    }

    /// Execute FIPS 203 ML-KEM-1024 ACVP codec + SampleNTT (`op = 1..=6`) natively.
    pub fn mlkem1024_acvp_codec_op(
        &self,
        ctx: &mut [u8; 64],
        io: &mut [u8; 1536],
        op: i64,
        arg: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        // SAFETY: `@pre writable_const 0 64`, `@pre writable_const 1 1536`.
        unsafe {
            self.runtime
                .call_symbol_rw("mlkem1024_acvp_codec_exec", ctx, io, op, arg)
        }
    }

    /// Execute FIPS 204 ML-DSA-87 Power2Round/Decompose/Hints/Norm (`op = 1..=8`) natively.
    pub fn ml_dsa87_poly_op(
        &self,
        io: &mut [u8; 4096],
        op: i64,
        arg: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        let mut ctx = [0u8; 64];
        // SAFETY: `@pre writable_const 0 64`, `@pre writable_const 1 4096`.
        unsafe {
            self.runtime
                .call_symbol_rw("ml_dsa87_poly_exec", &mut ctx, io, op, arg)
        }
    }

    /// Execute FIPS 204 ML-DSA-87 fast cached-zeta NTT (`op = 1..=5, 10..=13`) natively.
    pub fn ml_dsa87_ntt_fast_op(
        &self,
        ctx: &mut [u8; 2048],
        io: &mut [u8; 4096],
        op: i64,
        arg: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        // SAFETY: `@pre writable_const 0 2048`, `@pre writable_const 1 4096`.
        unsafe {
            self.runtime
                .call_symbol_rw("ml_dsa87_ntt_fast_exec", ctx, io, op, arg)
        }
    }

    /// Execute FIPS 204 ML-DSA-87 ACVP BitPack / HintBitUnpack / ZNormGate (`op = 1..=6`) natively.
    pub fn mldsa87_acvp_codec_op(
        &self,
        ctx: &mut [u8; 64],
        io: &mut [u8; 4096],
        op: i64,
        arg: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        // SAFETY: `@pre writable_const 0 64`, `@pre writable_const 1 4096`.
        unsafe {
            self.runtime
                .call_symbol_rw("mldsa87_acvp_codec_exec", ctx, io, op, arg)
        }
    }

    /// Execute Hybrid PQ TLS 1.3 handshake key-schedule & AEAD record layer (`op = 1..=5`) natively.
    pub fn pq_tls13_op(
        &self,
        world: &mut [u8; 4096],
        io: &mut [u8; 4096],
        op: i64,
        arg: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        // SAFETY: `@pre writable_const 0 4096`, `@pre writable_const 1 4096`.
        unsafe {
            self.runtime
                .call_symbol_rw("pq_tls13_record_exec", world, io, op, arg)
        }
    }

    fn call_levenshtein_sym(
        &self,
        sym: &str,
        a: &[u8],
        b: &[u8],
    ) -> Result<i64, DogfoodRuntimeError> {
        if a.len() > LEVENSHTEIN_MAX_LEN || b.len() > LEVENSHTEIN_MAX_LEN {
            return Err(DogfoodRuntimeError::new(
                E_D7_INPUT_TOO_LARGE,
                "levenshtein input exceeds 4096 B",
            ));
        }
        let (x, y) = if a.len() <= b.len() { (a, b) } else { (b, a) };
        let m = x.len();
        let n = y.len();
        // Myers bit-parallel kernel requires 16 + 2048 + 40 * m bytes of scratch in %ctx.
        let mut ctx = vec![0u8; 16 + 2048 + 40 * m.max(1)];
        ctx[0..8].copy_from_slice(&0u64.to_le_bytes());
        ctx[8..16].copy_from_slice(&(m as u64).to_le_bytes());
        let mut io = Vec::with_capacity((m + n).max(16));
        io.extend_from_slice(x);
        io.extend_from_slice(y);
        if io.len() < 16 {
            io.resize(16, 0);
        }
        let io_orig = io.clone();
        // SAFETY: `ctx` holds 16 B header + full scratch, `io` holds `x || y`, `0 <= m <= n`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw(sym, &mut ctx, &mut io, m as i64, n as i64)?
        };
        if io != io_orig {
            return Err(DogfoodRuntimeError::new(
                E_D7_RO_INPUT_MUTATED,
                format!("{sym} mutated read-only input buffer"),
            ));
        }
        Ok(rc)
    }

    /// Execute Wagner-Fischer scalar Levenshtein distance natively.
    pub fn levenshtein_scalar(&self, a: &[u8], b: &[u8]) -> Result<i64, DogfoodRuntimeError> {
        self.call_levenshtein_sym("noble_levenshtein_scalar", a, b)
    }

    /// Execute Myers 64-bit bit-parallel Levenshtein distance natively.
    pub fn levenshtein_fast(&self, a: &[u8], b: &[u8]) -> Result<i64, DogfoodRuntimeError> {
        self.call_levenshtein_sym("noble_levenshtein", a, b)
    }

    /// Execute SQLite columnar range filter + COUNT/SUM aggregate (`sql_filter_agg`) natively.
    pub fn sql_filter_agg(
        &self,
        col: &[i64],
        lo: i64,
        hi: i64,
        flags: i64,
    ) -> Result<(i64, i64, i64), DogfoodRuntimeError> {
        if col.len() > SQL_FILTER_MAX_ROWS {
            return Err(DogfoodRuntimeError::new(
                E_D7_INPUT_TOO_LARGE,
                format!("sql_filter_agg rows {} > {SQL_FILTER_MAX_ROWS}", col.len()),
            ));
        }
        let mut col_buf = vec![0u8; SQL_FILTER_MAX_ROWS * 8];
        for (i, &v) in col.iter().enumerate() {
            col_buf[i * 8..i * 8 + 8].copy_from_slice(&v.to_le_bytes());
        }
        let col_orig = col_buf.clone();
        let mut params_out = [0u8; 32];
        params_out[0..8].copy_from_slice(&lo.to_le_bytes());
        params_out[8..16].copy_from_slice(&hi.to_le_bytes());
        // SAFETY: `@pre readable_const 0 65536`, `@pre writable_const 1 32`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "sql_filter_agg",
                &mut col_buf,
                &mut params_out,
                col.len() as i64,
                flags,
            )?
        };
        if col_buf != col_orig {
            return Err(DogfoodRuntimeError::new(
                E_D7_RO_INPUT_MUTATED,
                "sql_filter_agg mutated read-only column buffer",
            ));
        }
        Ok((rc, read_i64_le_at(&params_out, 16), read_i64_le_at(&params_out, 24)))
    }
}
