//! Wave D5 Typed Safe Native Wrappers over 10 Admitted `.npkg` v3 Fleet, Stdlib, Crypto & Gatekeeper Kernels.
//!
//! Executes 10 real proved `.nssa` kernels directly from OS-W^X `PROT_READ | PROT_EXEC` memory
//! admitted via Gate 17 (`AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3`):
//! 1. `aspen_quorum_auth` (`kernels/fleet/aspen_quorum_auth.nssa`) — 2-of-4 HW threshold quorum
//! 2. `mantle_seal_verify` (`kernels/fleet/mantle_seal_verify.nssa`) — Mantle double-build & `/dev/null` seal
//! 3. `onixos_rescue_guard` (`kernels/fleet/onixos_rescue_guard.nssa`) — OnixOS anti-lockout guard
//! 4. `noble_stdlib_sha256_compress` (`kernels/stdlib/sha256_compress.nssa`) — FIPS 180-4 SHA-256
//! 5. `noble_stdlib_lz4_decompress` (`kernels/stdlib/lz4_decompress.nssa`) — LZ4 raw block decompressor
//! 6. `rfc8439_chacha20_exec` (`kernels/crypto/chacha20_block.nssa`) — RFC 8439 ChaCha20
//! 7. `rfc8439_poly1305_exec` (`kernels/crypto/poly1305_mac.nssa`) — RFC 8439 Poly1305 MAC
//! 8. `rfc8439_ct_verify_exec` (`kernels/crypto/rfc8439_ct_verify.nssa`) — Constant-time 128-bit tag gate
//! 9. `keccak_f1600_exec` (`kernels/crypto/keccak_f1600.nssa`) — FIPS 202 Keccak-f[1600] / SHA3 / SHAKE256
//! 10. `agent_eval_admit` (`kernels/gatekeeper/agent_eval_admit.nssa`) — RSI capability & nonce gatekeeper

use std::sync::Arc;

use crate::dogfood_runtime::{AdmittedStoreWorldRuntime, DogfoodRuntimeError};

pub const E_D5_INPUT_TOO_LARGE: &str = "E_D5_INPUT_TOO_LARGE";
pub const E_D5_RO_INPUT_MUTATED: &str = "E_D5_RO_INPUT_MUTATED";
pub const E_D5_KERNEL_FAILED: &str = "E_D5_KERNEL_FAILED";

const ASPEN_REQ_BYTES: usize = 128;
const MANTLE_REQ_BYTES: usize = 512;
const RESCUE_REQ_BYTES: usize = 64;
const AUDIT_BYTES: usize = 32;
const SHA256_MAX_BLOCKS_BYTES: usize = 65_536;
const LZ4_MAX_BYTES: usize = 65_536;
const CHACHA_MAX_IO_BYTES: usize = 1_024;
const POLY1305_MAX_IO_BYTES: usize = 1_024;
const KECCAK_MAX_INPUT_BYTES: usize = 1_024;
const KECCAK_MAX_XOF_BYTES: usize = 512;
const AGENT_EVAL_MAX_MANIFEST_BYTES: usize = 4_096;

/// Decoded 32-byte structured audit record emitted by Fleet Security TCB kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FleetAuditRecord {
    pub rc: i64,
    pub decision_code: i64,
    pub field1: u64,
    pub field2: u64,
    pub field3: u64,
}

/// Decoded decision and audit trail emitted natively by `agent_eval_admit`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AgentEvalNativeVerdict {
    pub decision: i64,
    pub audit_decision: i64,
    pub failed_check_mask: u64,
    pub effective_rights: u64,
    pub accepted_nonce: u64,
    pub updated_last_seen_nonce: u64,
}

fn read_u64_le_at(buf: &[u8], off: usize) -> u64 {
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(bytes)
}

fn decode_fleet_audit(rc: i64, audit: &[u8; AUDIT_BYTES]) -> FleetAuditRecord {
    FleetAuditRecord {
        rc,
        decision_code: read_u64_le_at(audit, 0) as i64,
        field1: read_u64_le_at(audit, 8),
        field2: read_u64_le_at(audit, 16),
        field3: read_u64_le_at(audit, 24),
    }
}

/// Safe typed facade executing 10 admitted `.npkg` v3 Fleet, Stdlib, Crypto & Gatekeeper kernels natively.
pub struct AdmittedFleetCryptoRuntime {
    runtime: Arc<AdmittedStoreWorldRuntime>,
}

impl AdmittedFleetCryptoRuntime {
    /// Validate that all 10 Wave D5 symbols exist inside the admitted OS-W^X runtime.
    pub fn new(runtime: Arc<AdmittedStoreWorldRuntime>) -> Result<Self, DogfoodRuntimeError> {
        for sym in [
            "aspen_quorum_auth",
            "mantle_seal_verify",
            "onixos_rescue_guard",
            "noble_stdlib_sha256_compress",
            "noble_stdlib_lz4_decompress",
            "rfc8439_chacha20_exec",
            "rfc8439_poly1305_exec",
            "rfc8439_ct_verify_exec",
            "keccak_f1600_exec",
            "agent_eval_admit",
        ] {
            if runtime.symbol_info(sym).is_none() {
                return Err(DogfoodRuntimeError::new(
                    crate::dogfood_runtime::E_DOGFOOD_UNKNOWN_SYMBOL,
                    format!("AdmittedFleetCryptoRuntime missing required symbol `{sym}`"),
                ));
            }
        }
        Ok(Self { runtime })
    }

    pub fn runtime(&self) -> &AdmittedStoreWorldRuntime {
        &self.runtime
    }

    /// Execute native admitted `aspen_quorum_auth` (`kernels/fleet/aspen_quorum_auth.nssa`).
    pub fn aspen_quorum_auth(
        &self,
        req: &[u8],
        req_len_arg: i64,
        flags: i64,
    ) -> Result<FleetAuditRecord, DogfoodRuntimeError> {
        if req.len() > ASPEN_REQ_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("aspen_quorum_auth req {} > {ASPEN_REQ_BYTES}", req.len()),
            ));
        }
        let mut req_buf = [0u8; ASPEN_REQ_BYTES];
        req_buf[..req.len()].copy_from_slice(req);
        let mut audit = [0u8; AUDIT_BYTES];
        // SAFETY: `@pre readable_const 0 128`, `@pre writable_const 1 32`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "aspen_quorum_auth",
                &mut req_buf,
                &mut audit,
                req_len_arg,
                flags,
            )?
        };
        if &req_buf[..req.len()] != req {
            return Err(DogfoodRuntimeError::new(
                E_D5_RO_INPUT_MUTATED,
                "aspen_quorum_auth mutated read-only request buffer",
            ));
        }
        Ok(decode_fleet_audit(rc, &audit))
    }

    /// Execute native admitted `mantle_seal_verify` (`kernels/fleet/mantle_seal_verify.nssa`).
    pub fn mantle_seal_verify(
        &self,
        req: &[u8],
        req_len_arg: i64,
        flags: i64,
    ) -> Result<FleetAuditRecord, DogfoodRuntimeError> {
        if req.len() > MANTLE_REQ_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("mantle_seal_verify req {} > {MANTLE_REQ_BYTES}", req.len()),
            ));
        }
        let mut req_buf = vec![0u8; MANTLE_REQ_BYTES];
        req_buf[..req.len()].copy_from_slice(req);
        let mut audit = [0u8; AUDIT_BYTES];
        // SAFETY: `@pre readable_const 0 512`, `@pre writable_const 1 32`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "mantle_seal_verify",
                &mut req_buf,
                &mut audit,
                req_len_arg,
                flags,
            )?
        };
        if &req_buf[..req.len()] != req {
            return Err(DogfoodRuntimeError::new(
                E_D5_RO_INPUT_MUTATED,
                "mantle_seal_verify mutated read-only request buffer",
            ));
        }
        Ok(decode_fleet_audit(rc, &audit))
    }

    /// Execute native admitted `onixos_rescue_guard` (`kernels/fleet/onixos_rescue_guard.nssa`).
    pub fn onixos_rescue_guard(
        &self,
        req: &[u8],
        req_len_arg: i64,
        flags: i64,
    ) -> Result<FleetAuditRecord, DogfoodRuntimeError> {
        if req.len() > RESCUE_REQ_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("onixos_rescue_guard req {} > {RESCUE_REQ_BYTES}", req.len()),
            ));
        }
        let mut req_buf = [0u8; RESCUE_REQ_BYTES];
        req_buf[..req.len()].copy_from_slice(req);
        let mut audit = [0u8; AUDIT_BYTES];
        // SAFETY: `@pre readable_const 0 64`, `@pre writable_const 1 32`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "onixos_rescue_guard",
                &mut req_buf,
                &mut audit,
                req_len_arg,
                flags,
            )?
        };
        if &req_buf[..req.len()] != req {
            return Err(DogfoodRuntimeError::new(
                E_D5_RO_INPUT_MUTATED,
                "onixos_rescue_guard mutated read-only request buffer",
            ));
        }
        Ok(decode_fleet_audit(rc, &audit))
    }

    /// Initialize FIPS 180-4 SHA-256 IV via native `noble_stdlib_sha256_compress` (`op=2`).
    pub fn sha256_init_iv(&self) -> Result<[u8; 32], DogfoodRuntimeError> {
        let mut state = [0u8; 32];
        let mut blocks = vec![0u8; SHA256_MAX_BLOCKS_BYTES];
        // SAFETY: `@pre writable_const 0 32`, `@pre readable_const 1 65536`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("noble_stdlib_sha256_compress", &mut state, &mut blocks, 2, 0)?
        };
        if rc != 32 {
            return Err(DogfoodRuntimeError::new(
                E_D5_KERNEL_FAILED,
                format!("sha256_init_iv returned rc={rc} (expected 32)"),
            ));
        }
        Ok(state)
    }

    /// Compress raw 64-byte SHA-256 blocks via native `noble_stdlib_sha256_compress` (`op=1`).
    pub fn sha256_compress_blocks_raw(
        &self,
        state: &mut [u8; 32],
        blocks: &[u8],
        op: i64,
        num_blocks: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        if blocks.len() > SHA256_MAX_BLOCKS_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("sha256 blocks {} > {SHA256_MAX_BLOCKS_BYTES}", blocks.len()),
            ));
        }
        let mut blocks_buf = vec![0u8; SHA256_MAX_BLOCKS_BYTES];
        blocks_buf[..blocks.len()].copy_from_slice(blocks);
        // SAFETY: `@pre writable_const 0 32`, `@pre readable_const 1 65536`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "noble_stdlib_sha256_compress",
                state,
                &mut blocks_buf,
                op,
                num_blocks,
            )?
        };
        if &blocks_buf[..blocks.len()] != blocks {
            return Err(DogfoodRuntimeError::new(
                E_D5_RO_INPUT_MUTATED,
                "noble_stdlib_sha256_compress mutated read-only blocks buffer",
            ));
        }
        Ok(rc)
    }

    /// Compute full FIPS 180-4 SHA-256 digest over `msg` using native `noble_stdlib_sha256_compress`.
    pub fn sha256_digest(&self, msg: &[u8]) -> Result<[u8; 32], DogfoodRuntimeError> {
        let mut state = self.sha256_init_iv()?;
        let bit_len = (msg.len() as u64).checked_mul(8).ok_or_else(|| {
            DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "sha256 bit length overflow")
        })?;
        let mut padded = Vec::with_capacity(msg.len() + 72);
        padded.extend_from_slice(msg);
        padded.push(0x80);
        while padded.len() % 64 != 56 {
            padded.push(0x00);
        }
        padded.extend_from_slice(&bit_len.to_be_bytes());
        for chunk in padded.chunks(SHA256_MAX_BLOCKS_BYTES) {
            let num_blocks = i64::try_from(chunk.len() / 64).map_err(|_| {
                DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "sha256 num_blocks overflow")
            })?;
            let rc = self.sha256_compress_blocks_raw(&mut state, chunk, 1, num_blocks)?;
            if rc != i64::try_from(chunk.len()).unwrap_or(-1) {
                return Err(DogfoodRuntimeError::new(
                    E_D5_KERNEL_FAILED,
                    format!("sha256_compress returned rc={rc} for {} bytes", chunk.len()),
                ));
            }
        }
        Ok(state)
    }

    /// Execute native admitted `noble_stdlib_lz4_decompress` (`kernels/stdlib/lz4_decompress.nssa`).
    pub fn lz4_decompress_raw(
        &self,
        src: &[u8],
        dst_cap: i64,
        src_len_arg: i64,
    ) -> Result<(i64, Vec<u8>), DogfoodRuntimeError> {
        if src.len() > LZ4_MAX_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("lz4 src {} > {LZ4_MAX_BYTES}", src.len()),
            ));
        }
        let mut dst_buf = vec![0u8; LZ4_MAX_BYTES];
        let mut src_buf = vec![0u8; LZ4_MAX_BYTES];
        src_buf[..src.len()].copy_from_slice(src);
        // SAFETY: `@pre writable_const 0 65536`, `@pre readable_const 1 65536`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "noble_stdlib_lz4_decompress",
                &mut dst_buf,
                &mut src_buf,
                dst_cap,
                src_len_arg,
            )?
        };
        if &src_buf[..src.len()] != src {
            return Err(DogfoodRuntimeError::new(
                E_D5_RO_INPUT_MUTATED,
                "noble_stdlib_lz4_decompress mutated read-only src buffer",
            ));
        }
        if rc >= 0 {
            let out_len = usize::try_from(rc).map_err(|_| {
                DogfoodRuntimeError::new(E_D5_KERNEL_FAILED, "lz4 output length conversion")
            })?;
            if out_len > dst_buf.len() {
                return Err(DogfoodRuntimeError::new(
                    E_D5_KERNEL_FAILED,
                    format!("lz4 output length {out_len} exceeds 65536"),
                ));
            }
            dst_buf.truncate(out_len);
            Ok((rc, dst_buf))
        } else {
            Ok((rc, Vec::new()))
        }
    }

    /// Execute RFC 8439 §2.3.2 ChaCha20 64-byte block via native `rfc8439_chacha20_exec` (`op=1`).
    pub fn chacha20_block(
        &self,
        key: &[u8; 32],
        nonce: &[u8; 12],
        counter: u32,
    ) -> Result<[u8; 64], DogfoodRuntimeError> {
        let mut ctx = vec![0u8; 256];
        ctx[0..32].copy_from_slice(key);
        ctx[32..44].copy_from_slice(nonce);
        ctx[44..48].copy_from_slice(&counter.to_le_bytes());
        let mut io = vec![0u8; 2048];
        // SAFETY: `@pre writable_const 0 256`, `@pre writable_const 1 2048`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("rfc8439_chacha20_exec", &mut ctx, &mut io, 1, 0)?
        };
        if rc != 64 {
            return Err(DogfoodRuntimeError::new(
                E_D5_KERNEL_FAILED,
                format!("chacha20_block returned rc={rc} (expected 64)"),
            ));
        }
        let mut out = [0u8; 64];
        out.copy_from_slice(&io[0..64]);
        Ok(out)
    }

    /// Execute RFC 8439 §2.4.2 ChaCha20 keystream XOR via native `rfc8439_chacha20_exec` (`op=2`).
    pub fn chacha20_xor(
        &self,
        key: &[u8; 32],
        nonce: &[u8; 12],
        counter: u32,
        input: &[u8],
    ) -> Result<Vec<u8>, DogfoodRuntimeError> {
        if input.len() > CHACHA_MAX_IO_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("chacha20_xor input {} > {CHACHA_MAX_IO_BYTES}", input.len()),
            ));
        }
        let mut ctx = vec![0u8; 256];
        ctx[0..32].copy_from_slice(key);
        ctx[32..44].copy_from_slice(nonce);
        ctx[44..48].copy_from_slice(&counter.to_le_bytes());
        let mut io = vec![0u8; 2048];
        io[..input.len()].copy_from_slice(input);
        let len_i64 = i64::try_from(input.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "chacha20_xor len overflow")
        })?;
        // SAFETY: `@pre writable_const 0 256`, `@pre writable_const 1 2048`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("rfc8439_chacha20_exec", &mut ctx, &mut io, 2, len_i64)?
        };
        if rc != len_i64 {
            return Err(DogfoodRuntimeError::new(
                E_D5_KERNEL_FAILED,
                format!("chacha20_xor returned rc={rc} (expected {len_i64})"),
            ));
        }
        Ok(io[1024..1024 + input.len()].to_vec())
    }

    /// Raw `rfc8439_chacha20_exec` call for negative controls (e.g., bad op `-44`, oversized len `-1`).
    pub fn chacha20_raw_rc(&self, op: i64, len: i64) -> Result<i64, DogfoodRuntimeError> {
        let mut ctx = vec![0u8; 256];
        let mut io = vec![0u8; 2048];
        // SAFETY: `@pre writable_const 0 256`, `@pre writable_const 1 2048`.
        unsafe {
            self.runtime
                .call_symbol_rw("rfc8439_chacha20_exec", &mut ctx, &mut io, op, len)
        }
    }

    /// Compute RFC 8439 §2.5 Poly1305 16-byte MAC via native `rfc8439_poly1305_exec` (`op=1`).
    pub fn poly1305_mac(
        &self,
        key: &[u8; 32],
        msg: &[u8],
    ) -> Result<[u8; 16], DogfoodRuntimeError> {
        if msg.len() > POLY1305_MAX_IO_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("poly1305_mac msg {} > {POLY1305_MAX_IO_BYTES}", msg.len()),
            ));
        }
        let mut ctx = [0u8; 128];
        ctx[0..32].copy_from_slice(key);
        let mut io = vec![0u8; POLY1305_MAX_IO_BYTES];
        io[..msg.len()].copy_from_slice(msg);
        let len_i64 = i64::try_from(msg.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "poly1305 len overflow")
        })?;
        // SAFETY: `@pre writable_const 0 128`, `@pre writable_const 1 1024`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("rfc8439_poly1305_exec", &mut ctx, &mut io, 1, len_i64)?
        };
        if rc != 16 {
            return Err(DogfoodRuntimeError::new(
                E_D5_KERNEL_FAILED,
                format!("poly1305_mac returned rc={rc} (expected 16)"),
            ));
        }
        let mut tag = [0u8; 16];
        tag.copy_from_slice(&ctx[32..48]);
        Ok(tag)
    }

    /// Constant-time verify RFC 8439 Poly1305 tag via native `rfc8439_poly1305_exec` (`op=2`).
    pub fn poly1305_verify(
        &self,
        key: &[u8; 32],
        msg: &[u8],
        expected_tag: &[u8; 16],
    ) -> Result<i64, DogfoodRuntimeError> {
        if msg.len() > POLY1305_MAX_IO_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("poly1305_verify msg {} > {POLY1305_MAX_IO_BYTES}", msg.len()),
            ));
        }
        let mut ctx = [0u8; 128];
        ctx[0..32].copy_from_slice(key);
        ctx[32..48].copy_from_slice(expected_tag);
        let mut io = vec![0u8; POLY1305_MAX_IO_BYTES];
        io[..msg.len()].copy_from_slice(msg);
        let len_i64 = i64::try_from(msg.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "poly1305 len overflow")
        })?;
        // SAFETY: `@pre writable_const 0 128`, `@pre writable_const 1 1024`.
        unsafe {
            self.runtime
                .call_symbol_rw("rfc8439_poly1305_exec", &mut ctx, &mut io, 2, len_i64)
        }
    }

    /// Execute constant-time 128-bit tag verify & fail-closed output zeroing via `rfc8439_ct_verify_exec`.
    pub fn rfc8439_ct_verify(
        &self,
        computed_tag: &[u8; 16],
        expected_tag: &[u8; 16],
        out_block: &mut [u8; 16],
    ) -> Result<i64, DogfoodRuntimeError> {
        let mut tags = [0u8; 64];
        tags[0..16].copy_from_slice(computed_tag);
        tags[16..32].copy_from_slice(expected_tag);
        let mut out = [0u8; 64];
        out[0..16].copy_from_slice(out_block);
        // SAFETY: `@pre writable_const 0 64`, `@pre writable_const 1 64`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("rfc8439_ct_verify_exec", &mut tags, &mut out, 0, 0)?
        };
        out_block.copy_from_slice(&out[0..16]);
        Ok(rc)
    }

    /// Execute raw FIPS 202 Keccak-f[1600] permutation via native `keccak_f1600_exec` (`op=1`).
    pub fn keccak_f1600_permute(
        &self,
        state_in: &[u8; 200],
    ) -> Result<[u8; 200], DogfoodRuntimeError> {
        let mut ctx = vec![0u8; 1024];
        let mut io = vec![0u8; 2048];
        io[0..200].copy_from_slice(state_in);
        // SAFETY: `@pre writable_const 0 1024`, `@pre writable_const 1 2048`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("keccak_f1600_exec", &mut ctx, &mut io, 1, 200)?
        };
        if rc != 200 {
            return Err(DogfoodRuntimeError::new(
                E_D5_KERNEL_FAILED,
                format!("keccak_f1600_permute returned rc={rc} (expected 200)"),
            ));
        }
        let mut out = [0u8; 200];
        out.copy_from_slice(&io[1024..1224]);
        Ok(out)
    }

    /// Execute FIPS 202 SHA3-384 via native `keccak_f1600_exec` (`op=2`).
    pub fn sha3_384(&self, msg: &[u8]) -> Result<[u8; 48], DogfoodRuntimeError> {
        if msg.len() > KECCAK_MAX_INPUT_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("sha3_384 msg {} > {KECCAK_MAX_INPUT_BYTES}", msg.len()),
            ));
        }
        let mut ctx = vec![0u8; 1024];
        let mut io = vec![0u8; 2048];
        io[..msg.len()].copy_from_slice(msg);
        let len_i64 = i64::try_from(msg.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "sha3_384 len overflow")
        })?;
        // SAFETY: `@pre writable_const 0 1024`, `@pre writable_const 1 2048`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("keccak_f1600_exec", &mut ctx, &mut io, 2, len_i64)?
        };
        if rc != 48 {
            return Err(DogfoodRuntimeError::new(
                E_D5_KERNEL_FAILED,
                format!("sha3_384 returned rc={rc} (expected 48)"),
            ));
        }
        let mut out = [0u8; 48];
        out.copy_from_slice(&io[1024..1072]);
        Ok(out)
    }

    /// Execute FIPS 202 SHA3-512 via native `keccak_f1600_exec` (`op=3`).
    pub fn sha3_512(&self, msg: &[u8]) -> Result<[u8; 64], DogfoodRuntimeError> {
        if msg.len() > KECCAK_MAX_INPUT_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!("sha3_512 msg {} > {KECCAK_MAX_INPUT_BYTES}", msg.len()),
            ));
        }
        let mut ctx = vec![0u8; 1024];
        let mut io = vec![0u8; 2048];
        io[..msg.len()].copy_from_slice(msg);
        let len_i64 = i64::try_from(msg.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "sha3_512 len overflow")
        })?;
        // SAFETY: `@pre writable_const 0 1024`, `@pre writable_const 1 2048`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("keccak_f1600_exec", &mut ctx, &mut io, 3, len_i64)?
        };
        if rc != 64 {
            return Err(DogfoodRuntimeError::new(
                E_D5_KERNEL_FAILED,
                format!("sha3_512 returned rc={rc} (expected 64)"),
            ));
        }
        let mut out = [0u8; 64];
        out.copy_from_slice(&io[1024..1088]);
        Ok(out)
    }

    /// Execute FIPS 202 SHAKE256 XOF via native `keccak_f1600_exec` (`op=4`).
    pub fn shake256(&self, msg: &[u8], out_len: usize) -> Result<Vec<u8>, DogfoodRuntimeError> {
        if msg.len() > KECCAK_MAX_INPUT_BYTES || out_len > KECCAK_MAX_XOF_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!(
                    "shake256 bounds exceeded (msg={}, out_len={})",
                    msg.len(),
                    out_len
                ),
            ));
        }
        let mut ctx = vec![0u8; 1024];
        let out_u64 = u64::try_from(out_len).map_err(|_| {
            DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "shake256 out_len overflow")
        })?;
        ctx[864..872].copy_from_slice(&out_u64.to_le_bytes());
        let mut io = vec![0u8; 2048];
        io[..msg.len()].copy_from_slice(msg);
        let len_i64 = i64::try_from(msg.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_D5_INPUT_TOO_LARGE, "shake256 len overflow")
        })?;
        // SAFETY: `@pre writable_const 0 1024`, `@pre writable_const 1 2048`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("keccak_f1600_exec", &mut ctx, &mut io, 4, len_i64)?
        };
        let eff_out = if out_len == 0 { 32 } else { out_len };
        if rc != i64::try_from(eff_out).unwrap_or(-1) {
            return Err(DogfoodRuntimeError::new(
                E_D5_KERNEL_FAILED,
                format!("shake256 returned rc={rc} (expected {eff_out})"),
            ));
        }
        Ok(io[1024..1024 + eff_out].to_vec())
    }

    /// Execute native admitted `agent_eval_admit` (`kernels/gatekeeper/agent_eval_admit.nssa`).
    pub fn agent_eval_admit(
        &self,
        manifest: &[u8],
        manifest_len_arg: i64,
        policy_buf: &mut [u8; 128],
        flags: i64,
    ) -> Result<AgentEvalNativeVerdict, DogfoodRuntimeError> {
        if manifest.len() > AGENT_EVAL_MAX_MANIFEST_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D5_INPUT_TOO_LARGE,
                format!(
                    "agent_eval_admit manifest {} > {AGENT_EVAL_MAX_MANIFEST_BYTES}",
                    manifest.len()
                ),
            ));
        }
        let mut manifest_buf = vec![0u8; AGENT_EVAL_MAX_MANIFEST_BYTES];
        manifest_buf[..manifest.len()].copy_from_slice(manifest);
        // SAFETY: `@pre readable_slice 0 2 4096`, `@pre writable_const 1 128`.
        let decision = unsafe {
            self.runtime.call_symbol_rw(
                "agent_eval_admit",
                &mut manifest_buf,
                policy_buf,
                manifest_len_arg,
                flags,
            )?
        };
        if &manifest_buf[..manifest.len()] != manifest {
            return Err(DogfoodRuntimeError::new(
                E_D5_RO_INPUT_MUTATED,
                "agent_eval_admit mutated read-only manifest buffer",
            ));
        }
        Ok(AgentEvalNativeVerdict {
            decision,
            audit_decision: read_u64_le_at(policy_buf, 96) as i64,
            failed_check_mask: read_u64_le_at(policy_buf, 104),
            effective_rights: read_u64_le_at(policy_buf, 112),
            accepted_nonce: read_u64_le_at(policy_buf, 120),
            updated_last_seen_nonce: read_u64_le_at(policy_buf, 88),
        })
    }
}
