//! Wave D6 Typed Safe Native Wrappers over 11 Admitted `.npkg` v3 PQC, AEAD, BLAKE3-Tree,
//! Arena, Graph, Gatekeeper, Search & Fast-UTF-8 Kernels.
//!
//! Executes 11 brand-new proved `.nssa` kernels directly from OS-W^X `PROT_READ | PROT_EXEC`
//! memory admitted via Gate 17 (`AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3`):
//!  1. `rfc8439_aead_exec` (`kernels/crypto/chacha20_poly1305_aead.nssa`) — RFC 8439 §2.8 AEAD
//!  2. `blake3_streaming_tree_exec` (`kernels/crypto/blake3_streaming_tree.nssa`) — BLAKE3 tree + XOF
//!  3. `mlkem1024_ct_select_exec` (`kernels/crypto/mlkem1024_ct_select.nssa`) — FIPS 203 CT select
//!  4. `mlkem1024_ntt_exec` (`kernels/crypto/mlkem1024_ntt.nssa`) — FIPS 203 ML-KEM-1024 NTT/INTT
//!  5. `ml_dsa87_ntt_exec` (`kernels/crypto/ml_dsa87_ntt.nssa`) — FIPS 204 ML-DSA-87 NTT/INTT
//!  6. `ml_dsa87_verify_gate_exec` (`kernels/crypto/ml_dsa87_verify_gate.nssa`) — FIPS 204 verify gate
//!  7. `packed_relptr_arena_exec` (`kernels/data/packed_relptr_arena.nssa`) — RelPtr BST & packed arena
//!  8. `csr_bfs_checkfree_exec` (`kernels/graph/csr_bfs_checkfree.nssa`) — Verified checkfree CSR BFS
//!  9. `mcp_egress_filter` (`kernels/gatekeeper/mcp_egress_filter.nssa`) — MCP egress allowlist filter
//! 10. `noble_literal_find` (`kernels/search/literal_find.nssa`) — SWAR literal substring finder
//! 11. `noble_utf8_validate_fast` (`kernels/parse/utf8_validate_simd.nssa`) — RFC 3629 fast UTF-8 DFA

use std::sync::Arc;

use crate::dogfood_runtime::{AdmittedStoreWorldRuntime, DogfoodRuntimeError};

pub const E_D6_INPUT_TOO_LARGE: &str = "E_D6_INPUT_TOO_LARGE";
pub const E_D6_RO_INPUT_MUTATED: &str = "E_D6_RO_INPUT_MUTATED";
pub const E_D6_KERNEL_FAILED: &str = "E_D6_KERNEL_FAILED";

const AEAD_MAX_AAD_BYTES: usize = 256;
const AEAD_MAX_MSG_BYTES: usize = 896;
const BLAKE3_TREE_CHUNK_MAX: usize = 4_096;
const CSR_GRAPH_BYTES: usize = 20_496;
const CSR_WORK_BYTES: usize = 8_192;
const MCP_REQ_BYTES: usize = 4_096;
const LITERAL_MAX_NEEDLE: usize = 64;
const LITERAL_MAX_HAYSTACK: usize = 65_536;
const UTF8_FAST_MAX_BYTES: usize = 65_536;

/// Decoded audit trail emitted by native `mcp_egress_filter`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct McpEgressVerdict {
    pub decision: i64,
    pub audit_decision: i64,
    pub offending_offset: u64,
    pub matched_slot: i64,
    pub scanned_bytes: u64,
}

fn read_u64_le_at(buf: &[u8], off: usize) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(b)
}

/// Safe typed facade executing 11 admitted `.npkg` v3 PQC, AEAD, BLAKE3, Arena, Graph, Gatekeeper,
/// Search, and Fast-UTF-8 kernels natively.
pub struct AdmittedPqcGraphRuntime {
    runtime: Arc<AdmittedStoreWorldRuntime>,
}

impl AdmittedPqcGraphRuntime {
    /// Validate that all 11 Wave D6 symbols exist inside the admitted OS-W^X runtime.
    pub fn new(runtime: Arc<AdmittedStoreWorldRuntime>) -> Result<Self, DogfoodRuntimeError> {
        for sym in [
            "rfc8439_aead_exec",
            "blake3_streaming_tree_exec",
            "mlkem1024_ct_select_exec",
            "mlkem1024_ntt_exec",
            "ml_dsa87_ntt_exec",
            "ml_dsa87_verify_gate_exec",
            "packed_relptr_arena_exec",
            "csr_bfs_checkfree_exec",
            "mcp_egress_filter",
            "noble_literal_find",
            "noble_utf8_validate_fast",
        ] {
            if runtime.symbol_info(sym).is_none() {
                return Err(DogfoodRuntimeError::new(
                    crate::dogfood_runtime::E_DOGFOOD_UNKNOWN_SYMBOL,
                    format!("AdmittedPqcGraphRuntime missing required symbol `{sym}`"),
                ));
            }
        }
        Ok(Self { runtime })
    }

    pub fn runtime(&self) -> &AdmittedStoreWorldRuntime {
        &self.runtime
    }

    /// Execute RFC 8439 §2.8 AEAD SEAL via native `rfc8439_aead_exec` (`op=1`).
    pub fn aead_seal(
        &self,
        key: &[u8; 32],
        nonce: &[u8; 12],
        aad: &[u8],
        plaintext: &[u8],
    ) -> Result<(Vec<u8>, [u8; 16]), DogfoodRuntimeError> {
        if aad.len() > AEAD_MAX_AAD_BYTES || plaintext.len() > AEAD_MAX_MSG_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D6_INPUT_TOO_LARGE,
                "aead_seal input exceeds bounded buffer",
            ));
        }
        let mut ctx = vec![0u8; 512];
        ctx[0..32].copy_from_slice(key);
        ctx[32..44].copy_from_slice(nonce);
        ctx[44..48].copy_from_slice(&(aad.len() as u32).to_le_bytes());
        let mut io = vec![0u8; 2048];
        io[0..aad.len()].copy_from_slice(aad);
        io[256..256 + plaintext.len()].copy_from_slice(plaintext);
        // SAFETY: `@pre writable_const 0 512`, `@pre writable_const 1 2048`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "rfc8439_aead_exec",
                &mut ctx,
                &mut io,
                1,
                plaintext.len() as i64,
            )?
        };
        if rc != 0 {
            return Err(DogfoodRuntimeError::new(
                E_D6_KERNEL_FAILED,
                format!("rfc8439_aead_exec SEAL returned rc={rc}"),
            ));
        }
        let mut tag = [0u8; 16];
        tag.copy_from_slice(&ctx[48..64]);
        Ok((io[1152..1152 + plaintext.len()].to_vec(), tag))
    }

    /// Execute RFC 8439 §2.8 AEAD OPEN via native `rfc8439_aead_exec` (`op=2`).
    /// Returns `(rc, output_slice)` so callers can also assert fail-closed zeroing on `-33`.
    pub fn aead_open(
        &self,
        key: &[u8; 32],
        nonce: &[u8; 12],
        aad: &[u8],
        ciphertext: &[u8],
        expected_tag: &[u8; 16],
    ) -> Result<(i64, Vec<u8>), DogfoodRuntimeError> {
        if aad.len() > AEAD_MAX_AAD_BYTES || ciphertext.len() > AEAD_MAX_MSG_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D6_INPUT_TOO_LARGE,
                "aead_open input exceeds bounded buffer",
            ));
        }
        let mut ctx = vec![0u8; 512];
        ctx[0..32].copy_from_slice(key);
        ctx[32..44].copy_from_slice(nonce);
        ctx[44..48].copy_from_slice(&(aad.len() as u32).to_le_bytes());
        ctx[48..64].copy_from_slice(expected_tag);
        let mut io = vec![0u8; 2048];
        io[0..aad.len()].copy_from_slice(aad);
        io[256..256 + ciphertext.len()].copy_from_slice(ciphertext);
        // Poison output region before call so `-33` zeroing is empirically proved!
        io[1152..1152 + ciphertext.len()].fill(0xAA);
        // SAFETY: `@pre writable_const 0 512`, `@pre writable_const 1 2048`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "rfc8439_aead_exec",
                &mut ctx,
                &mut io,
                2,
                ciphertext.len() as i64,
            )?
        };
        Ok((rc, io[1152..1152 + ciphertext.len()].to_vec()))
    }

    /// Compute full BLAKE3 streaming Merkle tree + XOF blocks (`xof_blocks >= 1`) natively.
    pub fn blake3_streaming_xof(
        &self,
        data: &[u8],
        xof_blocks: usize,
    ) -> Result<Vec<u8>, DogfoodRuntimeError> {
        let mut ctx = vec![0u8; 2048];
        let mut io = vec![0u8; 4096];
        // SAFETY: `@pre writable_const 0 2048`, `@pre writable_const 1 4096`.
        let rc_init = unsafe {
            self.runtime
                .call_symbol_rw("blake3_streaming_tree_exec", &mut ctx, &mut io, 1, 0)?
        };
        if rc_init != 0 {
            return Err(DogfoodRuntimeError::new(
                E_D6_KERNEL_FAILED,
                format!("blake3 INIT returned rc={rc_init}"),
            ));
        }
        for chunk in data.chunks(BLAKE3_TREE_CHUNK_MAX) {
            io[..chunk.len()].copy_from_slice(chunk);
            // SAFETY: `@pre writable_const 0 2048`, `@pre writable_const 1 4096`.
            let rc_u = unsafe {
                self.runtime.call_symbol_rw(
                    "blake3_streaming_tree_exec",
                    &mut ctx,
                    &mut io,
                    2,
                    chunk.len() as i64,
                )?
            };
            if rc_u != chunk.len() as i64 {
                return Err(DogfoodRuntimeError::new(
                    E_D6_KERNEL_FAILED,
                    format!("blake3 UPDATE returned rc={rc_u}"),
                ));
            }
        }
        // SAFETY: `@pre writable_const 0 2048`, `@pre writable_const 1 4096`.
        let rc_fin = unsafe {
            self.runtime
                .call_symbol_rw("blake3_streaming_tree_exec", &mut ctx, &mut io, 3, 0)?
        };
        if rc_fin != 64 {
            return Err(DogfoodRuntimeError::new(
                E_D6_KERNEL_FAILED,
                format!("blake3 FINALIZE returned rc={rc_fin}"),
            ));
        }
        let mut out = Vec::with_capacity(xof_blocks.saturating_mul(64));
        if xof_blocks >= 1 {
            out.extend_from_slice(&io[0..64]);
        }
        for blk_ctr in 1..xof_blocks {
            // SAFETY: `@pre writable_const 0 2048`, `@pre writable_const 1 4096`.
            let rc_x = unsafe {
                self.runtime.call_symbol_rw(
                    "blake3_streaming_tree_exec",
                    &mut ctx,
                    &mut io,
                    4,
                    blk_ctr as i64,
                )?
            };
            if rc_x != 64 {
                return Err(DogfoodRuntimeError::new(
                    E_D6_KERNEL_FAILED,
                    format!("blake3 XOF_BLOCK({blk_ctr}) returned rc={rc_x}"),
                ));
            }
            out.extend_from_slice(&io[0..64]);
        }
        Ok(out)
    }

    /// Execute FIPS 203 ML-KEM-1024 constant-time implicit rejection selector natively.
    pub fn mlkem1024_ct_select(
        &self,
        k_real: &[u8; 32],
        k_rej: &[u8; 32],
        ct_eq: i64,
    ) -> Result<(i64, [u8; 32]), DogfoodRuntimeError> {
        let mut keys = [0u8; 128];
        keys[0..32].copy_from_slice(k_real);
        keys[32..64].copy_from_slice(k_rej);
        let mut out = [0u8; 64];
        // SAFETY: `@pre writable_const 0 128`, `@pre writable_const 1 64`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("mlkem1024_ct_select_exec", &mut keys, &mut out, ct_eq, 0)?
        };
        let mut sel = [0u8; 32];
        sel.copy_from_slice(&out[0..32]);
        Ok((rc, sel))
    }

    /// Execute FIPS 203 ML-KEM-1024 NTT/INTT/MultiplyNTTs/Reduce (`op = 1..=5`) natively.
    pub fn mlkem1024_ntt_op(
        &self,
        op: i64,
        arg: i64,
        io: &mut [u8; 2048],
    ) -> Result<i64, DogfoodRuntimeError> {
        let mut ctx = vec![0u8; 1024];
        // SAFETY: `@pre writable_const 0 1024`, `@pre writable_const 1 2048`.
        unsafe {
            self.runtime
                .call_symbol_rw("mlkem1024_ntt_exec", &mut ctx, io, op, arg)
        }
    }

    /// Execute FIPS 204 ML-DSA-87 NTT/INTT/MultiplyNTT/Reduce (`op = 1..=5`) natively.
    pub fn ml_dsa87_ntt_op(
        &self,
        op: i64,
        arg: i64,
        io: &mut [u8; 4096],
    ) -> Result<i64, DogfoodRuntimeError> {
        let mut ctx = vec![0u8; 2048];
        // SAFETY: `@pre writable_const 0 2048`, `@pre writable_const 1 4096`.
        unsafe {
            self.runtime
                .call_symbol_rw("ml_dsa87_ntt_exec", &mut ctx, io, op, arg)
        }
    }

    /// Execute FIPS 204 ML-DSA-87 final constant-time verification gate natively.
    pub fn ml_dsa87_verify_gate(
        &self,
        c_tilde: &[u8; 64],
        c_tilde_prime: &[u8; 64],
        z_norm: i64,
        hint_cnt: i64,
    ) -> Result<(i64, u64), DogfoodRuntimeError> {
        let mut ctilde = [0u8; 128];
        ctilde[0..64].copy_from_slice(c_tilde);
        ctilde[64..128].copy_from_slice(c_tilde_prime);
        let mut out = [0u8; 64];
        // SAFETY: `@pre writable_const 0 128`, `@pre writable_const 1 64`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "ml_dsa87_verify_gate_exec",
                &mut ctilde,
                &mut out,
                z_norm,
                hint_cnt,
            )?
        };
        Ok((rc, read_u64_le_at(&out, 0)))
    }

    /// Execute `packed_relptr_arena_exec` (`op = 1..=5`) directly on caller's 4 KiB arena & io.
    pub fn packed_relptr_op(
        &self,
        arena: &mut [u8; 4096],
        io: &mut [u8; 4096],
        op: i64,
        arg: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        // SAFETY: `@pre writable_const 0 4096`, `@pre writable_const 1 4096`.
        unsafe {
            self.runtime
                .call_symbol_rw("packed_relptr_arena_exec", arena, io, op, arg)
        }
    }

    /// Execute `csr_bfs_checkfree_exec` (`op=0` validate, `op=1` checkfree BFS, `op=2` checked BFS).
    pub fn csr_bfs_op(
        &self,
        graph: &[u8; CSR_GRAPH_BYTES],
        work: &mut [u8; CSR_WORK_BYTES],
        op: i64,
        src: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        let mut graph_buf = graph.to_vec();
        // SAFETY: `@pre readable_const 0 20496`, `@pre writable_const 1 8192`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("csr_bfs_checkfree_exec", &mut graph_buf, work, op, src)?
        };
        if graph_buf.as_slice() != graph.as_slice() {
            return Err(DogfoodRuntimeError::new(
                E_D6_RO_INPUT_MUTATED,
                "csr_bfs_checkfree_exec mutated read-only CSR graph",
            ));
        }
        Ok(rc)
    }

    /// Execute `mcp_egress_filter` (`kernels/gatekeeper/mcp_egress_filter.nssa`) natively.
    pub fn mcp_egress_filter(
        &self,
        req: &[u8],
        req_len_arg: i64,
        policy: &mut [u8; 128],
        flags: i64,
    ) -> Result<McpEgressVerdict, DogfoodRuntimeError> {
        if req.len() > MCP_REQ_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D6_INPUT_TOO_LARGE,
                format!("mcp_egress_filter req {} > {MCP_REQ_BYTES}", req.len()),
            ));
        }
        let mut req_buf = vec![0u8; MCP_REQ_BYTES];
        req_buf[..req.len()].copy_from_slice(req);
        // SAFETY: `@pre writable_const 0 4096`, `@pre writable_const 1 128`.
        let decision = unsafe {
            self.runtime.call_symbol_rw(
                "mcp_egress_filter",
                &mut req_buf,
                policy,
                req_len_arg,
                flags,
            )?
        };
        if &req_buf[..req.len()] != req {
            return Err(DogfoodRuntimeError::new(
                E_D6_RO_INPUT_MUTATED,
                "mcp_egress_filter mutated read-only request buffer",
            ));
        }
        Ok(McpEgressVerdict {
            decision,
            audit_decision: read_u64_le_at(policy, 96) as i64,
            offending_offset: read_u64_le_at(policy, 104),
            matched_slot: read_u64_le_at(policy, 112) as i64,
            scanned_bytes: read_u64_le_at(policy, 120),
        })
    }

    /// Execute `noble_literal_find` (`kernels/search/literal_find.nssa`) natively.
    pub fn literal_find(
        &self,
        needle: &[u8],
        haystack: &[u8],
        op: i64,
    ) -> Result<i64, DogfoodRuntimeError> {
        if needle.len() > LITERAL_MAX_NEEDLE || haystack.len() > LITERAL_MAX_HAYSTACK {
            return Err(DogfoodRuntimeError::new(
                E_D6_INPUT_TOO_LARGE,
                "literal_find bounds exceeded",
            ));
        }
        let mut ctx = [0u8; 72];
        ctx[0..8].copy_from_slice(&(needle.len() as u64).to_le_bytes());
        ctx[8..8 + needle.len()].copy_from_slice(needle);
        let ctx_orig = ctx;
        let mut io = vec![0u8; haystack.len().max(8)];
        io[..haystack.len()].copy_from_slice(haystack);
        // SAFETY: `@pre readable_const 0 72`, `@pre readable_slice 1 3 65536`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "noble_literal_find",
                &mut ctx,
                &mut io,
                op,
                haystack.len() as i64,
            )?
        };
        if ctx != ctx_orig || &io[..haystack.len()] != haystack {
            return Err(DogfoodRuntimeError::new(
                E_D6_RO_INPUT_MUTATED,
                "noble_literal_find mutated read-only buffer",
            ));
        }
        Ok(rc)
    }

    /// Execute `noble_utf8_validate_fast` (`kernels/parse/utf8_validate_simd.nssa`) natively.
    pub fn utf8_validate_fast(&self, bytes: &[u8], op: i64) -> Result<i64, DogfoodRuntimeError> {
        if bytes.len() > UTF8_FAST_MAX_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_D6_INPUT_TOO_LARGE,
                format!("utf8_validate_fast {} > {UTF8_FAST_MAX_BYTES}", bytes.len()),
            ));
        }
        let mut ctx = [0u8; 128];
        let mut io = vec![0u8; UTF8_FAST_MAX_BYTES];
        io[..bytes.len()].copy_from_slice(bytes);
        // SAFETY: `@pre writable_const 0 128`, `@pre writable_const 1 65536`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "noble_utf8_validate_fast",
                &mut ctx,
                &mut io,
                op,
                bytes.len() as i64,
            )?
        };
        if &io[..bytes.len()] != bytes {
            return Err(DogfoodRuntimeError::new(
                E_D6_RO_INPUT_MUTATED,
                "noble_utf8_validate_fast mutated read-only input buffer",
            ));
        }
        Ok(rc)
    }
}
