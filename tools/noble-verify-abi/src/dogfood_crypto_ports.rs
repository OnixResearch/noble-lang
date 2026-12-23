//! Live Admitted Native `.npkg` v3 Cryptographic Ports (`AdmittedNpkgHashKernel` &
//! `AdmittedNpkgLmsVerifier`).
//!
//! Implements [`noble_verify_core::ports::HashKernelPort`] and
//! [`noble_verify_core::ports::LmsVerifierPort`] directly atop an OS-W^X sealed
//! [`AdmittedStoreWorldRuntime`] executing Noble's own Lean-proved `.nssa` kernels:
//! - `noble_blake3_compress` (`kernels/crypto/blake3_compress.nssa`) — official BLAKE3-256
//!   7-round compression over full single-block, multi-block, and multi-chunk Merkle trees.
//! - `lms_ct_root_eq_exec` (`kernels/crypto/lms_ct_root_eq.nssa`) — constant-time 256-bit
//!   LMS/HSS Merkle root verification gate with fail-closed auth-token zeroing (`rc = -33`).

use std::sync::Arc;

use noble_pcc_elf_core::pqc_lms_core::{
    lms_compute_root_from_wire, parse_hss_l2_pubkey_wire, parse_lms_pubkey_wire,
    validate_hss_l2_signature_wire, validate_lms_signature_wire,
};
use noble_verify_core::ports::{HashKernelPort, LmsVerifierPort};
use noble_verify_core::pqc_lms::{
    shake256, HssPublicKey, HssSignature, LmsError, LmsPublicKey, LmsSignature,
};

use crate::dogfood_runtime::{AdmittedStoreWorldRuntime, DogfoodRuntimeError};

/// Official BLAKE3 IV (`SHA-256` initial hash constants).
const BLAKE3_IV: [u32; 8] = [
    0x6A09_E667, 0xBB67_AE85, 0x3C6E_F372, 0xA54F_F53A, 0x510E_527F, 0x9B05_688C, 0x1F83_D9AB,
    0x5BE0_CD19,
];

const BLAKE3_CHUNK_LEN: usize = 1024;
const BLAKE3_BLOCK_LEN: usize = 64;

const FLAG_CHUNK_START: u32 = 1 << 0;
const FLAG_CHUNK_END: u32 = 1 << 1;
const FLAG_PARENT: u32 = 1 << 2;
const FLAG_ROOT: u32 = 1 << 3;

const OP_COMPRESS_CV: i64 = 2;

const LMS_AUTH_TOKEN_SENTINEL: u64 = 0xA110_C47E_5EA1_D00D;

/// [`HashKernelPort`] backed by an admitted native `.npkg` v3 `noble_blake3_compress` symbol.
pub struct AdmittedNpkgHashKernel {
    runtime: Arc<AdmittedStoreWorldRuntime>,
    blake3_symbol: String,
}

impl AdmittedNpkgHashKernel {
    /// Construct a native BLAKE3 [`HashKernelPort`] from an admitted runtime that exports
    /// `noble_blake3_compress`.
    pub fn new(runtime: Arc<AdmittedStoreWorldRuntime>) -> Result<Self, DogfoodRuntimeError> {
        Self::with_symbol(runtime, "noble_blake3_compress")
    }

    pub fn with_symbol(
        runtime: Arc<AdmittedStoreWorldRuntime>,
        symbol: &str,
    ) -> Result<Self, DogfoodRuntimeError> {
        if runtime.symbol_info(symbol).is_none() {
            return Err(DogfoodRuntimeError::new(
                crate::dogfood_runtime::E_DOGFOOD_UNKNOWN_SYMBOL,
                format!("admitted runtime missing BLAKE3 symbol `{symbol}`"),
            ));
        }
        Ok(Self {
            runtime,
            blake3_symbol: symbol.to_string(),
        })
    }

    /// Execute one BLAKE3 7-round compression (`op = 2`, returning the 8-word CV) natively in
    /// the admitted `.npkg` v3 RX mapping.
    pub fn compress_cv_native(
        &self,
        cv: &[u32; 8],
        block: &[u8; 64],
        counter: u64,
        block_len: u32,
        flags: u32,
    ) -> Result<[u32; 8], DogfoodRuntimeError> {
        let mut ctx = [0u8; 128];
        for (i, &w) in cv.iter().enumerate() {
            ctx[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
        }
        ctx[32..40].copy_from_slice(&counter.to_le_bytes());
        ctx[40..44].copy_from_slice(&block_len.to_le_bytes());
        ctx[44..48].copy_from_slice(&flags.to_le_bytes());

        let mut io = [0u8; 128];
        io[0..64].copy_from_slice(block);

        // SAFETY: `noble_blake3_compress` takes `@pre writable_const 0 128`,
        // `@pre writable_const 1 128`. Both `ctx` and `io` are 128-byte disjoint buffers.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                &self.blake3_symbol,
                &mut ctx,
                &mut io,
                OP_COMPRESS_CV,
                block_len as i64,
            )?
        };
        if rc != 32 {
            return Err(DogfoodRuntimeError::new(
                "E_DOGFOOD_BLAKE3_COMPRESS_RC",
                format!("noble_blake3_compress(op=2) returned unexpected rc={rc}"),
            ));
        }
        let mut out_cv = [0u32; 8];
        for (i, slot) in out_cv.iter_mut().enumerate() {
            let off = 64 + i * 4;
            *slot = u32::from_le_bytes([io[off], io[off + 1], io[off + 2], io[off + 3]]);
        }
        Ok(out_cv)
    }

    fn words_to_bytes(words: &[u32; 8]) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (i, &w) in words.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&w.to_le_bytes());
        }
        out
    }

    fn compress_chunk(&self, chunk: &[u8], chunk_counter: u64, is_root: bool) -> [u32; 8] {
        let mut cv = BLAKE3_IV;
        if chunk.is_empty() {
            let block = [0u8; 64];
            let flags = FLAG_CHUNK_START | FLAG_CHUNK_END | if is_root { FLAG_ROOT } else { 0 };
            return self
                .compress_cv_native(&cv, &block, chunk_counter, 0, flags)
                .expect("admitted native noble_blake3_compress empty chunk");
        }
        let num_blocks = chunk.len().div_ceil(BLAKE3_BLOCK_LEN);
        for block_idx in 0..num_blocks {
            let start = block_idx * BLAKE3_BLOCK_LEN;
            let end = (start + BLAKE3_BLOCK_LEN).min(chunk.len());
            let slice = &chunk[start..end];
            let mut block = [0u8; 64];
            block[..slice.len()].copy_from_slice(slice);
            let mut flags = 0u32;
            if block_idx == 0 {
                flags |= FLAG_CHUNK_START;
            }
            if block_idx + 1 == num_blocks {
                flags |= FLAG_CHUNK_END;
                if is_root {
                    flags |= FLAG_ROOT;
                }
            }
            cv = self
                .compress_cv_native(&cv, &block, chunk_counter, slice.len() as u32, flags)
                .expect("admitted native noble_blake3_compress chunk block");
        }
        cv
    }

    fn compress_parent(&self, left: &[u32; 8], right: &[u32; 8], is_root: bool) -> [u32; 8] {
        let mut block = [0u8; 64];
        block[0..32].copy_from_slice(&Self::words_to_bytes(left));
        block[32..64].copy_from_slice(&Self::words_to_bytes(right));
        let flags = FLAG_PARENT | if is_root { FLAG_ROOT } else { 0 };
        self.compress_cv_native(&BLAKE3_IV, &block, 0, 64, flags)
            .expect("admitted native noble_blake3_compress parent node")
    }
}

impl HashKernelPort for AdmittedNpkgHashKernel {
    fn blake3_256(&self, data: &[u8]) -> [u8; 32] {
        if data.len() <= BLAKE3_CHUNK_LEN {
            let root_cv = self.compress_chunk(data, 0, true);
            return Self::words_to_bytes(&root_cv);
        }

        // Standard BLAKE3 Merkle-tree stack reduction (official BLAKE3 spec §2.1).
        let mut cv_stack: Vec<[u32; 8]> = Vec::with_capacity(54);
        let num_chunks = data.len().div_ceil(BLAKE3_CHUNK_LEN);
        for chunk_idx in 0..num_chunks {
            let start = chunk_idx * BLAKE3_CHUNK_LEN;
            let end = (start + BLAKE3_CHUNK_LEN).min(data.len());
            let mut new_cv = self.compress_chunk(&data[start..end], chunk_idx as u64, false);
            let is_last_chunk = chunk_idx + 1 == num_chunks;
            if !is_last_chunk {
                let mut total_chunks = (chunk_idx as u64) + 1;
                while (total_chunks & 1) == 0 {
                    let left = cv_stack.pop().expect("cv_stack non-empty");
                    new_cv = self.compress_parent(&left, &new_cv, false);
                    total_chunks >>= 1;
                }
                cv_stack.push(new_cv);
            } else {
                // Final chunk: fold remaining stack entries right-to-left, setting ROOT on final parent.
                while let Some(left) = cv_stack.pop() {
                    let is_root = cv_stack.is_empty();
                    new_cv = self.compress_parent(&left, &new_cv, is_root);
                }
                return Self::words_to_bytes(&new_cv);
            }
        }
        unreachable!("non-empty multi-chunk loop always returns on final chunk")
    }

    fn shake256_xof(&self, data: &[u8], out: &mut [u8]) {
        shake256(data, out);
    }
}

/// [`LmsVerifierPort`] backed by an admitted native `.npkg` v3 `lms_ct_root_eq_exec` symbol.
pub struct AdmittedNpkgLmsVerifier {
    runtime: Arc<AdmittedStoreWorldRuntime>,
    ct_root_symbol: String,
}

impl AdmittedNpkgLmsVerifier {
    pub fn new(runtime: Arc<AdmittedStoreWorldRuntime>) -> Result<Self, DogfoodRuntimeError> {
        Self::with_symbol(runtime, "lms_ct_root_eq_exec")
    }

    pub fn with_symbol(
        runtime: Arc<AdmittedStoreWorldRuntime>,
        symbol: &str,
    ) -> Result<Self, DogfoodRuntimeError> {
        if runtime.symbol_info(symbol).is_none() {
            return Err(DogfoodRuntimeError::new(
                crate::dogfood_runtime::E_DOGFOOD_UNKNOWN_SYMBOL,
                format!("admitted runtime missing LMS CT root symbol `{symbol}`"),
            ));
        }
        Ok(Self {
            runtime,
            ct_root_symbol: symbol.to_string(),
        })
    }

    /// Execute the admitted native x86-64 `lms_ct_root_eq_exec` kernel over `(candidate, expected)`.
    ///
    /// Returns `Ok(true)` iff `rc == 0` AND the 8-byte sentinel auth token in `%out[0..8)` is
    /// preserved; returns `Ok(false)` iff `rc == -33` AND `%out[0..8)` was zeroed fail-closed.
    pub fn ct_root_eq_native(
        &self,
        candidate: &[u8; 32],
        expected: &[u8; 32],
    ) -> Result<bool, DogfoodRuntimeError> {
        let mut roots = [0u8; 64];
        roots[0..32].copy_from_slice(candidate);
        roots[32..64].copy_from_slice(expected);
        let mut out = [0u8; 64];
        out[0..8].copy_from_slice(&LMS_AUTH_TOKEN_SENTINEL.to_le_bytes());

        // SAFETY: `lms_ct_root_eq_exec` takes `@pre writable_const 0 64`,
        // `@pre writable_const 1 64`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw(&self.ct_root_symbol, &mut roots, &mut out, 0, 0)?
        };
        let out_token = u64::from_le_bytes(out[0..8].try_into().expect("8B"));
        if rc == 0 && out_token == LMS_AUTH_TOKEN_SENTINEL {
            Ok(true)
        } else if rc == -33 && out_token == 0 {
            Ok(false)
        } else {
            Err(DogfoodRuntimeError::new(
                "E_DOGFOOD_LMS_CT_PROTOCOL",
                format!(
                    "lms_ct_root_eq_exec returned inconsistent (rc={rc}, out_token=0x{out_token:x})"
                ),
            ))
        }
    }

    fn verify_lms_wire_with_native_root(
        &self,
        pk_wire: &[u8],
        sig_wire: &[u8],
        msg: &[u8],
    ) -> Result<(), LmsError> {
        let pk = parse_lms_pubkey_wire(pk_wire)
            .map_err(|e| LmsError::new("E_LMS_BAD_PUBKEY", format!("{e:?}")))?;
        let hdr = validate_lms_signature_wire(sig_wire)
            .map_err(|e| LmsError::new("E_LMS_BAD_SIG", format!("{e:?}")))?;
        if hdr.height != pk.height {
            return Err(LmsError::new(
                "E_LMS_TYPE_MISMATCH",
                "LMS signature tree height differs from public key",
            ));
        }
        let candidate_root = lms_compute_root_from_wire(&pk.tree_i, sig_wire, msg)
            .map_err(|e| LmsError::new("E_LMS_ROOT_COMPUTE", format!("{e:?}")))?;
        let matched = self
            .ct_root_eq_native(&candidate_root, &pk.root)
            .map_err(|e| LmsError::new("E_LMS_NATIVE_KERNEL", e.to_string()))?;
        if !matched {
            return Err(LmsError::new(
                "E_LMS_ROOT_MISMATCH",
                "admitted native lms_ct_root_eq_exec rejected mismatched Merkle root (rc=-33)",
            ));
        }
        Ok(())
    }
}

impl LmsVerifierPort for AdmittedNpkgLmsVerifier {
    fn verify_lms(
        &self,
        pk: &LmsPublicKey,
        msg: &[u8],
        sig: &LmsSignature,
    ) -> Result<(), LmsError> {
        let pk_wire = pk.to_bytes();
        let sig_wire = sig.to_bytes();
        self.verify_lms_wire_with_native_root(&pk_wire, &sig_wire, msg)
    }

    fn verify_hss(
        &self,
        pk: &HssPublicKey,
        msg: &[u8],
        sig: &HssSignature,
    ) -> Result<(), LmsError> {
        let pk_wire = pk.to_bytes();
        let sig_wire = sig.to_bytes();
        let _top_pk = parse_hss_l2_pubkey_wire(&pk_wire)
            .map_err(|e| LmsError::new("E_HSS_BAD_PUBKEY", format!("{e:?}")))?;
        let layout = validate_hss_l2_signature_wire(&sig_wire)
            .map_err(|e| LmsError::new("E_HSS_BAD_SIG", format!("{e:?}")))?;

        let top_pk_56 = &pk_wire[4..60];
        let parent_sig = &sig_wire[4..layout.sig0_end];
        let child_pk = &sig_wire[layout.sig0_end..layout.child_pk_end];
        let child_sig = &sig_wire[layout.child_pk_end..];

        // Level 0: parent LMS key signs child 56-byte LMS public key (checked by native lms_ct_root_eq_exec).
        self.verify_lms_wire_with_native_root(top_pk_56, parent_sig, child_pk)?;
        // Level 1: child LMS key signs message (checked by native lms_ct_root_eq_exec).
        self.verify_lms_wire_with_native_root(child_pk, child_sig, msg)
    }
}
