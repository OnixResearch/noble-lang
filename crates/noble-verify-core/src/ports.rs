#![forbid(unsafe_code)]
//! Shared `#![no_std]` + `alloc` Hexagonal Port contract for Noble verification cores.
//!
//! Decouples pure deterministic verification logic from concrete cryptographic primitives,
//! container verification engines, content-addressed byte stores, and monotonic clocks so
//! future Lean-proved `.nssa` kernels (`noble_blake3_compress`, `noble_keccak_f1600`,
//! `lms_verify.nssa`) can drop in behind identical zero-POSIX trait boundaries.
//!
//! TCB Invariants:
//! - Strict `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`.
//! - Zero `serde`, zero POSIX/OS/filesystem calls, zero `#[allow(...)]`, zero `..` wildcards,
//!   zero raw `bool` parameters.

use alloc::vec::Vec;

use crate::npkg_core::{
    verify_npkg_container_bytes, NpkgContainerView, NpkgCoreAuth, NpkgCoreError,
};
use crate::pqc_lms::{
    shake256, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature, LmsError,
    LmsPublicKey, LmsSignature,
};

/// Hexagonal port for cryptographic hash & XOF kernels (`BLAKE3-256` and `NIST FIPS 202 SHAKE256`).
///
/// Designed so pure-Rust reference implementations can be swapped for Lean-proved `.nssa`
/// native kernels (`noble_blake3_compress`, `noble_keccak_f1600`) without changing callers.
pub trait HashKernelPort {
    /// Computes the 32-byte `BLAKE3-256` digest of `data`.
    fn blake3_256(&self, data: &[u8]) -> [u8; 32];

    /// Computes the `NIST FIPS 202 SHAKE256` extendable-output digest of `data` into `out`.
    fn shake256_xof(&self, data: &[u8], out: &mut [u8]);
}

/// Default pure-Rust `#![no_std]` implementation of [`HashKernelPort`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustHashKernel;

impl RustHashKernel {
    pub const fn new() -> Self {
        Self
    }
}

impl HashKernelPort for RustHashKernel {
    fn blake3_256(&self, data: &[u8]) -> [u8; 32] {
        *blake3::hash(data).as_bytes()
    }

    fn shake256_xof(&self, data: &[u8], out: &mut [u8]) {
        shake256(data, out);
    }
}

/// Hexagonal port for post-quantum `NIST SP 800-208` / `RFC 8554` 1-level LMS and 2-level HSS
/// signature verification.
pub trait LmsVerifierPort {
    /// Verifies a 1-level `LMS_SHAKE_M32_H5` or `LMS_SHAKE_M32_H10` signature over `msg`.
    fn verify_lms(
        &self,
        pk: &LmsPublicKey,
        msg: &[u8],
        sig: &LmsSignature,
    ) -> Result<(), LmsError>;

    /// Verifies a 2-level `HSS (L = 2)` signature over `msg`.
    fn verify_hss(
        &self,
        pk: &HssPublicKey,
        msg: &[u8],
        sig: &HssSignature,
    ) -> Result<(), LmsError>;
}

/// Default pure-Rust `#![no_std]` implementation of [`LmsVerifierPort`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustLmsVerifier;

impl RustLmsVerifier {
    pub const fn new() -> Self {
        Self
    }
}

impl LmsVerifierPort for RustLmsVerifier {
    fn verify_lms(
        &self,
        pk: &LmsPublicKey,
        msg: &[u8],
        sig: &LmsSignature,
    ) -> Result<(), LmsError> {
        let _verified = verify_lms_signature(pk, sig, msg)?;
        Ok(())
    }

    fn verify_hss(
        &self,
        pk: &HssPublicKey,
        msg: &[u8],
        sig: &HssSignature,
    ) -> Result<(), LmsError> {
        let _verified = verify_hss_signature(pk, msg, sig)?;
        Ok(())
    }
}

/// Hexagonal port for zero-POSIX `.npkg` v1/v2 container structural & cryptographic verification.
pub trait NpkgVerifierPort {
    /// Verifies binary container integrity and closed-enum authentication against `auth`.
    fn verify_container<'a>(
        &self,
        bytes: &'a [u8],
        auth: &NpkgCoreAuth<'_>,
    ) -> Result<NpkgContainerView<'a>, NpkgCoreError>;
}

/// Default pure-Rust `#![no_std]` implementation of [`NpkgVerifierPort`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustNpkgVerifier;

impl RustNpkgVerifier {
    pub const fn new() -> Self {
        Self
    }
}

impl NpkgVerifierPort for RustNpkgVerifier {
    fn verify_container<'a>(
        &self,
        bytes: &'a [u8],
        auth: &NpkgCoreAuth<'_>,
    ) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
        verify_npkg_container_bytes(bytes, auth)
    }
}

/// Hexagonal port for pure content-addressed byte loading (strictly 32-byte digest keys,
/// zero filesystem paths or ambient OS state).
pub trait ArtifactByteSourcePort {
    /// Loads the raw bytes identified by the 32-byte content-addressed digest `id`.
    fn load_bytes(&self, id: &[u8; 32]) -> Result<Vec<u8>, NpkgCoreError>;
}

/// Hexagonal port for explicit monotonic clock queries (forbids ambient wall-clock reads
/// inside pure verification cores).
pub trait MonotonicClockPort {
    /// Returns a monotonically non-decreasing timestamp in whole seconds.
    fn now_secs(&self) -> u64;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::npkg_core::NpkgCoreErrorKind;
    use crate::pqc_lms::{
        shake256_32, LmsTreeHeight, E_LMS_ROOT_MISMATCH, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
    };
    use alloc::{collections::BTreeMap, vec};

    struct FixedClock {
        secs: u64,
    }

    impl MonotonicClockPort for FixedClock {
        fn now_secs(&self) -> u64 {
            self.secs
        }
    }

    struct InMemoryByteSource {
        entries: BTreeMap<[u8; 32], Vec<u8>>,
    }

    impl ArtifactByteSourcePort for InMemoryByteSource {
        fn load_bytes(&self, id: &[u8; 32]) -> Result<Vec<u8>, NpkgCoreError> {
            self.entries.get(id).cloned().ok_or_else(|| {
                NpkgCoreError::new(
                    NpkgCoreErrorKind::ArtifactHashMismatch,
                    "artifact digest not present in in-memory byte source",
                )
            })
        }
    }

    #[test]
    fn rust_hash_kernel_matches_blake3_and_shake256() {
        let kernel = RustHashKernel::new();
        let input = b"noble-verify-core-hexagonal-port";
        assert_eq!(kernel.blake3_256(input), *blake3::hash(input).as_bytes());

        let mut xof_out = [0u8; 32];
        kernel.shake256_xof(input, &mut xof_out);
        assert_eq!(xof_out, shake256_32(input));
    }

    #[test]
    fn rust_lms_verifier_rejects_forged_signature_fail_closed() {
        let verifier = RustLmsVerifier::new();

        let mut pk_raw = [0u8; 56];
        pk_raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        pk_raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        pk_raw[8..24].copy_from_slice(&[0x11u8; 16]);
        pk_raw[24..56].copy_from_slice(&[0x22u8; 32]);
        let pk = LmsPublicKey::from_bytes(&pk_raw).expect("valid synthetic pk");
        assert_eq!(pk.tree_height(), LmsTreeHeight::H5);

        let mut sig_raw = vec![0u8; 1292];
        sig_raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_raw[1128..1132].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let sig = LmsSignature::from_bytes(&sig_raw).expect("valid synthetic sig shape");

        let err = verifier
            .verify_lms(&pk, b"forged-message", &sig)
            .expect_err("forged LMS signature must fail closed");
        assert_eq!(err.code, E_LMS_ROOT_MISMATCH);
    }

    #[test]
    fn rust_npkg_verifier_byte_source_and_clock_ports_work_in_memory() {
        let hasher = RustHashKernel::new();
        let clock = FixedClock { secs: 1_700_000_042 };
        assert_eq!(clock.now_secs(), 1_700_000_042);

        let raw = b"not-a-valid-npkg".to_vec();
        let id = hasher.blake3_256(&raw);
        let mut entries = BTreeMap::new();
        entries.insert(id, raw.clone());
        let source = InMemoryByteSource { entries };

        let loaded = source.load_bytes(&id).expect("load by digest succeeds");
        assert_eq!(loaded, raw);
        let missing = source
            .load_bytes(&[0xFFu8; 32])
            .expect_err("unknown digest must fail closed");
        assert_eq!(missing.kind, NpkgCoreErrorKind::ArtifactHashMismatch);

        let npkg_verifier = RustNpkgVerifier::new();
        let auth = NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: [0u8; 32],
            expected_exec_text_blake3: [0u8; 32],
            expected_artifact_blake3: None,
        };
        let err = npkg_verifier
            .verify_container(&loaded, &auth)
            .expect_err("truncated non-npkg must fail closed");
        assert_eq!(err.kind, NpkgCoreErrorKind::TooShort);
    }
}
