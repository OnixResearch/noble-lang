//! Verus-verified `#![no_std]` PVH Boot Attestation Release-Gate Core.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero `unsafe`, zero proof bypasses,
//! and zero lint suppressions.
//!
//! Proves:
//! - Explicit separation between host/VMM pre-boot verification
//!   (`HostPreBootVerified`), hardware root-of-trust attestation
//!   (`HardwareRootAttested`), and untrusted in-guest diagnostic self-measurement
//!   (`InGuestSelfMeasuredDiagnostic`).
//! - `InGuestSelfMeasuredDiagnostic` alone can NEVER satisfy the release gate
//!   (`lemma_in_guest_diagnostic_never_satisfies_release_gate`), even when
//!   `guest_rx_hash_matched == true`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Closed enum separating trusted pre-boot / hardware PVH boot attestation from
/// untrusted in-guest self-measurement diagnostics.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PvhBootAttestation {
    /// Host/VMM pre-boot verification via static PVH ELF + 4-level page-table audit
    /// and pre-boot image BLAKE3 pinning before guest execution begins.
    HostPreBootVerified {
        pvh_pt_audit_passed: bool,
        boot_image_blake3_verified: bool,
    },
    /// Hardware measured-boot attestation (e.g., SEV-SNP / TDX / oreboot SPI root)
    /// bound to the audited static PVH page-table layout.
    HardwareRootAttested {
        hardware_quote_verified: bool,
        pvh_pt_audit_passed: bool,
    },
    /// Diagnostic RX self-measurement computed by unverified in-guest boot code.
    /// Explicitly untrusted for release attestation because compromised guest boot
    /// code can forge its own self-measurement.
    InGuestSelfMeasuredDiagnostic {
        guest_rx_hash_matched: bool,
    },
}

/// Fail-closed release-gate rejection reasons for [`PvhBootAttestation`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootAttestationGateError {
    DiagnosticSelfMeasurementForbidden,
    IncompleteHostPreBootVerification,
    IncompleteHardwareAttestation,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure specification of when a [`PvhBootAttestation`] satisfies the release gate.
pub open spec fn spec_attestation_satisfies_release_gate(att: PvhBootAttestation) -> bool {
    match att {
        PvhBootAttestation::HostPreBootVerified {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        } => pvh_pt_audit_passed && boot_image_blake3_verified,
        PvhBootAttestation::HardwareRootAttested {
            hardware_quote_verified,
            pvh_pt_audit_passed,
        } => hardware_quote_verified && pvh_pt_audit_passed,
        PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
            guest_rx_hash_matched: _,
        } => false,
    }
}

/// Non-bypassability theorem: `InGuestSelfMeasuredDiagnostic` alone can NEVER
/// satisfy hardware/pre-boot release attestation, regardless of whether the
/// guest self-reported RX hash matched.
pub proof fn lemma_in_guest_diagnostic_never_satisfies_release_gate(
    guest_rx_hash_matched: bool,
)
    ensures
        !spec_attestation_satisfies_release_gate(
            PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
                guest_rx_hash_matched,
            },
        ),
{
}

/// Both trusted roots require the static PVH page-table audit to have passed.
pub proof fn lemma_release_gate_requires_pt_audit(att: PvhBootAttestation)
    requires
        spec_attestation_satisfies_release_gate(att),
    ensures
        match att {
            PvhBootAttestation::HostPreBootVerified {
                pvh_pt_audit_passed,
                boot_image_blake3_verified,
            } => pvh_pt_audit_passed && boot_image_blake3_verified,
            PvhBootAttestation::HardwareRootAttested {
                hardware_quote_verified,
                pvh_pt_audit_passed,
            } => hardware_quote_verified && pvh_pt_audit_passed,
            PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
                guest_rx_hash_matched: _,
            } => false,
        },
{
}

} // verus!

/// Evaluates whether a [`PvhBootAttestation`] satisfies the hardware/pre-boot
/// release gate, failing closed on any in-guest diagnostic self-measurement or
/// incomplete verification.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_attestation_satisfies_release_gate(attestation),
            match attestation {
                PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
                    guest_rx_hash_matched: _,
                } => res == Err(BootAttestationGateError::DiagnosticSelfMeasurementForbidden),
                PvhBootAttestation::HostPreBootVerified {
                    pvh_pt_audit_passed,
                    boot_image_blake3_verified,
                } => {
                    if pvh_pt_audit_passed && boot_image_blake3_verified {
                        res == Ok(())
                    } else {
                        res == Err(BootAttestationGateError::IncompleteHostPreBootVerification)
                    }
                },
                PvhBootAttestation::HardwareRootAttested {
                    hardware_quote_verified,
                    pvh_pt_audit_passed,
                } => {
                    if hardware_quote_verified && pvh_pt_audit_passed {
                        res == Ok(())
                    } else {
                        res == Err(BootAttestationGateError::IncompleteHardwareAttestation)
                    }
                },
            },
    )
)]
pub fn attestation_satisfies_release_gate(
    attestation: PvhBootAttestation,
) -> Result<(), BootAttestationGateError> {
    match attestation {
        PvhBootAttestation::HostPreBootVerified {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        } => {
            if pvh_pt_audit_passed && boot_image_blake3_verified {
                Ok(())
            } else {
                Err(BootAttestationGateError::IncompleteHostPreBootVerification)
            }
        }
        PvhBootAttestation::HardwareRootAttested {
            hardware_quote_verified,
            pvh_pt_audit_passed,
        } => {
            if hardware_quote_verified && pvh_pt_audit_passed {
                Ok(())
            } else {
                Err(BootAttestationGateError::IncompleteHardwareAttestation)
            }
        }
        PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
            guest_rx_hash_matched: _,
        } => Err(BootAttestationGateError::DiagnosticSelfMeasurementForbidden),
    }
}
