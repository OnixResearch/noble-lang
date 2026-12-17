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

/// Stable fail-closed error code emitted when untrusted in-guest self-measurement
/// attempts to satisfy an authoritative PVH release boot-attestation gate.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE: &'static str =
    "E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE";

/// Stable fail-closed error code when external host/VMM pre-boot verification is incomplete.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOOT_ATTEST_INCOMPLETE_EXTERNAL_HOST: &'static str =
    "E_BOOT_ATTEST_INCOMPLETE_EXTERNAL_HOST";

/// Stable fail-closed error code when hardware TEE quote / PT audit verification is incomplete.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE: &'static str =
    "E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE";

/// Closed enum typing the authority backing a PVH boot-attestation claim (`r[PVHNET-ATTEST-01]`).
///
/// Explicitly makes it unrepresentable for unverified in-guest self-measurement
/// (`InGuestSelfMeasuredNonAuthoritative`) to masquerade as an external host VMM
/// audit (`HostVmmVerifiedExternal`) or hardware TEE quote (`HardwareTeeQuote`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootAttestAuthority {
    /// External host/VMM pre-boot ELF + static 4-level page-table audit + BLAKE3 pinning
    /// performed outside the guest before vCPU entry.
    HostVmmVerifiedExternal {
        pvh_pt_audit_passed: bool,
        boot_image_blake3_verified: bool,
    },
    /// Hardware TEE measured-boot quote (e.g., AMD SEV-SNP / Intel TDX / oreboot SPI RoT)
    /// bound to the audited static PVH page-table layout.
    HardwareTeeQuote {
        tee_quote_verified: bool,
        pvh_pt_audit_passed: bool,
    },
    /// In-guest RX self-measurement executed by unverified guest boot code.
    /// Diagnostic only: NEVER authoritative for release boot attestation.
    InGuestSelfMeasuredNonAuthoritative {
        guest_rx_hash_matched: bool,
    },
}

/// Fail-closed rejection reasons for [`require_authoritative_boot_attest`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BootAttestAuthorityError {
    /// `E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE`: in-guest self-measurement cannot be
    /// promoted to authoritative release boot attestation.
    SelfMeasureNonAuthoritative,
    /// `E_BOOT_ATTEST_INCOMPLETE_EXTERNAL_HOST`: external host/VMM audit flags incomplete.
    IncompleteExternalHostVerification,
    /// `E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE`: hardware TEE quote or PT audit flags incomplete.
    IncompleteHardwareTeeQuote,
}

#[cfg(verus_keep_ghost)]
verus! {

/// Pure specification of whether a [`BootAttestAuthority`] is authoritative for
/// PVH release boot attestation.
pub open spec fn spec_boot_attest_authoritative(auth: BootAttestAuthority) -> bool {
    match auth {
        BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        } => pvh_pt_audit_passed && boot_image_blake3_verified,
        BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified,
            pvh_pt_audit_passed,
        } => tee_quote_verified && pvh_pt_audit_passed,
        BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
            guest_rx_hash_matched: _,
        } => false,
    }
}

/// Pure total mapping from [`PvhBootAttestation`] to [`BootAttestAuthority`].
pub open spec fn spec_classify_pvh_boot_attestation(
    att: PvhBootAttestation,
) -> BootAttestAuthority {
    match att {
        PvhBootAttestation::HostPreBootVerified {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        } => BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        },
        PvhBootAttestation::HardwareRootAttested {
            hardware_quote_verified,
            pvh_pt_audit_passed,
        } => BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified: hardware_quote_verified,
            pvh_pt_audit_passed,
        },
        PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
            guest_rx_hash_matched,
        } => BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
            guest_rx_hash_matched,
        },
    }
}

/// Non-promotability theorem: `InGuestSelfMeasuredNonAuthoritative` can NEVER be
/// authoritative for release boot attestation, even if `guest_rx_hash_matched == true`.
pub proof fn lemma_self_measured_never_authoritative(guest_rx_hash_matched: bool)
    ensures
        !spec_boot_attest_authoritative(
            BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
                guest_rx_hash_matched,
            },
        ),
{
}

/// Soundness theorem: any authoritative [`BootAttestAuthority`] MUST be backed by
/// verified external host/VMM pre-boot checks or a verified hardware TEE quote,
/// with the static PVH page-table audit passed.
pub proof fn lemma_boot_attest_authoritative_requires_external_or_tee(
    auth: BootAttestAuthority,
)
    requires
        spec_boot_attest_authoritative(auth),
    ensures
        match auth {
            BootAttestAuthority::HostVmmVerifiedExternal {
                pvh_pt_audit_passed,
                boot_image_blake3_verified,
            } => pvh_pt_audit_passed && boot_image_blake3_verified,
            BootAttestAuthority::HardwareTeeQuote {
                tee_quote_verified,
                pvh_pt_audit_passed,
            } => tee_quote_verified && pvh_pt_audit_passed,
            BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
                guest_rx_hash_matched: _,
            } => false,
        },
{
}

/// Equivalence theorem: classifying a [`PvhBootAttestation`] into [`BootAttestAuthority`]
/// preserves release-gate authorization exactly.
pub proof fn lemma_classify_preserves_release_gate(att: PvhBootAttestation)
    ensures
        spec_boot_attest_authoritative(spec_classify_pvh_boot_attestation(att))
            == spec_attestation_satisfies_release_gate(att),
{
}

} // verus!

/// Returns `true` iff `authority` is authoritative for PVH release boot attestation.
/// Proved `false` for all `BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative` values.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_boot_attest_authoritative(authority),
            match authority {
                BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
                    guest_rx_hash_matched: _,
                } => res == false,
                BootAttestAuthority::HostVmmVerifiedExternal {
                    pvh_pt_audit_passed,
                    boot_image_blake3_verified,
                } => res == (pvh_pt_audit_passed && boot_image_blake3_verified),
                BootAttestAuthority::HardwareTeeQuote {
                    tee_quote_verified,
                    pvh_pt_audit_passed,
                } => res == (tee_quote_verified && pvh_pt_audit_passed),
            },
    )
)]
pub fn boot_attest_authoritative(authority: BootAttestAuthority) -> bool {
    match authority {
        BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        } => pvh_pt_audit_passed && boot_image_blake3_verified,
        BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified,
            pvh_pt_audit_passed,
        } => tee_quote_verified && pvh_pt_audit_passed,
        BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
            guest_rx_hash_matched: _,
        } => false,
    }
}

/// Fail-closed release gate for [`BootAttestAuthority`].
/// Always refuses `InGuestSelfMeasuredNonAuthoritative` with
/// `Err(BootAttestAuthorityError::SelfMeasureNonAuthoritative)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_boot_attest_authoritative(authority),
            match authority {
                BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
                    guest_rx_hash_matched: _,
                } => res == Err(BootAttestAuthorityError::SelfMeasureNonAuthoritative),
                BootAttestAuthority::HostVmmVerifiedExternal {
                    pvh_pt_audit_passed,
                    boot_image_blake3_verified,
                } => {
                    if pvh_pt_audit_passed && boot_image_blake3_verified {
                        res == Ok(())
                    } else {
                        res == Err(BootAttestAuthorityError::IncompleteExternalHostVerification)
                    }
                },
                BootAttestAuthority::HardwareTeeQuote {
                    tee_quote_verified,
                    pvh_pt_audit_passed,
                } => {
                    if tee_quote_verified && pvh_pt_audit_passed {
                        res == Ok(())
                    } else {
                        res == Err(BootAttestAuthorityError::IncompleteHardwareTeeQuote)
                    }
                },
            },
    )
)]
pub fn require_authoritative_boot_attest(
    authority: BootAttestAuthority,
) -> Result<(), BootAttestAuthorityError> {
    match authority {
        BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        } => {
            if pvh_pt_audit_passed && boot_image_blake3_verified {
                Ok(())
            } else {
                Err(BootAttestAuthorityError::IncompleteExternalHostVerification)
            }
        }
        BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified,
            pvh_pt_audit_passed,
        } => {
            if tee_quote_verified && pvh_pt_audit_passed {
                Ok(())
            } else {
                Err(BootAttestAuthorityError::IncompleteHardwareTeeQuote)
            }
        }
        BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
            guest_rx_hash_matched: _,
        } => Err(BootAttestAuthorityError::SelfMeasureNonAuthoritative),
    }
}

/// Converts a legacy [`PvhBootAttestation`] into the closed [`BootAttestAuthority`] enum
/// without ever promoting in-guest self-measurement.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_classify_pvh_boot_attestation(attestation),
            spec_boot_attest_authoritative(res)
                == spec_attestation_satisfies_release_gate(attestation),
    )
)]
pub fn classify_pvh_boot_attestation(attestation: PvhBootAttestation) -> BootAttestAuthority {
    match attestation {
        PvhBootAttestation::HostPreBootVerified {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        } => BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed,
            boot_image_blake3_verified,
        },
        PvhBootAttestation::HardwareRootAttested {
            hardware_quote_verified,
            pvh_pt_audit_passed,
        } => BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified: hardware_quote_verified,
            pvh_pt_audit_passed,
        },
        PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
            guest_rx_hash_matched,
        } => BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
            guest_rx_hash_matched,
        },
    }
}

/// Maps a [`BootAttestAuthorityError`] to its canonical stable error code string.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match err {
                BootAttestAuthorityError::SelfMeasureNonAuthoritative =>
                    res == E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE,
                BootAttestAuthorityError::IncompleteExternalHostVerification =>
                    res == E_BOOT_ATTEST_INCOMPLETE_EXTERNAL_HOST,
                BootAttestAuthorityError::IncompleteHardwareTeeQuote =>
                    res == E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE,
            },
    )
)]
pub const fn boot_attest_authority_error_code(err: BootAttestAuthorityError) -> &'static str {
    match err {
        BootAttestAuthorityError::SelfMeasureNonAuthoritative => {
            E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE
        }
        BootAttestAuthorityError::IncompleteExternalHostVerification => {
            E_BOOT_ATTEST_INCOMPLETE_EXTERNAL_HOST
        }
        BootAttestAuthorityError::IncompleteHardwareTeeQuote => {
            E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn boot_attest_authority_refuses_in_guest_self_measurement_fail_closed() {
        for matched in [false, true] {
            let self_auth = BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
                guest_rx_hash_matched: matched,
            };
            assert!(!boot_attest_authoritative(self_auth));
            let err = require_authoritative_boot_attest(self_auth)
                .expect_err("self-measurement must never be authoritative");
            assert_eq!(err, BootAttestAuthorityError::SelfMeasureNonAuthoritative);
            assert_eq!(
                boot_attest_authority_error_code(err),
                E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE
            );
        }

        let host_ok = BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed: true,
            boot_image_blake3_verified: true,
        };
        assert!(boot_attest_authoritative(host_ok));
        assert_eq!(require_authoritative_boot_attest(host_ok), Ok(()));

        let host_bad = BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed: true,
            boot_image_blake3_verified: false,
        };
        assert!(!boot_attest_authoritative(host_bad));
        assert_eq!(
            require_authoritative_boot_attest(host_bad),
            Err(BootAttestAuthorityError::IncompleteExternalHostVerification)
        );

        let tee_ok = BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified: true,
            pvh_pt_audit_passed: true,
        };
        assert!(boot_attest_authoritative(tee_ok));
        assert_eq!(require_authoritative_boot_attest(tee_ok), Ok(()));

        let tee_bad = BootAttestAuthority::HardwareTeeQuote {
            tee_quote_verified: false,
            pvh_pt_audit_passed: true,
        };
        assert!(!boot_attest_authoritative(tee_bad));
        assert_eq!(
            require_authoritative_boot_attest(tee_bad),
            Err(BootAttestAuthorityError::IncompleteHardwareTeeQuote)
        );

        let classified_self = classify_pvh_boot_attestation(
            PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
                guest_rx_hash_matched: true,
            },
        );
        assert!(!boot_attest_authoritative(classified_self));
        assert_eq!(
            require_authoritative_boot_attest(classified_self),
            Err(BootAttestAuthorityError::SelfMeasureNonAuthoritative)
        );
    }
}
