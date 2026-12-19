#![forbid(unsafe_code)]
//! E2E test suite verifying:
//! 1. Proof-bound AMD SEV-SNP `REPORT_DATA` + Verus `PvhBootAttestation` positive & 10 fail-closed
//!    negative controls over the 73,728 B Pure Noble OS Static-PVH ELF64 layout.
//! 2. 1,000x Real-Time Bare-Metal Deterministic Simulation Testing (DST) across 512 seeded
//!    campaigns (122,880 virtual-clock operations), paired same-seed bit-exact replayability,
//!    0 invariant violations, 0 silent corruptions, and >= 1,000x virtual/wall speedup.

use noble_chaoscontrol_dst::baremetal_dst_1000x::{
    run_baremetal_dst_campaign_suite, run_baremetal_dst_campaign_suite_with_workers,
    run_baremetal_dst_seed, verify_seed_replayability, BaremetalDstConfig,
};
use noble_chaoscontrol_dst::pvh_dst::{
    audit_pure_noble_os_pvh_elf, flip_rx_bit, tamper_guard_page_present, tamper_pt_load_wx,
    PURE_NOBLE_OS_BOOT_LAYOUT, PURE_NOBLE_OS_ELF_BYTES, PURE_NOBLE_OS_ENTRY_VADDR,
    PURE_NOBLE_OS_GUARD_VADDR, PURE_NOBLE_OS_KERNEL_FILE_OFFSET, PURE_NOBLE_OS_KERNEL_LEN,
    PURE_NOBLE_OS_PML4_VADDR,
};
use noble_chaoscontrol_dst::sev_snp_attest::{
    admit_pvh_enclave_attestation, build_canonical_pure_noble_os_pvh_elf,
    build_deterministic_sev_snp_report, compute_sev_snp_report_data, parse_sev_snp_report,
    AdmittedTrustMode, AttestationEvidenceMode, DeterministicHarnessVcekVerifier,
    FourLayerProofRoot, PvhAuditBindingFacts, SevSnpAttestError, UnavailableHardwareVcekVerifier,
    SEV_SNP_MEASUREMENT_LEN, SEV_SNP_MEASUREMENT_OFFSET, SEV_SNP_POLICY_DEBUG_BIT,
    SEV_SNP_REPORT_BYTES, SEV_SNP_REPORT_DATA_OFFSET, SEV_SNP_SIGNED_BODY_BYTES,
};
use noble_pcc_core::boot_attest_core::{
    BootAttestAuthority, BootAttestAuthorityError, BootAttestationGateError, PvhBootAttestation,
    E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE, E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE,
};
use noble_pcc_core::pvh_pt_audit::BootError;

fn fixture_proof_root() -> FourLayerProofRoot {
    FourLayerProofRoot {
        spec_id: *blake3::hash(b"noble-spec/v1:pure-noble-os").as_bytes(),
        contract_id: *blake3::hash(b"noble-contract/v1:pure-noble-os").as_bytes(),
        abi_id: *blake3::hash(b"noble-abi/v1:x86_64-static-pvh").as_bytes(),
        pcc_receipt_blake3: *blake3::hash(b"noble-pcc-receipt/v1:triple-kernel").as_bytes(),
    }
}

fn fixture_launch_measurement(elf: &[u8]) -> [u8; SEV_SNP_MEASUREMENT_LEN] {
    let mut out = [0u8; SEV_SNP_MEASUREMENT_LEN];
    let mut xof = blake3::Hasher::new();
    xof.update(b"noble-sev-snp-launch-measurement-fixture/v1");
    xof.update(elf);
    xof.finalize_xof().fill(&mut out);
    out
}

fn fixture_chip_id() -> [u8; 64] {
    let mut chip = [0u8; 64];
    let mut xof = blake3::Hasher::new();
    xof.update(b"noble-sev-snp-chip-id-fixture/v1");
    xof.finalize_xof().fill(&mut chip);
    chip
}

const FIXTURE_GIT_COMMIT: &str = "f97a686e";

#[test]
fn sev_snp_host_pre_boot_verified_and_report_data_binding_sensitivity() {
    let elf = build_canonical_pure_noble_os_pvh_elf(2026);
    assert_eq!(elf.len(), PURE_NOBLE_OS_ELF_BYTES);

    let facts = audit_pure_noble_os_pvh_elf(&elf)
        .expect("canonical 73,728 B Pure Noble PVH ELF MUST pass Verus audit");
    assert_eq!(facts.boot_entry_vaddr, PURE_NOBLE_OS_ENTRY_VADDR);
    assert_eq!(facts.pml4_vaddr, PURE_NOBLE_OS_PML4_VADDR);
    assert_eq!(facts.guard_vaddr, PURE_NOBLE_OS_GUARD_VADDR);
    assert_eq!(facts.pt_load_count, 2);
    assert_eq!(facts.table_pages_visited, 4);
    assert_eq!(facts.exec_leaf_count, 12);
    assert!(facts.initial_embedded_mappings_only);

    let elf_blake3 = *blake3::hash(&elf).as_bytes();
    let root = fixture_proof_root();

    let admitted = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::HostPreBootVerifiedOnly {
            expected_elf_blake3: elf_blake3,
        },
        &UnavailableHardwareVcekVerifier,
    )
    .expect("HostPreBootVerifiedOnly MUST succeed on clean audited PVH ELF");

    assert_eq!(admitted.elf_blake3(), elf_blake3);
    assert_eq!(admitted.trust_mode(), AdmittedTrustMode::HostPreBootVerifiedOnly);
    assert!(
        !admitted.hardware_vcek_silicon_verified(),
        "HostPreBootVerifiedOnly MUST NEVER claim AMD VCEK silicon verification"
    );
    assert_eq!(
        admitted.verus_attestation(),
        PvhBootAttestation::HostPreBootVerified {
            pvh_pt_audit_passed: true,
            boot_image_blake3_verified: true,
        }
    );
    assert_eq!(
        admitted.verus_authority(),
        BootAttestAuthority::HostVmmVerifiedExternal {
            pvh_pt_audit_passed: true,
            boot_image_blake3_verified: true,
        }
    );
    assert_eq!(admitted.audit_facts().verified_kernel_len, PURE_NOBLE_OS_KERNEL_LEN);

    let receipt = admitted.to_receipt_json();
    assert_eq!(
        receipt.get("hardware_vcek_silicon_verified").and_then(|v| v.as_bool()),
        Some(false)
    );
    assert_eq!(
        receipt.get("trust_mode").and_then(|v| v.as_str()),
        Some("host_pre_boot_verified_only")
    );

    // Every single bound field MUST perturb the 64-byte REPORT_DATA digest!
    let base_facts = PvhAuditBindingFacts {
        entry_vaddr: PURE_NOBLE_OS_ENTRY_VADDR,
        pml4_vaddr: PURE_NOBLE_OS_PML4_VADDR,
        guard_vaddr: PURE_NOBLE_OS_GUARD_VADDR,
        verified_kernel_len: PURE_NOBLE_OS_KERNEL_LEN,
    };
    let base_rd = compute_sev_snp_report_data(&elf_blake3, &base_facts, &root, FIXTURE_GIT_COMMIT)
        .expect("base REPORT_DATA");
    assert_eq!(base_rd, admitted.report_data());

    let mut diff_elf = elf_blake3;
    diff_elf[0] ^= 0x01;
    assert_ne!(
        compute_sev_snp_report_data(&diff_elf, &base_facts, &root, FIXTURE_GIT_COMMIT).expect("elf"),
        base_rd
    );

    let mut diff_spec = root;
    diff_spec.spec_id[0] ^= 0x01;
    assert_ne!(
        compute_sev_snp_report_data(&elf_blake3, &base_facts, &diff_spec, FIXTURE_GIT_COMMIT)
            .expect("spec"),
        base_rd
    );

    let mut diff_contract = root;
    diff_contract.contract_id[0] ^= 0x01;
    assert_ne!(
        compute_sev_snp_report_data(&elf_blake3, &base_facts, &diff_contract, FIXTURE_GIT_COMMIT)
            .expect("contract"),
        base_rd
    );

    let mut diff_abi = root;
    diff_abi.abi_id[0] ^= 0x01;
    assert_ne!(
        compute_sev_snp_report_data(&elf_blake3, &base_facts, &diff_abi, FIXTURE_GIT_COMMIT)
            .expect("abi"),
        base_rd
    );

    let mut diff_rcpt = root;
    diff_rcpt.pcc_receipt_blake3[0] ^= 0x01;
    assert_ne!(
        compute_sev_snp_report_data(&elf_blake3, &base_facts, &diff_rcpt, FIXTURE_GIT_COMMIT)
            .expect("rcpt"),
        base_rd
    );

    assert_ne!(
        compute_sev_snp_report_data(&elf_blake3, &base_facts, &root, "deadbeef").expect("commit"),
        base_rd
    );

    let diff_guard = PvhAuditBindingFacts {
        entry_vaddr: base_facts.entry_vaddr,
        pml4_vaddr: base_facts.pml4_vaddr,
        guard_vaddr: base_facts.guard_vaddr + 0x1000,
        verified_kernel_len: base_facts.verified_kernel_len,
    };
    assert_ne!(
        compute_sev_snp_report_data(&elf_blake3, &diff_guard, &root, FIXTURE_GIT_COMMIT)
            .expect("guard"),
        base_rd
    );
}

#[test]
fn sev_snp_hardware_quote_positive_and_fail_closed_negative_controls() {
    let elf = build_canonical_pure_noble_os_pvh_elf(4242);
    let elf_blake3 = *blake3::hash(&elf).as_bytes();
    let root = fixture_proof_root();
    let launch_meas = fixture_launch_measurement(&elf);
    let chip_id = fixture_chip_id();

    let audit_facts = PvhAuditBindingFacts {
        entry_vaddr: PURE_NOBLE_OS_ENTRY_VADDR,
        pml4_vaddr: PURE_NOBLE_OS_PML4_VADDR,
        guard_vaddr: PURE_NOBLE_OS_GUARD_VADDR,
        verified_kernel_len: PURE_NOBLE_OS_KERNEL_LEN,
    };
    let expected_rd =
        compute_sev_snp_report_data(&elf_blake3, &audit_facts, &root, FIXTURE_GIT_COMMIT)
            .expect("expected REPORT_DATA");

    let raw_report = build_deterministic_sev_snp_report(
        expected_rd,
        launch_meas,
        chip_id,
        0x0300_0000_0000_0008,
        1,
        0x0003_0000, // SMT allowed, DEBUG=0
        0,           // VMPL=0
    );
    assert_eq!(raw_report.len(), SEV_SNP_REPORT_BYTES);
    let parsed = parse_sev_snp_report(&raw_report).expect("valid 1,184 B SNP report parses");
    assert_eq!(parsed.report_data, expected_rd);
    assert_eq!(parsed.measurement, launch_meas);
    assert_eq!(parsed.vmpl, 0);

    // Positive control: valid 1,184 B report with DeterministicHarnessVcekVerifier passes Verus gate,
    // while honestly reporting hardware_vcek_silicon_verified() == false!
    let admitted = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::SevSnpHardwareQuoteVerified {
            raw_report: &raw_report,
            expected_launch_measurement: launch_meas,
            expected_elf_blake3: Some(elf_blake3),
        },
        &DeterministicHarnessVcekVerifier,
    )
    .expect("valid SEV-SNP report must pass Verus HardwareRootAttested gate");
    assert_eq!(admitted.report_data(), expected_rd);
    assert_eq!(admitted.launch_measurement(), Some(launch_meas));
    assert_eq!(
        admitted.trust_mode(),
        AdmittedTrustMode::SevSnpDeterministicHarnessVerified
    );
    assert!(!admitted.hardware_vcek_silicon_verified());
    assert_eq!(
        admitted.verus_attestation(),
        PvhBootAttestation::HardwareRootAttested {
            hardware_quote_verified: true,
            pvh_pt_audit_passed: true,
        }
    );

    // Negative control 1: UnavailableHardwareVcekVerifier on non-SNP host MUST fail closed via Verus!
    let err_no_vcek = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::SevSnpHardwareQuoteVerified {
            raw_report: &raw_report,
            expected_launch_measurement: launch_meas,
            expected_elf_blake3: Some(elf_blake3),
        },
        &UnavailableHardwareVcekVerifier,
    )
    .expect_err("non-SNP host without VCEK MUST reject SevSnpHardwareQuoteVerified");
    assert_eq!(
        err_no_vcek,
        SevSnpAttestError::VerusBootGateRejected {
            gate_error: BootAttestationGateError::IncompleteHardwareAttestation,
            authority_error: BootAttestAuthorityError::IncompleteHardwareTeeQuote,
            error_code: E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE,
        }
    );

    // Negative control 2: 1-bit ELF RX tamper -> rejected fail-closed (both HostPreBoot and SEV-SNP)!
    let tampered_rx = flip_rx_bit(&elf, PURE_NOBLE_OS_KERNEL_FILE_OFFSET + 17, 3)
        .expect("flip 1 bit in verified RX kernel");
    let err_rx_host = admit_pvh_enclave_attestation(
        &tampered_rx,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::HostPreBootVerifiedOnly {
            expected_elf_blake3: elf_blake3,
        },
        &UnavailableHardwareVcekVerifier,
    )
    .expect_err("1-bit ELF tamper MUST fail HostPreBootVerifiedOnly");
    assert_eq!(
        err_rx_host,
        SevSnpAttestError::ElfBlake3Mismatch {
            expected: elf_blake3,
            actual: *blake3::hash(&tampered_rx).as_bytes(),
        }
    );

    let err_rx_snp = admit_pvh_enclave_attestation(
        &tampered_rx,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::SevSnpHardwareQuoteVerified {
            raw_report: &raw_report,
            expected_launch_measurement: launch_meas,
            expected_elf_blake3: None, // even without pinned elf_blake3, REPORT_DATA catches 1-bit tamper!
        },
        &DeterministicHarnessVcekVerifier,
    )
    .expect_err("1-bit ELF tamper MUST fail SEV-SNP REPORT_DATA binding");
    match err_rx_snp {
        SevSnpAttestError::ReportDataMismatch { expected, actual } => {
            assert_ne!(expected, actual);
            assert_eq!(actual, expected_rd);
        }
        other => panic!("expected ReportDataMismatch, got {other:?}"),
    }

    // Negative control 3: Mismatched REPORT_DATA (1-bit flip inside SNP report) -> rejected!
    let mut bad_rd_report = raw_report;
    bad_rd_report[SEV_SNP_REPORT_DATA_OFFSET + 63] ^= 0x80;
    let err_rd = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::SevSnpHardwareQuoteVerified {
            raw_report: &bad_rd_report,
            expected_launch_measurement: launch_meas,
            expected_elf_blake3: Some(elf_blake3),
        },
        &DeterministicHarnessVcekVerifier,
    )
    .expect_err("mismatched REPORT_DATA MUST fail closed");
    match err_rd {
        SevSnpAttestError::ReportDataMismatch { expected, actual } => {
            assert_eq!(expected, expected_rd);
            assert_ne!(expected, actual);
        }
        other => panic!("expected ReportDataMismatch, got {other:?}"),
    }

    // Negative control 4: Mismatched 48-byte launch MEASUREMENT -> rejected!
    let mut bad_meas_report = raw_report;
    bad_meas_report[SEV_SNP_MEASUREMENT_OFFSET] ^= 0x01;
    let err_meas = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::SevSnpHardwareQuoteVerified {
            raw_report: &bad_meas_report,
            expected_launch_measurement: launch_meas,
            expected_elf_blake3: Some(elf_blake3),
        },
        &DeterministicHarnessVcekVerifier,
    )
    .expect_err("mismatched launch measurement MUST fail closed");
    match err_meas {
        SevSnpAttestError::LaunchMeasurementMismatch { expected, actual } => {
            assert_eq!(expected, launch_meas);
            assert_ne!(expected, actual);
        }
        other => panic!("expected LaunchMeasurementMismatch, got {other:?}"),
    }

    // Negative control 5: Tampered page-table guard page (P=1) -> Verus BootError::GuardPageMapped!
    let tampered_guard = tamper_guard_page_present(&elf).expect("tamper guard PTE");
    let tampered_guard_b3 = *blake3::hash(&tampered_guard).as_bytes();
    let err_guard = admit_pvh_enclave_attestation(
        &tampered_guard,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::HostPreBootVerifiedOnly {
            expected_elf_blake3: tampered_guard_b3,
        },
        &UnavailableHardwareVcekVerifier,
    )
    .expect_err("mapped guard page MUST be rejected by Verus audit_static_pvh_boot_image");
    assert_eq!(
        err_guard,
        SevSnpAttestError::VerusPvhAuditFailed(BootError::GuardPageMapped)
    );

    // Negative control 6: Tampered W+X PT_LOAD[0] -> rejected by Verus audit_static_pvh_boot_image!
    let tampered_wx = tamper_pt_load_wx(&elf).expect("tamper W+X PT_LOAD");
    let tampered_wx_b3 = *blake3::hash(&tampered_wx).as_bytes();
    let err_wx = admit_pvh_enclave_attestation(
        &tampered_wx,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::HostPreBootVerifiedOnly {
            expected_elf_blake3: tampered_wx_b3,
        },
        &UnavailableHardwareVcekVerifier,
    )
    .expect_err("W+X PT_LOAD MUST be rejected by Verus audit_static_pvh_boot_image");
    assert!(matches!(err_wx, SevSnpAttestError::VerusPvhAuditFailed(_)));

    // Negative control 7: InGuestSelfMeasuredDiagnostic bypass attempt (BOTH true and false!)
    for guest_rx_hash_matched in [true, false] {
        let err_diag = admit_pvh_enclave_attestation(
            &elf,
            &PURE_NOBLE_OS_BOOT_LAYOUT,
            root,
            FIXTURE_GIT_COMMIT,
            AttestationEvidenceMode::InGuestSelfMeasuredDiagnostic {
                guest_rx_hash_matched,
            },
            &DeterministicHarnessVcekVerifier,
        )
        .expect_err("InGuestSelfMeasuredDiagnostic MUST ALWAYS fail closed via Verus");
        assert_eq!(
            err_diag,
            SevSnpAttestError::VerusBootGateRejected {
                gate_error: BootAttestationGateError::DiagnosticSelfMeasurementForbidden,
                authority_error: BootAttestAuthorityError::SelfMeasureNonAuthoritative,
                error_code: E_BOOT_ATTEST_SELF_MEASURE_NON_AUTHORITATIVE,
            }
        );
    }

    // Negative control 8: Truncated (1,183 B) and oversized (1,185 B) SEV-SNP reports -> rejected!
    let truncated = &raw_report[..SEV_SNP_REPORT_BYTES - 1];
    let err_trunc = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::SevSnpHardwareQuoteVerified {
            raw_report: truncated,
            expected_launch_measurement: launch_meas,
            expected_elf_blake3: Some(elf_blake3),
        },
        &DeterministicHarnessVcekVerifier,
    )
    .expect_err("truncated SNP report MUST fail closed");
    assert_eq!(
        err_trunc,
        SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: SEV_SNP_REPORT_BYTES - 1,
        }
    );

    let mut oversized = raw_report.to_vec();
    oversized.push(0);
    let err_over = parse_sev_snp_report(&oversized).expect_err("oversized report MUST fail closed");
    assert_eq!(
        err_over,
        SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: SEV_SNP_REPORT_BYTES + 1,
        }
    );

    // Negative control 9: DEBUG policy bit set -> rejected!
    let debug_report = build_deterministic_sev_snp_report(
        expected_rd,
        launch_meas,
        chip_id,
        0x0300_0000_0000_0008,
        1,
        0x0003_0000 | SEV_SNP_POLICY_DEBUG_BIT,
        0,
    );
    let err_dbg = parse_sev_snp_report(&debug_report).expect_err("DEBUG policy MUST fail closed");
    assert!(matches!(err_dbg, SevSnpAttestError::DebugPolicyForbidden(_)));

    // Negative control 10: Non-zero VMPL -> rejected!
    let vmpl1_report = build_deterministic_sev_snp_report(
        expected_rd,
        launch_meas,
        chip_id,
        0x0300_0000_0000_0008,
        1,
        0x0003_0000,
        1,
    );
    let err_vmpl = parse_sev_snp_report(&vmpl1_report).expect_err("VMPL != 0 MUST fail closed");
    assert_eq!(err_vmpl, SevSnpAttestError::NonZeroVmplForbidden(1));

    // Negative control 11: 1-bit tamper in SNP report signature trailer -> rejected via Verus gate!
    let mut bad_sig_report = raw_report;
    bad_sig_report[SEV_SNP_SIGNED_BODY_BYTES + 5] ^= 0x04;
    let err_sig = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::SevSnpHardwareQuoteVerified {
            raw_report: &bad_sig_report,
            expected_launch_measurement: launch_meas,
            expected_elf_blake3: Some(elf_blake3),
        },
        &DeterministicHarnessVcekVerifier,
    )
    .expect_err("tampered report signature MUST fail Verus HardwareRootAttested gate");
    assert_eq!(
        err_sig,
        SevSnpAttestError::VerusBootGateRejected {
            gate_error: BootAttestationGateError::IncompleteHardwareAttestation,
            authority_error: BootAttestAuthorityError::IncompleteHardwareTeeQuote,
            error_code: E_BOOT_ATTEST_INCOMPLETE_TEE_QUOTE,
        }
    );

    // Negative control 12: Invalid git_commit -> rejected!
    let err_commit = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        root,
        "NOT_HEX!",
        AttestationEvidenceMode::HostPreBootVerifiedOnly {
            expected_elf_blake3: elf_blake3,
        },
        &UnavailableHardwareVcekVerifier,
    )
    .expect_err("invalid git_commit MUST fail closed");
    assert_eq!(err_commit, SevSnpAttestError::InvalidGitCommit);

    // Negative control 13: Zeroed 4-layer proof root field -> rejected!
    let zero_root = FourLayerProofRoot {
        spec_id: [0u8; 32],
        contract_id: root.contract_id,
        abi_id: root.abi_id,
        pcc_receipt_blake3: root.pcc_receipt_blake3,
    };
    let err_zero_root = admit_pvh_enclave_attestation(
        &elf,
        &PURE_NOBLE_OS_BOOT_LAYOUT,
        zero_root,
        FIXTURE_GIT_COMMIT,
        AttestationEvidenceMode::HostPreBootVerifiedOnly {
            expected_elf_blake3: elf_blake3,
        },
        &UnavailableHardwareVcekVerifier,
    )
    .expect_err("zero spec_id MUST fail closed");
    assert_eq!(err_zero_root, SevSnpAttestError::ZeroProofRootField("spec_id"));
}

#[test]
fn baremetal_dst_1000x_512_seeds_and_bit_exact_replayability() {
    let elf = build_canonical_pure_noble_os_pvh_elf(1337);
    assert_eq!(elf.len(), PURE_NOBLE_OS_ELF_BYTES);

    let cfg = BaremetalDstConfig::standard();
    let suite = run_baremetal_dst_campaign_suite(10_000, 512, cfg, &elf)
        .expect("512-seed bare-metal DST campaign suite must succeed");

    // Zero invariant violations & zero silent corruptions across all 512 seeds!
    assert_eq!(suite.seed_count, 512);
    assert_eq!(suite.elf_size_bytes, PURE_NOBLE_OS_ELF_BYTES);
    assert_eq!(suite.ledger.invariant_violations, 0);
    assert_eq!(suite.ledger.silent_corruptions, 0);
    assert_eq!(suite.ledger.ops_executed, 512 * cfg.ops_per_seed);

    // Verify every fault class was actively injected and caught fail-closed across the suite!
    assert!(
        suite.ledger.cafs_1bit_corruptions_caught >= 512,
        "expected >= 512 1-bit CAFS corruptions caught, got {}",
        suite.ledger.cafs_1bit_corruptions_caught
    );
    assert!(
        suite.ledger.cafs_multibit_corruptions_caught >= 512,
        "expected >= 512 multi-bit CAFS corruptions caught, got {}",
        suite.ledger.cafs_multibit_corruptions_caught
    );
    assert!(
        suite.ledger.mid_write_power_loss_recoveries_ok >= 512,
        "expected >= 512 mid-write power-loss crash recoveries, got {}",
        suite.ledger.mid_write_power_loss_recoveries_ok
    );
    assert!(
        suite.ledger.hotswap_escalations_rejected >= 512,
        "expected >= 512 ERR_HOTSWAP_ESCALATION rejections, got {}",
        suite.ledger.hotswap_escalations_rejected
    );
    assert!(
        suite.ledger.post_migration_split_brain_rejected >= 512,
        "expected >= 512 ERR_SIP_TRANSFERRED split-brain rejections, got {}",
        suite.ledger.post_migration_split_brain_rejected
    );
    assert!(
        suite.ledger.net_packets_dropped_and_retransmitted > 0,
        "expected packet drops + retransmits"
    );
    assert!(
        suite.ledger.net_duplicates_suppressed > 0,
        "expected duplicate frames suppressed"
    );
    assert!(
        suite.ledger.net_reordered_handled > 0,
        "expected out-of-order frames handled"
    );
    assert!(
        suite.ledger.cap_denials_rejected > 0,
        "expected ERR_CAP_DENIED mesh rejections"
    );
    assert!(
        suite.ledger.pvh_elf_audits_ok >= 512,
        "expected Verus PVH ELF audits across boots/reboots"
    );

    // Honest virtual-clock vs wall-clock speedup MUST be >= 1,000x!
    assert!(
        suite.speedup_x >= 1000.0,
        "expected >= 1,000x real-time speedup, measured {:.2}x (virtual={:.3}s, wall={:.4}s)",
        suite.speedup_x,
        suite.virtual_secs,
        suite.wall_secs
    );

    // Print crisp summary line (visible with --nocapture) for audit transparency.
    let suite_json = suite.to_json();
    assert_eq!(
        suite_json.get("seed_count").and_then(|v| v.as_u64()),
        Some(512)
    );
    eprintln!(
        "[baremetal_dst_1000x] seeds={} ops={} virtual={:.3}s wall={:.4}s speedup={:.1}x \
         cafs_1bit={} cafs_multibit={} power_loss_rec={} hotswap_esc={} split_brain={} \
         net_drop={} net_dup={} net_reorder={} violations={} silent_corrupt={}",
        suite.seed_count,
        suite.ledger.ops_executed,
        suite.virtual_secs,
        suite.wall_secs,
        suite.speedup_x,
        suite.ledger.cafs_1bit_corruptions_caught,
        suite.ledger.cafs_multibit_corruptions_caught,
        suite.ledger.mid_write_power_loss_recoveries_ok,
        suite.ledger.hotswap_escalations_rejected,
        suite.ledger.post_migration_split_brain_rejected,
        suite.ledger.net_packets_dropped_and_retransmitted,
        suite.ledger.net_duplicates_suppressed,
        suite.ledger.net_reordered_handled,
        suite.ledger.invariant_violations,
        suite.ledger.silent_corruptions
    );

    // Prove 100% bit-exact seed replayability across 16 distinct seeds + cross-seed divergence!
    let mut prev_trace: Option<[u8; 32]> = None;
    for seed in 20_000..20_016u64 {
        let verified = verify_seed_replayability(seed, cfg, &elf)
            .expect("paired same-seed replay MUST be 100% bit-identical");
        assert_eq!(verified.ledger.invariant_violations, 0);
        assert_eq!(verified.ledger.silent_corruptions, 0);
        if let Some(prev) = prev_trace {
            assert_ne!(
                prev, verified.trace_blake3,
                "distinct seeds MUST produce distinct execution traces"
            );
        }
        prev_trace = Some(verified.trace_blake3);
    }

    // Confirm single-seed run rejects tampered/wrong-size ELF fail-closed.
    assert!(run_baremetal_dst_seed(1, cfg, &elf[..1024]).is_err());

    // Confirm multi-threaded suite produces 100% bit-identical Merkle root & ledger vs serial (1 worker).
    let serial_16 = run_baremetal_dst_campaign_suite_with_workers(50_000, 16, cfg, &elf, 1)
        .expect("serial 16-seed run");
    let parallel_16 = run_baremetal_dst_campaign_suite_with_workers(50_000, 16, cfg, &elf, 4)
        .expect("parallel 16-seed run");
    assert_eq!(serial_16.suite_trace_blake3, parallel_16.suite_trace_blake3);
    assert_eq!(serial_16.total_virtual_ns, parallel_16.total_virtual_ns);
    assert_eq!(serial_16.ledger, parallel_16.ledger);
}
