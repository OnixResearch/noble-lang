#![forbid(unsafe_code)]
//! Proof-Bound AMD SEV-SNP Attestation (`PvhBootAttestation`) & 64-byte `REPORT_DATA`
//! cryptographic binding over Verus-verified `noble_pcc_core::boot_attest_core` and
//! `noble_pcc_core::pvh_pt_audit`.
//!
//! Design invariants:
//! - Strictly outside Noble's Lean PCC TCB; never fabricates Lean `ReleaseReceipt`s or
//!   fake AMD VCEK silicon signatures.
//! - Recomputes `elf_blake3` directly from the audited PVH ELF slice in memory (zero TOCTOU).
//! - Separates `HostPreBootVerifiedOnly`, `SevSnpHardwareQuoteVerified`, and
//!   `InGuestSelfMeasuredDiagnostic` via a closed enum; the diagnostic variant ALWAYS fails
//!   closed through Verus `attestation_satisfies_release_gate` and
//!   `require_authoritative_boot_attest`.
//! - Private-constructor `AdmittedEnclaveAttestation` newtype (zero `Deserialize`/`Default`,
//!   zero `..` struct wildcards in digest/binding/verification paths).

use noble_pcc_core::boot_attest_core::{
    attestation_satisfies_release_gate, boot_attest_authority_error_code,
    classify_pvh_boot_attestation, require_authoritative_boot_attest, BootAttestAuthority,
    BootAttestAuthorityError, BootAttestationGateError, PvhBootAttestation,
};
use noble_pcc_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_EXEC,
    EV_CURRENT, PAGE_SIZE, PF_R, PF_W, PF_X,
};
use noble_pcc_core::pvh_pt_audit::{
    audit_static_pvh_boot_image, BootError, PTE_NX, PTE_PRESENT, PTE_PS, PTE_WRITABLE, PT_LOAD,
    PT_NOTE, R5BootFacts, StaticPvhBootLayout, XEN_ELFNOTE_PHYS32_ENTRY,
};
use serde_json::{json, Value};

use crate::pvh_dst::{
    PURE_NOBLE_OS_BOOT_LAYOUT, PURE_NOBLE_OS_ELF_BYTES, PURE_NOBLE_OS_ENTRY_VADDR,
    PURE_NOBLE_OS_KERNEL_FILE_OFFSET, PURE_NOBLE_OS_KERNEL_LEN, PURE_NOBLE_OS_PML4_VADDR,
    PURE_NOBLE_OS_RX_FILE_OFFSET,
};

/// Canonical BLAKE3 XOF domain separator for 64-byte AMD SEV-SNP `REPORT_DATA` binding.
pub const SEV_SNP_REPORT_DATA_DOMAIN: &str = "noble-sev-snp-report-data/v1";

/// Exact architectural byte length of an AMD SEV-SNP `ATTESTATION_REPORT` (ABI Rev 1.55+, Table 21).
pub const SEV_SNP_REPORT_BYTES: usize = 1184;
/// Byte offset of the signed body end / signature start (`0x2A0` = 672 bytes).
pub const SEV_SNP_SIGNED_BODY_BYTES: usize = 0x2A0;
/// Byte offset of `REPORT_DATA` inside `ATTESTATION_REPORT`.
pub const SEV_SNP_REPORT_DATA_OFFSET: usize = 0x050;
/// Byte length of `REPORT_DATA`.
pub const SEV_SNP_REPORT_DATA_LEN: usize = 64;
/// Byte offset of SHA-384 launch `MEASUREMENT` inside `ATTESTATION_REPORT`.
pub const SEV_SNP_MEASUREMENT_OFFSET: usize = 0x090;
/// Byte length of SHA-384 launch `MEASUREMENT`.
pub const SEV_SNP_MEASUREMENT_LEN: usize = 48;
/// Byte offset of `CHIP_ID` inside `ATTESTATION_REPORT`.
pub const SEV_SNP_CHIP_ID_OFFSET: usize = 0x1A0;
/// Byte length of `CHIP_ID`.
pub const SEV_SNP_CHIP_ID_LEN: usize = 64;
/// Byte length of the ECDSA P-384 signature trailer (`0x200` = 512 bytes).
pub const SEV_SNP_SIGNATURE_BYTES: usize = 512;

/// AMD SEV-SNP `SIGNATURE_ALGO` value for ECDSA P-384 with SHA-384.
pub const SEV_SNP_SIG_ALGO_ECDSA_P384_SHA384: u32 = 1;
/// AMD SEV-SNP guest policy bit 19 (`DEBUG`): MUST be 0 for admitted production enclaves.
pub const SEV_SNP_POLICY_DEBUG_BIT: u64 = 1u64 << 19;
/// Minimum accepted AMD SEV-SNP report ABI version.
pub const SEV_SNP_MIN_REPORT_VERSION: u32 = 2;
/// Maximum accepted AMD SEV-SNP report ABI version.
pub const SEV_SNP_MAX_REPORT_VERSION: u32 = 5;

/// 4-layer content-addressed proof root bound into AMD SEV-SNP `REPORT_DATA`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourLayerProofRoot {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub pcc_receipt_blake3: [u8; 32],
}

/// Audited static PVH page-table and kernel layout facts bound into `REPORT_DATA`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PvhAuditBindingFacts {
    pub entry_vaddr: u64,
    pub pml4_vaddr: u64,
    pub guard_vaddr: u64,
    pub verified_kernel_len: u64,
}

/// Parsed fields of a raw 1,184-byte AMD SEV-SNP `ATTESTATION_REPORT` (zero `Deserialize`/`Default`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedSevSnpReport {
    pub version: u32,
    pub guest_svn: u32,
    pub policy: u64,
    pub family_id: [u8; 16],
    pub image_id: [u8; 16],
    pub vmpl: u32,
    pub signature_algo: u32,
    pub current_tcb: u64,
    pub platform_info: u64,
    pub author_key_en_flags: u32,
    pub report_data: [u8; SEV_SNP_REPORT_DATA_LEN],
    pub measurement: [u8; SEV_SNP_MEASUREMENT_LEN],
    pub host_data: [u8; 32],
    pub id_key_digest: [u8; 48],
    pub author_key_digest: [u8; 48],
    pub report_id: [u8; 32],
    pub report_id_ma: [u8; 32],
    pub reported_tcb: u64,
    pub chip_id: [u8; SEV_SNP_CHIP_ID_LEN],
    pub signature_r: [u8; 72],
    pub signature_s: [u8; 72],
}

/// Explicit outcome returned by a pluggable AMD VCEK ECDSA P-384 signature verifier port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcekVerificationOutcome {
    /// Hardware AMD ARK -> ASK -> VCEK certificate chain and ECDSA P-384 signature verified.
    VerifiedHardwareSilicon,
    /// Deterministic test-harness verifier confirmed report structure and signature binding
    /// (honestly distinguished from live AMD silicon VCEK verification).
    VerifiedDeterministicTestHarness,
    /// Signature or VCEK certificate chain verification failed.
    Rejected,
}

/// Hexagonal port for verifying the 512-byte ECDSA P-384 signature over bytes `[0..0x2A0]`
/// of an AMD SEV-SNP attestation report.
pub trait VcekSignatureVerifierPort {
    fn verify_report_signature(
        &self,
        signed_body: &[u8; SEV_SNP_SIGNED_BODY_BYTES],
        signature: &[u8; SEV_SNP_SIGNATURE_BYTES],
        chip_id: &[u8; SEV_SNP_CHIP_ID_LEN],
        reported_tcb: u64,
    ) -> VcekVerificationOutcome;
}

/// Fail-closed default VCEK verifier used on non-SNP hosts: NEVER fakes an AMD silicon quote.
#[derive(Clone, Copy, Debug)]
pub struct UnavailableHardwareVcekVerifier;

impl VcekSignatureVerifierPort for UnavailableHardwareVcekVerifier {
    fn verify_report_signature(
        &self,
        _signed_body: &[u8; SEV_SNP_SIGNED_BODY_BYTES],
        _signature: &[u8; SEV_SNP_SIGNATURE_BYTES],
        _chip_id: &[u8; SEV_SNP_CHIP_ID_LEN],
        _reported_tcb: u64,
    ) -> VcekVerificationOutcome {
        VcekVerificationOutcome::Rejected
    }
}

/// Closed enum separating honest host pre-boot verification, hardware SEV-SNP quote
/// verification, and untrusted in-guest self-measurement diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AttestationEvidenceMode<'a> {
    /// Non-SNP host/VMM pre-boot verification: runs Verus `audit_static_pvh_boot_image`
    /// and binds `elf_blake3` via `PvhBootAttestation::HostPreBootVerified`.
    /// Explicitly NEVER fakes an AMD VCEK silicon quote.
    HostPreBootVerifiedOnly {
        expected_elf_blake3: [u8; 32],
    },
    /// Hardware AMD SEV-SNP attestation quote verification: parses the 1,184-byte report,
    /// checks exact 64-byte `REPORT_DATA` + 48-byte launch `MEASUREMENT` + VCEK verifier,
    /// and gates via Verus `PvhBootAttestation::HardwareRootAttested`.
    SevSnpHardwareQuoteVerified {
        raw_report: &'a [u8],
        expected_launch_measurement: [u8; SEV_SNP_MEASUREMENT_LEN],
        expected_elf_blake3: Option<[u8; 32]>,
    },
    /// Untrusted in-guest RX self-measurement diagnostic: ALWAYS rejected fail-closed via
    /// Verus `boot_attest_core`, even when `guest_rx_hash_matched == true`.
    InGuestSelfMeasuredDiagnostic {
        guest_rx_hash_matched: bool,
    },
}

/// Honest provenance label recording what authority admitted an [`AdmittedEnclaveAttestation`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmittedTrustMode {
    HostPreBootVerifiedOnly,
    SevSnpHardwareSiliconVerified,
    SevSnpDeterministicHarnessVerified,
}

impl AdmittedTrustMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::HostPreBootVerifiedOnly => "host_pre_boot_verified_only",
            Self::SevSnpHardwareSiliconVerified => "sev_snp_hardware_silicon_verified",
            Self::SevSnpDeterministicHarnessVerified => "sev_snp_deterministic_harness_verified",
        }
    }

    pub const fn is_hardware_vcek_silicon_verified(self) -> bool {
        match self {
            Self::SevSnpHardwareSiliconVerified => true,
            Self::HostPreBootVerifiedOnly | Self::SevSnpDeterministicHarnessVerified => false,
        }
    }
}

/// Fail-closed error variants for proof-bound AMD SEV-SNP enclave attestation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SevSnpAttestError {
    EmptyElfImage,
    InvalidGitCommit,
    ZeroProofRootField(&'static str),
    InvalidVerifiedKernelLength,
    VerusPvhAuditFailed(BootError),
    ElfBlake3Mismatch {
        expected: [u8; 32],
        actual: [u8; 32],
    },
    InvalidReportLength {
        expected: usize,
        actual: usize,
    },
    UnsupportedReportVersion(u32),
    DebugPolicyForbidden(u64),
    NonZeroVmplForbidden(u32),
    UnsupportedSignatureAlgo(u32),
    ZeroChipIdForbidden,
    ZeroSignatureForbidden,
    ReportDataMismatch {
        expected: [u8; SEV_SNP_REPORT_DATA_LEN],
        actual: [u8; SEV_SNP_REPORT_DATA_LEN],
    },
    LaunchMeasurementMismatch {
        expected: [u8; SEV_SNP_MEASUREMENT_LEN],
        actual: [u8; SEV_SNP_MEASUREMENT_LEN],
    },
    VerusBootGateRejected {
        gate_error: BootAttestationGateError,
        authority_error: BootAttestAuthorityError,
        error_code: &'static str,
    },
}

/// Private-constructor proof-bound enclave attestation witness.
///
/// Constructible ONLY by [`admit_pvh_enclave_attestation`] after passing Verus
/// `audit_static_pvh_boot_image`, canonical 64-byte `REPORT_DATA` binding, mode-specific
/// verification, and Verus `boot_attest_core` release-gate authorization.
/// Zero `Deserialize`, zero `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedEnclaveAttestation {
    elf_blake3: [u8; 32],
    report_data: [u8; SEV_SNP_REPORT_DATA_LEN],
    audit_facts: PvhAuditBindingFacts,
    boot_facts: R5BootFacts,
    proof_root: FourLayerProofRoot,
    git_commit: String,
    trust_mode: AdmittedTrustMode,
    verus_attestation: PvhBootAttestation,
    verus_authority: BootAttestAuthority,
    launch_measurement: Option<[u8; SEV_SNP_MEASUREMENT_LEN]>,
    snp_report_version: Option<u32>,
    snp_guest_svn: Option<u32>,
    snp_reported_tcb: Option<u64>,
}

impl AdmittedEnclaveAttestation {
    pub fn elf_blake3(&self) -> [u8; 32] {
        self.elf_blake3
    }

    pub fn report_data(&self) -> [u8; SEV_SNP_REPORT_DATA_LEN] {
        self.report_data
    }

    pub fn audit_facts(&self) -> PvhAuditBindingFacts {
        self.audit_facts
    }

    pub fn boot_facts(&self) -> R5BootFacts {
        self.boot_facts
    }

    pub fn proof_root(&self) -> FourLayerProofRoot {
        self.proof_root
    }

    pub fn git_commit(&self) -> &str {
        &self.git_commit
    }

    pub fn trust_mode(&self) -> AdmittedTrustMode {
        self.trust_mode
    }

    pub fn verus_attestation(&self) -> PvhBootAttestation {
        self.verus_attestation
    }

    pub fn verus_authority(&self) -> BootAttestAuthority {
        self.verus_authority
    }

    pub fn launch_measurement(&self) -> Option<[u8; SEV_SNP_MEASUREMENT_LEN]> {
        self.launch_measurement
    }

    pub fn hardware_vcek_silicon_verified(&self) -> bool {
        self.trust_mode.is_hardware_vcek_silicon_verified()
    }

    /// Serialize to canonical JSON with exhaustive field destructuring (zero `..` wildcards).
    pub fn to_receipt_json(&self) -> Value {
        let Self {
            elf_blake3,
            report_data,
            audit_facts,
            boot_facts,
            proof_root,
            git_commit,
            trust_mode,
            verus_attestation,
            verus_authority,
            launch_measurement,
            snp_report_version,
            snp_guest_svn,
            snp_reported_tcb,
        } = self;

        let PvhAuditBindingFacts {
            entry_vaddr,
            pml4_vaddr,
            guard_vaddr,
            verified_kernel_len,
        } = *audit_facts;

        let FourLayerProofRoot {
            spec_id,
            contract_id,
            abi_id,
            pcc_receipt_blake3,
        } = *proof_root;

        let verus_att_label = match *verus_attestation {
            PvhBootAttestation::HostPreBootVerified {
                pvh_pt_audit_passed,
                boot_image_blake3_verified,
            } => json!({
                "kind": "HostPreBootVerified",
                "pvh_pt_audit_passed": pvh_pt_audit_passed,
                "boot_image_blake3_verified": boot_image_blake3_verified,
            }),
            PvhBootAttestation::HardwareRootAttested {
                hardware_quote_verified,
                pvh_pt_audit_passed,
            } => json!({
                "kind": "HardwareRootAttested",
                "hardware_quote_verified": hardware_quote_verified,
                "pvh_pt_audit_passed": pvh_pt_audit_passed,
            }),
            PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
                guest_rx_hash_matched,
            } => json!({
                "kind": "InGuestSelfMeasuredDiagnostic",
                "guest_rx_hash_matched": guest_rx_hash_matched,
            }),
        };

        let verus_auth_label = match *verus_authority {
            BootAttestAuthority::HostVmmVerifiedExternal {
                pvh_pt_audit_passed,
                boot_image_blake3_verified,
            } => json!({
                "kind": "HostVmmVerifiedExternal",
                "pvh_pt_audit_passed": pvh_pt_audit_passed,
                "boot_image_blake3_verified": boot_image_blake3_verified,
            }),
            BootAttestAuthority::HardwareTeeQuote {
                tee_quote_verified,
                pvh_pt_audit_passed,
            } => json!({
                "kind": "HardwareTeeQuote",
                "tee_quote_verified": tee_quote_verified,
                "pvh_pt_audit_passed": pvh_pt_audit_passed,
            }),
            BootAttestAuthority::InGuestSelfMeasuredNonAuthoritative {
                guest_rx_hash_matched,
            } => json!({
                "kind": "InGuestSelfMeasuredNonAuthoritative",
                "guest_rx_hash_matched": guest_rx_hash_matched,
            }),
        };

        json!({
            "schema": "noble-sev-snp-pvh-attestation/v1",
            "report_data_domain": SEV_SNP_REPORT_DATA_DOMAIN,
            "trust_mode": trust_mode.as_str(),
            "hardware_vcek_silicon_verified": trust_mode.is_hardware_vcek_silicon_verified(),
            "elf_blake3": hex_encode(elf_blake3),
            "report_data_hex": hex_encode(report_data),
            "git_commit": git_commit,
            "pvh_pt_audit": {
                "entry_vaddr": format!("{entry_vaddr:#x}"),
                "pml4_vaddr": format!("{pml4_vaddr:#x}"),
                "guard_vaddr": format!("{guard_vaddr:#x}"),
                "verified_kernel_len": verified_kernel_len,
                "xen_phys32_entry": format!("{:#x}", boot_facts.xen_phys32_entry),
                "pt_load_count": boot_facts.pt_load_count,
                "table_pages_visited": boot_facts.table_pages_visited,
                "present_2m_leaves": boot_facts.present_2m_leaves,
                "present_4k_leaves": boot_facts.present_4k_leaves,
                "exec_leaf_count": boot_facts.exec_leaf_count,
                "writable_leaf_count": boot_facts.writable_leaf_count,
                "initial_embedded_mappings_only": boot_facts.initial_embedded_mappings_only,
            },
            "proof_root": {
                "spec_id": hex_encode(&spec_id),
                "contract_id": hex_encode(&contract_id),
                "abi_id": hex_encode(&abi_id),
                "pcc_receipt_blake3": hex_encode(&pcc_receipt_blake3),
            },
            "verus_boot_attestation": verus_att_label,
            "verus_boot_authority": verus_auth_label,
            "launch_measurement_hex": launch_measurement.map(|m| hex_encode(&m)),
            "snp_report_version": snp_report_version,
            "snp_guest_svn": snp_guest_svn,
            "snp_reported_tcb": snp_reported_tcb,
        })
    }
}

fn is_all_zero(bytes: &[u8]) -> bool {
    bytes.iter().all(|&b| b == 0)
}

fn validate_git_commit(git_commit: &str) -> Result<(), SevSnpAttestError> {
    let len = git_commit.len();
    if !(7..=40).contains(&len)
        || !git_commit
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err(SevSnpAttestError::InvalidGitCommit);
    }
    Ok(())
}

fn validate_proof_root(root: &FourLayerProofRoot) -> Result<(), SevSnpAttestError> {
    let FourLayerProofRoot {
        spec_id,
        contract_id,
        abi_id,
        pcc_receipt_blake3,
    } = *root;
    if is_all_zero(&spec_id) {
        return Err(SevSnpAttestError::ZeroProofRootField("spec_id"));
    }
    if is_all_zero(&contract_id) {
        return Err(SevSnpAttestError::ZeroProofRootField("contract_id"));
    }
    if is_all_zero(&abi_id) {
        return Err(SevSnpAttestError::ZeroProofRootField("abi_id"));
    }
    if is_all_zero(&pcc_receipt_blake3) {
        return Err(SevSnpAttestError::ZeroProofRootField("pcc_receipt_blake3"));
    }
    Ok(())
}

/// Extract verified kernel byte length strictly from a validated [`StaticPvhBootLayout`].
///
/// For layouts with `active_exec_count >= 2` (page-0 trampoline + linked verified kernel(s)),
/// sums intervals `1..active_exec_count`; for single-interval layouts, uses interval `0`.
pub fn verified_kernel_len_from_layout(
    layout: &StaticPvhBootLayout,
) -> Result<u64, SevSnpAttestError> {
    let StaticPvhBootLayout {
        entry_vaddr: _,
        pml4_vaddr: _,
        guard_vaddr: _,
        active_exec_count,
        exec_intervals,
    } = *layout;

    if active_exec_count == 0 || active_exec_count > exec_intervals.len() {
        return Err(SevSnpAttestError::InvalidVerifiedKernelLength);
    }

    let start_idx = if active_exec_count >= 2 { 1 } else { 0 };
    let mut total = 0u64;
    for interval in &exec_intervals[start_idx..active_exec_count] {
        let len = interval
            .end_vaddr
            .checked_sub(interval.start_vaddr)
            .ok_or(SevSnpAttestError::InvalidVerifiedKernelLength)?;
        if len == 0 {
            return Err(SevSnpAttestError::InvalidVerifiedKernelLength);
        }
        total = total
            .checked_add(len)
            .ok_or(SevSnpAttestError::InvalidVerifiedKernelLength)?;
    }
    if total == 0 {
        return Err(SevSnpAttestError::InvalidVerifiedKernelLength);
    }
    Ok(total)
}

/// Compute the canonical 64-byte AMD SEV-SNP `REPORT_DATA` binding using
/// `blake3::Hasher::finalize_xof()` under domain `"noble-sev-snp-report-data/v1"`.
///
/// Exhaustively destructures every input struct (zero `..` wildcards).
pub fn compute_sev_snp_report_data(
    elf_blake3: &[u8; 32],
    audit_facts: &PvhAuditBindingFacts,
    proof_root: &FourLayerProofRoot,
    git_commit: &str,
) -> Result<[u8; SEV_SNP_REPORT_DATA_LEN], SevSnpAttestError> {
    validate_git_commit(git_commit)?;
    validate_proof_root(proof_root)?;

    let PvhAuditBindingFacts {
        entry_vaddr,
        pml4_vaddr,
        guard_vaddr,
        verified_kernel_len,
    } = *audit_facts;
    if verified_kernel_len == 0 {
        return Err(SevSnpAttestError::InvalidVerifiedKernelLength);
    }

    let FourLayerProofRoot {
        spec_id,
        contract_id,
        abi_id,
        pcc_receipt_blake3,
    } = *proof_root;

    let mut hasher = blake3::Hasher::new();
    // Domain tag with explicit u32 length prefix.
    let domain_bytes = SEV_SNP_REPORT_DATA_DOMAIN.as_bytes();
    hasher.update(&(domain_bytes.len() as u32).to_le_bytes());
    hasher.update(domain_bytes);

    // Recomputed PVH ELF BLAKE3 digest.
    hasher.update(elf_blake3);

    // Verus pvh_pt_audit facts.
    hasher.update(&entry_vaddr.to_le_bytes());
    hasher.update(&pml4_vaddr.to_le_bytes());
    hasher.update(&guard_vaddr.to_le_bytes());
    hasher.update(&verified_kernel_len.to_le_bytes());

    // 4-layer content-addressed proof root.
    hasher.update(&spec_id);
    hasher.update(&contract_id);
    hasher.update(&abi_id);
    hasher.update(&pcc_receipt_blake3);

    // Commit-bound receipt git commit hash with explicit u32 length prefix.
    let commit_bytes = git_commit.as_bytes();
    hasher.update(&(commit_bytes.len() as u32).to_le_bytes());
    hasher.update(commit_bytes);

    let mut out = [0u8; SEV_SNP_REPORT_DATA_LEN];
    hasher.finalize_xof().fill(&mut out);
    Ok(out)
}

fn read_u32_le(buf: &[u8], offset: usize) -> Option<u32> {
    let slice = buf.get(offset..offset.checked_add(4)?)?;
    let arr: [u8; 4] = slice.try_into().ok()?;
    Some(u32::from_le_bytes(arr))
}

fn read_u64_le(buf: &[u8], offset: usize) -> Option<u64> {
    let slice = buf.get(offset..offset.checked_add(8)?)?;
    let arr: [u8; 8] = slice.try_into().ok()?;
    Some(u64::from_le_bytes(arr))
}

fn read_array<const N: usize>(buf: &[u8], offset: usize) -> Option<[u8; N]> {
    let slice = buf.get(offset..offset.checked_add(N)?)?;
    slice.try_into().ok()
}

/// Strictly parse an exact 1,184-byte AMD SEV-SNP `ATTESTATION_REPORT`.
///
/// Rejects truncated/oversized reports, unsupported report versions, debug-enabled guest
/// policies, non-zero VMPL, unsupported signature algorithms, zero `CHIP_ID`, and zero
/// signature components fail-closed.
pub fn parse_sev_snp_report(raw: &[u8]) -> Result<ParsedSevSnpReport, SevSnpAttestError> {
    if raw.len() != SEV_SNP_REPORT_BYTES {
        return Err(SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        });
    }

    let version = read_u32_le(raw, 0x000).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    if !(SEV_SNP_MIN_REPORT_VERSION..=SEV_SNP_MAX_REPORT_VERSION).contains(&version) {
        return Err(SevSnpAttestError::UnsupportedReportVersion(version));
    }

    let guest_svn = read_u32_le(raw, 0x004).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    let policy = read_u64_le(raw, 0x008).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    if (policy & SEV_SNP_POLICY_DEBUG_BIT) != 0 {
        return Err(SevSnpAttestError::DebugPolicyForbidden(policy));
    }

    let family_id = read_array::<16>(raw, 0x010).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    let image_id = read_array::<16>(raw, 0x020).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;

    let vmpl = read_u32_le(raw, 0x030).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    if vmpl != 0 {
        return Err(SevSnpAttestError::NonZeroVmplForbidden(vmpl));
    }

    let signature_algo =
        read_u32_le(raw, 0x034).ok_or(SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        })?;
    if signature_algo != SEV_SNP_SIG_ALGO_ECDSA_P384_SHA384 {
        return Err(SevSnpAttestError::UnsupportedSignatureAlgo(signature_algo));
    }

    let current_tcb = read_u64_le(raw, 0x038).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    let platform_info = read_u64_le(raw, 0x040).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    let author_key_en_flags =
        read_u32_le(raw, 0x048).ok_or(SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        })?;

    let report_data = read_array::<SEV_SNP_REPORT_DATA_LEN>(raw, SEV_SNP_REPORT_DATA_OFFSET)
        .ok_or(SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        })?;
    let measurement = read_array::<SEV_SNP_MEASUREMENT_LEN>(raw, SEV_SNP_MEASUREMENT_OFFSET)
        .ok_or(SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        })?;
    let host_data = read_array::<32>(raw, 0x0C0).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    let id_key_digest =
        read_array::<48>(raw, 0x0E0).ok_or(SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        })?;
    let author_key_digest =
        read_array::<48>(raw, 0x110).ok_or(SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        })?;
    let report_id = read_array::<32>(raw, 0x140).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    let report_id_ma =
        read_array::<32>(raw, 0x160).ok_or(SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        })?;
    let reported_tcb = read_u64_le(raw, 0x180).ok_or(SevSnpAttestError::InvalidReportLength {
        expected: SEV_SNP_REPORT_BYTES,
        actual: raw.len(),
    })?;
    let chip_id = read_array::<SEV_SNP_CHIP_ID_LEN>(raw, SEV_SNP_CHIP_ID_OFFSET).ok_or(
        SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        },
    )?;
    if is_all_zero(&chip_id) {
        return Err(SevSnpAttestError::ZeroChipIdForbidden);
    }

    let signature_r = read_array::<72>(raw, SEV_SNP_SIGNED_BODY_BYTES).ok_or(
        SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        },
    )?;
    let signature_s = read_array::<72>(raw, SEV_SNP_SIGNED_BODY_BYTES + 72).ok_or(
        SevSnpAttestError::InvalidReportLength {
            expected: SEV_SNP_REPORT_BYTES,
            actual: raw.len(),
        },
    )?;
    if is_all_zero(&signature_r) || is_all_zero(&signature_s) {
        return Err(SevSnpAttestError::ZeroSignatureForbidden);
    }

    Ok(ParsedSevSnpReport {
        version,
        guest_svn,
        policy,
        family_id,
        image_id,
        vmpl,
        signature_algo,
        current_tcb,
        platform_info,
        author_key_en_flags,
        report_data,
        measurement,
        host_data,
        id_key_digest,
        author_key_digest,
        report_id,
        report_id_ma,
        reported_tcb,
        chip_id,
        signature_r,
        signature_s,
    })
}

/// Evaluate BOTH Verus-verified `boot_attest_core` release gates in lockstep.
fn enforce_verus_boot_attest_gates(
    attestation: PvhBootAttestation,
) -> Result<BootAttestAuthority, SevSnpAttestError> {
    let authority = classify_pvh_boot_attestation(attestation);
    let legacy_res = attestation_satisfies_release_gate(attestation);
    let auth_res = require_authoritative_boot_attest(authority);
    match (legacy_res, auth_res) {
        (Ok(()), Ok(())) => Ok(authority),
        (Err(gate_error), Err(authority_error)) => Err(SevSnpAttestError::VerusBootGateRejected {
            gate_error,
            authority_error,
            error_code: boot_attest_authority_error_code(authority_error),
        }),
        // Verus `lemma_classify_preserves_release_gate` proves these two gates always agree;
        // retain exhaustive fail-closed arms without wildcards.
        (Err(gate_error), Ok(())) => Err(SevSnpAttestError::VerusBootGateRejected {
            gate_error,
            authority_error: BootAttestAuthorityError::SelfMeasureNonAuthoritative,
            error_code: boot_attest_authority_error_code(
                BootAttestAuthorityError::SelfMeasureNonAuthoritative,
            ),
        }),
        (Ok(()), Err(authority_error)) => Err(SevSnpAttestError::VerusBootGateRejected {
            gate_error: BootAttestationGateError::DiagnosticSelfMeasurementForbidden,
            authority_error,
            error_code: boot_attest_authority_error_code(authority_error),
        }),
    }
}

/// Single authoritative admission gate producing an [`AdmittedEnclaveAttestation`].
///
/// Steps performed strictly in memory (zero disk TOCTOU):
/// 1. Recomputes `elf_blake3` directly from `elf_bytes`.
/// 2. Runs Verus-verified `audit_static_pvh_boot_image(elf_bytes, layout)`.
/// 3. Computes the canonical 64-byte AMD SEV-SNP `REPORT_DATA` binding `elf_blake3`,
///    `pvh_pt_audit` facts (`entry_vaddr`, `pml4_vaddr`, `guard_vaddr`, `verified_kernel_len`),
///    4-layer proof root, and `git_commit`.
/// 4. Validates the requested [`AttestationEvidenceMode`].
/// 5. Enforces Verus `boot_attest_core::{attestation_satisfies_release_gate, require_authoritative_boot_attest}`.
pub fn admit_pvh_enclave_attestation<V: VcekSignatureVerifierPort>(
    elf_bytes: &[u8],
    layout: &StaticPvhBootLayout,
    proof_root: FourLayerProofRoot,
    git_commit: &str,
    evidence_mode: AttestationEvidenceMode<'_>,
    vcek_verifier: &V,
) -> Result<AdmittedEnclaveAttestation, SevSnpAttestError> {
    if elf_bytes.is_empty() {
        return Err(SevSnpAttestError::EmptyElfImage);
    }
    validate_git_commit(git_commit)?;
    validate_proof_root(&proof_root)?;

    // Always reject untrusted in-guest diagnostic self-measurement via Verus gate first,
    // even if guest_rx_hash_matched == true.
    if let AttestationEvidenceMode::InGuestSelfMeasuredDiagnostic {
        guest_rx_hash_matched,
    } = evidence_mode
    {
        let diag = PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
            guest_rx_hash_matched,
        };
        let _ = enforce_verus_boot_attest_gates(diag)?;
        // Unreachable by Verus lemma_in_guest_diagnostic_never_satisfies_release_gate.
        return Err(SevSnpAttestError::VerusBootGateRejected {
            gate_error: BootAttestationGateError::DiagnosticSelfMeasurementForbidden,
            authority_error: BootAttestAuthorityError::SelfMeasureNonAuthoritative,
            error_code: boot_attest_authority_error_code(
                BootAttestAuthorityError::SelfMeasureNonAuthoritative,
            ),
        });
    }

    // Step 1: Recompute authoritative ELF BLAKE3 digest directly from the audited bytes.
    let elf_blake3 = *blake3::hash(elf_bytes).as_bytes();

    // Step 2: Run Verus-verified static PVH ELF64 + 4-level page-table + guard-page audit.
    let boot_facts =
        audit_static_pvh_boot_image(elf_bytes, layout).map_err(SevSnpAttestError::VerusPvhAuditFailed)?;
    let verified_kernel_len = verified_kernel_len_from_layout(layout)?;
    let audit_facts = PvhAuditBindingFacts {
        entry_vaddr: boot_facts.boot_entry_vaddr,
        pml4_vaddr: boot_facts.pml4_vaddr,
        guard_vaddr: boot_facts.guard_vaddr,
        verified_kernel_len,
    };

    // Step 3: Compute canonical 64-byte AMD SEV-SNP REPORT_DATA binding.
    let expected_report_data =
        compute_sev_snp_report_data(&elf_blake3, &audit_facts, &proof_root, git_commit)?;

    // Step 4 & 5: Mode-specific validation + Verus boot_attest_core gate enforcement.
    match evidence_mode {
        AttestationEvidenceMode::HostPreBootVerifiedOnly {
            expected_elf_blake3,
        } => {
            if elf_blake3 != expected_elf_blake3 {
                return Err(SevSnpAttestError::ElfBlake3Mismatch {
                    expected: expected_elf_blake3,
                    actual: elf_blake3,
                });
            }
            let verus_attestation = PvhBootAttestation::HostPreBootVerified {
                pvh_pt_audit_passed: true,
                boot_image_blake3_verified: true,
            };
            let verus_authority = enforce_verus_boot_attest_gates(verus_attestation)?;
            Ok(AdmittedEnclaveAttestation {
                elf_blake3,
                report_data: expected_report_data,
                audit_facts,
                boot_facts,
                proof_root,
                git_commit: git_commit.to_string(),
                trust_mode: AdmittedTrustMode::HostPreBootVerifiedOnly,
                verus_attestation,
                verus_authority,
                launch_measurement: None,
                snp_report_version: None,
                snp_guest_svn: None,
                snp_reported_tcb: None,
            })
        }
        AttestationEvidenceMode::SevSnpHardwareQuoteVerified {
            raw_report,
            expected_launch_measurement,
            expected_elf_blake3,
        } => {
            if let Some(exp_elf) = expected_elf_blake3 {
                if elf_blake3 != exp_elf {
                    return Err(SevSnpAttestError::ElfBlake3Mismatch {
                        expected: exp_elf,
                        actual: elf_blake3,
                    });
                }
            }
            let parsed = parse_sev_snp_report(raw_report)?;
            if !ct_eq_bytes(&parsed.report_data, &expected_report_data) {
                return Err(SevSnpAttestError::ReportDataMismatch {
                    expected: expected_report_data,
                    actual: parsed.report_data,
                });
            }
            if !ct_eq_bytes(&parsed.measurement, &expected_launch_measurement) {
                return Err(SevSnpAttestError::LaunchMeasurementMismatch {
                    expected: expected_launch_measurement,
                    actual: parsed.measurement,
                });
            }

            let signed_body = read_array::<SEV_SNP_SIGNED_BODY_BYTES>(raw_report, 0).ok_or(
                SevSnpAttestError::InvalidReportLength {
                    expected: SEV_SNP_REPORT_BYTES,
                    actual: raw_report.len(),
                },
            )?;
            let signature =
                read_array::<SEV_SNP_SIGNATURE_BYTES>(raw_report, SEV_SNP_SIGNED_BODY_BYTES)
                    .ok_or(SevSnpAttestError::InvalidReportLength {
                        expected: SEV_SNP_REPORT_BYTES,
                        actual: raw_report.len(),
                    })?;

            let vcek_outcome = vcek_verifier.verify_report_signature(
                &signed_body,
                &signature,
                &parsed.chip_id,
                parsed.reported_tcb,
            );
            let (hardware_quote_verified, trust_mode) = match vcek_outcome {
                VcekVerificationOutcome::VerifiedHardwareSilicon => {
                    (true, AdmittedTrustMode::SevSnpHardwareSiliconVerified)
                }
                VcekVerificationOutcome::VerifiedDeterministicTestHarness => {
                    (true, AdmittedTrustMode::SevSnpDeterministicHarnessVerified)
                }
                VcekVerificationOutcome::Rejected => {
                    (false, AdmittedTrustMode::HostPreBootVerifiedOnly)
                }
            };

            let verus_attestation = PvhBootAttestation::HardwareRootAttested {
                hardware_quote_verified,
                pvh_pt_audit_passed: true,
            };
            let verus_authority = enforce_verus_boot_attest_gates(verus_attestation)?;

            Ok(AdmittedEnclaveAttestation {
                elf_blake3,
                report_data: expected_report_data,
                audit_facts,
                boot_facts,
                proof_root,
                git_commit: git_commit.to_string(),
                trust_mode,
                verus_attestation,
                verus_authority,
                launch_measurement: Some(parsed.measurement),
                snp_report_version: Some(parsed.version),
                snp_guest_svn: Some(parsed.guest_svn),
                snp_reported_tcb: Some(parsed.reported_tcb),
            })
        }
        AttestationEvidenceMode::InGuestSelfMeasuredDiagnostic {
            guest_rx_hash_matched,
        } => {
            let diag = PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
                guest_rx_hash_matched,
            };
            let _ = enforce_verus_boot_attest_gates(diag)?;
            Err(SevSnpAttestError::VerusBootGateRejected {
                gate_error: BootAttestationGateError::DiagnosticSelfMeasurementForbidden,
                authority_error: BootAttestAuthorityError::SelfMeasureNonAuthoritative,
                error_code: boot_attest_authority_error_code(
                    BootAttestAuthorityError::SelfMeasureNonAuthoritative,
                ),
            })
        }
    }
}

/// Constant-time-style byte-slice equality (no early exit on mismatch).
fn ct_eq_bytes<const N: usize>(a: &[u8; N], b: &[u8; N]) -> bool {
    let mut diff = 0u8;
    for i in 0..N {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn hex_encode(bytes: &[u8]) -> String {
    const LUT: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(LUT[(b >> 4) as usize] as char);
        out.push(LUT[(b & 0x0f) as usize] as char);
    }
    out
}

/// Build an exact 73,728-byte Static-PVH ELF64 matching [`PURE_NOBLE_OS_BOOT_LAYOUT`]
/// (zero `unsafe`, zero external tools, exact 4-level static W^X page tables at `0x0020_C000`,
/// unmapped `P=0` hardware stack guard page at `0x0021_B000`, and `XEN_ELFNOTE_PHYS32_ENTRY`).
///
/// Intended for deterministic simulation & attestation verification tests when running offline
/// without invoking `noble-lower`.
pub fn build_canonical_pure_noble_os_pvh_elf(kernel_seed: u64) -> Vec<u8> {
    const RX_PAGES: usize = 12;
    const RX_SIZE: usize = RX_PAGES * (PAGE_SIZE as usize); // 0xC000
    const RW_FILE_OFFSET: usize = 0xD000;
    const RW_FILESZ: usize = 5 * (PAGE_SIZE as usize); // 0x5000 (0xD000..0x12000 = 73,728 B)
    const RW_MEMSZ: usize = 20 * (PAGE_SIZE as usize); // 0x14000 (0x0020_C000..0x0022_0000)
    const NOTE_FILE_OFFSET: usize = 0x1F00;
    const NOTE_VADDR: u64 = 0x0020_0F00;
    const NOTE_SIZE: u64 = 20;

    let mut elf = vec![0u8; PURE_NOBLE_OS_ELF_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
    elf[24..32].copy_from_slice(&PURE_NOBLE_OS_ENTRY_VADDR.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&0u64.to_le_bytes()); // e_shoff
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    elf[56..58].copy_from_slice(&3u16.to_le_bytes()); // e_phnum

    // PHDR 0: PT_LOAD (PF_R | PF_X), 0x1000..0xD000 -> VA/PA 0x0020_0000..0x0020_C000
    let ph0 = 64usize;
    elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[ph0 + 8..ph0 + 16].copy_from_slice(&(PURE_NOBLE_OS_RX_FILE_OFFSET as u64).to_le_bytes());
    elf[ph0 + 16..ph0 + 24].copy_from_slice(&PURE_NOBLE_OS_ENTRY_VADDR.to_le_bytes());
    elf[ph0 + 24..ph0 + 32].copy_from_slice(&PURE_NOBLE_OS_ENTRY_VADDR.to_le_bytes());
    elf[ph0 + 32..ph0 + 40].copy_from_slice(&(RX_SIZE as u64).to_le_bytes());
    elf[ph0 + 40..ph0 + 48].copy_from_slice(&(RX_SIZE as u64).to_le_bytes());
    elf[ph0 + 48..ph0 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

    // PHDR 1: PT_LOAD (PF_R | PF_W), 0xD000..0x12000 -> VA/PA 0x0020_C000..0x0022_0000
    let ph1 = ph0 + 56;
    elf[ph1..ph1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
    elf[ph1 + 8..ph1 + 16].copy_from_slice(&(RW_FILE_OFFSET as u64).to_le_bytes());
    elf[ph1 + 16..ph1 + 24].copy_from_slice(&PURE_NOBLE_OS_PML4_VADDR.to_le_bytes());
    elf[ph1 + 24..ph1 + 32].copy_from_slice(&PURE_NOBLE_OS_PML4_VADDR.to_le_bytes());
    elf[ph1 + 32..ph1 + 40].copy_from_slice(&(RW_FILESZ as u64).to_le_bytes());
    elf[ph1 + 40..ph1 + 48].copy_from_slice(&(RW_MEMSZ as u64).to_le_bytes());
    elf[ph1 + 48..ph1 + 56].copy_from_slice(&PAGE_SIZE.to_le_bytes());

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    elf[ph2..ph2 + 4].copy_from_slice(&PT_NOTE.to_le_bytes());
    elf[ph2 + 4..ph2 + 8].copy_from_slice(&PF_R.to_le_bytes());
    elf[ph2 + 8..ph2 + 16].copy_from_slice(&(NOTE_FILE_OFFSET as u64).to_le_bytes());
    elf[ph2 + 16..ph2 + 24].copy_from_slice(&NOTE_VADDR.to_le_bytes());
    elf[ph2 + 24..ph2 + 32].copy_from_slice(&NOTE_VADDR.to_le_bytes());
    elf[ph2 + 32..ph2 + 40].copy_from_slice(&NOTE_SIZE.to_le_bytes());
    elf[ph2 + 40..ph2 + 48].copy_from_slice(&NOTE_SIZE.to_le_bytes());
    elf[ph2 + 48..ph2 + 56].copy_from_slice(&4u64.to_le_bytes());

    // PT_LOAD[0] trap sled + deterministic kernel body + Xen PVH note
    let rx_end = PURE_NOBLE_OS_RX_FILE_OFFSET + RX_SIZE;
    elf[PURE_NOBLE_OS_RX_FILE_OFFSET..rx_end].fill(0xCC);
    // Minimal clean x86-64 trampoline stub (`cli; hlt`) at 0x0020_0000
    elf[PURE_NOBLE_OS_RX_FILE_OFFSET] = 0xFA;
    elf[PURE_NOBLE_OS_RX_FILE_OFFSET + 1] = 0xF4;

    // XEN_ELFNOTE_PHYS32_ENTRY at 0x1F00
    elf[NOTE_FILE_OFFSET..NOTE_FILE_OFFSET + 4].copy_from_slice(&4u32.to_le_bytes());
    elf[NOTE_FILE_OFFSET + 4..NOTE_FILE_OFFSET + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[NOTE_FILE_OFFSET + 8..NOTE_FILE_OFFSET + 12]
        .copy_from_slice(&XEN_ELFNOTE_PHYS32_ENTRY.to_le_bytes());
    elf[NOTE_FILE_OFFSET + 12..NOTE_FILE_OFFSET + 16].copy_from_slice(b"Xen\0");
    elf[NOTE_FILE_OFFSET + 16..NOTE_FILE_OFFSET + 20]
        .copy_from_slice(&(PURE_NOBLE_OS_ENTRY_VADDR as u32).to_le_bytes());

    // Deterministic 41,219 B kernel payload at 0x2000 (VA 0x0020_1000)
    let mut xof = blake3::Hasher::new();
    xof.update(b"noble-pure-os-pvh-kernel-fixture/v1");
    xof.update(&kernel_seed.to_le_bytes());
    xof.finalize_xof().fill(
        &mut elf[PURE_NOBLE_OS_KERNEL_FILE_OFFSET
            ..PURE_NOBLE_OS_KERNEL_FILE_OFFSET + (PURE_NOBLE_OS_KERNEL_LEN as usize)],
    );

    // Static 4-level 4 KiB W^X page tables at RW_FILE_OFFSET (VA 0x0020_C000)
    let pml4_va = PURE_NOBLE_OS_PML4_VADDR;
    let pdpt_va = pml4_va + PAGE_SIZE;
    let pd_va = pml4_va + 2 * PAGE_SIZE;
    let pt_va = pml4_va + 3 * PAGE_SIZE;

    // PML4[0] -> PDPT
    elf[RW_FILE_OFFSET..RW_FILE_OFFSET + 8]
        .copy_from_slice(&(pdpt_va | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
    // PDPT[0] -> PD
    let pdpt_off = RW_FILE_OFFSET + (PAGE_SIZE as usize);
    elf[pdpt_off..pdpt_off + 8]
        .copy_from_slice(&(pd_va | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());
    // PD[0]: 2 MiB identity RW+NX page for low PVH boot info; PD[1] -> PT
    let pd_off = RW_FILE_OFFSET + 2 * (PAGE_SIZE as usize);
    elf[pd_off..pd_off + 8]
        .copy_from_slice(&(PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX).to_le_bytes());
    elf[pd_off + 8..pd_off + 16]
        .copy_from_slice(&(pt_va | PTE_PRESENT | PTE_WRITABLE).to_le_bytes());

    // PT entries: 0..12 R+X, 12..27 RW+NX, 27 UNMAPPED P=0 guard page, 28..32 RW+NX stack
    let pt_off = RW_FILE_OFFSET + 3 * (PAGE_SIZE as usize);
    for i in 0..12usize {
        let pa = PURE_NOBLE_OS_ENTRY_VADDR + (i as u64) * PAGE_SIZE;
        elf[pt_off + i * 8..pt_off + (i + 1) * 8]
            .copy_from_slice(&(pa | PTE_PRESENT).to_le_bytes());
    }
    for i in 12..27usize {
        let pa = PURE_NOBLE_OS_ENTRY_VADDR + (i as u64) * PAGE_SIZE;
        elf[pt_off + i * 8..pt_off + (i + 1) * 8]
            .copy_from_slice(&(pa | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
    }
    // Page 27 (0x0021_B000): unmapped P=0 stack guard page
    elf[pt_off + 27 * 8..pt_off + 28 * 8].copy_from_slice(&0u64.to_le_bytes());
    for i in 28..32usize {
        let pa = PURE_NOBLE_OS_ENTRY_VADDR + (i as u64) * PAGE_SIZE;
        elf[pt_off + i * 8..pt_off + (i + 1) * 8]
            .copy_from_slice(&(pa | PTE_PRESENT | PTE_WRITABLE | PTE_NX).to_le_bytes());
    }

    // Verify our own layout constant alignment in debug builds.
    debug_assert_eq!(PURE_NOBLE_OS_BOOT_LAYOUT.entry_vaddr, PURE_NOBLE_OS_ENTRY_VADDR);
    elf
}

/// Deterministic builder for a well-formed 1,184-byte AMD SEV-SNP `ATTESTATION_REPORT`
/// (paired with [`DeterministicHarnessVcekVerifier`] for offline protocol & fail-closed
/// negative-control testing — NEVER claims live AMD silicon VCEK verification).
pub fn build_deterministic_sev_snp_report(
    report_data: [u8; SEV_SNP_REPORT_DATA_LEN],
    launch_measurement: [u8; SEV_SNP_MEASUREMENT_LEN],
    chip_id: [u8; SEV_SNP_CHIP_ID_LEN],
    reported_tcb: u64,
    guest_svn: u32,
    policy: u64,
    vmpl: u32,
) -> [u8; SEV_SNP_REPORT_BYTES] {
    let mut raw = [0u8; SEV_SNP_REPORT_BYTES];
    raw[0x000..0x004].copy_from_slice(&3u32.to_le_bytes()); // ABI version 3
    raw[0x004..0x008].copy_from_slice(&guest_svn.to_le_bytes());
    raw[0x008..0x010].copy_from_slice(&policy.to_le_bytes());
    raw[0x030..0x034].copy_from_slice(&vmpl.to_le_bytes());
    raw[0x034..0x038].copy_from_slice(&SEV_SNP_SIG_ALGO_ECDSA_P384_SHA384.to_le_bytes());
    raw[0x038..0x040].copy_from_slice(&reported_tcb.to_le_bytes());
    raw[0x040..0x048].copy_from_slice(&1u64.to_le_bytes()); // platform_info: SMT enabled
    raw[SEV_SNP_REPORT_DATA_OFFSET..SEV_SNP_REPORT_DATA_OFFSET + SEV_SNP_REPORT_DATA_LEN]
        .copy_from_slice(&report_data);
    raw[SEV_SNP_MEASUREMENT_OFFSET..SEV_SNP_MEASUREMENT_OFFSET + SEV_SNP_MEASUREMENT_LEN]
        .copy_from_slice(&launch_measurement);
    raw[0x180..0x188].copy_from_slice(&reported_tcb.to_le_bytes());
    raw[SEV_SNP_CHIP_ID_OFFSET..SEV_SNP_CHIP_ID_OFFSET + SEV_SNP_CHIP_ID_LEN]
        .copy_from_slice(&chip_id);

    // Deterministic domain-separated MAC over the 672-byte signed body written into R/S slots
    // for test-harness verification.
    let mut tag = [0u8; 96];
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-sev-snp-test-harness-sig/v1");
    hasher.update(&raw[0..SEV_SNP_SIGNED_BODY_BYTES]);
    hasher.finalize_xof().fill(&mut tag);
    raw[SEV_SNP_SIGNED_BODY_BYTES..SEV_SNP_SIGNED_BODY_BYTES + 48].copy_from_slice(&tag[0..48]);
    raw[SEV_SNP_SIGNED_BODY_BYTES + 72..SEV_SNP_SIGNED_BODY_BYTES + 120]
        .copy_from_slice(&tag[48..96]);

    raw
}

/// Deterministic test-harness verifier for [`build_deterministic_sev_snp_report`].
///
/// Explicitly returns [`VcekVerificationOutcome::VerifiedDeterministicTestHarness`], so
/// `AdmittedEnclaveAttestation::hardware_vcek_silicon_verified()` ALWAYS remains `false`
/// (honest label: never pretends a software test MAC is AMD VCEK silicon!).
#[derive(Clone, Copy, Debug)]
pub struct DeterministicHarnessVcekVerifier;

impl VcekSignatureVerifierPort for DeterministicHarnessVcekVerifier {
    fn verify_report_signature(
        &self,
        signed_body: &[u8; SEV_SNP_SIGNED_BODY_BYTES],
        signature: &[u8; SEV_SNP_SIGNATURE_BYTES],
        chip_id: &[u8; SEV_SNP_CHIP_ID_LEN],
        _reported_tcb: u64,
    ) -> VcekVerificationOutcome {
        if is_all_zero(chip_id) {
            return VcekVerificationOutcome::Rejected;
        }
        let mut expected = [0u8; 96];
        let mut hasher = blake3::Hasher::new();
        hasher.update(b"noble-sev-snp-test-harness-sig/v1");
        hasher.update(signed_body);
        hasher.finalize_xof().fill(&mut expected);

        let mut actual_r = [0u8; 48];
        let mut actual_s = [0u8; 48];
        actual_r.copy_from_slice(&signature[0..48]);
        actual_s.copy_from_slice(&signature[72..120]);
        let mut exp_r = [0u8; 48];
        let mut exp_s = [0u8; 48];
        exp_r.copy_from_slice(&expected[0..48]);
        exp_s.copy_from_slice(&expected[48..96]);

        if ct_eq_bytes(&actual_r, &exp_r) && ct_eq_bytes(&actual_s, &exp_s) {
            VcekVerificationOutcome::VerifiedDeterministicTestHarness
        } else {
            VcekVerificationOutcome::Rejected
        }
    }
}
