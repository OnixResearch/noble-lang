#![forbid(unsafe_code)]
//! Sealed Composed Authorized NVMe PVH OS Image Admission (`AdmittedComposedOsImage`).
//!
//! Extracted from `noble_pcc::loader_image` during TCB Diet Phase 7 so the core `noble-pcc`
//! bedrock has ZERO dependency on `bridge_audit` or `linkset`.
//!
//! Security & encapsulation invariants (audit-w11 P1-1):
//! - `AdmittedComposedOsImage` has strictly PRIVATE fields + `_sealed: ()`, NO `Deserialize`,
//!   NO `Default`, and ZERO unchecked `pub` constructors.
//! - Minted exclusively by [`AdmittedComposedOsImage::admit_composed_nvme_pvh`] and
//!   [`AdmittedComposedOsImage::admit_composed_nvme_parametric_pvh`], consuming ALL 5 independent
//!   sealed witnesses on ONE immutable `LoaderImage<StaticPvh>` & generation.
//! - Exhaustive struct destructuring with ZERO `..` wildcards.

use crate::r5_loader_admission::{StaticPvhAdmissionExt as _, 
    AdmittedEntry, CandidatePinPolicy, LoaderImage, LoaderImageError, ProfileEntry, StaticPvh,
    VerifiedDossierApproval, VerifiedR5BootAudit, E_LOADER_IMAGE_MISMATCH,
    E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED, E_PROFILE_BOOT_POLICY_MISMATCH,
    E_PROFILE_COMPOSED_WITNESS_MISMATCH, E_PROFILE_DOSSIER_APPROVAL_INVALID,
    E_PROFILE_DOSSIER_NOT_PINNED, E_PROFILE_EMPTY_SPEC, E_PROFILE_GRAPH_CATALOG_UNVERIFIED,
    E_PROFILE_MISSING_CONNECTED_OBLIGATION, E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED,
    PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3,
    PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3,
};
use crate::release::check::{
    decode_hex_32, ReleaseEvidence, Subject, COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM,
    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES,
    COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES, COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET,
    COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES,
    COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES,
};
use crate::release::custody::{ApprovedSourceClosure, RELEASE_TRUST_MODEL};
use crate::release::receipt::ReleaseReceipt;

use crate::bridge_audit::{ComposedNvmeBridgeReceipt, RatchetVerdict};
use crate::linkset::CertifiedRootGraph;

const ADMITTED_OS_IMAGE_DOMAIN: &str = "noble-admitted-os-image/v1";

fn update_len_prefixed_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn update_admitted_entry_digest(h: &mut blake3::Hasher, entry: &AdmittedEntry) {
    h.update(&entry.image_blake3());
    h.update(&entry.image_generation().to_le_bytes());
    let rx = entry.rx_range();
    h.update(&rx.vaddr().to_le_bytes());
    h.update(&rx.file_offset().to_le_bytes());
    h.update(&rx.len().to_le_bytes());
    h.update(&rx.range_blake3());
    h.update(&entry.entry_vaddr().to_le_bytes());
    match entry.proof_slot_vaddr() {
        Some(va) => {
            h.update(&[1u8]);
            h.update(&va.to_le_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    update_len_prefixed_str(h, entry.entry_symbol());
    h.update(&entry.spec_id());
    h.update(&entry.contract_id());
    h.update(&entry.abi_id());
    h.update(&entry.canonical_ssa_blake3());
    h.update(&entry.impl_cert_blake3());
    update_len_prefixed_str(h, entry.source_observation_model());
    update_len_prefixed_str(h, entry.target_observation_model());
    update_len_prefixed_str(h, entry.composition_theorem_name());
    let assumptions = entry.assumptions();
    h.update(&(assumptions.len() as u64).to_le_bytes());
    for a in assumptions {
        update_len_prefixed_str(h, a);
    }
    h.update(&entry.release_receipt_blake3());
}

type ParametricSubjectFields<'a> = (
    &'a str,
    [u8; 32],
    [u8; 32],
    [u8; 32],
    [u8; 32],
    [u8; 32],
    u64,
    u64,
    &'a str,
    usize,
);

fn extract_parametric_subject_fields(
    evidence: &ReleaseEvidence,
) -> Result<ParametricSubjectFields<'_>, LoaderImageError> {
    match evidence.subject() {
        Subject::ComposedNvmeAuthParametric {
            fn_name,
            ssa_blake3,
            elf_text_blake3,
            stmt_blake3: _,
            cand_nvme_ssa_blake3,
            cand_nvme_import_id,
            cand_nvme_bytes_blake3,
            cand_nvme_stack_bytes,
            root_peak_stack_bytes,
            connected_theorem,
            callee_count,
        } => Ok((
            fn_name.as_str(),
            *ssa_blake3,
            *elf_text_blake3,
            *cand_nvme_ssa_blake3,
            *cand_nvme_import_id,
            *cand_nvme_bytes_blake3,
            *cand_nvme_stack_bytes,
            *root_peak_stack_bytes,
            connected_theorem.as_str(),
            *callee_count,
        )),
        Subject::Leaf { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
        | Subject::Linked { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ }
        | Subject::StoreWorld { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
        | Subject::StoreWorldConnectedNvme { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _ }
        | Subject::GpuConnectedE2E { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _ }
        | Subject::ComposedNvmeAuthE2E { fn_name: _, ssa_blake3: _, elf_text_blake3: _, stmt_blake3: _, connected_theorem: _, callee_count: _ }
        | Subject::StoreWorldRegalloc { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _ }
        | Subject::StoreWorldRegallocLinked { fn_name: _, ssa_blake3: _, alloc_map_blake3: _, elf_text_blake3: _, stmt_blake3: _, callee_count: _ }
        | Subject::TransitionSpec { spec_name: _, spec_blake3: _, stmt_blake3: _ }
        | Subject::OptionBVerifiedExport { spec_id: _, contract_id: _, abi_id: _, candidate_ssa_blake3: _, artifact_blake3: _, theorem_name: _, target_theorem_ast_blake3: _ }
        | Subject::StoreWorldSuperopt { fn_name: _, kernel: _, elf_text_blake3: _, stmt_blake3: _ } => {
            Err(LoaderImageError::new(
                E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                format!(
                    "parametric admission requires Subject::ComposedNvmeAuthParametric evidence, got `{}`",
                    evidence.subject().kind_tag()
                ),
            ))
        }
    }
}

/// Policy header passed to [`AdmittedComposedOsImage::admit_composed_nvme_pvh`] binding all 5 Step 2
/// witnesses plus the verified detached human approval record on ONE immutable
/// `LoaderImage<StaticPvh>` and generation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComposedNvmePvhContract<'a> {
    pub profile_name: &'a str,
    pub expected_boot_entry_vaddr: u64,
    pub expected_pml4_vaddr: u64,
    pub expected_guard_vaddr: u64,
    pub expected_dossier_blake3: [u8; 32],
    pub dossier_approval: &'a VerifiedDossierApproval,
    pub max_unverified_rx_bytes: u64,
    pub root_entry: &'a ProfileEntry,
    pub expected_child_count: usize,
}

/// Bundled witness inputs for [`AdmittedComposedOsImage::admit_composed_nvme_parametric_pvh`].
pub(crate) struct ComposedNvmeParametricAdmissionInput<'a> {
    pub(crate) image: &'a LoaderImage<StaticPvh>,
    pub(crate) contract: &'a ComposedNvmePvhContract<'a>,
    pub(crate) boot_audit: VerifiedR5BootAudit,
    pub(crate) root_admitted: AdmittedEntry,
    pub(crate) root_evidence: &'a ReleaseEvidence,
    pub(crate) certified_graph: &'a CertifiedRootGraph,
    pub(crate) bridge_receipt: &'a ComposedNvmeBridgeReceipt,
    pub(crate) ratchet_verdict: &'a RatchetVerdict,
}

/// Sealed release-admitted composed authorized NVMe static PVH OS image.
/// Strictly PRIVATE fields; NO `Deserialize`, NO `Default`, ZERO unchecked `pub` constructors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedComposedOsImage {
    profile_name: String,
    image_blake3: [u8; 32],
    image_generation: u64,
    boot_audit: VerifiedR5BootAudit,
    admitted_entries: Vec<AdmittedEntry>,
    total_exec_rx_bytes: u64,
    admitted_rx_union_bytes: u64,
    unverified_rx_bytes: u64,
    max_unverified_rx_bytes: u64,
    frozen_dossier_blake3: [u8; 32],
    dossier_approval_blake3: [u8; 32],
    certified_root_graph_blake3: [u8; 32],
    composed_bridge_receipt_blake3: [u8; 32],
    ratchet_verdict_blake3: [u8; 32],
    admitted_image_digest: [u8; 32],
    _sealed: (),
}

impl AdmittedComposedOsImage {
    /// Assemble a sealed Step 2 [`AdmittedComposedOsImage`] consuming ALL 5 independent sealed
    /// witnesses + the verified detached human approval record on ONE immutable
    /// [`LoaderImage<StaticPvh>`] & generation.
    pub fn admit_composed_nvme_pvh(
        image: &LoaderImage<StaticPvh>,
        contract: &ComposedNvmePvhContract<'_>,
        boot_audit: VerifiedR5BootAudit,
        root_admitted: AdmittedEntry,
        certified_graph: &CertifiedRootGraph,
        bridge_receipt: &ComposedNvmeBridgeReceipt,
        ratchet_verdict: &RatchetVerdict,
    ) -> Result<Self, LoaderImageError> {
        Self::admit_composed_nvme_pvh_inner(
            image,
            contract,
            (boot_audit, root_admitted, None),
            (certified_graph, bridge_receipt, ratchet_verdict),
        )
    }

    /// Private Step 3 candidate-parametric admission constructor (`pub(crate)` ONLY!).
    pub(crate) fn admit_composed_nvme_parametric_pvh(
        input: ComposedNvmeParametricAdmissionInput<'_>,
    ) -> Result<Self, LoaderImageError> {
        let ComposedNvmeParametricAdmissionInput {
            image,
            contract,
            boot_audit,
            root_admitted,
            root_evidence,
            certified_graph,
            bridge_receipt,
            ratchet_verdict,
        } = input;
        Self::admit_composed_nvme_pvh_inner(
            image,
            contract,
            (boot_audit, root_admitted, Some(root_evidence)),
            (certified_graph, bridge_receipt, ratchet_verdict),
        )
    }

    fn admit_composed_nvme_pvh_inner(
        image: &LoaderImage<StaticPvh>,
        contract: &ComposedNvmePvhContract<'_>,
        (boot_audit, root_admitted, root_evidence_opt): (
            VerifiedR5BootAudit,
            AdmittedEntry,
            Option<&ReleaseEvidence>,
        ),
        (certified_graph, bridge_receipt, ratchet_verdict): (
            &CertifiedRootGraph,
            &ComposedNvmeBridgeReceipt,
            &RatchetVerdict,
        ),
    ) -> Result<Self, LoaderImageError> {
        let ComposedNvmePvhContract {
            profile_name,
            expected_boot_entry_vaddr,
            expected_pml4_vaddr,
            expected_guard_vaddr,
            expected_dossier_blake3,
            dossier_approval,
            max_unverified_rx_bytes,
            root_entry,
            expected_child_count,
        } = *contract;

        if root_evidence_opt.is_some() && profile_name != "r5-hw-authorized-nvme-submit" {
            return Err(LoaderImageError::new(
                E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                format!(
                    "admit_composed_nvme_parametric_pvh is strictly restricted to `r5-hw-authorized-nvme-submit`, refusing `{profile_name}`"
                ),
            ));
        }
        if profile_name.trim().is_empty() || expected_dossier_blake3 == [0u8; 32] {
            return Err(LoaderImageError::new(
                E_PROFILE_EMPTY_SPEC,
                "composed release profile requires non-empty name and non-zero frozen dossier digest",
            ));
        }

        let pinned_dossier =
            decode_hex_32(PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3, "pinned_dossier")
                .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_NOT_PINNED, e.message))?;
        if expected_dossier_blake3 != pinned_dossier {
            return Err(LoaderImageError::new(
                E_PROFILE_DOSSIER_NOT_PINNED,
                format!(
                    "expected_dossier_blake3 `{}` disagrees with compiled-in pinned Step 2 frozen dossier `{PINNED_STEP2_COMPOSED_AUTH_NVME_DOSSIER_BLAKE3}`",
                    blake3::Hash::from_bytes(expected_dossier_blake3).to_hex()
                ),
            ));
        }
        let pinned_approval =
            decode_hex_32(PINNED_STEP2_COMPOSED_AUTH_NVME_APPROVAL_BLAKE3, "pinned_approval")
                .map_err(|e| LoaderImageError::new(E_PROFILE_DOSSIER_APPROVAL_INVALID, e.message))?;
        if dossier_approval.approval_blake3() != pinned_approval
            || dossier_approval.dossier_blake3() != expected_dossier_blake3
            || dossier_approval.spec_id() != root_entry.expected_spec_id
            || dossier_approval.contract_id() != root_entry.expected_contract_id
            || dossier_approval.abi_id() != root_entry.expected_abi_id
        {
            return Err(LoaderImageError::new(
                E_PROFILE_DOSSIER_APPROVAL_INVALID,
                "VerifiedDossierApproval disagrees with pinned Step 2 frozen dossier/contract/ABI identity",
            ));
        }

        if boot_audit.image_blake3() != image.image_blake3()
            || boot_audit.image_generation() != image.image_generation()
        {
            return Err(LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                "VerifiedR5BootAudit does not belong to this LoaderImage instance/generation",
            ));
        }
        let facts = boot_audit.facts();
        if facts.boot_entry_vaddr != expected_boot_entry_vaddr
            || u64::from(facts.xen_phys32_entry) != expected_boot_entry_vaddr
            || facts.pml4_vaddr != expected_pml4_vaddr
            || facts.guard_vaddr != expected_guard_vaddr
            || !facts.initial_embedded_mappings_only
        {
            return Err(LoaderImageError::new(
                E_PROFILE_BOOT_POLICY_MISMATCH,
                format!(
                    "composed PVH boot audit facts (entry=0x{:x}, xen=0x{:x}, pml4=0x{:x}, guard=0x{:x}, initial_only={}) disagree with profile contract (entry=0x{:x}, pml4=0x{:x}, guard=0x{:x})",
                    facts.boot_entry_vaddr,
                    facts.xen_phys32_entry,
                    facts.pml4_vaddr,
                    facts.guard_vaddr,
                    facts.initial_embedded_mappings_only,
                    expected_boot_entry_vaddr,
                    expected_pml4_vaddr,
                    expected_guard_vaddr,
                ),
            ));
        }

        let ProfileEntry {
            entry_symbol,
            entry_vaddr,
            expected_len,
            expected_spec_id,
            expected_contract_id,
            expected_abi_id,
            candidate_pin,
            required_source_observation_model,
            required_target_observation_model,
            required_composition_theorem,
            required_assumptions,
            connected_proof_available,
            missing_obligation_reason,
        } = root_entry;

        if !*connected_proof_available {
            let detail = missing_obligation_reason
                .as_deref()
                .unwrap_or("connected composed E2E proof obligation is not discharged");
            return Err(LoaderImageError::new(
                E_PROFILE_MISSING_CONNECTED_OBLIGATION,
                format!("profile `{profile_name}` missing connected obligation: {detail}"),
            ));
        }

        if root_admitted.image_blake3() != image.image_blake3()
            || root_admitted.image_generation() != image.image_generation()
            || root_admitted.rx_range().image_blake3() != image.image_blake3()
            || root_admitted.rx_range().image_generation() != image.image_generation()
        {
            return Err(LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                "root AdmittedEntry does not belong to this LoaderImage instance/generation",
            ));
        }

        struct ParametricDigestExtra {
            cand_ssa: [u8; 32],
            cand_imp: [u8; 32],
            cand_bytes: [u8; 32],
            cand_stack: u64,
            root_peak: u64,
        }
        let mut parametric_digest_extra: Option<ParametricDigestExtra> = None;
        let expected_peak_stack_opt: Option<u64>;

        if let Some(root_evidence) = root_evidence_opt {
            if *candidate_pin != CandidatePinPolicy::BehavioralContractOnly {
                return Err(LoaderImageError::new(
                    E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                    "admit_composed_nvme_parametric_pvh requires CandidatePinPolicy::BehavioralContractOnly",
                ));
            }
            let (
                ev_fn_name,
                ev_root_ssa_blake3,
                ev_elf_text_blake3,
                cand_nvme_ssa_blake3,
                cand_nvme_import_id,
                cand_nvme_bytes_blake3,
                cand_nvme_stack_bytes,
                root_peak_stack_bytes,
                ev_connected_theorem,
                ev_callee_count,
            ) = extract_parametric_subject_fields(root_evidence)?;

            let expected_closure = decode_hex_32(
                ApprovedSourceClosure::ComposedNvmeAuthParametric.pinned_source_closure_blake3(),
                "parametric_closure",
            )
            .map_err(|e| LoaderImageError::new(E_PROFILE_COMPOSED_WITNESS_MISMATCH, e.message))?;
            let expected_peak = COMPOSED_NVME_PARAMETRIC_ROOT_CALLER_OVERHEAD_STACK_BYTES as u64
                + (COMPOSED_NVME_PARAMETRIC_PINNED_CHILDREN_MAX_STACK_BYTES as u64)
                    .max(cand_nvme_stack_bytes);
            if root_evidence.trust_model() != RELEASE_TRUST_MODEL
                || *root_evidence.source_closure_blake3() != expected_closure
                || ev_connected_theorem != COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM
                || root_evidence.connected_composition_theorem()
                    != Some(COMPOSED_NVME_AUTH_PARAMETRIC_THEOREM)
                || ev_callee_count != expected_child_count
                || cand_nvme_stack_bytes == 0
                || cand_nvme_stack_bytes % 8 != 0
                || cand_nvme_stack_bytes > COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_STACK_BYTES as u64
                || root_peak_stack_bytes != expected_peak
                || root_peak_stack_bytes > COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES as u64
                || root_evidence.certified_max_stack_bytes() != Some(root_peak_stack_bytes)
            {
                return Err(LoaderImageError::new(
                    E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                    format!(
                        "parametric ReleaseEvidence failed trust/closure/stack invariants (cand_stack={cand_nvme_stack_bytes}, root_peak={root_peak_stack_bytes}, certified={:?})",
                        root_evidence.certified_max_stack_bytes()
                    ),
                ));
            }
            let ev_receipt = ReleaseReceipt::from_evidence(root_evidence);
            let ev_receipt_b3 = decode_hex_32(ev_receipt.receipt_blake3(), "ev_receipt_blake3")
                .map_err(|e| {
                    LoaderImageError::new(E_PROFILE_COMPOSED_WITNESS_MISMATCH, e.message)
                })?;
            let min_linked_len = (COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET + 1) as u64;
            let max_linked_len = (COMPOSED_NVME_PARAMETRIC_CHILD3_OFFSET
                + COMPOSED_NVME_PARAMETRIC_CHILD3_MAX_CODE_BYTES)
                as u64;
            if root_admitted.entry_symbol() != ev_fn_name
                || root_admitted.rx_range().len() < min_linked_len
                || root_admitted.rx_range().len() > max_linked_len
                || root_admitted.rx_range().len() > *expected_len
                || root_admitted.canonical_ssa_blake3() != ev_root_ssa_blake3
                || root_admitted.rx_range().range_blake3() != ev_elf_text_blake3
                || root_admitted.rx_range().range_blake3() != *root_evidence.artifact_blake3()
                || root_admitted.release_receipt_blake3() != ev_receipt_b3
            {
                return Err(LoaderImageError::new(
                    E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                    format!(
                        "parametric root AdmittedEntry `{}` disagrees with live ReleaseEvidence or profile contract `{profile_name}`",
                        root_admitted.entry_symbol()
                    ),
                ));
            }
            parametric_digest_extra = Some(ParametricDigestExtra {
                cand_ssa: cand_nvme_ssa_blake3,
                cand_imp: cand_nvme_import_id,
                cand_bytes: cand_nvme_bytes_blake3,
                cand_stack: cand_nvme_stack_bytes,
                root_peak: root_peak_stack_bytes,
            });
            expected_peak_stack_opt = Some(root_peak_stack_bytes);
        } else {
            let (expected_canonical_ssa_blake3, expected_artifact_blake3) = match candidate_pin {
                CandidatePinPolicy::PinnedCandidate {
                    expected_canonical_ssa_blake3,
                    expected_artifact_blake3,
                } => (*expected_canonical_ssa_blake3, *expected_artifact_blake3),
                CandidatePinPolicy::BehavioralContractOnly => {
                    return Err(LoaderImageError::new(
                        E_PROFILE_BEHAVIORAL_ONLY_UNSUPPORTED,
                        format!(
                            "profile `{profile_name}` cannot admit `{entry_symbol}`: CandidatePinPolicy::BehavioralContractOnly is unsupported"
                        ),
                    ));
                }
            };
            if root_admitted.rx_range().len() != *expected_len
                || root_admitted.canonical_ssa_blake3() != expected_canonical_ssa_blake3
                || root_admitted.rx_range().range_blake3() != expected_artifact_blake3
            {
                return Err(LoaderImageError::new(
                    E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                    format!(
                        "root AdmittedEntry `{}` disagrees with compiled profile contract `{profile_name}`",
                        root_admitted.entry_symbol()
                    ),
                ));
            }
            expected_peak_stack_opt = None;
        }

        if root_admitted.entry_symbol() != entry_symbol.as_str()
            || root_admitted.entry_vaddr() != *entry_vaddr
            || root_admitted.proof_slot_vaddr() != Some(*entry_vaddr)
            || root_admitted.rx_range().vaddr() != *entry_vaddr
            || root_admitted.spec_id() != *expected_spec_id
            || root_admitted.contract_id() != *expected_contract_id
            || root_admitted.abi_id() != *expected_abi_id
            || root_admitted.source_observation_model() != required_source_observation_model.as_str()
            || root_admitted.target_observation_model() != required_target_observation_model.as_str()
            || root_admitted.composition_theorem_name() != required_composition_theorem.as_str()
            || root_admitted.assumptions() != required_assumptions.as_slice()
        {
            return Err(LoaderImageError::new(
                E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                format!(
                    "root AdmittedEntry `{}` disagrees with compiled profile contract `{profile_name}`",
                    root_admitted.entry_symbol()
                ),
            ));
        }

        if certified_graph.image_blake3() != image.image_blake3()
            || certified_graph.image_generation() != image.image_generation()
        {
            return Err(LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                "CertifiedRootGraph does not belong to this LoaderImage instance/generation",
            ));
        }
        if !certified_graph.is_import_catalog_verified() {
            return Err(LoaderImageError::new(
                E_PROFILE_GRAPH_CATALOG_UNVERIFIED,
                "CertifiedRootGraph MUST be minted via validate_with_import_catalog (legacy catalog-optional validate() is forbidden for composed admission)",
            ));
        }
        if !certified_graph.admit_receipt().admitted
            || certified_graph.root_entry_vaddr() != *entry_vaddr
            || *certified_graph.root_linked_range() != *root_admitted.rx_range()
            || certified_graph.nonroot_rx_ranges().len() != expected_child_count
            || certified_graph.node_count() != expected_child_count.saturating_add(1)
            || expected_peak_stack_opt.is_some_and(|peak| {
                certified_graph.root_peak_stack_bytes() != peak
                    || certified_graph.root_peak_stack_bytes()
                        > COMPOSED_NVME_PARAMETRIC_ROOT_MAX_STACK_BYTES as u64
            })
        {
            return Err(LoaderImageError::new(
                E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                format!(
                    "CertifiedRootGraph (admitted={}, root_va=0x{:x}, children={}, nodes={}, peak_stack={}) disagrees with composed contract",
                    certified_graph.admit_receipt().admitted,
                    certified_graph.root_entry_vaddr(),
                    certified_graph.nonroot_rx_ranges().len(),
                    certified_graph.node_count(),
                    certified_graph.root_peak_stack_bytes(),
                ),
            ));
        }

        if bridge_receipt.image_blake3() != image.image_blake3()
            || bridge_receipt.image_generation() != image.image_generation()
        {
            return Err(LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                format!(
                    "ComposedNvmeBridgeReceipt (generation={}) does not belong to this LoaderImage (generation={})",
                    bridge_receipt.image_generation(),
                    image.image_generation(),
                ),
            ));
        }
        if bridge_receipt.elf_e_entry() != expected_boot_entry_vaddr
            || bridge_receipt.derived_cr3_pml4_vaddr() != expected_pml4_vaddr
            || bridge_receipt.os_step_vaddr() != *entry_vaddr
            || !bridge_receipt.boot_mmio_mapper_audited()
            || !bridge_receipt.boot_region_unreachable_from_runtime()
            || bridge_receipt.bridge_to_nonroot_subsystem_edges() != 0
            || bridge_receipt.verified_submit_tx_count() != 1
            || bridge_receipt.verified_poll_tx_count() != 1
            || bridge_receipt.proven_body_bytes() != certified_graph.proven_body_union_bytes()
        {
            return Err(LoaderImageError::new(
                E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                format!(
                    "ComposedNvmeBridgeReceipt (e_entry=0x{:x}, cr3=0x{:x}, os_step=0x{:x}, nonroot_edges={}, submit_tx={}, poll_tx={}, proven_body={}) disagrees with composed contract/graph",
                    bridge_receipt.elf_e_entry(),
                    bridge_receipt.derived_cr3_pml4_vaddr(),
                    bridge_receipt.os_step_vaddr(),
                    bridge_receipt.bridge_to_nonroot_subsystem_edges(),
                    bridge_receipt.verified_submit_tx_count(),
                    bridge_receipt.verified_poll_tx_count(),
                    bridge_receipt.proven_body_bytes(),
                ),
            ));
        }

        let coverage = image.compute_rx_coverage(certified_graph.proven_body_ranges())?;
        if coverage.admitted_rx_union_bytes != certified_graph.proven_body_union_bytes()
            || coverage.total_exec_rx_bytes != bridge_receipt.total_exec_mapped_bytes()
            || coverage.unverified_rx_bytes != bridge_receipt.unverified_rx_bytes()
        {
            return Err(LoaderImageError::new(
                E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                format!(
                    "authoritative RX coverage (total={}, proven={}, unverified={}) disagrees with graph ({}) / bridge ({}, {})",
                    coverage.total_exec_rx_bytes,
                    coverage.admitted_rx_union_bytes,
                    coverage.unverified_rx_bytes,
                    certified_graph.proven_body_union_bytes(),
                    bridge_receipt.total_exec_mapped_bytes(),
                    bridge_receipt.unverified_rx_bytes(),
                ),
            ));
        }
        if coverage.unverified_rx_bytes > max_unverified_rx_bytes {
            return Err(LoaderImageError::new(
                E_PROFILE_UNVERIFIED_RX_CEILING_EXCEEDED,
                format!(
                    "profile `{profile_name}` uncovered RX bytes ({}) exceed frozen ceiling ({max_unverified_rx_bytes})",
                    coverage.unverified_rx_bytes,
                ),
            ));
        }

        if ratchet_verdict.candidate_image_blake3() != image.image_blake3()
            || ratchet_verdict.image_generation() != image.image_generation()
        {
            return Err(LoaderImageError::new(
                E_LOADER_IMAGE_MISMATCH,
                format!(
                    "RatchetVerdict (generation={}) does not belong to this LoaderImage (generation={})",
                    ratchet_verdict.image_generation(),
                    image.image_generation(),
                ),
            ));
        }
        if ratchet_verdict.profile_id() != profile_name
            || ratchet_verdict.candidate_witness_blake3() != bridge_receipt.receipt_blake3()
            || ratchet_verdict.bridge_to_nonroot_subsystem_edges() != 0
            || ratchet_verdict.total_exec_mapped_bytes() != coverage.total_exec_rx_bytes
            || ratchet_verdict.proven_body_bytes() != coverage.admitted_rx_union_bytes
            || ratchet_verdict.unverified_rx_bytes() != coverage.unverified_rx_bytes
            || ratchet_verdict.frozen_ceiling() > max_unverified_rx_bytes
            || !ratchet_verdict.strict_reduction_satisfied()
        {
            return Err(LoaderImageError::new(
                E_PROFILE_COMPOSED_WITNESS_MISMATCH,
                format!(
                    "RatchetVerdict (profile=`{}`, unverified={}, ceiling={}, strict_reduction={}) disagrees with composed admission contract",
                    ratchet_verdict.profile_id(),
                    ratchet_verdict.unverified_rx_bytes(),
                    ratchet_verdict.frozen_ceiling(),
                    ratchet_verdict.strict_reduction_satisfied(),
                ),
            ));
        }

        let graph_blake3 = certified_graph.graph_blake3();
        let bridge_blake3 = bridge_receipt.receipt_blake3();
        let ratchet_blake3 = ratchet_verdict.verdict_blake3();
        let approval_blake3 = dossier_approval.approval_blake3();

        let mut h = blake3::Hasher::new();
        h.update(ADMITTED_OS_IMAGE_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(if parametric_digest_extra.is_some() {
            b"composed-nvme-parametric-pvh/v1\0" as &[u8]
        } else {
            b"composed-nvme-pvh/v1\0" as &[u8]
        });
        update_len_prefixed_str(&mut h, profile_name);
        h.update(&image.image_blake3());
        h.update(&image.image_generation().to_le_bytes());
        h.update(&expected_dossier_blake3);
        h.update(&approval_blake3);
        if let Some(ParametricDigestExtra {
            cand_ssa,
            cand_imp,
            cand_bytes,
            cand_stack,
            root_peak,
        }) = parametric_digest_extra
        {
            h.update(&cand_ssa);
            h.update(&cand_imp);
            h.update(&cand_bytes);
            h.update(&cand_stack.to_le_bytes());
            h.update(&root_peak.to_le_bytes());
        }
        h.update(&facts.boot_entry_vaddr.to_le_bytes());
        h.update(&facts.xen_phys32_entry.to_le_bytes());
        h.update(&facts.pml4_vaddr.to_le_bytes());
        h.update(&facts.guard_vaddr.to_le_bytes());
        h.update(&graph_blake3);
        h.update(&bridge_blake3);
        h.update(&ratchet_blake3);
        h.update(&coverage.total_exec_rx_bytes.to_le_bytes());
        h.update(&coverage.admitted_rx_union_bytes.to_le_bytes());
        h.update(&coverage.unverified_rx_bytes.to_le_bytes());
        h.update(&max_unverified_rx_bytes.to_le_bytes());
        update_admitted_entry_digest(&mut h, &root_admitted);
        let admitted_image_digest = *h.finalize().as_bytes();

        Ok(Self {
            profile_name: profile_name.to_string(),
            image_blake3: image.image_blake3(),
            image_generation: image.image_generation(),
            boot_audit,
            admitted_entries: vec![root_admitted],
            total_exec_rx_bytes: coverage.total_exec_rx_bytes,
            admitted_rx_union_bytes: coverage.admitted_rx_union_bytes,
            unverified_rx_bytes: coverage.unverified_rx_bytes,
            max_unverified_rx_bytes,
            frozen_dossier_blake3: expected_dossier_blake3,
            dossier_approval_blake3: approval_blake3,
            certified_root_graph_blake3: graph_blake3,
            composed_bridge_receipt_blake3: bridge_blake3,
            ratchet_verdict_blake3: ratchet_blake3,
            admitted_image_digest,
            _sealed: (),
        })
    }

    pub fn profile_name(&self) -> &str { &self.profile_name }
    pub fn image_blake3(&self) -> [u8; 32] { self.image_blake3 }
    pub fn image_generation(&self) -> u64 { self.image_generation }
    pub fn boot_audit(&self) -> &VerifiedR5BootAudit { &self.boot_audit }
    pub fn admitted_entries(&self) -> &[AdmittedEntry] { &self.admitted_entries }
    pub fn total_exec_rx_bytes(&self) -> u64 { self.total_exec_rx_bytes }
    pub fn admitted_rx_union_bytes(&self) -> u64 { self.admitted_rx_union_bytes }
    pub fn unverified_rx_bytes(&self) -> u64 { self.unverified_rx_bytes }
    pub fn max_unverified_rx_bytes(&self) -> u64 { self.max_unverified_rx_bytes }
    pub fn frozen_dossier_blake3(&self) -> [u8; 32] { self.frozen_dossier_blake3 }
    pub fn dossier_approval_blake3(&self) -> [u8; 32] { self.dossier_approval_blake3 }
    pub fn certified_root_graph_blake3(&self) -> [u8; 32] { self.certified_root_graph_blake3 }
    pub fn composed_bridge_receipt_blake3(&self) -> [u8; 32] { self.composed_bridge_receipt_blake3 }
    pub fn ratchet_verdict_blake3(&self) -> [u8; 32] { self.ratchet_verdict_blake3 }
    pub fn admitted_image_digest(&self) -> [u8; 32] { self.admitted_image_digest }
}
