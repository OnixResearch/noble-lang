#![forbid(unsafe_code)]
//! Comprehensive Step 3 Gate Suite (`crates/noble-pcc/tests/step3_evidence_admission.rs`).
//!
//! Exercises every Step 3B admission, resource-bound, adapter-soundness, witness-envelope,
//! proof-index, and consumer-owned `NobleNativeRefine` pilot-binding invariant end-to-end:
//! 1. Both Myers builds (regalloc + superopt) and a real writable-output kernel (`kv_slot_commit`)
//!    reach consumer-built pilot statements and proof-index rows under distinct `(artifact, claim)` keys.
//! 2. Model-only (`NobleRegionMachine`) evidence FAILS slot installation & callable-callee admission
//!    (`E_ADMISSION_MODEL_ONLY_NOT_ADMITTED`), while `X86_64NativeAdmitted` and bridged models PASS.
//! 3. `ResourceEvidence::NotEstablished` and placeholder `u64::MAX` CANNOT satisfy any admitted profile.
//! 4. Unit mismatches (`RegionFragments` vs `InclusiveNativeInstructions`) fail closed
//!    (`E_BOUND_UNIT_MISMATCH`); crossing bounds (`100 + 20n` vs `1000 + 2n`) report `IncomparableCrossing`.
//! 5. Bound overflow (`u64::MAX + 1`, `a * n + b`, `Mul`, `Affine2`, and JSON big-int/negative) -> `E_BOUND_OVERFLOW`.
//! 6. Displaced fragments, duplicate fragments, omitted undecodable gaps, extra executable bytes,
//!    differing loader-view ELF bytes, invalid jump targets, and tampered compiler source hints
//!    are EACH rejected with exact error codes (including Verus-backed ELF64 `PT_LOAD` binding).
//! 7. Unsafe adapters (zeroed stack, vacuous entry pre, unconstrained existential resource observer,
//!    and guarantee widening) are EACH rejected fail-closed.
//! 8. Versioned witness envelope round-trip + unsupported version/duplicate/unknown field rejection;
//!    proof index multi-build coexistence + deterministic summary counts.

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use noble_pcc::release::{
    build_consumer_pilot_statement,
    evidence::{
        repackage_evidence, verify_repackage_monotone, AdapterSoundnessMeta, AdmissionSlotBinding,
        AdmittedTargetModel, BridgeTransferredProperty, BridgedSourceModel, CallableCalleeWitness,
        CallerVisibleMemoryObligations, ConsumerAdmissionPolicy, ConsumerAuthorityToken,
        EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
        LeakagePolicyEvidence, LeakagePolicyKind, ProofScope, ProjectionChoice, PropertyProjection,
        PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
        SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef, TrustedBridgeRule,
        E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER, E_ADAPTER_VACUOUS_ENTRY_PRECONDITION,
        E_ADAPTER_WIDENED_GUARANTEE, E_ADAPTER_ZEROED_STACK_ASSUMPTION,
        E_ADMISSION_BOUNDED_DOMAIN_REJECTED, E_ADMISSION_BOUND_REQUIRED,
        E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED, E_ADMISSION_INCOMPLETE_FINAL_MEMORY,
        E_ADMISSION_LEAKAGE_POLICY_MISMATCH, E_ADMISSION_MISSING_LEAKAGE_POLICY,
        E_ADMISSION_MODEL_ONLY_NOT_ADMITTED, E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
        E_ADMISSION_STACK_BOUND_MODEL_MISMATCH, E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED,
        E_ADMISSION_UNTRUSTED_BRIDGE, E_EVIDENCE_STACK_BOUND_WRONG_UNIT,
        E_POLICY_CHECKER_DIGEST_REQUIRED, E_THEOREM_REF_INVALID,
    },
    pilot_binding::{
        ElfBindingMode, HintFragment, LocationHints, NssaSourceParserPort, ValidatedImageBinding,
        E_ELF_DYNAMIC_FORBIDDEN, E_ELF_NOT_ET_EXEC, E_ELF_PVH_PHYSICAL_INVALID,
        E_IMAGE_EXTRA_EXEC_BYTES, E_IMAGE_FRAGMENT_DISPLACED, E_IMAGE_FRAGMENT_DUPLICATE,
        E_IMAGE_INVALID_JUMP_TARGET, E_IMAGE_LOADER_BYTES_MISMATCH,
        E_IMAGE_UNDECLARED_BRANCH_TARGET, E_IMAGE_UNDECODABLE_GAP, E_IMAGE_UNDECODABLE_INSTRUCTION,
        E_PILOT_SOURCE_AUTHORITY_MISMATCH,
    },
    proof_index::{
        ClaimKind, ProofIndex, ProofIndexKey, ProofIndexSummary, E_PROOF_INDEX_CONFLICTING_ENTRY,
    },
    resource_bound::{
        compare_bounds, AccountingRule, BoundExpr, BoundOrder, InputDomain, InputParamRange,
        ProvenBound, ResourceEvidence, ResourceUnit, E_BOUND_ACCOUNTING_UNIT_MISMATCH,
        E_BOUND_DOMAIN_MISMATCH, E_BOUND_EMPTY_DOMAIN, E_BOUND_INVALID_DOMAIN,
        E_BOUND_OUT_OF_DOMAIN, E_BOUND_OVERFLOW, E_BOUND_PLACEHOLDER_FORBIDDEN,
        E_BOUND_UNDECLARED_VAR, E_BOUND_UNIT_MISMATCH,
    },
    witness_envelope::{
        AllocationWitness, CalleeDependencyEntry, DependencyWitness, FragmentLayoutEntry,
        LayoutWitness, RewriteSite, RewriteWitness, SlotLocationKind, SlotWitnessEntry,
        WitnessEnvelopeV1, E_WITNESS_DUPLICATE_FIELD, E_WITNESS_MISSING_FIELD,
        E_WITNESS_UNKNOWN_FIELD, E_WITNESS_UNSUPPORTED_VERSION,
    },
    NobleSsaAstParser,
};
use noble_pcc_elf_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
    ET_EXEC, EV_CURRENT, PF_R, PF_X,
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn read_kernel_nssa(rel_path: &str) -> String {
    let full = repo_root().join(rel_path);
    fs::read_to_string(&full).unwrap_or_else(|e| panic!("failed reading {}: {e}", full.display()))
}

fn thm(module: &str, name: &str, tag: u8) -> TheoremRef {
    TheoremRef::new(module, name, [tag; 32]).expect("valid TheoremRef")
}

fn sound_adapter_meta() -> AdapterSoundnessMeta {
    AdapterSoundnessMeta {
        stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
        entry_precondition: EntryPreconditionWitness::Inhabited(thm(
            "NobleNativeRefineSound",
            "entry_pre_inhabited",
            0x10,
        )),
        resource_observer: ResourceObserverKind::ConcreteComputable,
    }
}

fn linear_domain(var: &str, max: Option<u64>) -> InputDomain {
    let mut params = BTreeMap::new();
    params.insert(var.to_string(), InputParamRange { min: 0, max });
    InputDomain::new(format!("dom_{var}"), params).expect("valid InputDomain")
}

fn myers_domain() -> InputDomain {
    let mut params = BTreeMap::new();
    params.insert(
        "m".to_string(),
        InputParamRange {
            min: 0,
            max: Some(1_073_741_823),
        },
    );
    params.insert(
        "n".to_string(),
        InputParamRange {
            min: 0,
            max: Some(1_073_741_823),
        },
    );
    InputDomain::new("byte_levenshtein_v1", params).expect("valid Myers domain")
}

fn native_insn_bound(model: ExecutionModel, coeff: u64, offset: u64, name: &str) -> ProvenBound {
    ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        linear_domain("n", Some(1_000_000)),
        BoundExpr::Linear {
            coeff,
            var: "n".to_string(),
            offset,
        },
        model,
        AccountingRule::InclusiveNativeInsnCount,
        name,
    )
    .expect("valid native insn bound")
}

fn stack_bound(model: ExecutionModel, bytes: u64, name: &str) -> ProvenBound {
    ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("static_frame", BTreeMap::new()).expect("valid empty domain"),
        BoundExpr::Const(bytes),
        model,
        AccountingRule::StaticPeakStackBytes,
        name,
    )
    .expect("valid stack bound")
}

fn full_caller_memory(model: ExecutionModel, frame_bytes: u64) -> CallerVisibleMemoryObligations {
    CallerVisibleMemoryObligations {
        output_bytes_match_source: PropertyStatus::Established(thm(
            "NobleNativeRefineSound",
            "output_bytes_match_source",
            0x21,
        )),
        preservation_outside_write_footprint: PropertyStatus::Established(thm(
            "NobleNativeRefineSound",
            "preservation_outside_write_footprint",
            0x22,
        )),
        private_frame_extent: PropertyStatus::Established(thm(
            "NobleNativeRefineSound",
            "private_frame_extent",
            0x23,
        )),
        stack_safety: PropertyStatus::Established(thm(
            "NobleNativeRefineSound",
            "stack_safety",
            0x24,
        )),
        return_slot_integrity: PropertyStatus::Established(thm(
            "NobleNativeRefineSound",
            "return_slot_integrity",
            0x25,
        )),
        region_frame_disjointness: PropertyStatus::Established(thm(
            "NobleNativeRefineSound",
            "region_frame_disjointness",
            0x26,
        )),
        stack_bound: PropertyStatus::Established(stack_bound(
            model,
            frame_bytes,
            "NobleNativeRefineSound.stack_bound",
        )),
    }
}

fn full_established_properties(
    model: ExecutionModel,
    spec_id: [u8; 32],
    exec_bound: ResourceEvidence,
    frame_bytes: u64,
    leakage: Option<LeakagePolicyEvidence>,
) -> EstablishedProperties {
    EstablishedProperties {
        return_value: PropertyStatus::Established(thm("NobleNativeRefineSound", "ret_eq", 0x31)),
        final_memory: full_caller_memory(model, frame_bytes),
        spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
            spec_id,
            behavioral_spec_ref: thm("NobleSpec", "behavioral_spec_eq", 0x32),
        }),
        termination: PropertyStatus::Established(thm("NobleNativeRefineSound", "term", 0x33)),
        execution_bound: exec_bound,
        access_safety: PropertyStatus::Established(thm("NobleNativeRefineSound", "access", 0x34)),
        abi_restoration: PropertyStatus::Established(thm("NobleNativeRefineSound", "abi", 0x35)),
        leakage,
    }
}

fn emit_valid_x86_64_block(len: usize, seed: u8) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    if len >= 4 {
        // add rax, imm8 (seed-distinct deterministic 4-byte x86-64 instruction)
        out.extend_from_slice(&[0x48, 0x83, 0xc0, seed]);
    }
    while out.len() + 3 <= len {
        // mov r8, r9 (3-byte x86-64 instruction)
        out.extend_from_slice(&[0x4d, 0x89, 0xc8]);
    }
    while out.len() + 2 <= len {
        // xor eax, eax (2-byte x86-64 instruction)
        out.extend_from_slice(&[0x31, 0xc0]);
    }
    while out.len() < len {
        // nop (1-byte x86-64 instruction)
        out.push(0x90);
    }
    out
}

fn build_deterministic_image(seed: u8, total_len: usize) -> (Vec<u8>, Vec<HintFragment>, u64) {
    assert!(total_len >= 16);
    let epi_len = 8usize;
    let body_len = total_len - epi_len;
    let mid = body_len / 2;
    let epi_off = body_len as u64;

    let frag0 = emit_valid_x86_64_block(mid, seed);
    let frag1 = emit_valid_x86_64_block(body_len - mid, seed.wrapping_add(1));
    // Valid 8-byte x86-64 epilogue: mov rax, rbx (3B) + add rax, imm8 (4B) + ret (1B)
    let frag2 = vec![0x48u8, 0x89, 0xd8, 0x48, 0x83, 0xc0, seed, 0xc3];
    let mut rx = Vec::with_capacity(total_len);
    rx.extend_from_slice(&frag0);
    rx.extend_from_slice(&frag1);
    rx.extend_from_slice(&frag2);
    assert_eq!(rx.len(), total_len);

    let frags = vec![
        HintFragment {
            offset: 0,
            len: mid as u64,
            bytes: frag0,
            jump_targets: vec![mid as u64, epi_off],
        },
        HintFragment {
            offset: mid as u64,
            len: (body_len - mid) as u64,
            bytes: frag1,
            jump_targets: vec![mid as u64, epi_off],
        },
        HintFragment {
            offset: epi_off,
            len: epi_len as u64,
            bytes: frag2,
            jump_targets: vec![],
        },
    ];
    (rx, frags, epi_off)
}

fn build_minimal_elf64_with_rx_slot(rx_bytes: &[u8], slot_vaddr: u64) -> Vec<u8> {
    let p_offset = 0x1000u64;
    let total_size = (p_offset as usize) + rx_bytes.len();
    let mut elf = vec![0u8; total_size];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
    elf[24..32].copy_from_slice(&slot_vaddr.to_le_bytes());
    elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    elf[56..58].copy_from_slice(&1u16.to_le_bytes());

    let ph = ELF64_EHDR_SIZE;
    let p_type: u32 = 1; // PT_LOAD
    let p_flags: u32 = PF_R | PF_X;
    let filesz = rx_bytes.len() as u64;
    elf[ph..ph + 4].copy_from_slice(&p_type.to_le_bytes());
    elf[ph + 4..ph + 8].copy_from_slice(&p_flags.to_le_bytes());
    elf[ph + 8..ph + 16].copy_from_slice(&p_offset.to_le_bytes());
    elf[ph + 16..ph + 24].copy_from_slice(&slot_vaddr.to_le_bytes());
    elf[ph + 24..ph + 32].copy_from_slice(&slot_vaddr.to_le_bytes());
    elf[ph + 32..ph + 40].copy_from_slice(&filesz.to_le_bytes());
    elf[ph + 40..ph + 48].copy_from_slice(&filesz.to_le_bytes());
    elf[ph + 48..ph + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    let start = p_offset as usize;
    elf[start..start + rx_bytes.len()].copy_from_slice(rx_bytes);
    elf
}

#[test]
fn gate1_both_myers_builds_and_writable_kernel_reach_pilot_statement_and_proof_index() {
    let myers_src = read_kernel_nssa("kernels/search/levenshtein.nssa");
    let kv_src = read_kernel_nssa("kernels/nssa2/kv_slot_commit.nssa");

    let myers_parsed = NobleSsaAstParser
        .parse_and_hash_nssa(&myers_src)
        .expect("consumer parses levenshtein.nssa");
    assert_eq!(myers_parsed.fn_name(), "noble_levenshtein");

    let kv_parsed = NobleSsaAstParser
        .parse_and_hash_nssa(&kv_src)
        .expect("consumer parses kv_slot_commit.nssa");
    assert_eq!(kv_parsed.fn_name(), "kv_slot_commit");

    let myers_spec_id = *blake3::hash(b"byte-levenshtein/v1").as_bytes();
    let kv_spec_id = *blake3::hash(b"kv-slot-commit/v1").as_bytes();
    let checker_digest = [0xC0u8; 32];

    // 1a. Regalloc Myers build (2,195 B, 176 B frame)
    let (reg_rx, reg_frags, reg_epi) = build_deterministic_image(0x41, 2195);
    let reg_hints = LocationHints {
        lowering: "regalloc".to_string(),
        claimed_fn_name: "noble_levenshtein".to_string(),
        claimed_ssa_blake3: myers_parsed.ssa_blake3(),
        claimed_text_blake3: *blake3::hash(&reg_rx).as_bytes(),
        claimed_text_bytes: reg_rx.len() as u64,
        epilogue_offset: reg_epi,
        frame_bytes: 176,
        fragments: reg_frags,
    };
    let reg_stmt = build_consumer_pilot_statement(
        &myers_src,
        &reg_hints,
        &reg_rx,
        reg_rx.len() as u64,
        Some(myers_spec_id),
    )
    .expect("regalloc Myers pilot statement");

    // 1b. Superopt Myers build (1,917 B, 160 B frame) sharing exact same parsed NSSA source!
    let (sup_rx, sup_frags, sup_epi) = build_deterministic_image(0x73, 1917);
    let sup_hints = LocationHints {
        lowering: "superopt".to_string(),
        claimed_fn_name: "noble_levenshtein".to_string(),
        claimed_ssa_blake3: myers_parsed.ssa_blake3(),
        claimed_text_blake3: *blake3::hash(&sup_rx).as_bytes(),
        claimed_text_bytes: sup_rx.len() as u64,
        epilogue_offset: sup_epi,
        frame_bytes: 160,
        fragments: sup_frags,
    };
    let sup_stmt = build_consumer_pilot_statement(
        &myers_src,
        &sup_hints,
        &sup_rx,
        sup_rx.len() as u64,
        Some(myers_spec_id),
    )
    .expect("superopt Myers pilot statement");

    assert_eq!(reg_stmt.ssa_blake3(), sup_stmt.ssa_blake3());
    assert_ne!(reg_stmt.artifact_blake3(), sup_stmt.artifact_blake3());
    assert_ne!(reg_stmt.statement_blake3(), sup_stmt.statement_blake3());

    // 1c. Writable-output kernel (`kv_slot_commit.nssa`, 128 B, 64 B frame)
    let (kv_rx, kv_frags, kv_epi) = build_deterministic_image(0xA5, 128);
    let kv_hints = LocationHints {
        lowering: "regalloc".to_string(),
        claimed_fn_name: "kv_slot_commit".to_string(),
        claimed_ssa_blake3: kv_parsed.ssa_blake3(),
        claimed_text_blake3: *blake3::hash(&kv_rx).as_bytes(),
        claimed_text_bytes: kv_rx.len() as u64,
        epilogue_offset: kv_epi,
        frame_bytes: 64,
        fragments: kv_frags,
    };
    let kv_stmt = build_consumer_pilot_statement(
        &kv_src,
        &kv_hints,
        &kv_rx,
        kv_rx.len() as u64,
        Some(kv_spec_id),
    )
    .expect("writable-output kv_slot_commit pilot statement");

    let bridge_thm = thm("NobleRegionBridge", "region_to_native_admitted", 0x99);
    let bridge_rule = TrustedBridgeRule::full_transfer(
        BridgedSourceModel::NobleRegionMachine,
        AdmittedTargetModel::X86_64NativeAdmitted,
        bridge_thm.statement_blake3(),
    )
    .expect("trusted bridge rule");
    let policy = ConsumerAdmissionPolicy::strict(checker_digest)
        .expect("strict policy")
        .with_trusted_bridge(bridge_rule);
    let bridged_model = ExecutionModel::BridgedToAdmitted {
        source_model: BridgedSourceModel::NobleRegionMachine,
        target_model: AdmittedTargetModel::X86_64NativeAdmitted,
        bridge_theorem: bridge_thm,
    };

    let reg_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        myers_domain(),
        BoundExpr::Affine2 {
            coeff_a: 64,
            var_a: "m".to_string(),
            coeff_b: 48,
            var_b: "n".to_string(),
            offset: 256,
        },
        bridged_model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "NobleRegMyersComplete.native_insns_bound",
    )
    .expect("regalloc Myers bound");
    let sup_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        myers_domain(),
        BoundExpr::Affine2 {
            coeff_a: 56,
            var_a: "m".to_string(),
            coeff_b: 40,
            var_b: "n".to_string(),
            offset: 224,
        },
        bridged_model.clone(),
        AccountingRule::InclusiveNativeInsnCount,
        "NobleSupMyersComplete.native_insns_bound",
    )
    .expect("superopt Myers bound");
    let kv_bound = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        InputDomain::new("kv_slot_commit_const", BTreeMap::new()).expect("kv domain"),
        BoundExpr::Const(42),
        ExecutionModel::X86_64NativeAdmitted,
        AccountingRule::InclusiveNativeInsnCount,
        "NobleKvSlotCommitComplete.native_insns_bound",
    )
    .expect("kv bound");

    let reg_ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: reg_stmt.fn_name().to_string(),
            artifact_blake3: reg_stmt.artifact_blake3(),
            source_ssa_blake3: reg_stmt.ssa_blake3(),
            spec_id: reg_stmt.spec_id(),
            checker_digest,
            statement_authority: reg_stmt.authority_token(),
        },
        bridged_model.clone(),
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        full_established_properties(
            bridged_model.clone(),
            myers_spec_id,
            ResourceEvidence::proven(reg_bound),
            176,
            None,
        ),
    )
    .expect("reg Myers evidence");

    let sup_ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: sup_stmt.fn_name().to_string(),
            artifact_blake3: sup_stmt.artifact_blake3(),
            source_ssa_blake3: sup_stmt.ssa_blake3(),
            spec_id: sup_stmt.spec_id(),
            checker_digest,
            statement_authority: sup_stmt.authority_token(),
        },
        bridged_model.clone(),
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        full_established_properties(
            bridged_model,
            myers_spec_id,
            ResourceEvidence::proven(sup_bound),
            160,
            None,
        ),
    )
    .expect("sup Myers evidence");

    let kv_ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: kv_stmt.fn_name().to_string(),
            artifact_blake3: kv_stmt.artifact_blake3(),
            source_ssa_blake3: kv_stmt.ssa_blake3(),
            spec_id: kv_stmt.spec_id(),
            checker_digest,
            statement_authority: kv_stmt.authority_token(),
        },
        ExecutionModel::X86_64NativeAdmitted,
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        full_established_properties(
            ExecutionModel::X86_64NativeAdmitted,
            kv_spec_id,
            ResourceEvidence::proven(kv_bound),
            64,
            None,
        ),
    )
    .expect("kv_slot_commit evidence");

    let reg_cap = policy
        .authorize(&reg_ev, ReleaseProfile::SpecVerified)
        .expect("reg Myers authorized");
    let sup_cap = policy
        .authorize(&sup_ev, ReleaseProfile::SpecVerified)
        .expect("sup Myers authorized");
    let kv_cap = policy
        .authorize(&kv_ev, ReleaseProfile::CallableCallee)
        .expect("kv_slot_commit authorized for CallableCallee");

    let kv_slot = AdmissionSlotBinding::from_capability(&kv_cap).expect("kv slot binding");
    let kv_callee = CallableCalleeWitness::from_capability(&kv_cap).expect("kv callee witness");
    assert_eq!(kv_slot.identities().artifact_blake3, kv_stmt.artifact_blake3());
    assert_eq!(
        kv_callee.identities().artifact_blake3,
        kv_stmt.artifact_blake3()
    );

    let mut index = ProofIndex::new();
    let k_reg = index
        .record_admitted("regalloc", &reg_cap, reg_stmt.statement_blake3())
        .expect("record reg Myers");
    let k_sup = index
        .record_admitted("superopt", &sup_cap, sup_stmt.statement_blake3())
        .expect("record sup Myers");
    let k_kv = index
        .record_admitted("regalloc", &kv_cap, kv_stmt.statement_blake3())
        .expect("record kv_slot_commit");

    assert_ne!(k_reg, k_sup);
    assert_ne!(k_reg, k_kv);
    assert_ne!(k_sup, k_kv);

    let myers_rows = index.entries_for_kernel("noble_levenshtein");
    assert_eq!(myers_rows.len(), 2);
    assert_eq!(
        index.summary(),
        ProofIndexSummary {
            total_entries: 3,
            compilation_verified: 0,
            spec_verified: 2,
            callable_callee: 1,
            secret_handling: 0,
            research_only: 0,
            proven_bound_count: 3,
        }
    );
}

#[test]
fn gate2_model_only_rejected_while_admitted_and_bridged_pass_and_missing_fields_never_weaken() {
    let spec_id = [0x5Au8; 32];
    let checker = [0x33u8; 32];
    let mut policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    policy.required_pinned_spec_id = Some(spec_id);
    policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeControlAndAddress);
    let auth = policy
        .mint_verified_authority([0x88u8; 32])
        .expect("minted consumer authority");
    let ids = EvidenceIdentities {
        kernel_name: "noble_levenshtein".to_string(),
        artifact_blake3: [0x11u8; 32],
        source_ssa_blake3: [0x22u8; 32],
        spec_id: Some(spec_id),
        checker_digest: checker,
        statement_authority: auth,
    };

    // Model-only NobleRegionMachine with valid hashes & proven bound CANNOT be admitted under any profile!
    let model_only_bound = native_insn_bound(
        ExecutionModel::NobleRegionMachine,
        16,
        32,
        "NobleRegion.bound",
    );
    let model_only_ev = ResearchEvidence::new(
        ids.clone(),
        ExecutionModel::NobleRegionMachine,
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        full_established_properties(
            ExecutionModel::NobleRegionMachine,
            spec_id,
            ResourceEvidence::proven(model_only_bound),
            176,
            Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("NobleCt", "ct_ok", 0x41),
            }),
        ),
    )
    .expect("valid research-only evidence");

    for profile in [
        ReleaseProfile::CompilationVerified,
        ReleaseProfile::SpecVerified,
        ReleaseProfile::CallableCallee,
        ReleaseProfile::SecretHandlingExecution,
    ] {
        let err = policy
            .authorize(&model_only_ev, profile)
            .expect_err("model-only must fail closed");
        assert_eq!(err.code, E_ADMISSION_MODEL_ONLY_NOT_ADMITTED);
    }

    // Fully qualified X86_64NativeAdmitted counterpart PASSES slot installation & callable-callee!
    let admitted_model = ExecutionModel::X86_64NativeAdmitted;
    let admitted_bound =
        native_insn_bound(admitted_model.clone(), 16, 32, "NobleNative.admitted_bound");
    let full_props = full_established_properties(
        admitted_model.clone(),
        spec_id,
        ResourceEvidence::proven(admitted_bound),
        176,
        Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: thm("NobleCt", "ct_ok", 0x41),
        }),
    );
    let admitted_ev = ResearchEvidence::new(
        ids.clone(),
        admitted_model.clone(),
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        full_props.clone(),
    )
    .expect("valid admitted evidence");

    // CompilationVerified capability cannot construct CallableCalleeWitness!
    let comp_cap = policy
        .authorize(&admitted_ev, ReleaseProfile::CompilationVerified)
        .expect("CompilationVerified succeeds");
    let weak_err = CallableCalleeWitness::from_capability(&comp_cap)
        .expect_err("CompilationVerified must not construct CallableCalleeWitness");
    assert_eq!(weak_err.code, E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE);

    // Full SecretHandlingExecution capability succeeds for BOTH slot binding & callable-callee witness!
    let secret_cap = policy
        .authorize(&admitted_ev, ReleaseProfile::SecretHandlingExecution)
        .expect("SecretHandlingExecution succeeds");
    let slot = AdmissionSlotBinding::from_capability(&secret_cap).expect("slot binding");
    let callee = CallableCalleeWitness::from_capability(&secret_cap).expect("callee witness");
    assert_eq!(slot.profile(), ReleaseProfile::SecretHandlingExecution);
    assert_eq!(slot.identities(), admitted_ev.identities());
    assert_eq!(slot.execution_model(), admitted_ev.execution_model());
    assert_eq!(slot.proof_scope(), admitted_ev.proof_scope());
    assert_eq!(slot.properties(), admitted_ev.properties());
    assert_eq!(callee.capability_blake3(), secret_cap.capability_blake3());

    // Dropping ANY SINGLE ONE of the 7 caller-visible final-memory obligations fails CallableCallee!
    for drop_idx in 0..7usize {
        let mut p = full_props.clone();
        match drop_idx {
            0 => p.final_memory.output_bytes_match_source = PropertyStatus::NotEstablished,
            1 => {
                p.final_memory.preservation_outside_write_footprint =
                    PropertyStatus::NotEstablished
            }
            2 => p.final_memory.private_frame_extent = PropertyStatus::NotEstablished,
            3 => p.final_memory.stack_safety = PropertyStatus::NotEstablished,
            4 => p.final_memory.return_slot_integrity = PropertyStatus::NotEstablished,
            5 => p.final_memory.region_frame_disjointness = PropertyStatus::NotEstablished,
            _ => p.final_memory.stack_bound = PropertyStatus::NotEstablished,
        }
        let partial_ev = ResearchEvidence::new(
            ids.clone(),
            admitted_model.clone(),
            ProofScope::UnboundedSymbolic,
            sound_adapter_meta(),
            p,
        )
        .expect("partial research evidence valid");
        let err = policy
            .authorize(&partial_ev, ReleaseProfile::CallableCallee)
            .expect_err("incomplete final_memory must fail CallableCallee");
        assert_eq!(err.code, E_ADMISSION_INCOMPLETE_FINAL_MEMORY);
    }

    // Leakage policy missing or mismatched fails SecretHandlingExecution!
    let mut no_leak = full_props.clone();
    no_leak.leakage = None;
    let no_leak_ev = ResearchEvidence::new(
        ids.clone(),
        admitted_model.clone(),
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        no_leak,
    )
    .expect("no-leak evidence");
    assert_eq!(
        policy
            .authorize(&no_leak_ev, ReleaseProfile::SecretHandlingExecution)
            .expect_err("missing leakage")
            .code,
        E_ADMISSION_MISSING_LEAKAGE_POLICY
    );

    let mut wrong_leak = full_props;
    wrong_leak.leakage = Some(LeakagePolicyEvidence {
        policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
        theorem_ref: thm("NobleCt", "fence_only", 0x42),
    });
    let wrong_leak_ev = ResearchEvidence::new(
        ids,
        admitted_model,
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        wrong_leak,
    )
    .expect("wrong-leak evidence");
    assert_eq!(
        policy
            .authorize(&wrong_leak_ev, ReleaseProfile::SecretHandlingExecution)
            .expect_err("mismatched leakage")
            .code,
        E_ADMISSION_LEAKAGE_POLICY_MISMATCH
    );
}

#[test]
fn gate3_unknown_resource_and_placeholder_u64_max_cannot_satisfy_any_admitted_profile() {
    let spec_id = [0x66u8; 32];
    let checker = [0x99u8; 32];
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let auth = policy
        .mint_verified_authority([0xAAu8; 32])
        .expect("minted consumer authority");
    let ids = EvidenceIdentities {
        kernel_name: "kv_slot_commit".to_string(),
        artifact_blake3: [0x77u8; 32],
        source_ssa_blake3: [0x88u8; 32],
        spec_id: Some(spec_id),
        checker_digest: checker,
        statement_authority: auth,
    };

    let unbound_ev = ResearchEvidence::new(
        ids.clone(),
        ExecutionModel::X86_64NativeAdmitted,
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        full_established_properties(
            ExecutionModel::X86_64NativeAdmitted,
            spec_id,
            ResourceEvidence::NotEstablished,
            64,
            Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("NobleCt", "ct", 0x12),
            }),
        ),
    )
    .expect("unbound evidence allowed only as ResearchEvidence");

    for profile in [
        ReleaseProfile::CompilationVerified,
        ReleaseProfile::SpecVerified,
        ReleaseProfile::CallableCallee,
        ReleaseProfile::SecretHandlingExecution,
    ] {
        let err = policy
            .authorize(&unbound_ev, profile)
            .expect_err("NotEstablished bound must fail admission on every profile");
        assert_eq!(err.code, E_ADMISSION_BOUND_REQUIRED);
    }

    // Placeholder u64::MAX rejected in EVERY BoundExpr variant and InputParamRange!
    let placeholder_exprs = [
        BoundExpr::Const(u64::MAX),
        BoundExpr::Linear {
            coeff: u64::MAX,
            var: "n".to_string(),
            offset: 1,
        },
        BoundExpr::Linear {
            coeff: 2,
            var: "n".to_string(),
            offset: u64::MAX,
        },
        BoundExpr::Affine2 {
            coeff_a: 1,
            var_a: "m".to_string(),
            coeff_b: 1,
            var_b: "n".to_string(),
            offset: u64::MAX,
        },
        BoundExpr::Add(
            Box::new(BoundExpr::Const(1)),
            Box::new(BoundExpr::Const(u64::MAX)),
        ),
        BoundExpr::Sum(vec![BoundExpr::Const(5), BoundExpr::Const(u64::MAX)]),
        BoundExpr::Mul(
            Box::new(BoundExpr::Const(2)),
            Box::new(BoundExpr::Const(u64::MAX)),
        ),
        BoundExpr::Max(
            Box::new(BoundExpr::Const(10)),
            Box::new(BoundExpr::Const(u64::MAX)),
        ),
    ];
    for expr in placeholder_exprs {
        let err = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            linear_domain("n", Some(1000)),
            expr,
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.placeholder_attempt",
        )
        .expect_err("u64::MAX sentinel must fail closed");
        assert_eq!(err.code, E_BOUND_PLACEHOLDER_FORBIDDEN);
    }

    // Unit vs AccountingRule mismatch rejected!
    let mismatch_err = ProvenBound::new(
        ResourceUnit::RegionFragments,
        linear_domain("n", Some(100)),
        BoundExpr::Const(10),
        ExecutionModel::X86_64NativeAdmitted,
        AccountingRule::InclusiveNativeInsnCount,
        "Noble.rule_mismatch",
    )
    .expect_err("rule/unit mismatch must fail");
    assert_eq!(mismatch_err.code, E_BOUND_ACCOUNTING_UNIT_MISMATCH);

    // Wrong unit on final_memory.stack_bound rejected!
    let mut bad_stack_props = full_established_properties(
        ExecutionModel::X86_64NativeAdmitted,
        spec_id,
        ResourceEvidence::proven(native_insn_bound(
            ExecutionModel::X86_64NativeAdmitted,
            4,
            8,
            "Noble.ok",
        )),
        64,
        None,
    );
    bad_stack_props.final_memory.stack_bound = PropertyStatus::Established(native_insn_bound(
        ExecutionModel::X86_64NativeAdmitted,
        1,
        16,
        "Noble.not_stack_bytes",
    ));
    let wrong_unit_err = ResearchEvidence::new(
        ids,
        ExecutionModel::X86_64NativeAdmitted,
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        bad_stack_props,
    )
    .expect_err("non-StackBytes stack_bound must fail");
    assert_eq!(wrong_unit_err.code, E_EVIDENCE_STACK_BOUND_WRONG_UNIT);
}

#[test]
fn gate4_and_gate5_unit_safety_crossing_bounds_and_checked_overflow() {
    let b_fast_small = native_insn_bound(ExecutionModel::X86_64NativeAdmitted, 20, 100, "b1");
    let b_fast_large = native_insn_bound(ExecutionModel::X86_64NativeAdmitted, 2, 1000, "b2");
    let b_tight = native_insn_bound(ExecutionModel::X86_64NativeAdmitted, 1, 50, "b3");

    let b_frags = ProvenBound::new(
        ResourceUnit::RegionFragments,
        linear_domain("n", Some(1_000_000)),
        BoundExpr::Linear {
            coeff: 2,
            var: "n".to_string(),
            offset: 10,
        },
        ExecutionModel::NobleRegionMachine,
        AccountingRule::RegionFragmentExecutions,
        "frags",
    )
    .expect("fragment bound");

    let points = vec![
        BTreeMap::from([("n".to_string(), 0u64)]),
        BTreeMap::from([("n".to_string(), 10u64)]),
        BTreeMap::from([("n".to_string(), 50u64)]),
        BTreeMap::from([("n".to_string(), 100u64)]),
    ];

    // Unit mismatch fails closed
    assert_eq!(
        compare_bounds(&b_fast_small, &b_frags, &points)
            .expect_err("mixed units")
            .code,
        E_BOUND_UNIT_MISMATCH
    );
    // Empty domain fails closed
    assert_eq!(
        compare_bounds(&b_fast_small, &b_fast_large, &[])
            .expect_err("empty domain")
            .code,
        E_BOUND_EMPTY_DOMAIN
    );
    // Out-of-domain point fails closed
    let oob_pts = vec![BTreeMap::from([("n".to_string(), 2_000_000u64)])];
    assert_eq!(
        compare_bounds(&b_fast_small, &b_fast_large, &oob_pts)
            .expect_err("oob point")
            .code,
        E_BOUND_OUT_OF_DOMAIN
    );

    // Crossing bounds 100 + 20n vs 1000 + 2n cross at n = 50 -> IncomparableCrossing
    match compare_bounds(&b_fast_small, &b_fast_large, &points).expect("same unit compare") {
        BoundOrder::IncomparableCrossing {
            lhs_smaller_at,
            rhs_smaller_at,
            lhs_at_first,
            rhs_at_first,
            lhs_at_second,
            rhs_at_second,
        } => {
            assert_eq!(lhs_smaller_at.get("n"), Some(&0));
            assert_eq!(rhs_smaller_at.get("n"), Some(&100));
            assert_eq!((lhs_at_first, rhs_at_first), (100, 1000));
            assert_eq!((lhs_at_second, rhs_at_second), (2100, 1200));
        }
        other => panic!("expected IncomparableCrossing, got {other:?}"),
    }

    assert_eq!(
        compare_bounds(&b_tight, &b_fast_small, &points).expect("tighter"),
        BoundOrder::LhsStrictlyTighter
    );
    assert_eq!(
        compare_bounds(&b_fast_small, &b_tight, &points).expect("looser"),
        BoundOrder::RhsStrictlyTighter
    );
    assert_eq!(
        compare_bounds(&b_tight, &b_tight, &points).expect("equal"),
        BoundOrder::EqualOnDomain
    );

    // Gate 5: Exact checked overflow on evaluation & strict JSON deserialization
    let env_large = BTreeMap::from([
        ("n".to_string(), u64::MAX / 2),
        ("m".to_string(), u64::MAX / 2),
    ]);
    assert_eq!(
        BoundExpr::Add(
            Box::new(BoundExpr::Const(u64::MAX - 1)),
            Box::new(BoundExpr::Const(2)),
        )
        .eval_u64(&env_large)
        .expect_err("u64::MAX+1 add overflow")
        .code,
        E_BOUND_OVERFLOW
    );
    assert_eq!(
        BoundExpr::Linear {
            coeff: 10,
            var: "n".to_string(),
            offset: 1,
        }
        .eval_u64(&env_large)
        .expect_err("a * n overflow")
        .code,
        E_BOUND_OVERFLOW
    );
    assert_eq!(
        BoundExpr::Mul(
            Box::new(BoundExpr::Const(1u64 << 40)),
            Box::new(BoundExpr::Const(1u64 << 40)),
        )
        .eval_u64(&env_large)
        .expect_err("mul overflow")
        .code,
        E_BOUND_OVERFLOW
    );
    assert_eq!(
        BoundExpr::Affine2 {
            coeff_a: 2,
            var_a: "m".to_string(),
            coeff_b: 2,
            var_b: "n".to_string(),
            offset: 10,
        }
        .eval_u64(&env_large)
        .expect_err("affine2 overflow")
        .code,
        E_BOUND_OVERFLOW
    );

    // Strict JSON u64 serialization round-trip (preserving exact u64::MAX - 1 without float loss)
    let large_exact = BoundExpr::Linear {
        coeff: 1,
        var: "n".to_string(),
        offset: u64::MAX - 1,
    };
    let json = large_exact.to_canonical_json();
    let parsed_back = BoundExpr::from_canonical_json(&json).expect("exact u64 round-trip");
    assert_eq!(parsed_back, large_exact);

    assert_eq!(
        BoundExpr::from_canonical_json(r#"{"op":"const","value":"18446744073709551616"}"#)
            .expect_err("u64::MAX+1 string overflow")
            .code,
        E_BOUND_OVERFLOW
    );
    assert_eq!(
        BoundExpr::from_canonical_json(r#"{"op":"const","value":-1}"#)
            .expect_err("negative bound overflow")
            .code,
        E_BOUND_OVERFLOW
    );
}

#[test]
fn gate6_image_binding_elf64_and_tampered_source_hints_rejected_with_exact_codes() {
    let myers_src = read_kernel_nssa("kernels/search/levenshtein.nssa");
    let parsed = NobleSsaAstParser
        .parse_and_hash_nssa(&myers_src)
        .expect("parse levenshtein");

    let (rx, frags, epi) = build_deterministic_image(0x37, 64);
    let slot_vaddr = 0x40_1000u64;
    let elf = build_minimal_elf64_with_rx_slot(&rx, slot_vaddr);

    // Positive ELF64 loader-view image binding via noble-pcc-elf-core
    let elf_binding =
        ValidatedImageBinding::check_from_elf64(&elf, slot_vaddr, rx.len() as u64, &frags, epi)
            .expect("valid ELF64 RX binding");
    assert_eq!(elf_binding.artifact_blake3(), *blake3::hash(&rx).as_bytes());

    // 1. Displaced fragments (out-of-order, overlapping, AND forward-shifted)
    let out_of_order = vec![frags[1].clone(), frags[0].clone(), frags[2].clone()];
    assert_eq!(
        ValidatedImageBinding::check(&rx, 64, &out_of_order, epi)
            .expect_err("out-of-order")
            .code,
        E_IMAGE_FRAGMENT_DISPLACED
    );
    let mut overlapping = frags.clone();
    overlapping[1].offset = frags[0].len - 2;
    overlapping[1].len += 2;
    overlapping[1].bytes = rx[overlapping[1].offset as usize
        ..(overlapping[1].offset + overlapping[1].len) as usize]
        .to_vec();
    assert_eq!(
        ValidatedImageBinding::check(&rx, 64, &overlapping, epi)
            .expect_err("overlapping")
            .code,
        E_IMAGE_FRAGMENT_DISPLACED
    );

    // 2. Duplicate fragment offsets
    let dup = vec![frags[0].clone(), frags[0].clone(), frags[2].clone()];
    assert_eq!(
        ValidatedImageBinding::check(&rx, 64, &dup, epi)
            .expect_err("duplicate offset")
            .code,
        E_IMAGE_FRAGMENT_DUPLICATE
    );

    // 3. Omitted undecodable bytes (interior gap AND trailing uncovered gap)
    let mut rx_interior_gap = frags[0].bytes.clone();
    rx_interior_gap.extend_from_slice(&[0x0f, 0x0b]); // omitted ud2 gap
    rx_interior_gap.extend_from_slice(&frags[1].bytes);
    rx_interior_gap.extend_from_slice(&frags[2].bytes);
    let gapped_frags = vec![
        frags[0].clone(),
        HintFragment {
            offset: frags[1].offset + 2,
            len: frags[1].len,
            bytes: frags[1].bytes.clone(),
            jump_targets: vec![epi + 2],
        },
        HintFragment {
            offset: frags[2].offset + 2,
            len: frags[2].len,
            bytes: frags[2].bytes.clone(),
            jump_targets: vec![],
        },
    ];
    assert_eq!(
        ValidatedImageBinding::check(
            &rx_interior_gap,
            rx_interior_gap.len() as u64,
            &gapped_frags,
            epi + 2
        )
        .expect_err("interior gap")
        .code,
        E_IMAGE_UNDECODABLE_GAP
    );

    let trailing_gap_frags = vec![frags[0].clone(), frags[1].clone()];
    assert_eq!(
        ValidatedImageBinding::check(&rx, 64, &trailing_gap_frags, frags[1].offset)
            .expect_err("trailing gap")
            .code,
        E_IMAGE_UNDECODABLE_GAP
    );

    // 4. Extra executable bytes outside claimed extent
    let mut rx_extra = rx.clone();
    rx_extra.extend_from_slice(&[0x90, 0x90, 0xc3]);
    assert_eq!(
        ValidatedImageBinding::check(&rx_extra, 64, &frags, epi)
            .expect_err("extra exec bytes")
            .code,
        E_IMAGE_EXTRA_EXEC_BYTES
    );

    // 5. Differing loader-view ELF bytes (1-byte flip in ELF PT_LOAD)
    let mut elf_tampered = elf;
    elf_tampered[0x1000 + 10] ^= 0x01;
    assert_eq!(
        ValidatedImageBinding::check_from_elf64(
            &elf_tampered,
            slot_vaddr,
            rx.len() as u64,
            &frags,
            epi
        )
        .expect_err("tampered ELF loader bytes")
        .code,
        E_IMAGE_LOADER_BYTES_MISMATCH
    );

    // 6. Invalid jump target & invalid epilogue offset
    let mut bad_jmp = frags.clone();
    bad_jmp[0].jump_targets = vec![frags[1].offset + 1]; // mid-fragment!
    assert_eq!(
        ValidatedImageBinding::check(&rx, 64, &bad_jmp, epi)
            .expect_err("invalid jump target")
            .code,
        E_IMAGE_INVALID_JUMP_TARGET
    );
    assert_eq!(
        ValidatedImageBinding::check(&rx, 64, &frags, epi + 1)
            .expect_err("invalid epilogue")
            .code,
        E_IMAGE_INVALID_JUMP_TARGET
    );

    // 7. Tampered compiler location-hint source hash AND tampered fn_name rejected!
    let mut tampered_hash = parsed.ssa_blake3();
    tampered_hash[0] ^= 0xFF;
    let bad_src_hints = LocationHints {
        lowering: "regalloc".to_string(),
        claimed_fn_name: "noble_levenshtein".to_string(),
        claimed_ssa_blake3: tampered_hash,
        claimed_text_blake3: *blake3::hash(&rx).as_bytes(),
        claimed_text_bytes: rx.len() as u64,
        epilogue_offset: epi,
        frame_bytes: 176,
        fragments: frags.clone(),
    };
    assert_eq!(
        build_consumer_pilot_statement(&myers_src, &bad_src_hints, &rx, rx.len() as u64, None)
            .expect_err("tampered hint ssa_blake3")
            .code,
        E_PILOT_SOURCE_AUTHORITY_MISMATCH
    );

    let bad_fn_hints = LocationHints {
        lowering: "regalloc".to_string(),
        claimed_fn_name: "forged_other_kernel".to_string(),
        claimed_ssa_blake3: parsed.ssa_blake3(),
        claimed_text_blake3: *blake3::hash(&rx).as_bytes(),
        claimed_text_bytes: rx.len() as u64,
        epilogue_offset: epi,
        frame_bytes: 176,
        fragments: frags,
    };
    assert_eq!(
        build_consumer_pilot_statement(&myers_src, &bad_fn_hints, &rx, rx.len() as u64, None)
            .expect_err("tampered hint fn_name")
            .code,
        E_PILOT_SOURCE_AUTHORITY_MISMATCH
    );
}

#[test]
fn gate7_unsafe_adapters_and_external_statement_authority_rejected() {
    let spec_id = [0xABu8; 32];
    let checker = [0x12u8; 32];
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let auth = policy
        .mint_verified_authority([0x34u8; 32])
        .expect("minted consumer authority");
    let ids = EvidenceIdentities {
        kernel_name: "kv_slot_commit".to_string(),
        artifact_blake3: [0xCDu8; 32],
        source_ssa_blake3: [0xEFu8; 32],
        spec_id: Some(spec_id),
        checker_digest: checker,
        statement_authority: auth,
    };
    let model = ExecutionModel::X86_64NativeAdmitted;
    let props = full_established_properties(
        model.clone(),
        spec_id,
        ResourceEvidence::proven(native_insn_bound(model.clone(), 8, 16, "Noble.b")),
        64,
        None,
    );
    let base_ev = ResearchEvidence::new(
        ids.clone(),
        model.clone(),
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        props.clone(),
    )
    .expect("valid base evidence");

    // 1. Zeroed stack assumption
    let mut zero_meta = sound_adapter_meta();
    zero_meta.stack_mem_initial = StackInitialStateAssumption::Zeroed;
    assert_eq!(
        repackage_evidence(&base_ev, &PropertyProjection::keep_all(), &zero_meta)
            .expect_err("zeroed stack adapter")
            .code,
        E_ADAPTER_ZEROED_STACK_ASSUMPTION
    );

    // 2. Vacuous entry precondition
    let mut vac_meta = sound_adapter_meta();
    vac_meta.entry_precondition = EntryPreconditionWitness::UnverifiedOrVacuous;
    assert_eq!(
        repackage_evidence(&base_ev, &PropertyProjection::keep_all(), &vac_meta)
            .expect_err("vacuous entry pre adapter")
            .code,
        E_ADAPTER_VACUOUS_ENTRY_PRECONDITION
    );

    // 3. Unconstrained existential resource observer
    let mut ex_meta = sound_adapter_meta();
    ex_meta.resource_observer = ResourceObserverKind::ExistentialPeakOrSteps;
    assert_eq!(
        repackage_evidence(&base_ev, &PropertyProjection::keep_all(), &ex_meta)
            .expect_err("existential resource observer adapter")
            .code,
        E_ADAPTER_UNCONSTRAINED_RESOURCE_OBSERVER
    );

    // 4. Adapter monotonicity: narrowing succeeds, widening fails closed!
    let mut narrow_proj = PropertyProjection::keep_all();
    narrow_proj.execution_bound = ProjectionChoice::Drop;
    narrow_proj.spec_agreement = ProjectionChoice::Drop;
    let narrowed = repackage_evidence(&base_ev, &narrow_proj, &sound_adapter_meta())
        .expect("monotone narrowing succeeds");
    assert_eq!(
        narrowed.properties().execution_bound,
        ResourceEvidence::NotEstablished
    );
    assert_eq!(
        narrowed.properties().spec_agreement,
        PropertyStatus::NotEstablished
    );
    assert_eq!(
        verify_repackage_monotone(narrowed.properties(), &props)
            .expect_err("widening must fail closed")
            .code,
        E_ADAPTER_WIDENED_GUARANTEE
    );

    // 5. External/non-consumer statement authority rejected on admission
    let mut ext_ids = ids;
    ext_ids.statement_authority = ConsumerAuthorityToken::untrusted_external();
    let ext_ev = ResearchEvidence::new(
        ext_ids,
        model,
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        props,
    )
    .expect("research evidence");
    assert_eq!(
        policy
            .authorize(&ext_ev, ReleaseProfile::CompilationVerified)
            .expect_err("untrusted external statement")
            .code,
        E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED
    );
}

#[test]
fn gate8_witness_envelope_versioning_and_proof_index_multi_build_coexistence() {
    // Part A: Versioned witness envelope round-trip + negative controls
    let env = WitnessEnvelopeV1::new(
        Some(AllocationWitness {
            frame_bytes: 176,
            saved_callee_regs: vec!["rbx".into(), "rbp".into(), "r12".into(), "r13".into()],
            slots: vec![
                SlotWitnessEntry {
                    slot: 0,
                    location: SlotLocationKind::Reg("rdi".into()),
                },
                SlotWitnessEntry {
                    slot: 8,
                    location: SlotLocationKind::Stack { rbp_offset: 16 },
                },
                SlotWitnessEntry {
                    slot: 9,
                    location: SlotLocationKind::Const(1073741823),
                },
                SlotWitnessEntry {
                    slot: 10,
                    location: SlotLocationKind::Folded,
                },
                SlotWitnessEntry {
                    slot: 11,
                    location: SlotLocationKind::Dead,
                },
            ],
        }),
        Some(RewriteWitness {
            pass_name: "myers_superopt".into(),
            rewritten_sites: vec![RewriteSite {
                offset: 120,
                original_len: 4,
                rewritten_len: 3,
                rule_id: "compact_shl_1".into(),
            }],
        }),
        Some(DependencyWitness {
            callees: vec![CalleeDependencyEntry {
                symbol: "kv_slot_commit".into(),
                artifact_blake3_hex: "11".repeat(32),
                call_offset: 64,
            }],
        }),
        Some(LayoutWitness {
            text_bytes: 1917,
            epilogue_offset: 1900,
            fragments: vec![
                FragmentLayoutEntry {
                    offset: 0,
                    len: 1900,
                    jump_targets: vec![1900],
                },
                FragmentLayoutEntry {
                    offset: 1900,
                    len: 17,
                    jump_targets: vec![],
                },
            ],
        }),
    );

    let canonical = env.to_canonical_json();
    let roundtrip = WitnessEnvelopeV1::from_strict_json(&canonical).expect("valid v1 round-trip");
    assert_eq!(roundtrip, env);
    assert_eq!(
        roundtrip.digest_blake3().expect("digest"),
        env.digest_blake3().expect("digest")
    );

    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(r#"{"schema":"noble-witness-envelope/v2"}"#)
            .expect_err("unsupported version")
            .code,
        E_WITNESS_UNSUPPORTED_VERSION
    );
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","layout":null,"layout":null}"#
        )
        .expect_err("duplicate field")
        .code,
        E_WITNESS_DUPLICATE_FIELD
    );
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(
            r#"{"schema":"noble-witness-envelope/v1","independent_kernel_verified":true}"#
        )
        .expect_err("unknown field")
        .code,
        E_WITNESS_UNKNOWN_FIELD
    );
    assert_eq!(
        WitnessEnvelopeV1::from_strict_json(r#"{"allocation":null}"#)
            .expect_err("missing schema")
            .code,
        E_WITNESS_MISSING_FIELD
    );

    // Part B: ProofIndex multi-build coexistence (scalar, regalloc, superopt, vector + research)
    let spec_id = [0x44u8; 32];
    let ssa_hash = [0x55u8; 32];
    let checker = [0x66u8; 32];
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let mut index = ProofIndex::new();

    let build_specs = [
        ("scalar", [0x01u8; 32], ReleaseProfile::CompilationVerified),
        ("regalloc", [0x02u8; 32], ReleaseProfile::SpecVerified),
        ("superopt", [0x03u8; 32], ReleaseProfile::CallableCallee),
        (
            "vector",
            [0x04u8; 32],
            ReleaseProfile::SecretHandlingExecution,
        ),
    ];

    for (variant, art_hash, profile) in build_specs {
        let model = ExecutionModel::X86_64NativeAdmitted;
        let stmt_hash = [art_hash[0].wrapping_add(0x80); 32];
        let auth = policy
            .mint_verified_authority(stmt_hash)
            .expect("minted consumer authority");
        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "noble_levenshtein".to_string(),
                artifact_blake3: art_hash,
                source_ssa_blake3: ssa_hash,
                spec_id: Some(spec_id),
                checker_digest: checker,
                statement_authority: auth,
            },
            model.clone(),
            ProofScope::UnboundedSymbolic,
            sound_adapter_meta(),
            full_established_properties(
                model.clone(),
                spec_id,
                ResourceEvidence::proven(native_insn_bound(model, 10, 20, "Noble.bound")),
                176,
                Some(LeakagePolicyEvidence {
                    policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                    theorem_ref: thm("NobleCt", "ct_ok", 0x91),
                }),
            ),
        )
        .expect("build evidence");
        let cap = policy.authorize(&ev, profile).expect("authorized");
        index
            .record_admitted(variant, &cap, stmt_hash)
            .expect("record admitted");
    }

    // Same kernel also carries a model-only ResearchOnly row without overwriting any admitted row!
    let research_auth = policy
        .mint_verified_authority([0xEEu8; 32])
        .expect("research auth");
    let research_ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "noble_levenshtein".to_string(),
            artifact_blake3: [0x02u8; 32], // same artifact as regalloc, distinct ClaimKind!
            source_ssa_blake3: ssa_hash,
            spec_id: Some(spec_id),
            checker_digest: checker,
            statement_authority: research_auth,
        },
        ExecutionModel::NobleRegionMachine,
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        full_established_properties(
            ExecutionModel::NobleRegionMachine,
            spec_id,
            ResourceEvidence::NotEstablished,
            176,
            None,
        ),
    )
    .expect("research evidence");
    let research_key = index
        .record_research("regalloc", &research_ev, [0xEEu8; 32])
        .expect("record research");
    assert_eq!(
        research_key,
        ProofIndexKey {
            artifact_blake3: [0x02u8; 32],
            claim_profile: ClaimKind::ResearchOnly,
            spec_id: Some(spec_id),
        }
    );

    // Conflicting overwrite on identical key rejected fail-closed!
    let conflict = index
        .record_research("regalloc", &research_ev, [0xFFu8; 32])
        .expect_err("conflicting statement_blake3 on same key must fail");
    assert_eq!(conflict.code, E_PROOF_INDEX_CONFLICTING_ENTRY);

    assert_eq!(index.entries_for_kernel("noble_levenshtein").len(), 5);
    assert_eq!(
        index.summary(),
        ProofIndexSummary {
            total_entries: 5,
            compilation_verified: 1,
            spec_verified: 1,
            callable_callee: 1,
            secret_handling: 1,
            research_only: 1,
            proven_bound_count: 4,
        }
    );
    let idx_json = index.to_canonical_json();
    assert!(idx_json.contains("\"schema\":\"noble-proof-index/v1\""));
    assert_eq!(index.digest_blake3(), index.digest_blake3());
}

#[test]
fn gate9_p0_p1_audit_poc_regressions_all_fail_closed() {
    let checker = [0xC1u8; 32];
    let spec_id = [0xD2u8; 32];
    let strict_policy = ConsumerAdmissionPolicy::strict(checker).expect("strict policy");
    let auth = strict_policy
        .mint_verified_authority([0xE3u8; 32])
        .expect("minted consumer authority");
    let ids = EvidenceIdentities {
        kernel_name: "poc_kernel".to_string(),
        artifact_blake3: [0x11u8; 32],
        source_ssa_blake3: [0x22u8; 32],
        spec_id: Some(spec_id),
        checker_digest: checker,
        statement_authority: auth,
    };

    // PoC 1: Fabricated zero-digest / bad-name TheoremRef + untrusted BridgedToAdmitted +
    // partial bridge missing required profile properties + zero policy checker digest.
    assert_eq!(
        TheoremRef::new("NobleFake", "forged_bridge", [0u8; 32])
            .expect_err("zero digest must fail")
            .code,
        E_THEOREM_REF_INVALID
    );
    assert_eq!(
        TheoremRef::new("Noble Fake", "bad_ws", [0x11u8; 32])
            .expect_err("whitespace module must fail")
            .code,
        E_THEOREM_REF_INVALID
    );
    assert_eq!(
        TheoremRef::new("NobleFake", "bad\x07ctrl", [0x11u8; 32])
            .expect_err("control char must fail")
            .code,
        E_THEOREM_REF_INVALID
    );
    assert_eq!(
        ConsumerAdmissionPolicy::strict([0u8; 32])
            .expect_err("zero checker digest must fail")
            .code,
        E_POLICY_CHECKER_DIGEST_REQUIRED
    );

    let forged_bridge = thm("ForgedMod", "fake_bridge", 0xFA);
    let bridged_model = ExecutionModel::BridgedToAdmitted {
        source_model: BridgedSourceModel::NobleRegionMachine,
        target_model: AdmittedTargetModel::X86_64NativeAdmitted,
        bridge_theorem: forged_bridge.clone(),
    };
    let bridged_ev = ResearchEvidence::new(
        ids.clone(),
        bridged_model.clone(),
        ProofScope::UnboundedSymbolic,
        sound_adapter_meta(),
        full_established_properties(
            bridged_model.clone(),
            spec_id,
            ResourceEvidence::proven(native_insn_bound(
                bridged_model.clone(),
                10,
                20,
                "Noble.bridged",
            )),
            128,
            Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("NobleCt", "ct_ok", 0xBB),
            }),
        ),
    )
    .expect("structural research evidence");
    for profile in [
        ReleaseProfile::CompilationVerified,
        ReleaseProfile::SpecVerified,
        ReleaseProfile::CallableCallee,
        ReleaseProfile::SecretHandlingExecution,
    ] {
        assert_eq!(
            strict_policy
                .authorize(&bridged_ev, profile)
                .expect_err("untrusted bridge must be rejected")
                .code,
            E_ADMISSION_UNTRUSTED_BRIDGE
        );
    }

    // Bridge registered without Leakage cannot admit SecretHandlingExecution!
    let mut no_leak_props = std::collections::BTreeSet::new();
    for p in BridgeTransferredProperty::required_for_profile(ReleaseProfile::CallableCallee) {
        no_leak_props.insert(*p);
    }
    let partial_bridge_pol = strict_policy.clone().with_trusted_bridge(
        TrustedBridgeRule::new(
            BridgedSourceModel::NobleRegionMachine,
            AdmittedTargetModel::X86_64NativeAdmitted,
            forged_bridge.statement_blake3(),
            no_leak_props,
        )
        .expect("partial bridge rule"),
    );
    assert!(partial_bridge_pol
        .authorize(&bridged_ev, ReleaseProfile::CallableCallee)
        .is_ok());
    assert_eq!(
        partial_bridge_pol
            .authorize(&bridged_ev, ReleaseProfile::SecretHandlingExecution)
            .expect_err("bridge without Leakage must fail SecretHandlingExecution")
            .code,
        E_ADMISSION_BRIDGE_PROPERTY_NOT_TRANSFERRED
    );

    // PoC 2: ProofScope::BoundedDomain rejected on ALL 4 release profiles by default!
    let native_ev_bounded = ResearchEvidence::new(
        ids.clone(),
        ExecutionModel::X86_64NativeAdmitted,
        ProofScope::BoundedDomain {
            max_input_measure: 256,
        },
        sound_adapter_meta(),
        full_established_properties(
            ExecutionModel::X86_64NativeAdmitted,
            spec_id,
            ResourceEvidence::proven(native_insn_bound(
                ExecutionModel::X86_64NativeAdmitted,
                10,
                20,
                "Noble.native",
            )),
            128,
            Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: thm("NobleCt", "ct_ok", 0xBC),
            }),
        ),
    )
    .expect("bounded research evidence");
    for profile in [
        ReleaseProfile::CompilationVerified,
        ReleaseProfile::SpecVerified,
        ReleaseProfile::CallableCallee,
        ReleaseProfile::SecretHandlingExecution,
    ] {
        assert_eq!(
            strict_policy
                .authorize(&native_ev_bounded, profile)
                .expect_err("BoundedDomain must fail on all release profiles by default")
                .code,
            E_ADMISSION_BOUNDED_DOMAIN_REJECTED
        );
    }

    // PoC 3: NobleRegionMachine stack_bound rejected on BOTH direct native and bridged models!
    let mut bad_stack_direct = full_established_properties(
        ExecutionModel::X86_64NativeAdmitted,
        spec_id,
        ResourceEvidence::proven(native_insn_bound(
            ExecutionModel::X86_64NativeAdmitted,
            10,
            20,
            "Noble.native",
        )),
        128,
        Some(LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: thm("NobleCt", "ct_ok", 0xBD),
        }),
    );
    bad_stack_direct.final_memory.stack_bound = PropertyStatus::Established(stack_bound(
        ExecutionModel::NobleRegionMachine,
        128,
        "NobleRegion.fake_stack",
    ));
    assert_eq!(
        ResearchEvidence::new(
            ids.clone(),
            ExecutionModel::X86_64NativeAdmitted,
            ProofScope::UnboundedSymbolic,
            sound_adapter_meta(),
            bad_stack_direct,
        )
        .expect_err("NobleRegionMachine stack_bound must fail on native model")
        .code,
        E_ADMISSION_STACK_BOUND_MODEL_MISMATCH
    );

    let mut bad_stack_bridged = full_established_properties(
        bridged_model.clone(),
        spec_id,
        ResourceEvidence::proven(native_insn_bound(
            bridged_model.clone(),
            10,
            20,
            "Noble.bridged",
        )),
        128,
        None,
    );
    bad_stack_bridged.final_memory.stack_bound = PropertyStatus::Established(stack_bound(
        ExecutionModel::NobleRegionMachine,
        128,
        "NobleRegion.fake_stack_bridged",
    ));
    assert_eq!(
        ResearchEvidence::new(
            ids,
            bridged_model,
            ProofScope::UnboundedSymbolic,
            sound_adapter_meta(),
            bad_stack_bridged,
        )
        .expect_err("NobleRegionMachine stack_bound must fail on bridged model")
        .code,
        E_ADMISSION_STACK_BOUND_MODEL_MISMATCH
    );

    // PoC 4: Invariant 8 — ET_DYN + PT_DYNAMIC + p_paddr != p_vaddr ELF rejected fail-closed!
    let (rx, frags, epi) = build_deterministic_image(0x51, 32);
    let slot_vaddr = 0x40_1000u64;
    let base_elf = build_minimal_elf64_with_rx_slot(&rx, slot_vaddr);
    assert!(
        ValidatedImageBinding::check_from_elf64(&base_elf, slot_vaddr, 32, &frags, epi).is_ok()
    );

    // 4a. Combined hostile ELF: ET_DYN + PT_DYNAMIC + p_paddr != p_vaddr
    let mut hostile_elf = base_elf.clone();
    hostile_elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    let ph0 = ELF64_EHDR_SIZE;
    hostile_elf[ph0 + 24..ph0 + 32].copy_from_slice(&(slot_vaddr + 0x2000).to_le_bytes());
    assert_eq!(
        ValidatedImageBinding::check_from_elf64(&hostile_elf, slot_vaddr, 32, &frags, epi)
            .expect_err("ET_DYN hostile ELF rejected in StaticPvhExec mode")
            .code,
        E_ELF_NOT_ET_EXEC
    );
    // Explicit DynamicSharedObject mode accepts ET_DYN when W^X PT_LOAD geometry is valid.
    assert!(ValidatedImageBinding::check_from_elf64_with_mode(
        &hostile_elf,
        slot_vaddr,
        32,
        &frags,
        epi,
        ElfBindingMode::DynamicSharedObject,
    )
    .is_ok());

    // 4b. ET_EXEC with p_paddr != p_vaddr rejected via validate_pvh_physical_placement!
    let mut bad_paddr_elf = base_elf.clone();
    bad_paddr_elf[ph0 + 24..ph0 + 32].copy_from_slice(&(slot_vaddr + 0x2000).to_le_bytes());
    assert_eq!(
        ValidatedImageBinding::check_from_elf64(&bad_paddr_elf, slot_vaddr, 32, &frags, epi)
            .expect_err("p_paddr != p_vaddr rejected")
            .code,
        E_ELF_PVH_PHYSICAL_INVALID
    );

    // 4c. ET_EXEC with PT_DYNAMIC program header rejected!
    let mut dyn_phdr_elf = base_elf.clone();
    dyn_phdr_elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2
    let ph1 = ELF64_EHDR_SIZE + usize::from(ELF64_PHENTSIZE);
    dyn_phdr_elf[ph1..ph1 + 4].copy_from_slice(&2u32.to_le_bytes()); // PT_DYNAMIC
    assert_eq!(
        ValidatedImageBinding::check_from_elf64(&dyn_phdr_elf, slot_vaddr, 32, &frags, epi)
            .expect_err("PT_DYNAMIC rejected in StaticPvhExec")
            .code,
        E_ELF_DYNAMIC_FORBIDDEN
    );

    // 4d. ET_EXEC with SHT_RELA relocation section header rejected!
    let mut rela_elf = base_elf;
    let sh_off = rela_elf.len() as u64;
    let mut shdr = [0u8; 64];
    shdr[4..8].copy_from_slice(&4u32.to_le_bytes()); // SHT_RELA
    rela_elf.extend_from_slice(&shdr);
    rela_elf[40..48].copy_from_slice(&sh_off.to_le_bytes()); // e_shoff
    rela_elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    rela_elf[60..62].copy_from_slice(&1u16.to_le_bytes()); // e_shnum
    assert_eq!(
        ValidatedImageBinding::check_from_elf64(&rela_elf, slot_vaddr, 32, &frags, epi)
            .expect_err("SHT_RELA rejected in StaticPvhExec")
            .code,
        E_ELF_DYNAMIC_FORBIDDEN
    );

    // PoC 5: Undecodable x86-64 bytes AND undeclared mid-fragment jmp rejected!
    let bad_op = vec![0x06u8, 0x90, 0xc3];
    let bad_op_frags = vec![HintFragment {
        offset: 0,
        len: 3,
        bytes: bad_op.clone(),
        jump_targets: vec![],
    }];
    assert_eq!(
        ValidatedImageBinding::check(&bad_op, 3, &bad_op_frags, 0)
            .expect_err("invalid x86-64 opcode 0x06")
            .code,
        E_IMAGE_UNDECODABLE_INSTRUCTION
    );

    let mid_jmp_rx = vec![0xeb, 0x01, 0x90, 0x90, 0xc3];
    let mid_jmp_frags = vec![
        HintFragment {
            offset: 0,
            len: 2,
            bytes: mid_jmp_rx[0..2].to_vec(),
            jump_targets: vec![],
        },
        HintFragment {
            offset: 2,
            len: 3,
            bytes: mid_jmp_rx[2..5].to_vec(),
            jump_targets: vec![],
        },
    ];
    assert_eq!(
        ValidatedImageBinding::check(&mid_jmp_rx, 5, &mid_jmp_frags, 2)
            .expect_err("undeclared mid-fragment jmp")
            .code,
        E_IMAGE_INVALID_JUMP_TARGET
    );

    let undecl_valid_jmp_rx = vec![0xeb, 0x00, 0xc3];
    let undecl_valid_jmp_frags = vec![
        HintFragment {
            offset: 0,
            len: 2,
            bytes: undecl_valid_jmp_rx[0..2].to_vec(),
            jump_targets: vec![],
        },
        HintFragment {
            offset: 2,
            len: 1,
            bytes: undecl_valid_jmp_rx[2..3].to_vec(),
            jump_targets: vec![],
        },
    ];
    assert_eq!(
        ValidatedImageBinding::check(&undecl_valid_jmp_rx, 3, &undecl_valid_jmp_frags, 2)
            .expect_err("omitted valid-fragment jmp target")
            .code,
        E_IMAGE_UNDECLARED_BRANCH_TARGET
    );

    // PoC 6: compare_bounds single-point [0] gaming, mismatched domain, undeclared var,
    // and degenerate min == u64::MAX && max == None!
    let dom_100 = linear_domain("n", Some(100));
    let b_lhs = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom_100.clone(),
        BoundExpr::Linear {
            coeff: 20,
            var: "n".to_string(),
            offset: 100,
        },
        ExecutionModel::X86_64NativeAdmitted,
        AccountingRule::InclusiveNativeInsnCount,
        "Noble.lhs",
    )
    .expect("lhs");
    let b_rhs = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom_100,
        BoundExpr::Linear {
            coeff: 2,
            var: "n".to_string(),
            offset: 1000,
        },
        ExecutionModel::X86_64NativeAdmitted,
        AccountingRule::InclusiveNativeInsnCount,
        "Noble.rhs",
    )
    .expect("rhs");
    let skewed_single = vec![BTreeMap::from([("n".to_string(), 0u64)])];
    match compare_bounds(&b_lhs, &b_rhs, &skewed_single).expect("must detect crossing") {
        BoundOrder::IncomparableCrossing {
            lhs_smaller_at,
            rhs_smaller_at,
            lhs_at_first,
            rhs_at_first,
            lhs_at_second,
            rhs_at_second,
        } => {
            assert_eq!(lhs_smaller_at.get("n"), Some(&0));
            assert!(lhs_at_first < rhs_at_first);
            assert!(rhs_smaller_at.get("n").copied().unwrap_or(0) > 50);
            assert!(rhs_at_second < lhs_at_second);
        }
        other => panic!("expected IncomparableCrossing on single-point [0], got {other:?}"),
    }

    let b_other_dom = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        linear_domain("n", Some(200)),
        BoundExpr::Linear {
            coeff: 2,
            var: "n".to_string(),
            offset: 1000,
        },
        ExecutionModel::X86_64NativeAdmitted,
        AccountingRule::InclusiveNativeInsnCount,
        "Noble.rhs_200",
    )
    .expect("rhs_200");
    assert_eq!(
        compare_bounds(&b_lhs, &b_other_dom, &skewed_single)
            .expect_err("mismatched input_domain")
            .code,
        E_BOUND_DOMAIN_MISMATCH
    );

    assert_eq!(
        ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            linear_domain("n", Some(100)),
            BoundExpr::Var("ghost_var".to_string()),
            ExecutionModel::X86_64NativeAdmitted,
            AccountingRule::InclusiveNativeInsnCount,
            "Noble.ghost",
        )
        .expect_err("undeclared AST variable")
        .code,
        E_BOUND_UNDECLARED_VAR
    );

    assert_eq!(
        InputDomain::new(
            "bad_unbounded",
            BTreeMap::from([(
                "n".to_string(),
                InputParamRange {
                    min: u64::MAX,
                    max: None,
                },
            )]),
        )
        .expect_err("degenerate u64::MAX.. range")
        .code,
        E_BOUND_INVALID_DOMAIN
    );
}
