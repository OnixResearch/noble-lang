#![forbid(unsafe_code)]
//! Standalone regression tests for `noble_verify_ext::proof_index::ProofIndex`.

use std::collections::BTreeMap;

use noble_verify_core::evidence::{
    AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
    LeakagePolicyEvidence, LeakagePolicyKind, ProofScope, PropertyStatus, ReleaseProfile,
    ResearchEvidence, ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption,
    TheoremRef,
};
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
};
use noble_verify_ext::proof_index::{
    ClaimKind, ProofIndex, ProofIndexKey, ProofIndexSummary, E_PROOF_INDEX_CONFLICTING_ENTRY,
};

fn mk_thm(m: &str, n: &str, tag: u8) -> TheoremRef {
    TheoremRef::new(m, n, [tag; 32]).expect("thm ref")
}

fn mk_evidence(
    policy: &ConsumerAdmissionPolicy,
    spec_id: [u8; 32],
    art: [u8; 32],
    stmt: [u8; 32],
    model: ExecutionModel,
) -> ResearchEvidence {
    let auth = policy.mint_verified_authority(stmt).expect("auth");
    let stack_bound = ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("unit_stack", BTreeMap::new()).expect("empty domain"),
        BoundExpr::Const(64),
        model.clone(),
        AccountingRule::StaticPeakStackBytes,
        "Noble.stack_bound",
    )
    .expect("stack bound");
    let exec_bound = if matches!(model, ExecutionModel::X86_64NativeAdmitted) {
        ResourceEvidence::proven(
            ProvenBound::new(
                ResourceUnit::InclusiveNativeInstructions,
                InputDomain::new("unit_exec", BTreeMap::new()).expect("empty domain"),
                BoundExpr::Const(64),
                model.clone(),
                AccountingRule::InclusiveNativeInsnCount,
                "Noble.exec_bound",
            )
            .expect("exec bound"),
        )
    } else {
        ResourceEvidence::NotEstablished
    };
    ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "noble_levenshtein".to_string(),
            artifact_blake3: art,
            source_ssa_blake3: [0x55; 32],
            spec_id: Some(spec_id),
            checker_digest: [0x66; 32],
            statement_authority: auth,
        },
        model,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(mk_thm("M", "pre", 8)),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(mk_thm("M", "ret", 3)),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(mk_thm("M", "out", 10)),
                preservation_outside_write_footprint: PropertyStatus::Established(mk_thm("M", "pres", 11)),
                private_frame_extent: PropertyStatus::Established(mk_thm("M", "frame", 12)),
                stack_safety: PropertyStatus::Established(mk_thm("M", "stack", 13)),
                return_slot_integrity: PropertyStatus::Established(mk_thm("M", "retslot", 14)),
                region_frame_disjointness: PropertyStatus::Established(mk_thm("M", "disj", 15)),
                stack_bound: PropertyStatus::Established(stack_bound),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id,
                behavioral_spec_ref: mk_thm("M", "spec", 6),
            }),
            termination: PropertyStatus::Established(mk_thm("M", "term", 5)),
            execution_bound: exec_bound,
            access_safety: PropertyStatus::Established(mk_thm("M", "acc", 1)),
            abi_restoration: PropertyStatus::Established(mk_thm("M", "abi", 2)),
            leakage: Some(LeakagePolicyEvidence {
                policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
                theorem_ref: mk_thm("M", "ct", 7),
            }),
        },
    )
    .expect("evidence")
}

#[test]
fn proof_index_multi_build_coexistence_and_conflict_refusal() {
    let spec_id = [0x44u8; 32];
    let policy = ConsumerAdmissionPolicy::strict([0x66u8; 32]).expect("strict");
    let mut index = ProofIndex::new();
    for (variant, art, profile) in [
        ("scalar", [0x01u8; 32], ReleaseProfile::CompilationVerified),
        ("regalloc", [0x02u8; 32], ReleaseProfile::SpecVerified),
        ("superopt", [0x03u8; 32], ReleaseProfile::CallableCallee),
        ("vector", [0x04u8; 32], ReleaseProfile::SecretHandlingExecution),
    ] {
        let stmt = [art[0].wrapping_add(0x80u8); 32];
        let ev = mk_evidence(&policy, spec_id, art, stmt, ExecutionModel::X86_64NativeAdmitted);
        let cap = policy.authorize(&ev, profile).expect("cap");
        index.record_admitted(variant, &cap, stmt).expect("record");
    }
    let research_ev = mk_evidence(
        &policy,
        spec_id,
        [0x02u8; 32],
        [0xEEu8; 32],
        ExecutionModel::NobleRegionMachine,
    );
    let rkey = index
        .record_research("regalloc", &research_ev, [0xEEu8; 32])
        .expect("research");
    assert_eq!(
        rkey,
        ProofIndexKey {
            artifact_blake3: [0x02u8; 32],
            claim_profile: ClaimKind::ResearchOnly,
            spec_id: Some(spec_id),
        }
    );
    let conflict = index
        .record_research("regalloc", &research_ev, [0xFFu8; 32])
        .expect_err("conflicting statement_blake3 must fail closed");
    assert_eq!(conflict.code, E_PROOF_INDEX_CONFLICTING_ENTRY);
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
    assert!(index.to_canonical_json().contains("\"schema\":\"noble-proof-index/v1\""));
}
