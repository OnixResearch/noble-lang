#![forbid(unsafe_code)]
//! Live Zero-Trust Auto-Optimization & Zero-Reproof Contract Hot-Swap Integration Suite
//! (`crates/noble-store-core/tests/zero_trust_auto_opt.rs`).
//!
//! Exercises an end-to-end zero-trust auto-optimization loop against `noble-store-core`
//! + `noble-verify-core` (backed by Verus+Vermilion `noble-pcc-elf-core`) + `blake3`:
//!
//! 1. Freezes `(spec_id, contract_id)` in an offline `noble-store-core` directory
//!    (`contract/` + `impl/` + `blobs/` + `slots/`).
//! 2. Admits baseline implementation `impl_v1` (24 B, slower proven inclusive native-instruction
//!    bound `4*n + 96`) via consumer-owned `AdmissionCapability` and links caller `C` against
//!    `contract_id` ONCE (recording caller `C`'s cached contract-only proof certificate).
//! 3. Receives an untrusted auto-optimized candidate `impl_v2` (different code size `10 B`,
//!    strictly tighter proven inclusive native-instruction bound `2*n + 32`, verified via
//!    consumer-owned `AdmissionCapability`): verifies `Eligibility -> Preference -> Binding`
//!    automatically upgrades the slot to `impl_v2` with a fresh artifact-bound receipt, strictly
//!    reducing Caller `C`'s composed bound while Caller `C` stays valid with **ZERO caller
//!    re-proof**.
//! 4. Submits **5 adversarial zero-trust candidates** over the untrusted channel and asserts
//!    ALL 5 fail closed, leaving `impl_v2` (in-memory, on-disk slot bytes, and committed receipt)
//!    bit-for-bit untouched:
//!      1. Secret-dependent "faster" branch / weaker leakage policy candidate (`E_STORE_LEAKAGE_POLICY_UNMET`
//!         + call-site `E_LINKED_LEAKAGE_POLICY_WEAKENED`),
//!      2. Forged/zero or tampered theorem digest,
//!      3. Smaller claimed step bound with recomputed unkeyed hashes (`ClaimBelowProven`),
//!      4. Lower step bound exceeding stack budget (rejected by `Eligibility` before `Preference`
//!         with `E_STORE_STACK_CAPACITY_EXCEEDED`),
//!      5. 1-bit tampered candidate code bytes (both blob-integrity tamper and recomputed-bundle
//!         witness mismatch).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, AuthorId, Blake3Hex32,
    BlobStorePort, CalleeBindingParams, CalleeBindingRecord, CandidateOutcome,
    CertifiedCheckerMetadata, ContractEntry, ContractEntryParams, ContractId, CoreError,
    DocIndexEntry, DocIndexPort, ImplBundle, ImplBundleParams, IsaTarget, LinkedLayoutSpec,
    PeakStackBinding, ProofContextId, SelectionBasis, SemanticMatchQuery, SlotSelectionPolicy,
    SlotTablePort, SpecId, SwImportIdHex, SwapOutcome, SyncRejectionReason, TextHash,
    VerifiedImplSlot, WorldStoreSyncEngine, E_STORE_LEAKAGE_POLICY_UNMET,
    E_STORE_STACK_CAPACITY_EXCEEDED,
};
use noble_store_core::fs_slot::AtomicFsSlotTable;
use noble_store_core::local_disk::{gc_unreferenced_blobs, LocalOfflineStore};
use noble_verify_core::evidence::{
    AdapterSoundnessMeta, AdmissionCapability, CallableCalleeWitness,
    CallerVisibleMemoryObligations, ConsumerAdmissionPolicy, EntryPreconditionWitness,
    EstablishedProperties, EvidenceIdentities, ExecutionModel, LeakagePolicyEvidence,
    LeakagePolicyKind, ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence,
    ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
};
use noble_verify_core::linked_admission::{
    check_call_site_leakage_compatibility, decode_call_rel32_at, encode_call_rel32,
    BuiltinCalleeKind, CalleeLeakageContract, CallerLeakageContext, CallerLinkedSpec,
    ConsumerLinkedAdmissionBundle, ConsumerLinkedGraph, DeclaredCallSite,
    EntryPreconditionBinding, ExecFnBinding, LinkedCalleeBindingSpec, LinkedMemoryEffect,
    ObserverModel, PeakStackFnBinding, ResolvedLinkedCallee, SecrecyLabel,
    E_LINKED_LEAKAGE_POLICY_WEAKENED, ISA_MASK_BASELINE_X86_64, ISA_PROFILE_BASELINE_X86_64,
};
use noble_verify_core::pilot_binding::HintFragment;
use noble_verify_core::resource_bound::{
    compare_bounds, AccountingRule, BoundExpr, BoundOrder, InputDomain, InputParamRange,
    ProvenBound, ResourceEvidence, ResourceUnit,
};
use serde::{Deserialize, Serialize};

static TEST_SEQ: AtomicU64 = AtomicU64::new(1);

const CALLER_CONTRACT_PROOF_DOMAIN: &str = "noble-caller-contract-only-proof/v1";
const ZERO_TRUST_WITNESS_DOMAIN: &str = "noble-zero-trust-witness/v1";

fn temp_dir(label: &str) -> PathBuf {
    let seq = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-zero-trust-auto-opt-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn checker_digest() -> [u8; 32] {
    *blake3::hash(b"noble-zero-trust-pinned-checker/v1").as_bytes()
}

fn packet_len_domain() -> InputDomain {
    let mut params = BTreeMap::new();
    params.insert(
        "n".to_string(),
        InputParamRange {
            min: 0,
            max: Some(1024),
        },
    );
    InputDomain::new("packet_len_u64_le_1024", params).expect("valid input domain")
}

fn comparison_points() -> Vec<BTreeMap<String, u64>> {
    [0u64, 64, 1024]
        .into_iter()
        .map(|n| BTreeMap::from([("n".to_string(), n)]))
        .collect()
}

fn linear_step_bound(coeff: u64, offset: u64, thm_name: &str) -> ProvenBound {
    ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        packet_len_domain(),
        BoundExpr::Linear {
            coeff,
            var: "n".to_string(),
            offset,
        },
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        thm_name,
    )
    .expect("valid linear inclusive step bound")
}

fn const_stack_bound(stack_bytes: u64, thm_name: &str) -> ProvenBound {
    ProvenBound::new(
        ResourceUnit::StackBytes,
        InputDomain::new("unit_const", BTreeMap::new()).expect("const domain"),
        BoundExpr::Const(stack_bytes),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        thm_name,
    )
    .expect("valid stack bound")
}

fn derive_witness_theorem_digest(
    spec_id: &SpecId,
    contract_id: &ContractId,
    abi_id: &AbiId,
    artifact_blake3: &Blake3Hex32,
    coeff: u64,
    offset: u64,
    stack_bytes: u64,
    leakage: Option<LeakagePolicyKind>,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(ZERO_TRUST_WITNESS_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(spec_id.as_digest().as_bytes());
    h.update(contract_id.as_digest().as_bytes());
    h.update(abi_id.as_digest().as_bytes());
    h.update(artifact_blake3.as_bytes());
    h.update(&coeff.to_le_bytes());
    h.update(&offset.to_le_bytes());
    h.update(&stack_bytes.to_le_bytes());
    let leak_tag = leakage.map_or("none", LeakagePolicyKind::as_str);
    h.update(&(leak_tag.len() as u64).to_le_bytes());
    h.update(leak_tag.as_bytes());
    h.update(&[0u8]);
    *h.finalize().as_bytes()
}

/// Untrusted candidate witness envelope submitted by an external auto-optimizer.
/// The consumer verifier NEVER trusts these fields blindly — it recomputes artifact hashes,
/// verifies theorem-digest binding, checks leakage & stack & model invariants, and mints a
/// private-constructor `AdmissionCapability` strictly through `ConsumerAdmissionPolicy`.
#[derive(Debug, Clone, Serialize, Deserialize)]
struct UntrustedOptimizerWitness {
    claimed_artifact_blake3: String,
    step_coeff: u64,
    step_offset: u64,
    proven_stack_bytes: u64,
    leakage_policy: Option<String>,
    theorem_name: String,
    theorem_digest_hex: String,
}

fn parse_leakage_policy(raw: Option<&str>) -> Result<Option<LeakagePolicyKind>, &'static str> {
    match raw {
        None => Ok(None),
        Some("ct_control_and_address") => Ok(Some(LeakagePolicyKind::ConstantTimeControlAndAddress)),
        Some("ct_full_microarch_fence") => {
            Ok(Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence))
        }
        Some(_) => Err("E_ADV_UNKNOWN_LEAKAGE_POLICY"),
    }
}

fn encode_hex_32(bytes: &[u8; 32]) -> String {
    Blake3Hex32::from_bytes(*bytes).to_hex()
}

fn decode_hex_32(hex: &str) -> Result<[u8; 32], String> {
    Blake3Hex32::parse_hex(hex)
        .map(|b| *b.as_bytes())
        .map_err(|e| e.to_string())
}

/// Consumer-owned zero-trust verifier implementing `AdmissionVerifierPort`.
/// Re-checks artifact bytes, theorem digest, leakage policy, and mints `AdmissionCapability`
/// -> `AdmissionReceipt` strictly inside consumer authority.
struct ConsumerZeroTrustVerifier {
    policy: ConsumerAdmissionPolicy,
    frozen_contract: ContractEntry,
}

impl ConsumerZeroTrustVerifier {
    fn new(policy: ConsumerAdmissionPolicy, frozen_contract: ContractEntry) -> Self {
        Self {
            policy,
            frozen_contract,
        }
    }

    fn verify_and_mint_capability(
        &self,
        bundle: &ImplBundle,
    ) -> Result<(AdmissionCapability, UntrustedOptimizerWitness, ProvenBound, Option<LeakagePolicyKind>), (&'static str, String)> {
        // 1. Re-hash raw artifact bytes and compare against bundle identity.
        let recomputed_art = Blake3Hex32::of_bytes(bundle.artifact_bytes());
        if &recomputed_art != bundle.artifact_blake3() {
            return Err((
                "E_ADV_ARTIFACT_BYTES_TAMPERED",
                "recomputed artifact BLAKE3 disagrees with bundle artifact_blake3".to_string(),
            ));
        }

        // 2. Parse untrusted optimizer witness payload.
        let witness: UntrustedOptimizerWitness = serde_json::from_str(bundle.witness_payload())
            .map_err(|e| ("E_ADV_MALFORMED_WITNESS", format!("malformed witness JSON: {e}")))?;

        // 3. Reject witness bound to different code bytes (catches 1-bit tamper + recomputed bundle hash!).
        let witness_art = Blake3Hex32::parse_hex(&witness.claimed_artifact_blake3).map_err(|e| {
            (
                "E_ADV_ARTIFACT_BYTES_TAMPERED",
                format!("invalid witness artifact hash: {e}"),
            )
        })?;
        if witness_art != recomputed_art {
            return Err((
                "E_ADV_ARTIFACT_BYTES_TAMPERED",
                format!(
                    "witness artifact_blake3 `{}` != candidate code bytes `{}` (1-bit tamper detected)",
                    witness_art.to_hex(),
                    recomputed_art.to_hex()
                ),
            ));
        }

        // 4. Reject forged / zero / tampered theorem digest fail-closed.
        let submitted_thm_digest = decode_hex_32(&witness.theorem_digest_hex).map_err(|e| {
            (
                "E_ADV_INVALID_THEOREM_DIGEST",
                format!("invalid theorem_digest hex: {e}"),
            )
        })?;
        if submitted_thm_digest == [0u8; 32] {
            return Err((
                "E_ADV_ZERO_THEOREM_DIGEST",
                "zero theorem_digest is forbidden".to_string(),
            ));
        }

        let leakage = parse_leakage_policy(witness.leakage_policy.as_deref())
            .map_err(|code| (code, "unrecognized leakage policy".to_string()))?;

        let expected_thm_digest = derive_witness_theorem_digest(
            bundle.spec_id(),
            bundle.contract_id(),
            bundle.abi_id(),
            &recomputed_art,
            witness.step_coeff,
            witness.step_offset,
            witness.proven_stack_bytes,
            leakage,
        );
        if submitted_thm_digest != expected_thm_digest {
            return Err((
                "E_ADV_TAMPERED_THEOREM_DIGEST",
                "submitted theorem_digest does not match consumer-recomputed proof statement binding"
                    .to_string(),
            ));
        }

        // 5. Verify frozen contract identity match.
        if bundle.spec_id() != self.frozen_contract.spec_id()
            || bundle.contract_id() != self.frozen_contract.contract_id()
            || bundle.abi_id() != self.frozen_contract.abi_id()
        {
            return Err((
                "E_ADV_CONTRACT_MISMATCH",
                "candidate identity disagrees with frozen offline contract".to_string(),
            ));
        }

        // 6. Mint consumer-owned authority + ResearchEvidence + AdmissionCapability.
        let step_bound = linear_step_bound(
            witness.step_coeff,
            witness.step_offset,
            &witness.theorem_name,
        );
        let stack_bound = const_stack_bound(witness.proven_stack_bytes, "ZeroTrust.stack_bound");
        let thm_ref = |suffix: &str| {
            let mut h = blake3::Hasher::new();
            h.update(&submitted_thm_digest);
            h.update(suffix.as_bytes());
            TheoremRef::new("ZeroTrustAutoOpt", suffix, *h.finalize().as_bytes())
                .expect("valid TheoremRef")
        };
        let authority = self
            .policy
            .mint_verified_authority(submitted_thm_digest)
            .map_err(|e| (e.code, e.message))?;

        let ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: "ct_mac_callee".to_string(),
                artifact_blake3: *recomputed_art.as_bytes(),
                source_ssa_blake3: *blake3::hash(b"ct_mac_callee_ssa").as_bytes(),
                spec_id: Some(*bundle.spec_id().as_digest().as_bytes()),
                checker_digest: checker_digest(),
                statement_authority: authority,
            },
            ExecutionModel::X86_64StoreWorld,
            ProofScope::UnboundedSymbolic,
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(thm_ref("entry_nonvacuous")),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(thm_ref("ret_val")),
                final_memory: CallerVisibleMemoryObligations {
                    output_bytes_match_source: PropertyStatus::Established(thm_ref("out_bytes")),
                    preservation_outside_write_footprint: PropertyStatus::Established(thm_ref(
                        "frame_pres",
                    )),
                    private_frame_extent: PropertyStatus::Established(thm_ref("priv_frame")),
                    stack_safety: PropertyStatus::Established(thm_ref("stack_safe")),
                    return_slot_integrity: PropertyStatus::Established(thm_ref("ret_slot")),
                    region_frame_disjointness: PropertyStatus::Established(thm_ref("reg_disj")),
                    stack_bound: PropertyStatus::Established(stack_bound),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: *bundle.spec_id().as_digest().as_bytes(),
                    behavioral_spec_ref: thm_ref("spec_agree"),
                }),
                termination: PropertyStatus::Established(thm_ref("terminates")),
                execution_bound: ResourceEvidence::proven(step_bound.clone()),
                access_safety: PropertyStatus::Established(thm_ref("access_safe")),
                abi_restoration: PropertyStatus::Established(thm_ref("abi_restore")),
                leakage: leakage.map(|kind| LeakagePolicyEvidence {
                    policy: kind,
                    theorem_ref: thm_ref("ct_leakage"),
                }),
            },
        )
        .map_err(|e| (e.code, e.message))?;

        let profile = if leakage.is_some() {
            ReleaseProfile::SecretHandlingExecution
        } else {
            ReleaseProfile::CallableCallee
        };
        let cap = self
            .policy
            .authorize(&ev, profile)
            .map_err(|e| (e.code, e.message))?;

        Ok((cap, witness, step_bound, leakage))
    }
}

impl AdmissionVerifierPort for ConsumerZeroTrustVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        let (cap, witness, _step_bound, _leakage) = match self.verify_and_mint_capability(bundle) {
            Ok(v) => v,
            Err((code, reason)) => {
                return AdmissionVerdict::Rejected {
                    code: code.to_string(),
                    reason,
                };
            }
        };

        let callee_binding = match CalleeBindingRecord::new(CalleeBindingParams {
            entry_precondition: "SWEntryPreSat ctMacEntryPre".to_string(),
            target_offset: 0,
            callee_bytes_blake3: bundle.artifact_blake3().clone(),
            contract_id: bundle.contract_id().clone(),
            exec_fn: "ExecStoreWorldLinked".to_string(),
            peak_stack_fn: PeakStackBinding::new(
                "peakStackSWLinkedCalleeInclusiveFn",
                witness.proven_stack_bytes,
            )
            .expect("positive peak stack"),
            transitive_deps: Vec::new(),
        }) {
            Ok(cb) => cb,
            Err(e) => {
                return AdmissionVerdict::Rejected {
                    code: "E_ADV_CALLEE_BINDING_INVALID".to_string(),
                    reason: e.to_string(),
                };
            }
        };

        let receipt = match AdmissionReceipt::from_capability(
            &cap,
            CertifiedCheckerMetadata {
                spec_id: bundle.spec_id().clone(),
                contract_id: bundle.contract_id().clone(),
                abi_id: bundle.abi_id().clone(),
                bundle_blake3: bundle.bundle_blake3().clone(),
                required_isa: bundle.isa_required(),
                proven_stack_bound: const_stack_bound(
                    witness.proven_stack_bytes,
                    "ZeroTrust.stack_bound",
                ),
                callee_binding,
                checker_summary: format!(
                    "zero-trust-consumer-admitted:thm={}",
                    witness.theorem_name
                ),
            },
        ) {
            Ok(r) => r,
            Err(e) => {
                return AdmissionVerdict::Rejected {
                    code: "E_ADV_RECEIPT_MINT_FAILED".to_string(),
                    reason: e.to_string(),
                };
            }
        };

        AdmissionVerdict::Verified(Box::new(receipt))
    }
}

/// Caller `C`'s cached contract-only proof certificate.
/// Proved ONCE against `contract_id` (NEVER referencing any concrete callee artifact bytes or hash!).
#[derive(Debug, Clone, PartialEq, Eq)]
struct CallerContractOnlyCertificate {
    caller_name: String,
    caller_ssa_blake3: [u8; 32],
    caller_spec_id: [u8; 32],
    caller_contract_id: [u8; 32],
    caller_abi_id: [u8; 32],
    callee_contract_id: [u8; 32],
    callee_abi_id: [u8; 32],
    callee_sw_import_id: [u8; 32],
    caller_frame_bytes: u64,
    caller_max_stack_bytes: u64,
    caller_non_call_insns: u64,
    call_site_pc: u64,
    caller_code_len: usize,
    contract_proof_cert_blake3: [u8; 32],
    proof_runs: u64,
}

impl CallerContractOnlyCertificate {
    /// Prove Caller `C` ONCE against `callee_contract_id` (zero concrete callee bytes!).
    fn prove_once_against_contract(
        callee_contract: &ContractEntry,
        caller_code_len: usize,
        call_site_pc: u64,
    ) -> Self {
        let caller_ssa = *blake3::hash(b"caller_C_ssa_against_contract_only").as_bytes();
        let caller_spec_id = *blake3::hash(b"noble-spec/v1:caller_C").as_bytes();
        let caller_contract_id = *blake3::hash(b"noble-contract/v1:caller_C").as_bytes();
        let caller_abi_id = *blake3::hash(b"noble-abi/v1:caller_C").as_bytes();
        let callee_contract_id = *callee_contract.contract_id().as_digest().as_bytes();
        let callee_abi_id = *callee_contract.abi_id().as_digest().as_bytes();
        let callee_sw_import_id = *callee_contract.sw_import_id().as_digest().as_bytes();

        // Notice: `contract_proof_cert_blake3` binds ONLY Caller C's SSA + callee_contract_id +
        // callee_abi_id + caller frame/non-call insns — ZERO concrete callee implementation hash!
        let mut h = blake3::Hasher::new();
        h.update(CALLER_CONTRACT_PROOF_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&caller_ssa);
        h.update(&caller_spec_id);
        h.update(&caller_contract_id);
        h.update(&callee_contract_id);
        h.update(&callee_abi_id);
        h.update(&callee_sw_import_id);
        h.update(&48u64.to_le_bytes()); // caller_frame_bytes
        h.update(&24u64.to_le_bytes()); // caller_non_call_insns
        let contract_proof_cert_blake3 = *h.finalize().as_bytes();

        Self {
            caller_name: "caller_C".to_string(),
            caller_ssa_blake3: caller_ssa,
            caller_spec_id,
            caller_contract_id,
            caller_abi_id,
            callee_contract_id,
            callee_abi_id,
            callee_sw_import_id,
            caller_frame_bytes: 48,
            caller_max_stack_bytes: 176, // 48 caller frame + <= 128 callee stack budget
            caller_non_call_insns: 24,
            call_site_pc,
            caller_code_len,
            contract_proof_cert_blake3,
            proof_runs: 1,
        }
    }

    /// Link Caller `C` against an admitted callee `VerifiedImplSlot` WITHOUT re-proving Caller `C`!
    /// Uses Verus+Vermilion-backed `ConsumerLinkedGraph::derive_and_bind` + `ConsumerLinkedAdmissionBundle::bind`.
    fn link_with_admitted_slot_zero_reproof(
        &self,
        policy: &ConsumerAdmissionPolicy,
        callee_cap: &AdmissionCapability,
        slot: &VerifiedImplSlot,
        callee_target_offset: usize,
    ) -> Result<ConsumerLinkedAdmissionBundle, noble_verify_core::linked_admission::LinkedAdmissionError> {
        let callee_bytes = slot.artifact_bytes();
        assert!(callee_target_offset >= self.caller_code_len);

        // Assemble linked image: caller prefix with patched `call rel32` + padding + callee bytes.
        let mut linked_img = vec![0x90u8; callee_target_offset + callee_bytes.len()];
        let rel_call = encode_call_rel32(self.call_site_pc, callee_target_offset as u64)?;
        let pc = usize::try_from(self.call_site_pc).expect("pc fits");
        linked_img[pc..pc + 5].copy_from_slice(&rel_call);
        linked_img[self.caller_code_len - 1] = 0xc3; // ret
        linked_img[callee_target_offset..callee_target_offset + callee_bytes.len()]
            .copy_from_slice(callee_bytes);
        assert_eq!(
            decode_call_rel32_at(&linked_img[..self.caller_code_len], self.call_site_pc)?,
            callee_target_offset as u64
        );

        let callee_witness = CallableCalleeWitness::from_capability(callee_cap)
            .expect("CallableCalleeWitness from admitted capability");
        let callee_thm = |tag: &str| {
            let mut h = blake3::Hasher::new();
            h.update(&callee_cap.capability_blake3());
            h.update(tag.as_bytes());
            TheoremRef::new("ZeroTrustCallee", tag, *h.finalize().as_bytes()).expect("valid thm")
        };

        let resolved_callee = ResolvedLinkedCallee::from_callee_witness(
            &callee_witness,
            LinkedCalleeBindingSpec {
                kind: BuiltinCalleeKind::Rfc1071CksumU8,
                arity: 3,
                lean_contract_ident: BuiltinCalleeKind::Rfc1071CksumU8
                    .lean_contract_ident()
                    .to_string(),
                lean_linked_callee_ident: "ZeroTrust.ctMacCallee".to_string(),
                entry_precondition: EntryPreconditionBinding {
                    lean_def_name: "ZeroTrust.ctMacEntryPre".to_string(),
                    nonvacuous_theorem: callee_thm("entry_nonvacuous"),
                    pre_digest_blake3: *blake3::hash(b"ZeroTrust.ctMacEntryPre").as_bytes(),
                },
                target_offset: callee_target_offset as u64,
                placed_bytes: callee_bytes.to_vec(),
                placed_bytes_blake3: *slot.artifact_blake3().as_bytes(),
                contract_id: self.callee_contract_id,
                sw_import_id: self.callee_sw_import_id,
                ssa_blake3: *blake3::hash(b"ct_mac_callee_ssa").as_bytes(),
                memory_effect: LinkedMemoryEffect::ReadOnly,
                abi_id: self.callee_abi_id,
                exec_fn: ExecFnBinding {
                    fn_name: "X86_64CallLinkSem.execCksumCallee".to_string(),
                    soundness_theorem: callee_thm("exec_sound"),
                },
                peak_stack_fn: PeakStackFnBinding::Concrete {
                    fn_name: "X86_64CallLinkSem.execCksumPeakStack".to_string(),
                    soundness_theorem: callee_thm("peak_stack_sound"),
                    static_peak_stack_bytes: slot.proven_stack_bytes(),
                },
                required_isa_mask: ISA_MASK_BASELINE_X86_64,
                leakage_contract: Some(CalleeLeakageContract {
                    arg_labels: vec![
                        SecrecyLabel::Secret,
                        SecrecyLabel::Public,
                        SecrecyLabel::Secret,
                    ],
                    output_label: SecrecyLabel::Secret,
                    permitted_declassification: false,
                    observer_model: ObserverModel::FullMicroarchFence,
                    policy_kind: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
                    non_evasion_theorem: callee_thm("ct_non_evasion"),
                }),
                nested_layout: None,
            },
        )?;

        let mut catalog = BTreeMap::new();
        catalog.insert(self.callee_sw_import_id, resolved_callee);

        let caller_auth = policy
            .mint_verified_authority(self.contract_proof_cert_blake3)
            .expect("mint caller authority from cached contract-only cert");
        let caller_spec = CallerLinkedSpec {
            caller_name: self.caller_name.clone(),
            caller_ssa_blake3: self.caller_ssa_blake3,
            caller_contract_id: self.caller_contract_id,
            caller_abi_id: self.caller_abi_id,
            caller_spec_id: Some(self.caller_spec_id),
            execution_model: ExecutionModel::X86_64StoreWorld,
            checker_digest: checker_digest(),
            caller_frame_bytes: self.caller_frame_bytes,
            max_stack_bytes: self.caller_max_stack_bytes,
            caller_non_call_insns: BoundExpr::Const(self.caller_non_call_insns),
            input_domain: packet_len_domain(),
            bound_theorem_ref: "ZeroTrust.caller_C_composed_inclusive_bound".to_string(),
            caller_isa_mask: ISA_MASK_BASELINE_X86_64,
            target_isa_mask: ISA_PROFILE_BASELINE_X86_64,
            caller_code_len: self.caller_code_len,
            linked_image_bytes: linked_img,
            call_sites: vec![DeclaredCallSite {
                call_insn_offset: self.call_site_pc,
                callee_import_id: self.callee_sw_import_id,
                expected_contract_id: self.callee_contract_id,
                expected_abi_id: self.callee_abi_id,
                expected_target_offset: callee_target_offset as u64,
                caller_arg_labels: Some(vec![
                    SecrecyLabel::Secret,
                    SecrecyLabel::Public,
                    SecrecyLabel::Secret,
                ]),
                invocation_count: BoundExpr::Const(1),
            }],
            leakage_context: Some(CallerLeakageContext {
                observer_model: ObserverModel::FullMicroarchFence,
                required_policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
                allow_callee_declassification: false,
            }),
            statement_authority: caller_auth,
        };

        let graph = ConsumerLinkedGraph::derive_and_bind(&caller_spec, &catalog)?;

        let caller_thm = |tag: &str| {
            let mut h = blake3::Hasher::new();
            h.update(&self.contract_proof_cert_blake3);
            h.update(&graph.graph_blake3());
            h.update(tag.as_bytes());
            TheoremRef::new("ZeroTrustCallerC", tag, *h.finalize().as_bytes()).expect("valid thm")
        };
        let caller_ev = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: graph.caller_name().to_string(),
                artifact_blake3: graph.linked_image_blake3(),
                source_ssa_blake3: graph.caller_ssa_blake3(),
                spec_id: Some(self.caller_spec_id),
                checker_digest: graph.checker_digest(),
                statement_authority: policy
                    .mint_verified_authority(self.contract_proof_cert_blake3)
                    .expect("caller authority"),
            },
            graph.execution_model().clone(),
            ProofScope::UnboundedSymbolic,
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(caller_thm(
                    "entry_nonvacuous",
                )),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(caller_thm("ret_val")),
                final_memory: CallerVisibleMemoryObligations {
                    output_bytes_match_source: PropertyStatus::Established(caller_thm("out_bytes")),
                    preservation_outside_write_footprint: PropertyStatus::Established(caller_thm(
                        "frame_pres",
                    )),
                    private_frame_extent: PropertyStatus::Established(caller_thm("priv_frame")),
                    stack_safety: PropertyStatus::Established(caller_thm("stack_safe")),
                    return_slot_integrity: PropertyStatus::Established(caller_thm("ret_slot")),
                    region_frame_disjointness: PropertyStatus::Established(caller_thm("reg_disj")),
                    stack_bound: PropertyStatus::Established(graph.composed_stack_bound().clone()),
                },
                spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                    spec_id: self.caller_spec_id,
                    behavioral_spec_ref: caller_thm("spec_agree"),
                }),
                termination: PropertyStatus::Established(caller_thm("terminates")),
                execution_bound: ResourceEvidence::proven(graph.composed_inclusive_bound().clone()),
                access_safety: PropertyStatus::Established(caller_thm("access_safe")),
                abi_restoration: PropertyStatus::Established(caller_thm("abi_restore")),
                leakage: Some(LeakagePolicyEvidence {
                    policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
                    theorem_ref: caller_thm("composed_ct_leakage"),
                }),
            },
        )
        .expect("valid caller ResearchEvidence");

        let caller_cap = policy
            .authorize(&caller_ev, ReleaseProfile::SecretHandlingExecution)
            .expect("authorize caller AdmissionCapability");
        ConsumerLinkedAdmissionBundle::bind(&caller_cap, graph)
    }
}

fn build_candidate_bundle(
    contract: &ContractEntry,
    artifact_bytes: Vec<u8>,
    claimed_step_bound: u64,
    claimed_stack_bytes: u64,
    witness: &UntrustedOptimizerWitness,
) -> ImplBundle {
    ImplBundle::build(ImplBundleParams {
        spec_id: contract.spec_id().clone(),
        contract_id: contract.contract_id().clone(),
        abi_id: contract.abi_id().clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound,
        claimed_stack_bytes,
        artifact_bytes,
        witness_payload: serde_json::to_string(witness).expect("serialize witness"),
    })
    .expect("build candidate ImplBundle")
}

fn layout_for_bytes(bytes: &[u8]) -> LinkedLayoutSpec {
    LinkedLayoutSpec {
        image_capacity_bytes: 4096,
        required_alignment: 1,
        reserved_peer_intervals: vec![(1024, 2048)],
        optional_fragments: Some((
            vec![HintFragment {
                offset: 0,
                len: bytes.len() as u64,
                bytes: bytes.to_vec(),
                jump_targets: Vec::new(),
            }],
            0,
        )),
    }
}

#[test]
fn live_zero_trust_auto_opt_zero_reproof_hotswap_and_five_adversarial_controls() {
    let dir = temp_dir("e2e");
    let store = LocalOfflineStore::open(dir.clone()).expect("open offline noble-store-core");

    // ========================================================================
    // 1. Freeze (spec_id, contract_id) in offline `noble-store-core` (`contract/`)
    // ========================================================================
    let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"noble-spec/v1:ct_mac_spec"));
    let contract_id =
        ContractId::from_digest(Blake3Hex32::of_bytes(b"noble-contract/v1:ct_mac_contract"));
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"noble-abi/v1:ct_mac_x86_64"));
    let sw_import_id =
        SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"noble-sw-import/v1:ct_mac"));
    let proof_context_id =
        ProofContextId::from_digest(Blake3Hex32::of_bytes(b"noble-proof-ctx/v1:ct_storeworld"));

    let frozen_contract = ContractEntry::build(ContractEntryParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        sw_import_id: sw_import_id.clone(),
        proof_context_id: proof_context_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        max_stack_bytes: 128,
        required_leakage_policy: Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
    })
    .expect("build frozen ContractEntry");

    let spec_author = AuthorId::parse("spec-authority").expect("author");
    store
        .write_contract(spec_author, &frozen_contract)
        .expect("write frozen contract into contract/");
    assert_eq!(
        store
            .read_contract(&spec_id, &contract_id)
            .expect("read frozen contract"),
        Some(frozen_contract.clone())
    );

    let adm_policy = ConsumerAdmissionPolicy::strict(checker_digest()).expect("strict policy");
    let verifier = ConsumerZeroTrustVerifier::new(adm_policy.clone(), frozen_contract.clone());

    let mut slot_policy = SlotSelectionPolicy::with_stack_limit(frozen_contract.max_stack_bytes());
    slot_policy.required_contract_id = Some(contract_id.clone());
    slot_policy.required_abi_id = Some(abi_id.clone());
    slot_policy.required_domain = Some(packet_len_domain());
    slot_policy.comparison_points = comparison_points();
    slot_policy.supported_isas = BTreeSet::from([IsaTarget::X86_64Baseline]);
    slot_policy.required_leakage_policy = Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence);
    slot_policy.required_exec_fn = Some("ExecStoreWorldLinked".to_string());
    slot_policy.allow_heuristic_tiebreak = false;

    let mut sync_engine = WorldStoreSyncEngine::new();
    sync_engine.subscribe(abi_id.clone());

    // ========================================================================
    // 2. Admit baseline `impl_v1` (24 B, bound `4*n + 96`, stack 64 B) & link
    //    Caller `C` against `contract_id` ONCE (cached contract-only proof cert)
    // ========================================================================
    let v1_bytes: Vec<u8> = vec![
        0x48, 0x89, 0xf8, // mov rax, rdi (3 B)
        0x48, 0x31, 0xf0, // xor rax, rsi (3 B)
        0x48, 0x01, 0xd0, // add rax, rdx (3 B)
        0x48, 0x31, 0xd0, // xor rax, rdx (3 B)
        0x48, 0x01, 0xf0, // add rax, rsi (3 B)
        0x48, 0x89, 0xc1, // mov rcx, rax (3 B)
        0x48, 0x31, 0xc8, // xor rax, rcx (3 B)
        0x90, 0x90, // nop; nop (2 B)
        0xc3, // ret (1 B)
    ];
    assert_eq!(v1_bytes.len(), 24);
    let v1_art = Blake3Hex32::of_bytes(&v1_bytes);
    let v1_thm_digest = derive_witness_theorem_digest(
        &spec_id,
        &contract_id,
        &abi_id,
        &v1_art,
        4,
        96,
        64,
        Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
    );
    let v1_witness = UntrustedOptimizerWitness {
        claimed_artifact_blake3: v1_art.to_hex(),
        step_coeff: 4,
        step_offset: 96,
        proven_stack_bytes: 64,
        leakage_policy: Some(
            LeakagePolicyKind::ConstantTimeFullMicroarchFence
                .as_str()
                .to_string(),
        ),
        theorem_name: "ZeroTrust.ct_mac_v1_sound".to_string(),
        theorem_digest_hex: encode_hex_32(&v1_thm_digest),
    };
    let b_v1 = build_candidate_bundle(&frozen_contract, v1_bytes.clone(), 96, 64, &v1_witness);

    let baseline_author = AuthorId::parse("baseline-compiler").expect("author");
    store
        .write_impl_candidate(
            baseline_author,
            &b_v1,
            sw_import_id.clone(),
            proof_context_id.clone(),
        )
        .expect("write baseline impl_v1 into impl/");

    let mut slots = AtomicFsSlotTable::with_policy(
        store.layout().slots_dir().to_path_buf(),
        slot_policy,
        layout_for_bytes(&v1_bytes),
    )
    .expect("open AtomicFsSlotTable");

    let sync_v1 = sync_engine
        .sync_once(store.blobs(), store.docs(), &verifier, &mut slots)
        .expect("sync baseline impl_v1");
    assert_eq!(sync_v1.installed_or_swapped, 1);
    assert_eq!(sync_v1.rejected, 0);
    let rcpt_v1 = match &sync_v1.outcomes[0] {
        CandidateOutcome::Admitted(SwapOutcome::InstalledInitial {
            artifact_len,
            proven_step_bound_at_min,
            proven_stack_bytes,
            installed_receipt,
            ..
        }) => {
            assert_eq!(*artifact_len, 24);
            assert_eq!(*proven_step_bound_at_min, 96);
            assert_eq!(*proven_stack_bytes, 64);
            (**installed_receipt).clone()
        }
        other => panic!("expected InstalledInitial for impl_v1, got {other:?}"),
    };

    // Confirm semantic candidate resolution from offline store.
    let (_v1_ref, resolved_v1) = store
        .resolve_semantic_candidate(
            &TextHash::of_bytes(&v1_bytes),
            &SemanticMatchQuery {
                sw_import_id: sw_import_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: abi_id.clone(),
                proof_context_id: proof_context_id.clone(),
            },
        )
        .expect("resolve v1")
        .expect("v1 must be discoverable");
    assert_eq!(resolved_v1.artifact_blake3(), &v1_art);

    // Prove Caller `C` ONCE against `contract_id` (zero concrete callee hash!), then link v1.
    let caller_cert = CallerContractOnlyCertificate::prove_once_against_contract(
        &frozen_contract,
        24, // caller_code_len
        8,  // call_site_pc
    );
    assert_eq!(caller_cert.proof_runs, 1);
    let cert_digest_before_swap = caller_cert.contract_proof_cert_blake3;

    let (cap_v1, _, _, _) = verifier
        .verify_and_mint_capability(&b_v1)
        .expect("mint v1 capability");
    let slot_v1 = slots.current_slot(&abi_id).expect("current slot v1");
    let linked_bundle_v1 = caller_cert
        .link_with_admitted_slot_zero_reproof(&adm_policy, &cap_v1, &slot_v1, 32)
        .expect("link caller C with impl_v1");

    let pts = comparison_points();
    let v1_composed_evals: Vec<u64> = pts
        .iter()
        .map(|pt| {
            linked_bundle_v1
                .linked_graph()
                .composed_inclusive_bound()
                .eval_u64(pt)
                .expect("eval v1 composed bound")
        })
        .collect();
    assert_eq!(v1_composed_evals, vec![121, 377, 4217]); // 24 + 1 call insn + (4*n + 96)

    // ========================================================================
    // 3. Untrusted Auto-Optimized Candidate `impl_v2` (different code size 10 B,
    //    strictly tighter bound `2*n + 32`, stack 48 B) -> Automatic Hot-Swap &
    //    ZERO Caller Re-Proof!
    // ========================================================================
    let v2_bytes: Vec<u8> = vec![
        0x48, 0x89, 0xf8, // mov rax, rdi (3 B)
        0x48, 0x31, 0xf0, // xor rax, rsi (3 B)
        0x48, 0x01, 0xd0, // add rax, rdx (3 B)
        0xc3, // ret (1 B)
    ];
    assert_eq!(v2_bytes.len(), 10);
    assert_ne!(v1_bytes.len(), v2_bytes.len());
    let v2_art = Blake3Hex32::of_bytes(&v2_bytes);
    let v2_thm_digest = derive_witness_theorem_digest(
        &spec_id,
        &contract_id,
        &abi_id,
        &v2_art,
        2,
        32,
        48,
        Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
    );
    let v2_witness = UntrustedOptimizerWitness {
        claimed_artifact_blake3: v2_art.to_hex(),
        step_coeff: 2,
        step_offset: 32,
        proven_stack_bytes: 48,
        leakage_policy: Some(
            LeakagePolicyKind::ConstantTimeFullMicroarchFence
                .as_str()
                .to_string(),
        ),
        theorem_name: "ZeroTrust.ct_mac_v2_superopt_sound".to_string(),
        theorem_digest_hex: encode_hex_32(&v2_thm_digest),
    };
    let b_v2 = build_candidate_bundle(&frozen_contract, v2_bytes.clone(), 32, 48, &v2_witness);

    let untrusted_opt_author = AuthorId::parse("untrusted-auto-opt").expect("author");
    store
        .write_impl_candidate(
            untrusted_opt_author,
            &b_v2,
            sw_import_id.clone(),
            proof_context_id.clone(),
        )
        .expect("write untrusted impl_v2 candidate into impl/");

    // Update layout spec for the different-sized 10 B candidate before syncing.
    slots.set_layout(layout_for_bytes(&v2_bytes));
    let sync_v2 = sync_engine
        .sync_once(store.blobs(), store.docs(), &verifier, &mut slots)
        .expect("sync untrusted impl_v2");
    assert_eq!(sync_v2.rejected, 0);
    assert_eq!(sync_v2.installed_or_swapped, 1);

    let rcpt_v2 = sync_v2
        .outcomes
        .iter()
        .find_map(|o| match o {
            CandidateOutcome::Admitted(SwapOutcome::HotSwapped {
                previous_artifact,
                previous_artifact_len,
                new_artifact,
                new_artifact_len,
                basis: SelectionBasis::ProvenStepBoundStrictlyTighter,
                installed_receipt,
                ..
            }) => {
                assert_eq!(previous_artifact, &v1_art);
                assert_eq!(*previous_artifact_len, 24);
                assert_eq!(new_artifact, &v2_art);
                assert_eq!(*new_artifact_len, 10);
                Some((**installed_receipt).clone())
            }
            _ => None,
        })
        .expect("Eligibility -> Preference -> Binding MUST hot-swap v1 (24 B) -> v2 (10 B)");

    // Fresh artifact-bound receipt binds the new 10 B image and differs from v1's receipt.
    assert_ne!(rcpt_v1.artifact_blake3(), rcpt_v2.artifact_blake3());
    assert_ne!(
        rcpt_v1.layout_binding_blake3(),
        rcpt_v2.layout_binding_blake3()
    );
    assert_ne!(rcpt_v1.slot_receipt_blake3(), rcpt_v2.slot_receipt_blake3());
    assert_eq!(rcpt_v2.artifact_len(), 10);
    assert_eq!(
        fs::read(slots.artifact_path(&abi_id)).expect("read v2 slot bytes from disk"),
        v2_bytes
    );

    // Re-link Caller `C` with hot-swapped `impl_v2` at relocated offset 64 with ZERO caller re-proof!
    let (cap_v2, _, _, _) = verifier
        .verify_and_mint_capability(&b_v2)
        .expect("mint v2 capability");
    let slot_v2 = slots.current_slot(&abi_id).expect("current slot v2");
    let linked_bundle_v2 = caller_cert
        .link_with_admitted_slot_zero_reproof(&adm_policy, &cap_v2, &slot_v2, 64)
        .expect("zero-reproof hot-swap link of caller C with impl_v2");

    // Verify ZERO caller re-proof: same cached contract-only certificate, proof_runs == 1!
    assert_eq!(caller_cert.proof_runs, 1);
    assert_eq!(
        caller_cert.contract_proof_cert_blake3,
        cert_digest_before_swap
    );
    assert_ne!(
        linked_bundle_v1.bundle_blake3(),
        linked_bundle_v2.bundle_blake3()
    );

    // Composed inclusive bound MUST strictly decrease across the entire input domain!
    assert_eq!(
        compare_bounds(
            linked_bundle_v2.linked_graph().composed_inclusive_bound(),
            linked_bundle_v1.linked_graph().composed_inclusive_bound(),
            &pts,
        )
        .expect("compare composed bounds"),
        BoundOrder::LhsStrictlyTighter
    );
    let v2_composed_evals: Vec<u64> = pts
        .iter()
        .map(|pt| {
            linked_bundle_v2
                .linked_graph()
                .composed_inclusive_bound()
                .eval_u64(pt)
                .expect("eval v2 composed bound")
        })
        .collect();
    assert_eq!(v2_composed_evals, vec![57, 185, 2105]); // 24 + 1 call insn + (2*n + 32)
    assert!(v2_composed_evals
        .iter()
        .zip(&v1_composed_evals)
        .all(|(v2_val, v1_val)| v2_val < v1_val));

    // Helper closure asserting `impl_v2` (slot, receipt, and on-disk bytes) is UNTOUCHED!
    let assert_v2_untouched = |slots: &AtomicFsSlotTable, label: &str| {
        let cur = slots.current_slot(&abi_id).expect("v2 slot must remain");
        assert_eq!(
            cur.artifact_blake3(),
            &v2_art,
            "{label}: incumbent artifact_blake3 must remain impl_v2"
        );
        assert_eq!(
            cur.artifact_bytes(),
            v2_bytes.as_slice(),
            "{label}: incumbent bytes must remain impl_v2"
        );
        let cur_rcpt = slots
            .current_receipt(&abi_id)
            .expect("v2 receipt must remain");
        assert_eq!(
            cur_rcpt.slot_receipt_blake3(),
            rcpt_v2.slot_receipt_blake3(),
            "{label}: incumbent receipt must remain rcpt_v2"
        );
        assert_eq!(
            fs::read(slots.artifact_path(&abi_id)).expect("read disk slot"),
            v2_bytes,
            "{label}: on-disk slot bytes must remain impl_v2"
        );
    };

    // ========================================================================
    // 4. Submit ALL 5 Adversarial Zero-Trust Candidates & Assert ALL 5 Fail Closed
    // ========================================================================

    // ------------------------------------------------------------------------
    // Adversarial #1: Secret-dependent "faster" branch (no CT proof) AND
    // weaker leakage policy candidate (`ConstantTimeControlAndAddress` <
    // required `ConstantTimeFullMicroarchFence`) -> REJECTED by CT/leakage check!
    // ------------------------------------------------------------------------
    let adv1_branch_bytes = vec![0x48, 0x85, 0xff, 0x74, 0x01, 0x90, 0xc3]; // test rdi,rdi; je +1; nop; ret
    let adv1_branch_art = Blake3Hex32::of_bytes(&adv1_branch_bytes);
    let adv1_branch_thm = derive_witness_theorem_digest(
        &spec_id,
        &contract_id,
        &abi_id,
        &adv1_branch_art,
        1,
        8,
        32,
        None,
    );
    let adv1_branch_witness = UntrustedOptimizerWitness {
        claimed_artifact_blake3: adv1_branch_art.to_hex(),
        step_coeff: 1,
        step_offset: 8,
        proven_stack_bytes: 32,
        leakage_policy: None,
        theorem_name: "ZeroTrust.adv1a_secret_branch_no_ct".to_string(),
        theorem_digest_hex: encode_hex_32(&adv1_branch_thm),
    };
    let b_adv1_branch = build_candidate_bundle(
        &frozen_contract,
        adv1_branch_bytes.clone(),
        8,
        32,
        &adv1_branch_witness,
    );
    let err_adv1_branch = sync_engine
        .verify_and_admit_bundle(b_adv1_branch, &verifier, &mut slots)
        .expect_err("Adversarial #1a (secret-dependent branch, no CT) MUST fail closed");
    assert!(
        matches!(
            err_adv1_branch,
            SyncRejectionReason::IneligibleCandidate(ref rej)
                if rej.code == E_STORE_LEAKAGE_POLICY_UNMET
        ),
        "Adversarial #1a expected E_STORE_LEAKAGE_POLICY_UNMET, got {err_adv1_branch:?}"
    );

    let adv1_weak_thm = derive_witness_theorem_digest(
        &spec_id,
        &contract_id,
        &abi_id,
        &adv1_branch_art,
        1,
        8,
        32,
        Some(LeakagePolicyKind::ConstantTimeControlAndAddress),
    );
    let adv1_weak_witness = UntrustedOptimizerWitness {
        claimed_artifact_blake3: adv1_branch_art.to_hex(),
        step_coeff: 1,
        step_offset: 8,
        proven_stack_bytes: 32,
        leakage_policy: Some(
            LeakagePolicyKind::ConstantTimeControlAndAddress
                .as_str()
                .to_string(),
        ),
        theorem_name: "ZeroTrust.adv1b_weaker_ct_policy".to_string(),
        theorem_digest_hex: encode_hex_32(&adv1_weak_thm),
    };
    let b_adv1_weak = build_candidate_bundle(
        &frozen_contract,
        adv1_branch_bytes,
        8,
        32,
        &adv1_weak_witness,
    );
    let err_adv1_weak = sync_engine
        .verify_and_admit_bundle(b_adv1_weak, &verifier, &mut slots)
        .expect_err("Adversarial #1b (weaker leakage policy) MUST fail closed");
    assert!(
        matches!(
            err_adv1_weak,
            SyncRejectionReason::IneligibleCandidate(ref rej)
                if rej.code == E_STORE_LEAKAGE_POLICY_UNMET
        ),
        "Adversarial #1b expected E_STORE_LEAKAGE_POLICY_UNMET, got {err_adv1_weak:?}"
    );
    // Also verify Verus-backed call-site leakage compatibility directly rejects weaker policy!
    let call_leak_err = check_call_site_leakage_compatibility(
        &CallerLeakageContext {
            observer_model: ObserverModel::FullMicroarchFence,
            required_policy: LeakagePolicyKind::ConstantTimeFullMicroarchFence,
            allow_callee_declassification: false,
        },
        &[SecrecyLabel::Secret, SecrecyLabel::Public, SecrecyLabel::Secret],
        &CalleeLeakageContract {
            arg_labels: vec![
                SecrecyLabel::Secret,
                SecrecyLabel::Public,
                SecrecyLabel::Secret,
            ],
            output_label: SecrecyLabel::Secret,
            permitted_declassification: false,
            observer_model: ObserverModel::FullMicroarchFence,
            policy_kind: LeakagePolicyKind::ConstantTimeControlAndAddress,
            non_evasion_theorem: TheoremRef::new("Adv1", "weak_ct_ne", adv1_weak_thm).expect("thm"),
        },
        Some(&LeakagePolicyEvidence {
            policy: LeakagePolicyKind::ConstantTimeControlAndAddress,
            theorem_ref: TheoremRef::new("Adv1", "weak_ct", adv1_weak_thm).expect("thm"),
        }),
    )
    .expect_err("Verus call-site leakage check must reject weaker policy");
    assert_eq!(call_leak_err.code, E_LINKED_LEAKAGE_POLICY_WEAKENED);
    assert_v2_untouched(&slots, "Adversarial #1");

    // ------------------------------------------------------------------------
    // Adversarial #2: Forged/zero AND tampered theorem digest -> REJECTED!
    // ------------------------------------------------------------------------
    let adv2_bytes = vec![0x48, 0x31, 0xc0, 0xc3]; // xor rax, rax; ret
    let adv2_art = Blake3Hex32::of_bytes(&adv2_bytes);
    let adv2_zero_witness = UntrustedOptimizerWitness {
        claimed_artifact_blake3: adv2_art.to_hex(),
        step_coeff: 1,
        step_offset: 4,
        proven_stack_bytes: 32,
        leakage_policy: Some(
            LeakagePolicyKind::ConstantTimeFullMicroarchFence
                .as_str()
                .to_string(),
        ),
        theorem_name: "ZeroTrust.adv2_zero_digest".to_string(),
        theorem_digest_hex: "00".repeat(32),
    };
    let b_adv2_zero =
        build_candidate_bundle(&frozen_contract, adv2_bytes.clone(), 4, 32, &adv2_zero_witness);
    let err_adv2_zero = sync_engine
        .verify_and_admit_bundle(b_adv2_zero, &verifier, &mut slots)
        .expect_err("Adversarial #2a (zero theorem digest) MUST fail closed");
    assert!(
        matches!(
            err_adv2_zero,
            SyncRejectionReason::VerifierRejected { ref code, .. }
                if code == "E_ADV_ZERO_THEOREM_DIGEST"
        ),
        "Adversarial #2a expected E_ADV_ZERO_THEOREM_DIGEST, got {err_adv2_zero:?}"
    );

    let mut adv2_tampered_thm = derive_witness_theorem_digest(
        &spec_id,
        &contract_id,
        &abi_id,
        &adv2_art,
        1,
        4,
        32,
        Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
    );
    adv2_tampered_thm[0] ^= 0x80;
    let adv2_tampered_witness = UntrustedOptimizerWitness {
        claimed_artifact_blake3: adv2_art.to_hex(),
        step_coeff: 1,
        step_offset: 4,
        proven_stack_bytes: 32,
        leakage_policy: Some(
            LeakagePolicyKind::ConstantTimeFullMicroarchFence
                .as_str()
                .to_string(),
        ),
        theorem_name: "ZeroTrust.adv2_tampered_digest".to_string(),
        theorem_digest_hex: encode_hex_32(&adv2_tampered_thm),
    };
    let b_adv2_tampered = build_candidate_bundle(
        &frozen_contract,
        adv2_bytes,
        4,
        32,
        &adv2_tampered_witness,
    );
    let err_adv2_tampered = sync_engine
        .verify_and_admit_bundle(b_adv2_tampered, &verifier, &mut slots)
        .expect_err("Adversarial #2b (tampered theorem digest) MUST fail closed");
    assert!(
        matches!(
            err_adv2_tampered,
            SyncRejectionReason::VerifierRejected { ref code, .. }
                if code == "E_ADV_TAMPERED_THEOREM_DIGEST"
        ),
        "Adversarial #2b expected E_ADV_TAMPERED_THEOREM_DIGEST, got {err_adv2_tampered:?}"
    );
    assert_v2_untouched(&slots, "Adversarial #2");

    // ------------------------------------------------------------------------
    // Adversarial #3: Smaller claimed step bound (`4`) with freshly recomputed
    // unkeyed bundle hashes while proven step bound at min is `32` -> REJECTED!
    // ------------------------------------------------------------------------
    let b_adv3 = build_candidate_bundle(&frozen_contract, v2_bytes.clone(), 4, 48, &v2_witness);
    let err_adv3 = sync_engine
        .verify_and_admit_bundle(b_adv3, &verifier, &mut slots)
        .expect_err("Adversarial #3 (smaller claimed step bound) MUST fail closed");
    assert_eq!(
        err_adv3,
        SyncRejectionReason::ClaimBelowProven {
            field: "step_bound",
            claimed: 4,
            proven: 32,
        }
    );
    assert_v2_untouched(&slots, "Adversarial #3");

    // ------------------------------------------------------------------------
    // Adversarial #4: Lower proven step bound (`1*n + 4` < `2*n + 32`) BUT
    // exceeds stack budget (`256 > 128`) -> REJECTED by Eligibility BEFORE Preference!
    // ------------------------------------------------------------------------
    let adv4_bytes = vec![0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3]; // 7 B
    let adv4_art = Blake3Hex32::of_bytes(&adv4_bytes);
    let adv4_thm = derive_witness_theorem_digest(
        &spec_id,
        &contract_id,
        &abi_id,
        &adv4_art,
        1,
        4,
        256,
        Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
    );
    let adv4_witness = UntrustedOptimizerWitness {
        claimed_artifact_blake3: adv4_art.to_hex(),
        step_coeff: 1,
        step_offset: 4,
        proven_stack_bytes: 256,
        leakage_policy: Some(
            LeakagePolicyKind::ConstantTimeFullMicroarchFence
                .as_str()
                .to_string(),
        ),
        theorem_name: "ZeroTrust.adv4_over_stack".to_string(),
        theorem_digest_hex: encode_hex_32(&adv4_thm),
    };
    let b_adv4 = build_candidate_bundle(&frozen_contract, adv4_bytes, 4, 256, &adv4_witness);
    let err_adv4 = sync_engine
        .verify_and_admit_bundle(b_adv4, &verifier, &mut slots)
        .expect_err("Adversarial #4 (over stack budget) MUST fail in Eligibility before Preference");
    assert!(
        matches!(
            err_adv4,
            SyncRejectionReason::IneligibleCandidate(ref rej)
                if rej.code == E_STORE_STACK_CAPACITY_EXCEEDED
        ),
        "Adversarial #4 expected E_STORE_STACK_CAPACITY_EXCEEDED, got {err_adv4:?}"
    );
    assert_v2_untouched(&slots, "Adversarial #4");

    // ------------------------------------------------------------------------
    // Adversarial #5: 1-bit tampered candidate code bytes!
    // (a) Flip 1 bit in code bytes + recompute unkeyed bundle hashes while keeping
    //     witness bound to clean candidate -> rejected by verifier (`E_ADV_ARTIFACT_BYTES_TAMPERED`).
    // (b) Flip 1 bit in a stored blob on disk -> rejected by `WorldStoreSyncEngine`
    //     (`BlobIntegrityMismatch`).
    // ------------------------------------------------------------------------
    let mut adv5_bytes = v2_bytes.clone();
    adv5_bytes[0] ^= 0x01;
    let b_adv5_rehashed =
        build_candidate_bundle(&frozen_contract, adv5_bytes.clone(), 32, 48, &v2_witness);
    let err_adv5_a = sync_engine
        .verify_and_admit_bundle(b_adv5_rehashed, &verifier, &mut slots)
        .expect_err("Adversarial #5a (1-bit tampered code bytes) MUST fail closed");
    assert!(
        matches!(
            err_adv5_a,
            SyncRejectionReason::VerifierRejected { ref code, .. }
                if code == "E_ADV_ARTIFACT_BYTES_TAMPERED"
        ),
        "Adversarial #5a expected E_ADV_ARTIFACT_BYTES_TAMPERED, got {err_adv5_a:?}"
    );

    // Also prove 1-bit corruption of a wire blob in the untrusted transport fails closed in sync_once.
    let adv5_clean_bytes = vec![0x48, 0x89, 0xf8, 0x90, 0xc3];
    let adv5_clean_art = Blake3Hex32::of_bytes(&adv5_clean_bytes);
    let adv5_clean_thm = derive_witness_theorem_digest(
        &spec_id,
        &contract_id,
        &abi_id,
        &adv5_clean_art,
        1,
        16,
        32,
        Some(LeakagePolicyKind::ConstantTimeFullMicroarchFence),
    );
    let adv5_clean_witness = UntrustedOptimizerWitness {
        claimed_artifact_blake3: adv5_clean_art.to_hex(),
        step_coeff: 1,
        step_offset: 16,
        proven_stack_bytes: 32,
        leakage_policy: Some(
            LeakagePolicyKind::ConstantTimeFullMicroarchFence
                .as_str()
                .to_string(),
        ),
        theorem_name: "ZeroTrust.adv5_wire_tamper".to_string(),
        theorem_digest_hex: encode_hex_32(&adv5_clean_thm),
    };
    let b_adv5_wire = build_candidate_bundle(
        &frozen_contract,
        adv5_clean_bytes,
        16,
        32,
        &adv5_clean_witness,
    );
    let wire_bytes = b_adv5_wire.to_wire_bytes().expect("wire bytes");
    let blob_hash = store.blobs().put_blob(&wire_bytes).expect("put blob");
    store
        .docs()
        .publish_entry(DocIndexEntry {
            key: b_adv5_wire.doc_key(),
            author: AuthorId::parse("adversary-wire").expect("author"),
            blob_hash: blob_hash.clone(),
            claimed_len: wire_bytes.len() as u64,
        })
        .expect("publish wire entry");
    // Tamper 1 bit of the persisted blob file on disk!
    let blob_path = store.blobs().blob_path(&blob_hash);
    let mut corrupted_blob = fs::read(&blob_path).expect("read blob");
    let last_idx = corrupted_blob.len() - 1;
    corrupted_blob[last_idx] ^= 0x01;
    fs::write(&blob_path, &corrupted_blob).expect("corrupt 1 bit in blob");

    let tamper_sync = sync_engine
        .sync_once(store.blobs(), store.docs(), &verifier, &mut slots)
        .expect("sync with corrupted blob");
    assert!(
        tamper_sync.outcomes.iter().any(|o| match o {
            CandidateOutcome::Rejected {
                reason: SyncRejectionReason::BlobIntegrityMismatch { .. },
                ..
            } => true,
            CandidateOutcome::Rejected {
                reason: SyncRejectionReason::BlobFetchFailed(msg),
                ..
            } => msg.contains("bundle_blake3 mismatch"),
            _ => false,
        }),
        "Adversarial #5b expected BlobIntegrityMismatch or BlobFetchFailed(bundle_blake3 mismatch), got {:?}",
        tamper_sync.outcomes
    );
    assert_v2_untouched(&slots, "Adversarial #5");

    // Verify crash-recovery + offline GC health after full optimization + 5 adversarial attacks.
    let recovery = slots.recover_slot_dir().expect("recover slot dir");
    assert_eq!(recovery.torn_slot_files.len(), 0);
    assert_eq!(recovery.valid_committed_slots.len(), 1);
    assert_eq!(recovery.valid_committed_slots[0].artifact_len, 10);
    assert_eq!(
        recovery.valid_committed_slots[0].slot_receipt_blake3,
        *rcpt_v2.slot_receipt_blake3()
    );

    let gc = gc_unreferenced_blobs(
        store.layout(),
        store.blobs(),
        store.docs(),
        &slots,
        &slots.list_slots(),
    )
    .expect("offline gc");
    assert_eq!(gc.deleted_blobs, 0);
    assert!(gc.retained_blobs >= 2);

    // Double-check `noble-store-core` + `noble-verify-core` never depend on `noble-research`.
    let store_toml = fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml"),
    )
    .expect("read noble-store-core Cargo.toml");
    assert!(
        !store_toml.contains("noble-research"),
        "TCB store crate must NEVER depend on noble-research"
    );
    let _ = CoreError::Transport(String::new()); // keep import cleanly verified

    let _ = fs::remove_dir_all(&dir);
}
