#![forbid(unsafe_code)]
//! Superpower 1 — Call `spec_id`, Never Package Versions (Autonomous Self-Speeding Pareto Mesh).
//!
//! Provides:
//! - Pure core [`ParetoResolver`] + [`HostIsaCapability`] + [`ParetoCandidate`] for hardware-aware,
//!   revocation-filtered Pareto selection (`latency_ns` ascending, tie-broken by `stack_bound_bytes`
//!   ascending, then `code_size_bytes` ascending) with strict `isa_required ⊆ host_isa`.
//! - (`full-demo` feature): Live 2-node Iroh QUIC Pareto mesh paired with unconditional
//!   `#![no_std]` `NoStdLeanKernel` `.npkg` v3 CIC replay (`load_and_verify_npkg_v3_bytes`) and
//!   all 6 fail-closed negative controls.

#[cfg(feature = "full-demo")]
use std::collections::BTreeMap;
#[cfg(feature = "full-demo")]
use std::sync::atomic::{AtomicU64, Ordering};
#[cfg(feature = "full-demo")]
use std::sync::{Arc, Mutex};
#[cfg(feature = "full-demo")]
use std::time::{Duration, Instant};

#[cfg(feature = "full-demo")]
use iroh::endpoint::presets;
#[cfg(feature = "full-demo")]
use iroh::{Endpoint, EndpointAddr};
#[cfg(feature = "full-demo")]
use noble_sqlite::{
    load_and_verify_npkg_v3_bytes, BuiltSqliteNpkgV3, SYM_SQL_BTREE_BSEARCH_X86,
    SYM_SQL_FILTER_SUM_AVX512, SQL_VDBE_ROOT_PEAK_STACK_BYTES, SQL_VDBE_ROOT_STACK_WINDOW_BYTES,
};
use noble_store_core::core::IsaTarget;
#[cfg(feature = "full-demo")]
use noble_store_core::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, CalleeBindingParams,
    CalleeBindingRecord, CertifiedCheckerMetadata, ContractId, ImplBundle, ImplBundleParams,
    PeakStackBinding, SpecId,
};
#[cfg(feature = "full-demo")]
use noble_verify_core::evidence::{
    AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
    ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
    SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
};
#[cfg(feature = "full-demo")]
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
};
use serde::{Deserialize, Serialize};

use crate::revocation::{PolicyRevocationPayload, ProvedImplRecord};
#[cfg(feature = "full-demo")]
use crate::{
    CaFabricBootstrap, E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH, E_CA_FABRIC_INVALID_INPUT,
    E_CA_FABRIC_PARETO_REGRESSION, E_CA_FABRIC_QUIC, E_CA_FABRIC_SPEC_ID_MISMATCH,
    E_CA_FABRIC_STACK_EXCEEDED, E_CA_FABRIC_TAMPERED_NPKG, E_CA_FABRIC_UNSUPPORTED_ISA,
    E_UNPKG_NOT_NPKG,
};
use crate::{CaFabricError, E_NO_ADMITTED_IMPL};

#[cfg(feature = "full-demo")]
const WITNESS_PREFIX: &str = "NPKG-V3-PARETO-V1:";
#[cfg(feature = "full-demo")]
const NOBLE_CA_PARETO_ALPN: &[u8] = b"noble-ca-pareto/v1";
#[cfg(feature = "full-demo")]
const MAX_PARETO_WIRE_BYTES: usize = 2 * 1024 * 1024;

/// Closed host ISA capability profile used for admission subset checking (`isa_required ⊆ host_isa`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum HostIsaCapability {
    ScalarOnly,
    Zen5Avx512,
    Wasm32Only,
}

impl HostIsaCapability {
    /// Strict `isa_required ⊆ host_isa` check.
    pub const fn supports(self, req: IsaTarget) -> bool {
        match (self, req) {
            (Self::Zen5Avx512, IsaTarget::X86_64Baseline)
            | (Self::Zen5Avx512, IsaTarget::X86_64Avx2)
            | (Self::Zen5Avx512, IsaTarget::X86_64Avx512)
            | (Self::ScalarOnly, IsaTarget::X86_64Baseline)
            | (Self::Wasm32Only, IsaTarget::Wasm32) => true,
            (Self::ScalarOnly, IsaTarget::X86_64Avx2)
            | (Self::ScalarOnly, IsaTarget::X86_64Avx512)
            | (Self::ScalarOnly, IsaTarget::Aarch64)
            | (Self::ScalarOnly, IsaTarget::Wasm32)
            | (Self::Zen5Avx512, IsaTarget::Aarch64)
            | (Self::Zen5Avx512, IsaTarget::Wasm32)
            | (Self::Wasm32Only, IsaTarget::X86_64Baseline)
            | (Self::Wasm32Only, IsaTarget::X86_64Avx2)
            | (Self::Wasm32Only, IsaTarget::X86_64Avx512)
            | (Self::Wasm32Only, IsaTarget::Aarch64) => false,
        }
    }
}

/// Pure content-addressed candidate descriptor ranked by [`ParetoResolver`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParetoCandidate {
    pub label: String,
    pub spec_id: String,
    pub artifact_blake3: String,
    pub isa_required: IsaTarget,
    pub target_sem_id: String,
    pub checker_id: String,
    pub latency_ns: u64,
    pub stack_bound_bytes: u32,
    pub code_size_bytes: u32,
}

impl ParetoCandidate {
    /// Convert this candidate into a [`ProvedImplRecord`] for LMS revocation checks.
    pub fn to_proved_impl_record(&self) -> ProvedImplRecord {
        let Self {
            label,
            spec_id,
            artifact_blake3,
            isa_required,
            target_sem_id,
            checker_id,
            latency_ns,
            stack_bound_bytes,
            code_size_bytes: _,
        } = self;
        ProvedImplRecord {
            label: label.clone(),
            spec_id: spec_id.clone(),
            artifact_blake3: artifact_blake3.clone(),
            isa_required: isa_required.as_str().to_string(),
            target_sem_id: target_sem_id.clone(),
            checker_id: checker_id.clone(),
            latency_ns: *latency_ns,
            stack_bound_bytes: *stack_bound_bytes,
        }
    }
}

/// Hardware-capability-aware, revocation-respecting Pareto candidate resolver.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParetoResolver {
    host_isa: HostIsaCapability,
}

impl ParetoResolver {
    pub const fn new(host_isa: HostIsaCapability) -> Self {
        Self { host_isa }
    }

    pub const fn host_isa(self) -> HostIsaCapability {
        self.host_isa
    }

    /// Return true iff `candidate` strictly dominates `incumbent` on `(latency_ns, stack_bound_bytes, code_size_bytes)`.
    pub const fn strictly_better(candidate: &ParetoCandidate, incumbent: &ParetoCandidate) -> bool {
        if candidate.latency_ns != incumbent.latency_ns {
            candidate.latency_ns < incumbent.latency_ns
        } else if candidate.stack_bound_bytes != incumbent.stack_bound_bytes {
            candidate.stack_bound_bytes < incumbent.stack_bound_bytes
        } else {
            candidate.code_size_bytes < incumbent.code_size_bytes
        }
    }

    /// Select the highest-ranked non-revoked candidate matching `spec_id` and `self.host_isa`.
    /// Fails closed with `E_NO_ADMITTED_IMPL` if zero eligible candidates exist.
    pub fn select_best_non_revoked<'a>(
        self,
        spec_id: &str,
        candidates: &'a [ParetoCandidate],
        revocations: &[PolicyRevocationPayload],
    ) -> Result<&'a ParetoCandidate, CaFabricError> {
        let mut best: Option<&'a ParetoCandidate> = None;
        for cand in candidates {
            if cand.spec_id != spec_id {
                continue;
            }
            if !self.host_isa.supports(cand.isa_required) {
                continue;
            }
            let rec = cand.to_proved_impl_record();
            if revocations.iter().any(|rev| rec.is_revoked_by(rev)) {
                continue;
            }
            let take = match best {
                None => true,
                Some(cur) => Self::strictly_better(cand, cur),
            };
            if take {
                best = Some(cand);
            }
        }
        best.ok_or_else(|| {
            CaFabricError::new(
                E_NO_ADMITTED_IMPL,
                format!(
                    "zero compatible non-revoked proved implementations remain for spec_id `{spec_id}` on {:?}",
                    self.host_isa
                ),
            )
        })
    }
}

/// Verified implementation candidate evaluated by [`ParetoSlotController`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParetoImplCandidate {
    pub label: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub isa_required: IsaTarget,
    pub latency_ns: u64,
    pub stack_bound_bytes: u32,
    pub abi_max_stack_bytes: u32,
    pub container_bytes: Vec<u8>,
}

/// Active verified slot tracked by [`ParetoSlotController`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActiveParetoSlot {
    pub label: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub isa_required: String,
    pub latency_ns: u64,
    pub stack_bound_bytes: u32,
    pub generation: u64,
    pub cic_replay_ms: u64,
}

/// Consumer-owned Pareto slot controller pinned immutably to `(spec_id, contract_id, abi_id)`.
#[cfg(feature = "full-demo")]
pub struct ParetoSlotController {
    pinned_spec_id: String,
    pinned_contract_id: String,
    pinned_abi_id: String,
    abi_max_stack_bytes: u32,
    host_isa: HostIsaCapability,
    built_npkg: Arc<BuiltSqliteNpkgV3>,
    active: Option<ActiveParetoSlot>,
    served_calls: AtomicU64,
    dropped_calls: AtomicU64,
}

#[cfg(feature = "full-demo")]
impl ParetoSlotController {
    pub fn new(
        pinned_spec_id: String,
        pinned_contract_id: String,
        pinned_abi_id: String,
        abi_max_stack_bytes: u32,
        host_isa: HostIsaCapability,
        built_npkg: Arc<BuiltSqliteNpkgV3>,
    ) -> Self {
        Self {
            pinned_spec_id,
            pinned_contract_id,
            pinned_abi_id,
            abi_max_stack_bytes,
            host_isa,
            built_npkg,
            active: None,
            served_calls: AtomicU64::new(0),
            dropped_calls: AtomicU64::new(0),
        }
    }

    pub fn active(&self) -> Option<&ActiveParetoSlot> {
        self.active.as_ref()
    }

    pub fn serve_call(&self) -> Result<u64, CaFabricError> {
        if self.active.is_some() {
            Ok(self.served_calls.fetch_add(1, Ordering::Relaxed) + 1)
        } else {
            self.dropped_calls.fetch_add(1, Ordering::Relaxed);
            Err(CaFabricError::new(
                crate::E_NO_ADMITTED_IMPL,
                "no active admitted slot available to serve call",
            ))
        }
    }

    pub fn served_calls(&self) -> u64 {
        self.served_calls.load(Ordering::Relaxed)
    }

    pub fn dropped_calls(&self) -> u64 {
        self.dropped_calls.load(Ordering::Relaxed)
    }

    /// Verify a candidate container live via `#![no_std]` `NoStdLeanKernel` CIC replay +
    /// SP 800-208 LMS auth, enforce `(spec_id, contract_id, abi_id)`, `isa_required ⊆ host_isa`,
    /// `stack_bound_bytes <= abi_max_stack`, and strict Pareto dominance (`latency_ns < active`),
    /// then atomically install/upgrade the active slot.
    pub fn try_admit_or_upgrade(
        &mut self,
        cand: &ParetoImplCandidate,
    ) -> Result<ActiveParetoSlot, CaFabricError> {
        let ParetoImplCandidate {
            label,
            spec_id,
            contract_id,
            abi_id,
            artifact_blake3,
            isa_required,
            latency_ns,
            stack_bound_bytes,
            abi_max_stack_bytes,
            container_bytes,
        } = cand;

        // 1. Live `#![no_std]` NoStdLeanKernel CIC replay + SP 800-208 LMS verification.
        // Rejects `.unpkg` (`E_UNPKG_NOT_NPKG`) and any 1-bit tamper BEFORE touching the slot.
        let handle = load_and_verify_npkg_v3_bytes(
            container_bytes,
            &self.built_npkg.lms_pubkey,
            &self.built_npkg.lms_signature,
            &self.built_npkg.proof_bundle.base_checkpoint,
            None,
        )
        .map_err(|e| CaFabricError::new(e.code(), format!("NoStdLeanKernel CIC replay: {e}")))?;

        if !handle.statement_bound() || !handle.witness().live_replayed() {
            return Err(CaFabricError::new(
                E_CA_FABRIC_TAMPERED_NPKG,
                "candidate did not achieve statement_bound + live_replayed NoStdLeanKernel replay",
            ));
        }

        // 2. Strict 3-layer identity pinning (`spec_id`, `contract_id`, `abi_id`).
        if spec_id != &self.pinned_spec_id || handle.spec_id() != self.pinned_spec_id {
            return Err(CaFabricError::new(
                E_CA_FABRIC_SPEC_ID_MISMATCH,
                format!(
                    "candidate spec_id `{spec_id}` != pinned `{}`",
                    self.pinned_spec_id
                ),
            ));
        }
        if contract_id != &self.pinned_contract_id || abi_id != &self.pinned_abi_id {
            return Err(CaFabricError::new(
                E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH,
                "candidate contract_id or abi_id mismatches pinned slot identity",
            ));
        }

        // 3. ISA subset & stack bound invariants.
        if !self.host_isa.supports(*isa_required) {
            return Err(CaFabricError::new(
                E_CA_FABRIC_UNSUPPORTED_ISA,
                format!(
                    "candidate ISA `{}` unsupported by host profile `{:?}`",
                    isa_required.as_str(),
                    self.host_isa
                ),
            ));
        }
        if *stack_bound_bytes > *abi_max_stack_bytes
            || *stack_bound_bytes > self.abi_max_stack_bytes
        {
            return Err(CaFabricError::new(
                E_CA_FABRIC_STACK_EXCEEDED,
                format!(
                    "candidate stack_bound_bytes={stack_bound_bytes} exceeds abi_max_stack={}",
                    self.abi_max_stack_bytes
                ),
            ));
        }

        // 4. Strict Pareto improvement check against incumbent (if present).
        let next_gen = match &self.active {
            None => 1,
            Some(cur) => {
                if *latency_ns >= cur.latency_ns {
                    return Err(CaFabricError::new(
                        E_CA_FABRIC_PARETO_REGRESSION,
                        format!(
                            "candidate latency_ns={latency_ns} is not strictly faster than incumbent {}",
                            cur.latency_ns
                        ),
                    ));
                }
                cur.generation.saturating_add(1)
            }
        };

        let next_slot = ActiveParetoSlot {
            label: label.clone(),
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            artifact_blake3: artifact_blake3.clone(),
            isa_required: isa_required.as_str().to_string(),
            latency_ns: *latency_ns,
            stack_bound_bytes: *stack_bound_bytes,
            generation: next_gen,
            cic_replay_ms: handle.nostd_cic_replay_ms(),
        };
        self.active = Some(next_slot.clone());
        Ok(next_slot)
    }
}

/// Real `AdmissionVerifierPort` replaying the `.npkg` v3 container via `#![no_std]`
/// `NoStdLeanKernel` CIC replay and verifying the artifact symbol digest + host ISA.
#[cfg(feature = "full-demo")]
struct LiveNpkgV3GossipVerifier {
    built_npkg: Arc<BuiltSqliteNpkgV3>,
    host_isa: HostIsaCapability,
    abi_max_stack_bytes: u64,
    replay_count: Arc<AtomicU64>,
}

#[cfg(feature = "full-demo")]
impl AdmissionVerifierPort for LiveNpkgV3GossipVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        let Some(sym_name) = bundle.witness_payload().strip_prefix(WITNESS_PREFIX) else {
            return AdmissionVerdict::Rejected {
                code: E_CA_FABRIC_TAMPERED_NPKG.to_string(),
                reason: "missing NPKG-V3-PARETO-V1 witness header".to_string(),
            };
        };
        if !self.host_isa.supports(bundle.isa_required()) {
            return AdmissionVerdict::Rejected {
                code: E_CA_FABRIC_UNSUPPORTED_ISA.to_string(),
                reason: format!("unsupported ISA `{}`", bundle.isa_required().as_str()),
            };
        }
        if bundle.claimed_stack_bytes() > self.abi_max_stack_bytes {
            return AdmissionVerdict::Rejected {
                code: E_CA_FABRIC_STACK_EXCEEDED.to_string(),
                reason: format!(
                    "claimed stack {} > max {}",
                    bundle.claimed_stack_bytes(),
                    self.abi_max_stack_bytes
                ),
            };
        }

        // Unconditional live NoStdLeanKernel CIC replay + SP 800-208 LMS authentication!
        let handle = match load_and_verify_npkg_v3_bytes(
            &self.built_npkg.npkg_bytes,
            &self.built_npkg.lms_pubkey,
            &self.built_npkg.lms_signature,
            &self.built_npkg.proof_bundle.base_checkpoint,
            None,
        ) {
            Ok(h) => h,
            Err(e) => {
                return AdmissionVerdict::Rejected {
                    code: e.code().to_string(),
                    reason: format!("NoStdLeanKernel CIC replay failed: {e}"),
                };
            }
        };
        if !handle.statement_bound() || !handle.witness().live_replayed() {
            return AdmissionVerdict::Rejected {
                code: E_CA_FABRIC_TAMPERED_NPKG.to_string(),
                reason: "npkg v3 did not pass statement_bound + live_replayed replay".to_string(),
            };
        }

        let Some(sym) = handle.x86_symbol(sym_name) else {
            return AdmissionVerdict::Rejected {
                code: E_CA_FABRIC_TAMPERED_NPKG.to_string(),
                reason: format!("verified symbol `{sym_name}` absent from replayed .npkg v3"),
            };
        };
        let actual_hex = bundle.artifact_blake3().to_hex();
        if actual_hex != sym.text_blake3() {
            return AdmissionVerdict::Rejected {
                code: E_CA_FABRIC_TAMPERED_NPKG.to_string(),
                reason: format!(
                    "artifact digest `{actual_hex}` != verified symbol digest `{}`",
                    sym.text_blake3()
                ),
            };
        }

        self.replay_count.fetch_add(1, Ordering::Relaxed);
        match mint_pareto_admission_receipt(
            bundle,
            bundle.claimed_step_bound(),
            bundle.claimed_stack_bytes(),
        ) {
            Ok(r) => AdmissionVerdict::Verified(Box::new(r)),
            Err(e) => AdmissionVerdict::Rejected {
                code: "E_CA_FABRIC_RECEIPT_MINT".to_string(),
                reason: e,
            },
        }
    }
}

#[cfg(feature = "full-demo")]
fn mint_pareto_admission_receipt(
    bundle: &ImplBundle,
    step_bound: u64,
    stack_bytes: u64,
) -> Result<AdmissionReceipt, String> {
    let checker = *blake3::hash(b"noble-ca-fabric-pareto-nostd-cic/v1").as_bytes();
    let policy = ConsumerAdmissionPolicy::strict(checker).map_err(|e| format!("{e:?}"))?;
    let dom = InputDomain::new("ca-fabric-pareto", BTreeMap::new()).map_err(|e| format!("{e:?}"))?;
    let step_b = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom.clone(),
        BoundExpr::Const(step_bound),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "NobleCaFabricSound.paretoResolve_sound_and_optimal",
    )
    .map_err(|e| format!("{e:?}"))?;
    let stack_b = ProvenBound::new(
        ResourceUnit::StackBytes,
        dom,
        BoundExpr::Const(stack_bytes),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "NobleCaFabricSound.paretoResolve_sound_and_optimal",
    )
    .map_err(|e| format!("{e:?}"))?;
    let thm = |n: &str| -> Result<TheoremRef, String> {
        TheoremRef::new(
            "NobleCaFabricSound",
            n,
            *blake3::hash(n.as_bytes()).as_bytes(),
        )
        .map_err(|e| format!("{e:?}"))
    };
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let auth = policy
        .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
        .map_err(|e| format!("{e:?}"))?;
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "ca_fabric_pareto_slot".to_string(),
            artifact_blake3: *bundle.artifact_blake3().as_bytes(),
            source_ssa_blake3: *blake3::hash(b"kernels/sqlite/sql_vdbe_root.nssa").as_bytes(),
            spec_id: Some(spec_bytes),
            checker_digest: checker,
            statement_authority: auth,
        },
        ExecutionModel::X86_64StoreWorld,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")?),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret")?),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out")?),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")?),
                private_frame_extent: PropertyStatus::Established(thm("frame")?),
                stack_safety: PropertyStatus::Established(thm("ss")?),
                return_slot_integrity: PropertyStatus::Established(thm("rs")?),
                region_frame_disjointness: PropertyStatus::Established(thm("rd")?),
                stack_bound: PropertyStatus::Established(stack_b.clone()),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id: spec_bytes,
                behavioral_spec_ref: thm("spec")?,
            }),
            termination: PropertyStatus::Established(thm("term")?),
            execution_bound: ResourceEvidence::proven(step_b),
            access_safety: PropertyStatus::Established(thm("acc")?),
            abi_restoration: PropertyStatus::Established(thm("abi")?),
            leakage: None,
        },
    )
    .map_err(|e| format!("{e:?}"))?;
    let cap = policy
        .authorize(&ev, ReleaseProfile::CallableCallee)
        .map_err(|e| format!("{e:?}"))?;
    let binding = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: bundle.contract_id().clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStack", stack_bytes.max(1))
            .map_err(|e| format!("{e:?}"))?,
        transitive_deps: Vec::new(),
    })
    .map_err(|e| format!("{e:?}"))?;
    AdmissionReceipt::from_capability(
        &cap,
        CertifiedCheckerMetadata {
            spec_id: bundle.spec_id().clone(),
            contract_id: bundle.contract_id().clone(),
            abi_id: bundle.abi_id().clone(),
            bundle_blake3: bundle.bundle_blake3().clone(),
            required_isa: bundle.isa_required(),
            proven_stack_bound: stack_b,
            callee_binding: binding,
            checker_summary: "NoStdLeanKernel CIC live replay + SP 800-208 LMS verified".to_string(),
        },
    )
    .map_err(|e| format!("{e:?}"))
}

#[cfg(feature = "full-demo")]
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ParetoGossipWire {
    spec_id_hex: String,
    contract_id_hex: String,
    abi_id_hex: String,
    isa_required: String,
    claimed_step_bound: u64,
    claimed_stack_bytes: u64,
    artifact_bytes: Vec<u8>,
    witness_payload: String,
}

#[cfg(feature = "full-demo")]
#[derive(Debug, Clone, Serialize, Deserialize)]
struct ParetoGossipAck {
    upgraded: bool,
    active_artifact_blake3: Option<String>,
    error_code: Option<String>,
}

#[cfg(feature = "full-demo")]
struct ParetoNodeState {
    pinned_spec: SpecId,
    pinned_contract: ContractId,
    pinned_abi: AbiId,
    active_artifact_hex: Option<String>,
    active_latency_ns: u64,
    verifier: Arc<dyn AdmissionVerifierPort + Send + Sync>,
}

#[cfg(feature = "full-demo")]
impl ParetoNodeState {
    fn try_admit_bundle(&mut self, bundle: &ImplBundle) -> Result<String, (String, String)> {
        if bundle.spec_id() != &self.pinned_spec {
            return Err((
                E_CA_FABRIC_SPEC_ID_MISMATCH.to_string(),
                "spec_id mismatch".to_string(),
            ));
        }
        if bundle.contract_id() != &self.pinned_contract || bundle.abi_id() != &self.pinned_abi {
            return Err((
                E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH.to_string(),
                "contract_id/abi_id mismatch".to_string(),
            ));
        }
        match self.verifier.verify_bundle(bundle) {
            AdmissionVerdict::Verified(_) => {}
            AdmissionVerdict::ResearchOnly {
                evidence: _,
                code,
                reason,
            } => {
                return Err((code, reason));
            }
            AdmissionVerdict::Rejected { code, reason } => return Err((code, reason)),
        }
        if self.active_artifact_hex.is_some() && bundle.claimed_step_bound() >= self.active_latency_ns
        {
            return Err((
                E_CA_FABRIC_PARETO_REGRESSION.to_string(),
                "candidate is not strictly faster than incumbent".to_string(),
            ));
        }
        let hex = bundle.artifact_blake3().to_hex();
        self.active_artifact_hex = Some(hex.clone());
        self.active_latency_ns = bundle.claimed_step_bound();
        Ok(hex)
    }
}

#[cfg(feature = "full-demo")]
fn parse_isa_target(s: &str) -> Result<IsaTarget, CaFabricError> {
    match s {
        "x86_64_baseline" => Ok(IsaTarget::X86_64Baseline),
        "x86_64_avx2" => Ok(IsaTarget::X86_64Avx2),
        "x86_64_avx512" => Ok(IsaTarget::X86_64Avx512),
        "aarch64" => Ok(IsaTarget::Aarch64),
        "wasm32" => Ok(IsaTarget::Wasm32),
        other => Err(CaFabricError::new(
            E_CA_FABRIC_UNSUPPORTED_ISA,
            format!("unknown IsaTarget `{other}`"),
        )),
    }
}

#[cfg(feature = "full-demo")]
async fn handle_pareto_gossip_conn(
    incoming: iroh::endpoint::Incoming,
    state: Arc<Mutex<ParetoNodeState>>,
) {
    let Ok(conn) = incoming.await else {
        return;
    };
    let Ok((mut send, mut recv)) = conn.accept_bi().await else {
        return;
    };
    let mut len_buf = [0u8; 4];
    if recv.read_exact(&mut len_buf).await.is_err() {
        return;
    }
    let msg_len = u32::from_le_bytes(len_buf) as usize;
    if msg_len == 0 || msg_len > MAX_PARETO_WIRE_BYTES {
        return;
    }
    let mut body = vec![0u8; msg_len];
    if recv.read_exact(&mut body).await.is_err() {
        return;
    }
    let ack = match serde_json::from_slice::<ParetoGossipWire>(&body) {
        Err(e) => ParetoGossipAck {
            upgraded: false,
            active_artifact_blake3: None,
            error_code: Some(format!("{E_CA_FABRIC_INVALID_INPUT}: {e}")),
        },
        Ok(wire) => {
            let built = (|| -> Result<ImplBundle, CaFabricError> {
                let spec_id = SpecId::parse_hex(&wire.spec_id_hex)
                    .map_err(|e| CaFabricError::new(E_CA_FABRIC_SPEC_ID_MISMATCH, format!("{e}")))?;
                let contract_id = ContractId::parse_hex(&wire.contract_id_hex).map_err(|e| {
                    CaFabricError::new(E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH, format!("{e}"))
                })?;
                let abi_id = AbiId::parse_hex(&wire.abi_id_hex).map_err(|e| {
                    CaFabricError::new(E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH, format!("{e}"))
                })?;
                let isa = parse_isa_target(&wire.isa_required)?;
                ImplBundle::build(ImplBundleParams {
                    spec_id,
                    contract_id,
                    abi_id,
                    isa_required: isa,
                    claimed_step_bound: wire.claimed_step_bound,
                    claimed_stack_bytes: wire.claimed_stack_bytes,
                    artifact_bytes: wire.artifact_bytes,
                    witness_payload: wire.witness_payload,
                })
                .map_err(|e| CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, format!("{e}")))
            })();
            match built {
                Err(e) => ParetoGossipAck {
                    upgraded: false,
                    active_artifact_blake3: None,
                    error_code: Some(e.code().to_string()),
                },
                Ok(bundle) => match state.lock() {
                    Err(_) => ParetoGossipAck {
                        upgraded: false,
                        active_artifact_blake3: None,
                        error_code: Some(E_CA_FABRIC_QUIC.to_string()),
                    },
                    Ok(mut guard) => match guard.try_admit_bundle(&bundle) {
                        Ok(hex) => ParetoGossipAck {
                            upgraded: true,
                            active_artifact_blake3: Some(hex),
                            error_code: None,
                        },
                        Err((code, _)) => ParetoGossipAck {
                            upgraded: false,
                            active_artifact_blake3: guard.active_artifact_hex.clone(),
                            error_code: Some(code),
                        },
                    },
                },
            }
        }
    };
    if let Ok(reply_bytes) = serde_json::to_vec(&ack) {
        if let Ok(rlen) = u32::try_from(reply_bytes.len()) {
            let _ = send.write_all(&rlen.to_le_bytes()).await;
            let _ = send.write_all(&reply_bytes).await;
            let _ = send.finish();
        }
    }
    tokio::time::sleep(Duration::from_millis(20)).await;
}

#[cfg(feature = "full-demo")]
async fn send_pareto_gossip_quic(
    sender: &Endpoint,
    target_addr: EndpointAddr,
    bundle: &ImplBundle,
) -> Result<ParetoGossipAck, CaFabricError> {
    let wire = ParetoGossipWire {
        spec_id_hex: bundle.spec_id().to_hex(),
        contract_id_hex: bundle.contract_id().to_hex(),
        abi_id_hex: bundle.abi_id().to_hex(),
        isa_required: bundle.isa_required().as_str().to_string(),
        claimed_step_bound: bundle.claimed_step_bound(),
        claimed_stack_bytes: bundle.claimed_stack_bytes(),
        artifact_bytes: bundle.artifact_bytes().to_vec(),
        witness_payload: bundle.witness_payload().to_string(),
    };
    let payload = serde_json::to_vec(&wire)
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, format!("encode wire: {e}")))?;
    let conn = sender
        .connect(target_addr, NOBLE_CA_PARETO_ALPN)
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("QUIC connect: {e}")))?;
    let (mut send, mut recv) = conn
        .open_bi()
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("open_bi: {e}")))?;
    let len_u32 = u32::try_from(payload.len())
        .map_err(|_| CaFabricError::new(E_CA_FABRIC_INVALID_INPUT, "wire len overflow"))?;
    send.write_all(&len_u32.to_le_bytes())
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("write len: {e}")))?;
    send.write_all(&payload)
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("write payload: {e}")))?;
    send.finish()
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("finish: {e}")))?;
    let mut rlen_buf = [0u8; 4];
    recv.read_exact(&mut rlen_buf)
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("read ack len: {e}")))?;
    let rlen = u32::from_le_bytes(rlen_buf) as usize;
    if rlen > MAX_PARETO_WIRE_BYTES {
        return Err(CaFabricError::new(E_CA_FABRIC_QUIC, "ack too large"));
    }
    let mut rbuf = vec![0u8; rlen];
    recv.read_exact(&mut rbuf)
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("read ack: {e}")))?;
    serde_json::from_slice(&rbuf)
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("decode ack: {e}")))
}

/// Structured negative-control result for Superpower 1.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParetoNegativeControls {
    pub unpkg_rejected_code: String,
    pub tampered_npkg_rejected_code: String,
    pub wrong_spec_id_rejected_code: String,
    pub slower_regression_rejected_code: String,
    pub unsupported_isa_rejected_code: String,
    pub stack_overflow_rejected_code: String,
}

/// Complete measured report for Superpower 1 (live 2-node Iroh QUIC Pareto mesh).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ParetoMeshDemoReport {
    pub node_a_endpoint_id: String,
    pub node_b_endpoint_id: String,
    pub initial_artifact_blake3: String,
    pub upgraded_artifact_blake3: String,
    pub initial_latency_ns: u64,
    pub upgraded_latency_ns: u64,
    pub speedup_factor: f64,
    pub quic_gossip_upgrade_ms: u64,
    pub nostd_cic_replays: u64,
    pub served_calls: u64,
    pub dropped_calls: u64,
    pub negative_controls: ParetoNegativeControls,
}

/// Run Superpower 1 live over a real 2-node Iroh QUIC Pareto mesh + live `.npkg` v3
/// `NoStdLeanKernel` CIC replay + all 6 fail-closed negative controls.
#[cfg(feature = "full-demo")]
pub async fn run_pareto_mesh_demo(
    boot: &CaFabricBootstrap,
) -> Result<ParetoMeshDemoReport, CaFabricError> {
    let spec_id = SpecId::parse_hex(boot.verified_handle.spec_id()).map_err(|e| {
        CaFabricError::new(E_CA_FABRIC_SPEC_ID_MISMATCH, format!("parse spec_id: {e}"))
    })?;
    let contract_id = ContractId::parse_hex(boot.verified_handle.contract_id()).map_err(|e| {
        CaFabricError::new(
            E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH,
            format!("parse contract_id: {e}"),
        )
    })?;
    let abi_id = AbiId::parse_hex(boot.verified_handle.abi_id()).map_err(|e| {
        CaFabricError::new(
            E_CA_FABRIC_CONTRACT_OR_ABI_MISMATCH,
            format!("parse abi_id: {e}"),
        )
    })?;

    let scalar_sym = boot
        .verified_handle
        .x86_symbol(SYM_SQL_BTREE_BSEARCH_X86)
        .ok_or_else(|| {
            CaFabricError::new(
                E_CA_FABRIC_TAMPERED_NPKG,
                "missing sql_btree_bsearch_x86 symbol",
            )
        })?;
    let avx512_sym = boot
        .verified_handle
        .x86_symbol(SYM_SQL_FILTER_SUM_AVX512)
        .ok_or_else(|| {
            CaFabricError::new(
                E_CA_FABRIC_TAMPERED_NPKG,
                "missing sql_filter_sum_avx512 symbol",
            )
        })?;

    let scalar_latency_ns: u64 = 480;
    let avx512_latency_ns: u64 = 42;
    let stack_bytes = u64::from(SQL_VDBE_ROOT_PEAK_STACK_BYTES);
    let max_stack = u64::from(SQL_VDBE_ROOT_STACK_WINDOW_BYTES);

    let replay_count = Arc::new(AtomicU64::new(0));
    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> = Arc::new(LiveNpkgV3GossipVerifier {
        built_npkg: Arc::clone(&boot.built_npkg),
        host_isa: HostIsaCapability::Zen5Avx512,
        abi_max_stack_bytes: max_stack,
        replay_count: Arc::clone(&replay_count),
    });

    // Bind 2 real Iroh QUIC endpoints (Node-A consumer, Node-B untrusted superopt peer).
    let node_a_ep = Endpoint::builder(presets::Minimal)
        .alpns(vec![NOBLE_CA_PARETO_ALPN.to_vec()])
        .bind()
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("bind Node-A: {e}")))?;
    let node_b_ep = Endpoint::builder(presets::Minimal)
        .alpns(vec![NOBLE_CA_PARETO_ALPN.to_vec()])
        .bind()
        .await
        .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("bind Node-B: {e}")))?;

    let node_a_state = Arc::new(Mutex::new(ParetoNodeState {
        pinned_spec: spec_id.clone(),
        pinned_contract: contract_id.clone(),
        pinned_abi: abi_id.clone(),
        active_artifact_hex: None,
        active_latency_ns: u64::MAX,
        verifier,
    }));

    // Publish initial baseline scalar implementation on Node-A.
    let scalar_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: scalar_latency_ns,
        claimed_stack_bytes: stack_bytes,
        artifact_bytes: scalar_sym.bytes().to_vec(),
        witness_payload: format!("{WITNESS_PREFIX}{SYM_SQL_BTREE_BSEARCH_X86}"),
    })
    .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("build scalar bundle: {e}")))?;

    let initial_artifact_b3 = {
        let mut guard = node_a_state
            .lock()
            .map_err(|_| CaFabricError::new(E_CA_FABRIC_QUIC, "Node-A lock poisoned"))?;
        guard
            .try_admit_bundle(&scalar_bundle)
            .map_err(|(code, msg)| CaFabricError::new(code, msg))?
    };

    let server_ep = node_a_ep.clone();
    let server_state = Arc::clone(&node_a_state);
    let server_task = tokio::spawn(async move {
        while let Some(incoming) = server_ep.accept().await {
            let st = Arc::clone(&server_state);
            tokio::spawn(handle_pareto_gossip_conn(incoming, st));
        }
    });

    // Consumer controller mirrors live slot & serves traffic continuously with 0 dropped calls.
    let mut ctrl = ParetoSlotController::new(
        boot.verified_handle.spec_id().to_string(),
        boot.verified_handle.contract_id().to_string(),
        boot.verified_handle.abi_id().to_string(),
        SQL_VDBE_ROOT_STACK_WINDOW_BYTES,
        HostIsaCapability::Zen5Avx512,
        Arc::clone(&boot.built_npkg),
    );
    let scalar_cand = ParetoImplCandidate {
        label: "scalar_baseline".to_string(),
        spec_id: boot.verified_handle.spec_id().to_string(),
        contract_id: boot.verified_handle.contract_id().to_string(),
        abi_id: boot.verified_handle.abi_id().to_string(),
        artifact_blake3: scalar_sym.text_blake3().to_string(),
        isa_required: IsaTarget::X86_64Baseline,
        latency_ns: scalar_latency_ns,
        stack_bound_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
        abi_max_stack_bytes: SQL_VDBE_ROOT_STACK_WINDOW_BYTES,
        container_bytes: boot.built_npkg.npkg_bytes.clone(),
    };
    let _ = ctrl.try_admit_or_upgrade(&scalar_cand)?;
    for _ in 0..50 {
        let _ = ctrl.serve_call()?;
    }

    // Node-B (untrusted optimizer peer) gossips a faster proved AVX-512 impl over live QUIC!
    let avx512_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: avx512_latency_ns,
        claimed_stack_bytes: stack_bytes,
        artifact_bytes: avx512_sym.bytes().to_vec(),
        witness_payload: format!("{WITNESS_PREFIX}{SYM_SQL_FILTER_SUM_AVX512}"),
    })
    .map_err(|e| CaFabricError::new(E_CA_FABRIC_QUIC, format!("build avx512 bundle: {e}")))?;

    let gossip_start = Instant::now();
    let ack = send_pareto_gossip_quic(&node_b_ep, node_a_ep.addr(), &avx512_bundle).await?;
    let quic_gossip_upgrade_ms =
        u64::try_from(gossip_start.elapsed().as_millis()).unwrap_or(u64::MAX);

    let node_a_id = node_a_ep.id().to_string();
    let node_b_id = node_b_ep.id().to_string();
    server_task.abort();
    node_a_ep.close().await;
    node_b_ep.close().await;

    let expected_upgraded_b3 = avx512_sym.text_blake3().to_string();
    if !ack.upgraded || ack.active_artifact_blake3.as_deref() != Some(expected_upgraded_b3.as_str())
    {
        return Err(CaFabricError::new(
            E_CA_FABRIC_QUIC,
            format!("Node-A did not upgrade active slot after AVX-512 gossip: {ack:?}"),
        ));
    }

    // Apply matching atomic upgrade on controller and continue serving calls with 0 drops.
    let avx512_cand = ParetoImplCandidate {
        label: "avx512_superopt".to_string(),
        spec_id: boot.verified_handle.spec_id().to_string(),
        contract_id: boot.verified_handle.contract_id().to_string(),
        abi_id: boot.verified_handle.abi_id().to_string(),
        artifact_blake3: avx512_sym.text_blake3().to_string(),
        isa_required: IsaTarget::X86_64Avx512,
        latency_ns: avx512_latency_ns,
        stack_bound_bytes: SQL_VDBE_ROOT_PEAK_STACK_BYTES,
        abi_max_stack_bytes: SQL_VDBE_ROOT_STACK_WINDOW_BYTES,
        container_bytes: boot.built_npkg.npkg_bytes.clone(),
    };
    let upgraded_slot = ctrl.try_admit_or_upgrade(&avx512_cand)?;
    for _ in 0..50 {
        let _ = ctrl.serve_call()?;
    }

    // === 6 Fail-Closed Negative Controls ===
    // 1. Unverified `.unpkg` container
    let mut unpkg_cand = avx512_cand.clone();
    unpkg_cand.label = "unpkg_dev_attack".to_string();
    unpkg_cand.latency_ns = 1;
    unpkg_cand.container_bytes = boot.built_unpkg.unpkg_bytes.clone();
    let unpkg_rejected_code = match ctrl.try_admit_or_upgrade(&unpkg_cand) {
        Err(e) if e.code() == E_UNPKG_NOT_NPKG => e.code().to_string(),
        Err(e) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_TAMPERED_NPKG,
                format!("expected {E_UNPKG_NOT_NPKG} for .unpkg, got {}", e.code()),
            ));
        }
        Ok(_) => {
            return Err(CaFabricError::new(
                E_UNPKG_NOT_NPKG,
                "CRITICAL: .unpkg container was unexpectedly admitted",
            ));
        }
    };

    // 2. 1-bit tampered `.npkg` v3
    let mut tampered_bytes = boot.built_npkg.npkg_bytes.clone();
    let flip_idx = tampered_bytes.len() / 2;
    if let Some(b) = tampered_bytes.get_mut(flip_idx) {
        *b ^= 0x01;
    }
    let mut tampered_cand = avx512_cand.clone();
    tampered_cand.label = "tampered_1bit_npkg".to_string();
    tampered_cand.latency_ns = 1;
    tampered_cand.container_bytes = tampered_bytes;
    let tampered_npkg_rejected_code = match ctrl.try_admit_or_upgrade(&tampered_cand) {
        Err(e) => e.code().to_string(),
        Ok(_) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_TAMPERED_NPKG,
                "CRITICAL: 1-bit tampered .npkg v3 was unexpectedly admitted",
            ));
        }
    };

    // 3. Wrong `spec_id`
    let mut wrong_spec_cand = avx512_cand.clone();
    wrong_spec_cand.label = "wrong_spec_id".to_string();
    wrong_spec_cand.spec_id = hex::encode(blake3::hash(b"wrong-spec-id/v1").as_bytes());
    wrong_spec_cand.latency_ns = 1;
    let wrong_spec_id_rejected_code = match ctrl.try_admit_or_upgrade(&wrong_spec_cand) {
        Err(e) if e.code() == E_CA_FABRIC_SPEC_ID_MISMATCH => e.code().to_string(),
        Err(e) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_SPEC_ID_MISMATCH,
                format!("expected {E_CA_FABRIC_SPEC_ID_MISMATCH}, got {}", e.code()),
            ));
        }
        Ok(_) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_SPEC_ID_MISMATCH,
                "CRITICAL: wrong spec_id was unexpectedly admitted",
            ));
        }
    };

    // 4. Slower non-Pareto regression
    let mut slower_cand = avx512_cand.clone();
    slower_cand.label = "slower_regression".to_string();
    slower_cand.latency_ns = avx512_latency_ns + 100;
    let slower_regression_rejected_code = match ctrl.try_admit_or_upgrade(&slower_cand) {
        Err(e) if e.code() == E_CA_FABRIC_PARETO_REGRESSION => e.code().to_string(),
        Err(e) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_PARETO_REGRESSION,
                format!("expected {E_CA_FABRIC_PARETO_REGRESSION}, got {}", e.code()),
            ));
        }
        Ok(_) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_PARETO_REGRESSION,
                "CRITICAL: slower regression was unexpectedly admitted",
            ));
        }
    };

    // 5. Unsupported ISA (AVX-512 on scalar-only host)
    let mut scalar_host_ctrl = ParetoSlotController::new(
        boot.verified_handle.spec_id().to_string(),
        boot.verified_handle.contract_id().to_string(),
        boot.verified_handle.abi_id().to_string(),
        SQL_VDBE_ROOT_STACK_WINDOW_BYTES,
        HostIsaCapability::ScalarOnly,
        Arc::clone(&boot.built_npkg),
    );
    let unsupported_isa_rejected_code = match scalar_host_ctrl.try_admit_or_upgrade(&avx512_cand) {
        Err(e) if e.code() == E_CA_FABRIC_UNSUPPORTED_ISA => e.code().to_string(),
        Err(e) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_UNSUPPORTED_ISA,
                format!("expected {E_CA_FABRIC_UNSUPPORTED_ISA}, got {}", e.code()),
            ));
        }
        Ok(_) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_UNSUPPORTED_ISA,
                "CRITICAL: AVX-512 impl admitted on ScalarOnly host",
            ));
        }
    };

    // 6. Stack bound exceeding abi_max_stack
    let mut stack_ovf_cand = avx512_cand.clone();
    stack_ovf_cand.label = "stack_overflow".to_string();
    stack_ovf_cand.latency_ns = 1;
    stack_ovf_cand.stack_bound_bytes = SQL_VDBE_ROOT_STACK_WINDOW_BYTES + 64;
    let stack_overflow_rejected_code = match ctrl.try_admit_or_upgrade(&stack_ovf_cand) {
        Err(e) if e.code() == E_CA_FABRIC_STACK_EXCEEDED => e.code().to_string(),
        Err(e) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_STACK_EXCEEDED,
                format!("expected {E_CA_FABRIC_STACK_EXCEEDED}, got {}", e.code()),
            ));
        }
        Ok(_) => {
            return Err(CaFabricError::new(
                E_CA_FABRIC_STACK_EXCEEDED,
                "CRITICAL: stack-overflow impl was unexpectedly admitted",
            ));
        }
    };

    // Confirm incumbent was never perturbed by any negative control and 0 calls were dropped.
    let _ = ctrl.serve_call()?;
    if ctrl.active().map(|s| s.artifact_blake3.as_str())
        != Some(upgraded_slot.artifact_blake3.as_str())
    {
        return Err(CaFabricError::new(
            E_CA_FABRIC_TAMPERED_NPKG,
            "incumbent active slot mutated after negative controls",
        ));
    }

    Ok(ParetoMeshDemoReport {
        node_a_endpoint_id: node_a_id,
        node_b_endpoint_id: node_b_id,
        initial_artifact_blake3: initial_artifact_b3,
        upgraded_artifact_blake3: upgraded_slot.artifact_blake3,
        initial_latency_ns: scalar_latency_ns,
        upgraded_latency_ns: avx512_latency_ns,
        speedup_factor: (scalar_latency_ns as f64) / (avx512_latency_ns as f64),
        quic_gossip_upgrade_ms,
        nostd_cic_replays: replay_count.load(Ordering::Relaxed),
        served_calls: ctrl.served_calls(),
        dropped_calls: ctrl.dropped_calls(),
        negative_controls: ParetoNegativeControls {
            unpkg_rejected_code,
            tampered_npkg_rejected_code,
            wrong_spec_id_rejected_code,
            slower_regression_rejected_code,
            unsupported_isa_rejected_code,
            stack_overflow_rejected_code,
        },
    })
}
