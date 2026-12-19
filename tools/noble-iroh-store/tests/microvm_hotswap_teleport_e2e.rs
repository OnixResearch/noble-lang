#![forbid(unsafe_code)]
//! Live Multi-Peer Iroh QUIC E2E Tests for:
//! 1. Zero-Downtime Verified Kernel Hot-Swap (`c_new ⊑ c_old`) under concurrent live traffic
//! 2. Sub-ms Pointer-Free Cross-Node MicroVM `World` Teleport (`RUNNING -> FROZEN -> TRANSFERRED -> RESUMED`)
//! 3. Cross-ISA (`x86_64` ↔ `wasm32`) pointer-free `World` snapshot portability & boundary controls
//!
//! Strictly outside Noble's TCB. Always uses fresh isolated tempdirs (never touches any
//! host systemd service state directory).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

use noble_iroh_store::core::{
    AbiId, AdmissionReceipt, AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32,
    CalleeBindingParams, CalleeBindingRecord, CertifiedCheckerMetadata, ContractId, ImplBundle,
    ImplBundleParams, IsaTarget, PeakStackBinding, SpecId,
};
use noble_iroh_store::microvm_teleport::{
    compute_world_blake3, decode_wasm_sleb128_i64_strict, decode_wasm_uleb128_u32_strict,
    emit_portable_world_step_wasm_module, execute_world_step_native,
    verify_cross_isa_world_parity, HotSwapCandidate, LiveKernelHotSwapController,
    MicroVmTeleportNode, MicroVmWorldRegistry, PinnedKernelIdentity, SipCapRights,
    SipLifecycleState, VerifiedWorldSnapshot, WorldEnvelopeSealParams, WorldTeleportEnvelope,
    ERR_ABI_MISMATCH, ERR_ADMISSION_REJECTED, ERR_CONTRACT_MISMATCH, ERR_CROSS_ISA_DIVERGENCE,
    ERR_ENVELOPE_SEAL_MISMATCH, ERR_HOTSWAP_ESCALATION, ERR_HOTSWAP_REGRESSION,
    ERR_INVALID_STATE_TRANSITION, ERR_SIP_REPLAY, ERR_SIP_TRANSFERRED, ERR_SPEC_MISMATCH,
    ERR_WORLD_ARENA_INVALID, ERR_WORLD_DIGEST_MISMATCH, MAX_WORLD_ARENA_BYTES,
    MIN_WORLD_ARENA_BYTES,
};
use noble_verify_core::evidence::{
    AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
    ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
    SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
};
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
};

static E2E_SEQ: AtomicU64 = AtomicU64::new(1);
const PROOF_PREFIX: &str = "NOBLE-UVM-PROOF";

const ART_V1_BASELINE: &[u8] = b"\x48\x31\xc0\x48\xff\xc0\x48\xff\xc8\x90\x90\x90\xc3";
const ART_V2_FAST: &[u8] = b"\x31\xc0\xc3";
const ART_V3_PATCH: &[u8] = b"\x31\xc0\x90\xc3";
const ART_EVIL_ESCALATE: &[u8] = b"\x31\xd2\xc3";
const ART_UNVERIFIED: &[u8] = b"\xcc\xc3";
const ART_REGRESS: &[u8] = b"\x90\x90\x90\x90\x31\xc0\xc3";

struct TempWorkDir(PathBuf);

impl TempWorkDir {
    fn new(label: &str) -> Self {
        let seq = E2E_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-uvm-teleport-{label}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create fresh test tempdir");
        Self(dir)
    }

    fn path(&self) -> PathBuf {
        self.0.clone()
    }
}

impl Drop for TempWorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn mint_receipt(bundle: &ImplBundle, step: u64, stack: u64) -> AdmissionReceipt {
    let checker = *blake3::hash(b"uvm-hotswap-teleport-e2e-checker").as_bytes();
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("policy");
    let dom = InputDomain::new("unit", BTreeMap::new()).expect("domain");
    let step_b = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom.clone(),
        BoundExpr::Const(step),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "UvmTeleportE2E.step",
    )
    .expect("step bound");
    let stack_b = ProvenBound::new(
        ResourceUnit::StackBytes,
        dom,
        BoundExpr::Const(stack),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "UvmTeleportE2E.stack",
    )
    .expect("stack bound");
    let thm = |n: &str| {
        TheoremRef::new("UvmTeleportE2E", n, *blake3::hash(n.as_bytes()).as_bytes())
            .expect("theorem ref")
    };
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let auth = policy
        .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
        .expect("authority");
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "uvm_teleport_e2e".to_string(),
            artifact_blake3: *bundle.artifact_blake3().as_bytes(),
            source_ssa_blake3: *blake3::hash(b"uvm_teleport_ssa").as_bytes(),
            spec_id: Some(spec_bytes),
            checker_digest: checker,
            statement_authority: auth,
        },
        ExecutionModel::X86_64StoreWorld,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret")),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out")),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")),
                private_frame_extent: PropertyStatus::Established(thm("frame")),
                stack_safety: PropertyStatus::Established(thm("ss")),
                return_slot_integrity: PropertyStatus::Established(thm("rs")),
                region_frame_disjointness: PropertyStatus::Established(thm("rd")),
                stack_bound: PropertyStatus::Established(stack_b.clone()),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id: spec_bytes,
                behavioral_spec_ref: thm("spec"),
            }),
            termination: PropertyStatus::Established(thm("term")),
            execution_bound: ResourceEvidence::proven(step_b),
            access_safety: PropertyStatus::Established(thm("acc")),
            abi_restoration: PropertyStatus::Established(thm("abi")),
            leakage: None,
        },
    )
    .expect("evidence");
    let cap = policy
        .authorize(&ev, ReleaseProfile::CallableCallee)
        .expect("capability");
    let binding = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: bundle.contract_id().clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("peakStack", stack).expect("peak stack"),
        transitive_deps: Vec::new(),
    })
    .expect("binding");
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
            checker_summary: "uvm-hotswap-teleport-e2e".to_string(),
        },
    )
    .expect("receipt")
}

struct DeterministicProofVerifier;

impl AdmissionVerifierPort for DeterministicProofVerifier {
    fn verify_bundle(&self, bundle: &ImplBundle) -> AdmissionVerdict {
        match parse_proof_witness(bundle.witness_payload()) {
            Some((step, stack)) => {
                AdmissionVerdict::Verified(Box::new(mint_receipt(bundle, step, stack)))
            }
            None => AdmissionVerdict::Rejected {
                code: "E_UVM_UNVERIFIABLE_WITNESS".to_string(),
                reason: "witness failed deterministic proof replay".to_string(),
            },
        }
    }
}

fn parse_proof_witness(witness: &str) -> Option<(u64, u64)> {
    let mut parts = witness.split_whitespace();
    if parts.next()? != PROOF_PREFIX {
        return None;
    }
    let step = parts.next()?.strip_prefix("step=")?.parse().ok()?;
    let stack = parts.next()?.strip_prefix("stack=")?.parse().ok()?;
    if parts.next().is_some() {
        return None;
    }
    Some((step, stack))
}

fn make_identity(tag: &str) -> PinnedKernelIdentity {
    PinnedKernelIdentity::new(
        SpecId::from_digest(Blake3Hex32::of_bytes(format!("spec:{tag}").as_bytes())),
        ContractId::from_digest(Blake3Hex32::of_bytes(format!("contract:{tag}").as_bytes())),
        AbiId::from_digest(Blake3Hex32::of_bytes(format!("abi:{tag}").as_bytes())),
    )
}

fn make_bundle(
    id: &PinnedKernelIdentity,
    claimed: (u64, u64),
    proven: Option<(u64, u64)>,
    artifact: &[u8],
) -> ImplBundle {
    let witness = match proven {
        Some((step, stack)) => format!("{PROOF_PREFIX} step={step} stack={stack}"),
        None => "UNVERIFIED-GARBAGE".to_string(),
    };
    ImplBundle::build(ImplBundleParams {
        spec_id: id.spec_id().clone(),
        contract_id: id.contract_id().clone(),
        abi_id: id.abi_id().clone(),
        isa_required: IsaTarget::X86_64Avx512,
        claimed_step_bound: claimed.0,
        claimed_stack_bytes: claimed.1,
        artifact_bytes: artifact.to_vec(),
        witness_payload: witness,
    })
    .expect("build ImplBundle")
}

fn make_deterministic_arena(len: usize, seed: u64) -> Vec<u8> {
    assert_eq!(len % 8, 0);
    let mut out = vec![0u8; len];
    let mut s = seed ^ 0x517c_c1b7_2722_0a95;
    for chunk in out.chunks_exact_mut(8) {
        s = s.wrapping_mul(0x2545_f491_4f6c_dd1d).wrapping_add(0x9e37_79b9_7f4a_7c15);
        chunk.copy_from_slice(&s.to_le_bytes());
    }
    out
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn live_zero_downtime_verified_hotswap_over_iroh_quic() {
    let dir_a = TempWorkDir::new("hotswap-a");
    let dir_b = TempWorkDir::new("hotswap-b");

    let id = make_identity("kv-router-v1");
    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> =
        Arc::new(DeterministicProofVerifier);

    let initial_caps = SipCapRights::from_bits(
        SipCapRights::CAP_READ_ARENA
            | SipCapRights::CAP_WRITE_ARENA
            | SipCapRights::CAP_IPC_SEND
            | SipCapRights::CAP_NET_TX
            | SipCapRights::CAP_TELEPORT_MIGRATE
            | SipCapRights::CAP_HOTSWAP_ACCEPT,
    )
    .expect("initial caps");

    let baseline_v1 = make_bundle(&id, (200, 128), Some((200, 128)), ART_V1_BASELINE);

    let hotswap_a = Arc::new(
        LiveKernelHotSwapController::new_with_initial_bundle(
            id.clone(),
            baseline_v1.clone(),
            initial_caps,
            1,
            verifier.as_ref(),
        )
        .expect("init hotswap A"),
    );
    let hotswap_b = Arc::new(
        LiveKernelHotSwapController::new_with_initial_bundle(
            id.clone(),
            baseline_v1,
            initial_caps,
            1,
            verifier.as_ref(),
        )
        .expect("init hotswap B"),
    );

    let world_a = Arc::new(MicroVmWorldRegistry::new(id.clone(), initial_caps));
    let world_b = Arc::new(MicroVmWorldRegistry::new(id.clone(), initial_caps));

    let node_a = MicroVmTeleportNode::bind_loopback(
        dir_a.path(),
        Arc::clone(&hotswap_a),
        world_a,
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node A");
    let node_b = MicroVmTeleportNode::bind_loopback(
        dir_b.path(),
        Arc::clone(&hotswap_b),
        world_b,
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node B");

    let server_a = node_a.spawn_server();
    let server_b = node_b.spawn_server();

    let link_a_to_b = node_a
        .connect_peer(node_b.endpoint_addr())
        .await
        .expect("connect A -> B over Iroh QUIC");

    // Precompute reference spec output for determinism verification across hot-swap.
    let ref_out_42 = hotswap_b
        .execute_request(42)
        .expect("baseline execute")
        .output_word;

    // Launch 4 concurrent live SIP request workers continuously firing requests into Node B.
    let stop_flag = Arc::new(AtomicBool::new(false));
    let served_total = Arc::new(AtomicU64::new(0));
    let dropped_total = Arc::new(AtomicU64::new(0));
    let seen_gen1 = Arc::new(AtomicU64::new(0));
    let seen_gen2 = Arc::new(AtomicU64::new(0));

    let mut worker_handles = Vec::new();
    for worker_id in 0u64..4 {
        let hs = Arc::clone(&hotswap_b);
        let stop = Arc::clone(&stop_flag);
        let served = Arc::clone(&served_total);
        let dropped = Arc::clone(&dropped_total);
        let g1 = Arc::clone(&seen_gen1);
        let g2 = Arc::clone(&seen_gen2);
        worker_handles.push(tokio::spawn(async move {
            let mut seq = 0u64;
            while !stop.load(Ordering::Relaxed) {
                let input = if seq.is_multiple_of(16) {
                    42
                } else {
                    (worker_id << 32) ^ seq
                };
                match hs.execute_request(input) {
                    Ok(res) => {
                        if input == 42 {
                            assert_eq!(
                                res.output_word, ref_out_42,
                                "spec output must remain invariant across hot-swap"
                            );
                        }
                        if res.generation == 1 {
                            g1.fetch_add(1, Ordering::Relaxed);
                        } else if res.generation == 2 {
                            g2.fetch_add(1, Ordering::Relaxed);
                        }
                        served.fetch_add(1, Ordering::Relaxed);
                    }
                    Err(_) => {
                        dropped.fetch_add(1, Ordering::Relaxed);
                    }
                }
                seq = seq.wrapping_add(1);
                if seq.is_multiple_of(64) {
                    tokio::task::yield_now().await;
                }
            }
        }));
    }

    // Wait until workers have served live traffic on generation 1.
    while seen_gen1.load(Ordering::Relaxed) < 200 {
        tokio::time::sleep(Duration::from_millis(1)).await;
    }

    // Stream strictly faster, capability-attenuated verified kernel v2 over real Iroh QUIC!
    // Attenuates away CAP_IPC_SEND and CAP_NET_TX while retaining CAP_HOTSWAP_ACCEPT.
    let attenuated_v2_caps = SipCapRights::from_bits(
        SipCapRights::CAP_READ_ARENA
            | SipCapRights::CAP_WRITE_ARENA
            | SipCapRights::CAP_TELEPORT_MIGRATE
            | SipCapRights::CAP_HOTSWAP_ACCEPT,
    )
    .expect("v2 caps");
    let fast_v2 = make_bundle(&id, (72, 64), Some((72, 64)), ART_V2_FAST);
    let cand_v2 = HotSwapCandidate::new(fast_v2.clone(), attenuated_v2_caps, 2);

    let swap_t0 = Instant::now();
    let ack = link_a_to_b
        .send_hotswap_candidate(&cand_v2)
        .await
        .expect("verified faster v2 hot-swap must succeed over Iroh QUIC");
    let swap_ms = swap_t0.elapsed().as_secs_f64() * 1000.0;

    assert_eq!(ack.previous_generation, 1);
    assert_eq!(ack.new_generation, 2);
    assert_eq!(ack.previous_version, 1);
    assert_eq!(ack.new_version, 2);
    assert_eq!(ack.new_step_bound, 72);
    assert_eq!(ack.new_stack_bytes, 64);
    assert_eq!(ack.new_cap_rights_bits, attenuated_v2_caps.bits());
    assert_eq!(ack.new_artifact_blake3, fast_v2.artifact_blake3().to_hex());

    // Let live traffic observe generation 2 cleanly.
    while seen_gen2.load(Ordering::Relaxed) < 200 {
        tokio::time::sleep(Duration::from_millis(1)).await;
    }

    stop_flag.store(true, Ordering::Relaxed);
    for h in worker_handles {
        h.await.expect("join traffic worker");
    }

    let total_served = served_total.load(Ordering::Relaxed);
    let total_dropped = dropped_total.load(Ordering::Relaxed);
    assert_eq!(total_dropped, 0, "zero dropped requests required during hot-swap");
    assert!(total_served >= 400, "expected >=400 live requests, got {total_served}");
    assert!(seen_gen1.load(Ordering::Relaxed) >= 200);
    assert!(seen_gen2.load(Ordering::Relaxed) >= 200);

    let active_after_v2 = hotswap_b.active_slot().expect("active slot");
    assert_eq!(active_after_v2.generation(), 2);
    assert_eq!(active_after_v2.proven_step_bound_at_min(), 72);
    assert_eq!(active_after_v2.proven_stack_bytes(), 64);
    assert_eq!(active_after_v2.cap_rights(), attenuated_v2_caps);
    assert_eq!(active_after_v2.artifact_blake3(), fast_v2.artifact_blake3());

    // -----------------------------------------------------------------------
    // Adversarial Fail-Closed Negative Controls Over Real Iroh QUIC
    // -----------------------------------------------------------------------

    // 1. Capability escalation (trying to re-acquire CAP_NET_TX dropped in v2) -> ERR_HOTSWAP_ESCALATION
    let escalated_caps = SipCapRights::from_bits(
        attenuated_v2_caps.bits() | SipCapRights::CAP_NET_TX,
    )
    .expect("escalated caps");
    let esc_bundle = make_bundle(&id, (40, 32), Some((40, 32)), ART_EVIL_ESCALATE);
    let err = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(esc_bundle, escalated_caps, 3))
        .await
        .expect_err("capability escalation must fail closed");
    assert_eq!(err.code(), ERR_HOTSWAP_ESCALATION);

    // 2. Spoofed spec_id -> ERR_SPEC_MISMATCH
    let wrong_spec_id = PinnedKernelIdentity::new(
        SpecId::from_digest(Blake3Hex32::of_bytes(b"spec:evil-spoof")),
        id.contract_id().clone(),
        id.abi_id().clone(),
    );
    let wrong_spec_bundle = make_bundle(&wrong_spec_id, (40, 32), Some((40, 32)), ART_V3_PATCH);
    let err = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(
            wrong_spec_bundle,
            attenuated_v2_caps,
            3,
        ))
        .await
        .expect_err("spoofed spec_id must fail closed");
    assert_eq!(err.code(), ERR_SPEC_MISMATCH);

    // 3. Spoofed contract_id -> ERR_CONTRACT_MISMATCH
    let wrong_contract_id = PinnedKernelIdentity::new(
        id.spec_id().clone(),
        ContractId::from_digest(Blake3Hex32::of_bytes(b"contract:evil-spoof")),
        id.abi_id().clone(),
    );
    let wrong_contract_bundle =
        make_bundle(&wrong_contract_id, (40, 32), Some((40, 32)), ART_V3_PATCH);
    let err = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(
            wrong_contract_bundle,
            attenuated_v2_caps,
            3,
        ))
        .await
        .expect_err("spoofed contract_id must fail closed");
    assert_eq!(err.code(), ERR_CONTRACT_MISMATCH);

    // 4. Spoofed abi_id -> ERR_ABI_MISMATCH
    let wrong_abi_id = PinnedKernelIdentity::new(
        id.spec_id().clone(),
        id.contract_id().clone(),
        AbiId::from_digest(Blake3Hex32::of_bytes(b"abi:evil-spoof")),
    );
    let wrong_abi_bundle = make_bundle(&wrong_abi_id, (40, 32), Some((40, 32)), ART_V3_PATCH);
    let err = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(
            wrong_abi_bundle,
            attenuated_v2_caps,
            3,
        ))
        .await
        .expect_err("spoofed abi_id must fail closed");
    assert_eq!(err.code(), ERR_ABI_MISMATCH);

    // 5. Failed verifier admission -> ERR_ADMISSION_REJECTED
    let unverified_bundle = make_bundle(&id, (30, 32), None, ART_UNVERIFIED);
    let err = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(
            unverified_bundle,
            attenuated_v2_caps,
            3,
        ))
        .await
        .expect_err("unverifiable witness must fail closed");
    assert_eq!(err.code(), ERR_ADMISSION_REJECTED);

    // 6. Forged cost claim below proven bound -> ERR_ADMISSION_REJECTED
    let forged_claim_bundle = make_bundle(&id, (10, 32), Some((50, 32)), ART_V3_PATCH);
    let err = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(
            forged_claim_bundle,
            attenuated_v2_caps,
            3,
        ))
        .await
        .expect_err("forged cost claim below proven must fail closed");
    assert_eq!(err.code(), ERR_ADMISSION_REJECTED);

    // 7. Regressing candidate (worse step bound even with higher version) -> ERR_HOTSWAP_REGRESSION
    let regress_bundle = make_bundle(&id, (150, 64), Some((150, 64)), ART_REGRESS);
    let err = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(
            regress_bundle,
            attenuated_v2_caps,
            3,
        ))
        .await
        .expect_err("regressing candidate must fail closed");
    assert_eq!(err.code(), ERR_HOTSWAP_REGRESSION);

    // Verify NONE of the 7 adversarial candidates disturbed the active slot!
    let still_v2 = hotswap_b.active_slot().expect("active slot untouched");
    assert_eq!(still_v2.generation(), 2);
    assert_eq!(still_v2.artifact_blake3(), fast_v2.artifact_blake3());
    assert_eq!(still_v2.cap_rights(), attenuated_v2_caps);

    // 8. Positive control: non-regressing version advance that ALSO revokes CAP_HOTSWAP_ACCEPT,
    // permanently sealing the slot against any future hot-swaps.
    let v3_caps =
        SipCapRights::from_bits(SipCapRights::CAP_READ_ARENA | SipCapRights::CAP_WRITE_ARENA)
            .expect("v3 caps");
    let v3_patch = make_bundle(&id, (72, 64), Some((72, 64)), ART_V3_PATCH);
    let ack3 = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(v3_patch.clone(), v3_caps, 3))
        .await
        .expect("non-regressing v3 version advance must succeed");
    assert_eq!(ack3.new_generation, 3);
    assert_eq!(ack3.new_version, 3);
    assert_eq!(ack3.new_cap_rights_bits, v3_caps.bits());

    // 9. Negative control: after CAP_HOTSWAP_ACCEPT is revoked on v3, even a strictly faster
    // verified v4 candidate with subset caps MUST fail closed with ERR_HOTSWAP_ESCALATION!
    let v4_faster = make_bundle(&id, (32, 32), Some((32, 32)), ART_V2_FAST);
    let err = link_a_to_b
        .send_hotswap_candidate(&HotSwapCandidate::new(v4_faster, v3_caps, 4))
        .await
        .expect_err("hot-swap after revoking CAP_HOTSWAP_ACCEPT must fail closed");
    assert_eq!(err.code(), ERR_HOTSWAP_ESCALATION);
    let still_v3 = hotswap_b.active_slot().expect("v3 remains locked");
    assert_eq!(still_v3.generation(), 3);
    assert_eq!(still_v3.artifact_blake3(), v3_patch.artifact_blake3());

    eprintln!(
        "[uvm-hotswap-e2e] live QUIC hot-swap v1->v2={swap_ms:.3} ms | served={total_served} dropped=0 | gen1={} gen2={} | 8/8 negative controls (incl. revoked CAP_HOTSWAP_ACCEPT) rejected fail-closed",
        seen_gen1.load(Ordering::Relaxed),
        seen_gen2.load(Ordering::Relaxed),
    );

    server_a.shutdown().await;
    server_b.shutdown().await;
}

#[tokio::test(flavor = "multi_thread", worker_threads = 4)]
async fn live_subms_pointer_free_world_teleport_over_iroh_quic() {
    let dir_a = TempWorkDir::new("teleport-a");
    let dir_b = TempWorkDir::new("teleport-b");

    let id = make_identity("linear-world-sip");
    let verifier: Arc<dyn AdmissionVerifierPort + Send + Sync> =
        Arc::new(DeterministicProofVerifier);
    let node_ceiling_caps = SipCapRights::from_bits(
        SipCapRights::CAP_READ_ARENA
            | SipCapRights::CAP_WRITE_ARENA
            | SipCapRights::CAP_TELEPORT_MIGRATE
            | SipCapRights::CAP_HOTSWAP_ACCEPT,
    )
    .expect("ceiling caps");
    let sip_caps = SipCapRights::from_bits(
        SipCapRights::CAP_READ_ARENA
            | SipCapRights::CAP_WRITE_ARENA
            | SipCapRights::CAP_TELEPORT_MIGRATE,
    )
    .expect("sip caps");

    let baseline = make_bundle(&id, (100, 64), Some((100, 64)), ART_V1_BASELINE);
    let hotswap_a = Arc::new(
        LiveKernelHotSwapController::new_with_initial_bundle(
            id.clone(),
            baseline.clone(),
            node_ceiling_caps,
            1,
            verifier.as_ref(),
        )
        .expect("hotswap A"),
    );
    let hotswap_b = Arc::new(
        LiveKernelHotSwapController::new_with_initial_bundle(
            id.clone(),
            baseline,
            node_ceiling_caps,
            1,
            verifier.as_ref(),
        )
        .expect("hotswap B"),
    );

    let world_a = Arc::new(MicroVmWorldRegistry::new(id.clone(), node_ceiling_caps));
    let world_b = Arc::new(MicroVmWorldRegistry::new(id.clone(), node_ceiling_caps));

    let node_a = MicroVmTeleportNode::bind_loopback(
        dir_a.path(),
        hotswap_a,
        Arc::clone(&world_a),
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node A");
    let node_b = MicroVmTeleportNode::bind_loopback(
        dir_b.path(),
        hotswap_b,
        Arc::clone(&world_b),
        Arc::clone(&verifier),
    )
    .await
    .expect("bind node B");

    let server_a = node_a.spawn_server();
    let server_b = node_b.spawn_server();

    let link_a_to_b = node_a
        .connect_peer(node_b.endpoint_addr())
        .await
        .expect("connect A -> B");
    let link_b_to_a = node_b
        .connect_peer(node_a.endpoint_addr())
        .await
        .expect("connect B -> A");

    // 16 KiB flat pointer-free World arena.
    const ARENA_SIZE: usize = 16 * 1024;
    let initial_arena = make_deterministic_arena(ARENA_SIZE, 0xC0DE_2026_1616_0001);
    let initial_cont = 0x1234_5678_9ABC_DEF0u64;
    let inputs: Vec<u64> = (0u64..64)
        .map(|i| i.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_1122_3344)
        .collect();

    // Compute unbroken local ground truth across all 64 steps.
    let mut reference_arena = initial_arena.clone();
    let mut ref_step = 0u64;
    let mut ref_cont = initial_cont;
    for &inp in &inputs {
        let (ns, nc) = execute_world_step_native(&mut reference_arena, ref_step, ref_cont, inp)
            .expect("reference step");
        ref_step = ns;
        ref_cont = nc;
    }
    let expected_final_blake3 = compute_world_blake3(&reference_arena);

    // Spawn SIP on Node A and execute first 32 steps.
    let sip_id = "sip:kv-shard-01";
    let init_out = world_a
        .spawn_sip(sip_id, initial_arena, sip_caps, initial_cont)
        .expect("spawn SIP on A");
    assert_eq!(init_out.state, SipLifecycleState::Running);

    for &inp in &inputs[0..32] {
        let step_out = world_a.step_sip(sip_id, inp).expect("step on A");
        assert_eq!(step_out.state, SipLifecycleState::Running);
    }

    // Freeze on Node A (RUNNING -> FROZEN).
    let frozen_out = world_a.freeze_sip(sip_id).expect("freeze on A");
    assert_eq!(frozen_out.state, SipLifecycleState::Frozen);
    assert_eq!(frozen_out.epoch, 1);
    assert_eq!(frozen_out.step_count, 32);

    // Stepping a FROZEN SIP must fail closed with ERR_INVALID_STATE_TRANSITION.
    let err = world_a
        .step_sip(sip_id, 999)
        .expect_err("step while FROZEN must fail");
    assert_eq!(err.code(), ERR_INVALID_STATE_TRANSITION);

    // Teleport 16 KiB World over real Iroh QUIC from Node A -> Node B!
    let teleport_t0 = Instant::now();
    let (sealed_envelope, ack) = node_a
        .teleport_frozen_sip_via_link(&link_a_to_b, sip_id)
        .await
        .expect("16 KiB World teleport over real Iroh QUIC must succeed");
    let teleport_ms = teleport_t0.elapsed().as_secs_f64() * 1000.0;

    assert_eq!(ack.sip_id, sip_id);
    assert_eq!(ack.state, SipLifecycleState::Resumed);
    assert_eq!(ack.epoch, 1);
    assert_eq!(ack.step_count, 32);
    assert_eq!(ack.world_blake3, frozen_out.world_blake3.to_hex());

    // ZERO SPLIT-BRAIN on Node A: state is TRANSFERRED, ALL local operations fail closed!
    assert_eq!(
        world_a.sip_state(sip_id).expect("state on A"),
        SipLifecycleState::Transferred
    );
    assert_eq!(
        world_a
            .step_sip(sip_id, 1)
            .expect_err("post-transfer step on A must fail")
            .code(),
        ERR_SIP_TRANSFERRED
    );
    assert_eq!(
        world_a
            .freeze_sip(sip_id)
            .expect_err("post-transfer freeze on A must fail")
            .code(),
        ERR_SIP_TRANSFERRED
    );
    assert_eq!(
        world_a
            .seal_and_mark_transferred(sip_id)
            .expect_err("post-transfer double teleport on A must fail")
            .code(),
        ERR_SIP_TRANSFERRED
    );

    // Resume on Node B and execute remaining 32 steps!
    assert_eq!(
        world_b.sip_state(sip_id).expect("state on B"),
        SipLifecycleState::Resumed
    );
    for &inp in &inputs[32..64] {
        let out = world_b.step_sip(sip_id, inp).expect("step resumed SIP on B");
        assert_eq!(out.state, SipLifecycleState::Resumed);
    }
    let final_b = world_b.sip_summary(sip_id).expect("summary on B");
    assert_eq!(final_b.step_count, 64);
    assert_eq!(final_b.continuation_tag, ref_cont);
    assert_eq!(
        final_b.world_blake3, expected_final_blake3,
        "teleported World final BLAKE3 must match unbroken local execution bit-for-bit!"
    );

    // -----------------------------------------------------------------------
    // Adversarial Wire Controls Over Real Iroh QUIC Against Node B
    // -----------------------------------------------------------------------

    // 1. 1-bit World arena tamper -> ERR_WORLD_DIGEST_MISMATCH
    let mut tampered_world = sealed_envelope.clone();
    tampered_world.sip_id = "sip:tampered-1bit".to_string();
    tampered_world.arena_bytes[8192] ^= 0x01;
    let err = link_a_to_b
        .send_world_envelope(&tampered_world)
        .await
        .expect_err("1-bit World arena tamper must fail closed");
    assert_eq!(err.code(), ERR_WORLD_DIGEST_MISMATCH);

    // 2. Envelope metadata tamper (step_count altered without changing seal) -> ERR_ENVELOPE_SEAL_MISMATCH
    let mut tampered_meta = sealed_envelope.clone();
    tampered_meta.step_count = 999;
    let err = link_a_to_b
        .send_world_envelope(&tampered_meta)
        .await
        .expect_err("envelope metadata tamper must fail closed");
    assert_eq!(err.code(), ERR_ENVELOPE_SEAL_MISMATCH);

    // 3. Epoch replay (exact replay of epoch 1 for sip:kv-shard-01) -> ERR_SIP_REPLAY
    let err = link_a_to_b
        .send_world_envelope(&sealed_envelope)
        .await
        .expect_err("epoch replay must fail closed");
    assert_eq!(err.code(), ERR_SIP_REPLAY);

    // 4. Capability escalation in validly re-sealed envelope -> ERR_HOTSWAP_ESCALATION
    let escalated_world_caps =
        SipCapRights::from_bits(sip_caps.bits() | SipCapRights::CAP_NET_TX).expect("esc caps");
    let esc_env = WorldTeleportEnvelope::seal(WorldEnvelopeSealParams {
        identity: id.clone(),
        sip_id: "sip:escalated-world".to_string(),
        epoch: 1,
        cap_rights: escalated_world_caps,
        step_count: 10,
        continuation_tag: 7,
        arena_bytes: make_deterministic_arena(ARENA_SIZE, 77),
    })
    .expect("seal escalated env");
    let err = link_a_to_b
        .send_world_envelope(&esc_env)
        .await
        .expect_err("escalated capability in teleported World must fail closed");
    assert_eq!(err.code(), ERR_HOTSWAP_ESCALATION);

    // 5. Cross-spec substitution -> ERR_SPEC_MISMATCH
    let wrong_spec = PinnedKernelIdentity::new(
        SpecId::from_digest(Blake3Hex32::of_bytes(b"spec:other")),
        id.contract_id().clone(),
        id.abi_id().clone(),
    );
    let wrong_spec_env = WorldTeleportEnvelope::seal(WorldEnvelopeSealParams {
        identity: wrong_spec,
        sip_id: "sip:wrong-spec".to_string(),
        epoch: 1,
        cap_rights: sip_caps,
        step_count: 1,
        continuation_tag: 1,
        arena_bytes: make_deterministic_arena(ARENA_SIZE, 88),
    })
    .expect("seal wrong-spec env");
    let err = link_a_to_b
        .send_world_envelope(&wrong_spec_env)
        .await
        .expect_err("wrong spec_id teleport must fail closed");
    assert_eq!(err.code(), ERR_SPEC_MISMATCH);

    // 6. Returning-SIP capability re-escalation control (P2 hardening):
    // sip:kv-shard-01 left Node A with `sip_caps` (NO CAP_HOTSWAP_ACCEPT). A compromised
    // remote peer trying to return it at epoch 2 with `node_ceiling_caps` (re-escalated
    // CAP_HOTSWAP_ACCEPT) must be rejected fail-closed with ERR_HOTSWAP_ESCALATION!
    let reescalated_return_env = WorldTeleportEnvelope::seal(WorldEnvelopeSealParams {
        identity: id.clone(),
        sip_id: sip_id.to_string(),
        epoch: 2,
        cap_rights: node_ceiling_caps,
        step_count: 64,
        continuation_tag: ref_cont,
        arena_bytes: make_deterministic_arena(ARENA_SIZE, 99),
    })
    .expect("seal re-escalated return env");
    let err = link_b_to_a
        .send_world_envelope(&reescalated_return_env)
        .await
        .expect_err("returning SIP capability re-escalation must fail closed");
    assert_eq!(err.code(), ERR_HOTSWAP_ESCALATION);
    assert_eq!(
        world_a.sip_state(sip_id).expect("still Transferred on A"),
        SipLifecycleState::Transferred
    );

    // 7. Honest multi-hop return teleport (Node B -> Node A at epoch 2): proves monotonic epoch advance.
    let frozen_b = world_b.freeze_sip(sip_id).expect("freeze resumed SIP on B");
    assert_eq!(frozen_b.epoch, 2);
    let (_return_env, return_ack) = node_b
        .teleport_frozen_sip_via_link(&link_b_to_a, sip_id)
        .await
        .expect("return teleport B -> A at epoch 2 must succeed");
    assert_eq!(return_ack.epoch, 2);
    assert_eq!(return_ack.state, SipLifecycleState::Resumed);
    assert_eq!(
        world_b
            .step_sip(sip_id, 1)
            .expect_err("Node B must refuse post-return step")
            .code(),
        ERR_SIP_TRANSFERRED
    );
    let step65_a = world_a
        .step_sip(sip_id, 0xDEAD_BEEF_CAFE_0065)
        .expect("Node A executes step 65 after epoch-2 return");
    assert_eq!(step65_a.step_count, 65);

    // Measure 5 warm 16 KiB teleports over the live Iroh QUIC link for honest latency telemetry.
    let mut warm_latencies_ms = Vec::with_capacity(5);
    for idx in 0u64..5 {
        let bench_sip = format!("sip:bench-16k-{idx}");
        world_a
            .spawn_sip(
                &bench_sip,
                make_deterministic_arena(ARENA_SIZE, 1000 + idx),
                sip_caps,
                idx + 1,
            )
            .expect("spawn bench SIP");
        world_a.freeze_sip(&bench_sip).expect("freeze bench SIP");
        let t0 = Instant::now();
        let (_env, bench_ack) = node_a
            .teleport_frozen_sip_via_link(&link_a_to_b, &bench_sip)
            .await
            .expect("bench teleport");
        warm_latencies_ms.push(t0.elapsed().as_secs_f64() * 1000.0);
        assert_eq!(bench_ack.state, SipLifecycleState::Resumed);
    }
    warm_latencies_ms.sort_by(|a, b| a.total_cmp(b));
    let min_ms = warm_latencies_ms[0];
    let p50_ms = warm_latencies_ms[2];
    let max_ms = warm_latencies_ms[4];

    eprintln!(
        "[uvm-teleport-e2e] 16 KiB live Iroh QUIC teleport={teleport_ms:.3} ms | warm 5x (min={min_ms:.3} ms, p50={p50_ms:.3} ms, max={max_ms:.3} ms) | final_world_blake3={} | 5/5 negative controls + multi-hop epoch 2 PASS",
        final_b.world_blake3.to_hex(),
    );

    server_a.shutdown().await;
    server_b.shutdown().await;
}

#[test]
fn cross_isa_world_snapshot_portability_x86_64_vs_wasm32_and_boundaries() {
    let id = make_identity("cross-isa-portability");
    let caps = SipCapRights::from_bits(
        SipCapRights::CAP_READ_ARENA
            | SipCapRights::CAP_WRITE_ARENA
            | SipCapRights::CAP_TELEPORT_MIGRATE,
    )
    .expect("caps");

    // Verify 4 KiB (min), 16 KiB (typical), and 64 KiB (max) arenas for exact x86_64 == wasm32 parity.
    let inputs: Vec<u64> = (0u64..48)
        .map(|i| i.wrapping_mul(0xD1B5_4A32_D192_ED03) ^ 0xCAFE_BABE_1234_5678)
        .collect();

    for (idx, arena_len) in [MIN_WORLD_ARENA_BYTES, 16 * 1024, MAX_WORLD_ARENA_BYTES]
        .into_iter()
        .enumerate()
    {
        let arena = make_deterministic_arena(arena_len, 0x7777 + idx as u64);
        let env = WorldTeleportEnvelope::seal(WorldEnvelopeSealParams {
            identity: id.clone(),
            sip_id: format!("sip:cross-isa-{arena_len}"),
            epoch: 1,
            cap_rights: caps,
            step_count: 16,
            continuation_tag: 0x0F0E_0D0C_0B0A_0908 ^ (arena_len as u64),
            arena_bytes: arena,
        })
        .expect("seal valid arena");

        // Wire round-trip + whole-input exhaustion check (trailing garbage rejected!).
        let wire = env.to_wire_bytes().expect("encode wire");
        let decoded = WorldTeleportEnvelope::from_wire_bytes(&wire).expect("decode wire");
        assert_eq!(decoded, env);
        let mut with_trailing = wire.clone();
        with_trailing.push(0x00);
        let err = WorldTeleportEnvelope::from_wire_bytes(&with_trailing)
            .expect_err("trailing garbage byte must be rejected");
        assert_eq!(err.code(), ERR_WORLD_ARENA_INVALID);

        let snapshot = VerifiedWorldSnapshot::verify_envelope(decoded, &id, caps)
            .expect("verify snapshot");
        let parity = verify_cross_isa_world_parity(&snapshot, &inputs)
            .expect("x86_64 vs wasm32 bytecode VM parity must match bit-for-bit");
        assert_eq!(parity.steps_executed, inputs.len());
        assert_eq!(parity.native_world_blake3, parity.wasm32_world_blake3);
        assert_eq!(
            parity.native_continuation_tag,
            parity.wasm32_continuation_tag
        );
        assert!(parity.wasm_module_bytes_len > 100);

        // Optional live `bun` WebAssembly.Instance parity check when `BUN_BIN` or `bun` is present.
        if arena_len == 16 * 1024 {
            if let Some((bun_world_hex, bun_cont_hex)) =
                try_run_bun_wasm_parity(&snapshot, &inputs)
            {
                assert_eq!(bun_world_hex, parity.native_world_blake3.to_hex());
                assert_eq!(
                    bun_cont_hex,
                    format!("{:016x}", parity.native_continuation_tag)
                );
                eprintln!(
                    "[uvm-cross-isa] 3-way x86_64 == wasm32-vm == bun-wasm32 parity PASS (16 KiB, {} steps)",
                    inputs.len()
                );
            } else {
                eprintln!(
                    "[uvm-cross-isa] 2-way x86_64 == wasm32-vm parity PASS ({arena_len} B, {} steps, wasm={} B)",
                    inputs.len(),
                    parity.wasm_module_bytes_len,
                );
            }
        }
    }

    // Boundary rejections: < 4 KiB and > 64 KiB must fail closed.
    for bad_len in [MIN_WORLD_ARENA_BYTES - 8, MAX_WORLD_ARENA_BYTES + 8, 4097] {
        let err = WorldTeleportEnvelope::seal(WorldEnvelopeSealParams {
            identity: id.clone(),
            sip_id: "sip:bad-len".to_string(),
            epoch: 1,
            cap_rights: caps,
            step_count: 0,
            continuation_tag: 0,
            arena_bytes: vec![0u8; bad_len],
        })
        .expect_err("out-of-range arena length must fail closed");
        assert_eq!(err.code(), ERR_WORLD_ARENA_INVALID);
    }
}

#[test]
fn capability_lattice_sip_id_hygiene_and_migrate_cap_enforcement() {
    // Unknown high capability bits must be rejected fail-closed.
    let err = SipCapRights::from_bits(1 << 31).expect_err("reserved cap bit must fail");
    assert_eq!(err.code(), ERR_HOTSWAP_ESCALATION);

    let full = SipCapRights::from_bits(SipCapRights::CAP_ALL_KNOWN_MASK).expect("all known");
    let read_only = SipCapRights::from_bits(SipCapRights::CAP_READ_ARENA).expect("ro");
    let read_write =
        SipCapRights::from_bits(SipCapRights::CAP_READ_ARENA | SipCapRights::CAP_WRITE_ARENA)
            .expect("rw");
    assert!(read_only.is_subset_of(read_write));
    assert!(read_write.is_subset_of(full));
    assert!(!read_write.is_subset_of(read_only));
    assert_eq!(
        SipCapRights::check_attenuation(read_write, read_only)
            .expect_err("escalation must fail")
            .code(),
        ERR_HOTSWAP_ESCALATION
    );

    let id = make_identity("cap-and-id-hygiene");
    let reg = MicroVmWorldRegistry::new(id.clone(), full);

    // Path-traversal and invalid sip_ids must be rejected fail-closed.
    for bad_sip in ["", ".", "..", "../escape", "sip/slash", "sip space"] {
        let err = reg
            .spawn_sip(
                bad_sip,
                make_deterministic_arena(MIN_WORLD_ARENA_BYTES, 1),
                read_write,
                0,
            )
            .expect_err("invalid sip_id must fail");
        assert_eq!(err.code(), ERR_WORLD_ARENA_INVALID);
    }

    // SIP without CAP_TELEPORT_MIGRATE cannot be teleported out.
    reg.spawn_sip(
        "sip:no-migrate",
        make_deterministic_arena(MIN_WORLD_ARENA_BYTES, 2),
        read_write,
        9,
    )
    .expect("spawn non-migratable SIP");
    reg.freeze_sip("sip:no-migrate").expect("freeze");
    let err = reg
        .seal_and_mark_transferred("sip:no-migrate")
        .expect_err("missing CAP_TELEPORT_MIGRATE must fail");
    assert_eq!(err.code(), ERR_HOTSWAP_ESCALATION);

    // HotSwapCandidate wire codec round-trip + trailing garbage rejection.
    let b = make_bundle(&id, (80, 64), Some((80, 64)), ART_V2_FAST);
    let cand = HotSwapCandidate::new(b, read_write, 2);
    let wire = cand.to_wire_bytes().expect("encode hotswap wire");
    let decoded = HotSwapCandidate::from_wire_bytes(&wire).expect("decode hotswap wire");
    assert_eq!(decoded, cand);
    let mut bad_wire = wire.clone();
    bad_wire.push(0xAA);
    let err = HotSwapCandidate::from_wire_bytes(&bad_wire)
        .expect_err("trailing byte in hotswap wire must fail");
    assert_eq!(err.code(), ERR_ADMISSION_REJECTED);
}

#[test]
fn world_envelope_seal_exhaustively_covers_every_field() {
    let id = make_identity("exhaustive-seal-check");
    let caps = SipCapRights::from_bits(
        SipCapRights::CAP_READ_ARENA
            | SipCapRights::CAP_WRITE_ARENA
            | SipCapRights::CAP_TELEPORT_MIGRATE,
    )
    .expect("caps");
    let valid = WorldTeleportEnvelope::seal(WorldEnvelopeSealParams {
        identity: id.clone(),
        sip_id: "sip:seal-target".to_string(),
        epoch: 3,
        cap_rights: caps,
        step_count: 42,
        continuation_tag: 0x1122_3344_5566_7788,
        arena_bytes: make_deterministic_arena(MIN_WORLD_ARENA_BYTES, 55),
    })
    .expect("seal valid");

    // Mutating sip_id -> ERR_ENVELOPE_SEAL_MISMATCH
    let mut m = valid.clone();
    m.sip_id = "sip:other-target".to_string();
    assert_eq!(
        VerifiedWorldSnapshot::verify_envelope(m, &id, caps)
            .expect_err("sip_id tamper")
            .code(),
        ERR_ENVELOPE_SEAL_MISMATCH
    );

    // Mutating epoch -> ERR_ENVELOPE_SEAL_MISMATCH
    let mut m = valid.clone();
    m.epoch = 4;
    assert_eq!(
        VerifiedWorldSnapshot::verify_envelope(m, &id, caps)
            .expect_err("epoch tamper")
            .code(),
        ERR_ENVELOPE_SEAL_MISMATCH
    );

    // Mutating cap_rights_bits (even downwards!) -> ERR_ENVELOPE_SEAL_MISMATCH
    let mut m = valid.clone();
    m.cap_rights_bits = SipCapRights::CAP_READ_ARENA;
    assert_eq!(
        VerifiedWorldSnapshot::verify_envelope(m, &id, caps)
            .expect_err("cap_rights tamper")
            .code(),
        ERR_ENVELOPE_SEAL_MISMATCH
    );

    // Mutating continuation_tag -> ERR_ENVELOPE_SEAL_MISMATCH
    let mut m = valid.clone();
    m.continuation_tag ^= 1;
    assert_eq!(
        VerifiedWorldSnapshot::verify_envelope(m, &id, caps)
            .expect_err("continuation_tag tamper")
            .code(),
        ERR_ENVELOPE_SEAL_MISMATCH
    );

    // Mutating arena_bytes -> ERR_WORLD_DIGEST_MISMATCH
    let mut m = valid.clone();
    m.arena_bytes[0] ^= 0x80;
    assert_eq!(
        VerifiedWorldSnapshot::verify_envelope(m, &id, caps)
            .expect_err("arena tamper")
            .code(),
        ERR_WORLD_DIGEST_MISMATCH
    );

    // Mutating contract_id -> ERR_CONTRACT_MISMATCH; abi_id -> ERR_ABI_MISMATCH
    let mut m = valid.clone();
    m.contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"wrong-contract"));
    assert_eq!(
        VerifiedWorldSnapshot::verify_envelope(m, &id, caps)
            .expect_err("contract_id tamper")
            .code(),
        ERR_CONTRACT_MISMATCH
    );
    let mut m = valid.clone();
    m.abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"wrong-abi"));
    assert_eq!(
        VerifiedWorldSnapshot::verify_envelope(m, &id, caps)
            .expect_err("abi_id tamper")
            .code(),
        ERR_ABI_MISMATCH
    );
}

#[test]
fn wasm_leb128_exact_width_parity_rejects_noncanonical_overflow() {
    // Valid 5-byte u32 ULEB128 boundary values.
    let mut c = 0usize;
    assert_eq!(
        decode_wasm_uleb128_u32_strict(&[0x80, 0x80, 0x80, 0x80, 0x0f], &mut c)
            .expect("valid 0xf000_0000"),
        0xf000_0000
    );
    assert_eq!(c, 5);

    let mut c = 0usize;
    assert_eq!(
        decode_wasm_uleb128_u32_strict(&[0xff, 0xff, 0xff, 0xff, 0x0f], &mut c)
            .expect("valid u32::MAX"),
        u32::MAX
    );
    assert_eq!(c, 5);

    // Non-canonical / overflowing 5th byte (`>= 0x10`, incl. Vault §6.1 `80 80 80 80 10` vector).
    for bad_5th in [0x10u8, 0x11, 0x7f, 0x80, 0xff] {
        let mut c = 0usize;
        let err = decode_wasm_uleb128_u32_strict(&[0x80, 0x80, 0x80, 0x80, bad_5th], &mut c)
            .expect_err("overflowing 5th uleb128 byte must fail closed");
        assert_eq!(err.code(), ERR_CROSS_ISA_DIVERGENCE);
    }

    // Valid 10-byte i64 SLEB128 boundary values (`i64::MAX` -> 10th byte 0x00, `i64::MIN` -> 0x7f).
    let mut c = 0usize;
    assert_eq!(
        decode_wasm_sleb128_i64_strict(
            &[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00],
            &mut c
        )
        .expect("valid i64::MAX"),
        i64::MAX as u64
    );
    assert_eq!(c, 10);

    let mut c = 0usize;
    assert_eq!(
        decode_wasm_sleb128_i64_strict(
            &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x7f],
            &mut c
        )
        .expect("valid i64::MIN"),
        i64::MIN as u64
    );
    assert_eq!(c, 10);

    // Non-canonical / overflowing 10th SLEB128 byte (anything outside {0x00, 0x7f}).
    for bad_10th in [0x01u8, 0x02, 0x40, 0x7e, 0x80, 0xff] {
        let mut c = 0usize;
        let err = decode_wasm_sleb128_i64_strict(
            &[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, bad_10th],
            &mut c,
        )
        .expect_err("non-canonical 10th sleb128 byte must fail closed");
        assert_eq!(err.code(), ERR_CROSS_ISA_DIVERGENCE);
    }
}

fn try_run_bun_wasm_parity(
    snapshot: &VerifiedWorldSnapshot,
    inputs: &[u64],
) -> Option<(String, String)> {
    let bun_cmd = std::env::var("BUN_BIN")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| "bun".to_string());
    let probe = Command::new(&bun_cmd).arg("--version").output().ok()?;
    if !probe.status.success() {
        return None;
    }

    let work = TempWorkDir::new("bun-wasm-parity");
    let wasm_path = work.path().join("world_step.wasm");
    let arena_path = work.path().join("arena.bin");
    let out_path = work.path().join("arena_out.bin");
    fs::write(&wasm_path, emit_portable_world_step_wasm_module()).expect("write wasm");
    fs::write(&arena_path, snapshot.arena_bytes()).expect("write arena");

    let inputs_json: Vec<String> = inputs.iter().map(|v| format!("\"{v}\"")).collect();
    let script = format!(
        "const fs = require('fs');\n\
         const wasm = fs.readFileSync({wasm_p});\n\
         const init = fs.readFileSync({arena_p});\n\
         const mod = new WebAssembly.Module(wasm);\n\
         const inst = new WebAssembly.Instance(mod);\n\
         const mem = new Uint8Array(inst.exports.memory.buffer, 0, init.length);\n\
         mem.set(init);\n\
         const wordCount = BigInt(init.length >> 3);\n\
         let step = {step}n;\n\
         let cont = {cont}n;\n\
         const inputs = [{ins}].map(BigInt);\n\
         for (const inp of inputs) {{\n\
           cont = BigInt.asUintN(64, inst.exports.world_step(wordCount, step, cont, inp));\n\
           step += 1n;\n\
         }}\n\
         fs.writeFileSync({out_p}, mem);\n\
         console.log(cont.toString(16).padStart(16, '0'));",
        wasm_p = serde_json::to_string(&wasm_path.to_string_lossy().to_string()).expect("json"),
        arena_p = serde_json::to_string(&arena_path.to_string_lossy().to_string()).expect("json"),
        out_p = serde_json::to_string(&out_path.to_string_lossy().to_string()).expect("json"),
        step = snapshot.step_count(),
        cont = snapshot.continuation_tag(),
        ins = inputs_json.join(","),
    );

    let script_path = work.path().join("parity.js");
    fs::write(&script_path, &script).expect("write parity script");

    let out = Command::new(&bun_cmd)
        .arg(&script_path)
        .output()
        .expect("spawn bun");
    if !out.status.success() {
        panic!(
            "bun wasm parity execution failed (status={}): stderr={}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let cont_hex = String::from_utf8(out.stdout)
        .expect("utf8 stdout")
        .trim()
        .to_string();
    let final_arena = fs::read(&out_path).unwrap_or_else(|e| {
        panic!(
            "read arena_out.bin failed: {e}; bun_cmd=`{bun_cmd}`, status={}, stdout=`{cont_hex}`, stderr=`{}`, script=`{script}`",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
    });
    let world_hex = compute_world_blake3(&final_arena).to_hex();
    Some((world_hex, cont_hex))
}
