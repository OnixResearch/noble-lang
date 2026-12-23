#![forbid(unsafe_code)]
//! End-to-End 4-Round Autonomous Superopt Market -> Live `SpecHandle` W^X Hot-Swap ->
//! SP 800-208 LMS Revocation Rollback Suite (`noble-iroh-store::rsi_market_loop`).
//!
//! Exercises ALL 4 autonomous optimization rounds on real Lean 4.35 code-bound `.npkg` v3
//! candidates (`noble-code-bind-fixture`) delivered over 4 KiB `bao-tree` Merkle streams:
//! - Round 1: Admits baseline verified scalar `.npkg` v3 -> installs at generation `1`,
//!   `active_rx_region_count == 1`.
//! - Round 2: Submits faster/smaller code-bound AVX2 superopt `.npkg` v3 -> verifies code-bound
//!   replay + strict Pareto dominance -> hot-swaps live to generation `2` with zero downtime
//!   and `active_rx_region_count == 1` (`revoked_rx_region_count == 1`).
//! - Round 3: Submits 7 adversarial / forged / worse-Pareto candidates (1-bit Bao chunk-#0 tamper,
//!   swapped code bytes, sabotaged semantics, `DEV_CI_LMS_PUBKEY_BLAKE3` dev key, worse-Pareto
//!   latency regression, stack widening, LMS signature replay) -> ALL 7 rejected fail-closed;
//!   generation stays `2` and `active_rx_region_count == 1`.
//! - Round 4: Rejects forged LMS revocation (`E_REVOCATION_SIG_INVALID`), then applies valid
//!   SP 800-208 LMS-signed revocation of Round 2 winner -> controller atomically revokes and rolls
//!   back to Round 1 verified fallback at monotonic generation `3` (`1 -> 2 -> 3`),
//!   `active_rx_region_count == 1`, `revoked_rx_region_count == 2`, zero RX leaks!

use noble_ca_fabric::late_binder::HardwareProfile;
use noble_ca_fabric::revocation::{PolicyRevocationPayload, SignedPolicyRevocation};
use noble_ca_fabric::{E_NO_ADMITTED_IMPL, E_REVOCATION_SIG_INVALID};
use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, SABOTAGED_X86_CODE, X86_ROOT};
use noble_iroh_store::bao_stream_verify::{encode_bao_stream, BaoEncodedStream, E_BAO_ROOT_MISMATCH};
use noble_iroh_store::foundry_daemon::{
    FoundryCandidatePacket, FrozenFoundrySpec, FrozenFoundrySpecParams, RevocableInMemoryExecPort,
    DEFAULT_FOUNDRY_WX_MEMORY_CAP, E_FOUNDRY_SIGNATURE_REPLAY,
};
use noble_iroh_store::rsi_market_loop::{RsiMarketHotswapController, RsiMarketStepOutcome};
use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
use noble_store_core::spec_market::{
    canonical_candidate_signing_message, CandidateAuthProof, ConsumerMeasuredPerf, FrozenSpecId,
    SelectionObjective, TargetIsa, VerifiedReplayEvidence, E_MARKET_NOT_STRICTLY_IMPROVING,
    E_MARKET_STACK_WIDENED,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_replay_code_bound,
    NpkgV3AdmissionPolicy,
    NpkgV3Auth,
    E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::pqc_lms::{
    encode_hex, shake256, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract,
};

const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

const MARKET_SYMBOL: &str = "noble_rsi_market_kernel";

fn shake256_32(input: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256(input, &mut out);
    out
}

fn lmots_chain_step(
    tree_i: &[u8; 16],
    q_be: &[u8; 4],
    i: u16,
    j: u8,
    x: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 55];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = j;
    buf[23..55].copy_from_slice(x);
    shake256_32(&buf)
}

fn lmots_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
    let mut sum: u16 = 0;
    for &b in q_hash {
        sum = sum.wrapping_add(255u16.wrapping_sub(u16::from(b)));
    }
    let mut out = [0u8; LMOTS_P];
    out[0..32].copy_from_slice(q_hash);
    out[32..34].copy_from_slice(&sum.to_be_bytes());
    out
}

struct MarketH5Signer {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl MarketH5Signer {
    fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn new(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let max_leaves: u32 = 32;
        let mut nodes = vec![[0u8; 32]; 64];
        for q in 0..max_leaves {
            let q_be = q.to_be_bytes();
            let mut kc_in = Vec::with_capacity(22 + LMOTS_P * 32);
            kc_in.extend_from_slice(&tree_i);
            kc_in.extend_from_slice(&q_be);
            kc_in.extend_from_slice(&D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::derive_secret(&seed, &tree_i, q, i as u16);
                for j in 0..255u8 {
                    tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc_in.extend_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_in);
            let mut leaf_in = [0u8; 54];
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&(max_leaves + q).to_be_bytes());
            leaf_in[20..22].copy_from_slice(&D_LEAF);
            leaf_in[22..54].copy_from_slice(&kc);
            nodes[(max_leaves + q) as usize] = shake256_32(&leaf_in);
        }
        for r in (1..32usize).rev() {
            let mut intr_in = [0u8; 86];
            intr_in[0..16].copy_from_slice(&tree_i);
            intr_in[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr_in[20..22].copy_from_slice(&D_INTR);
            intr_in[22..54].copy_from_slice(&nodes[2 * r]);
            intr_in[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&intr_in);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn dev_ci_default() -> Self {
        let mut tree_i = [0u8; 16];
        for (i, b) in tree_i.iter_mut().enumerate() {
            *b = ((i * 11 + 3) & 0xff) as u8;
        }
        let mut seed = [0u8; 32];
        for (i, b) in seed.iter_mut().enumerate() {
            *b = ((i * 17 + 5) & 0xff) as u8;
        }
        Self::new(tree_i, seed)
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS pubkey")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = lmots_q_with_cksm(&q_hash);

        let mut sig_bytes = Vec::with_capacity(1292);
        sig_bytes.extend_from_slice(&q_be);
        sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_bytes.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig_bytes.extend_from_slice(&tmp);
        }
        sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = (32 + q) as usize;
        for _ in 0..LMS_TREE_HEIGHT {
            let sibling = if node_num % 2 == 1 {
                node_num - 1
            } else {
                node_num + 1
            };
            sig_bytes.extend_from_slice(&self.nodes[sibling]);
            node_num /= 2;
        }
        LmsSignature::from_bytes(&sig_bytes).expect("valid LMS signature")
    }

    fn sign_revocation(
        &self,
        payload: PolicyRevocationPayload,
        q: u32,
        c: [u8; 32],
    ) -> SignedPolicyRevocation {
        let msg = payload
            .canonical_signing_message()
            .expect("canonical revocation message");
        let sig = self.sign(q, c, &msg);
        SignedPolicyRevocation::from_lms_parts(payload, &self.public_key(), &sig)
    }
}

fn build_bound_x86_64_elf64(exec_text: &[u8], payload_tag: u8) -> Vec<u8> {
    const RO_END: usize = 8192;
    let mut buf = vec![0u8; RO_END + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&62u16.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[256..RO_END].fill(payload_tag);

    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[RO_END..RO_END + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn build_contract(max_stack_bytes: u64, max_insn_bound: u64) -> RefinementCalleeContract {
    RefinementCalleeContract {
        param_types: vec![
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096")
                .expect("param refined type"),
        ],
        return_type: parse_canonical_refined_type(RefinePrimType::U64, "self <= 65536")
            .expect("return refined type"),
        max_stack_bytes,
        max_insn_bound,
    }
}

fn build_candidate_stream_raw(
    spec: &FrozenFoundrySpec,
    isa_profile: NpkgCoreIsaProfile,
    code: &[u8],
    nld1: &[u8],
    stack_bound: u32,
    payload_tag: u8,
) -> (Vec<u8>, BaoEncodedStream) {
    let payload = build_bound_x86_64_elf64(code, payload_tag);
    let syms = [NpkgV3BuildSymbol {
        name: MARKET_SYMBOL,
        exec_offset: 0,
        size_bytes: u32::try_from(code.len()).expect("code len fits u32"),
        stack_bound_bytes: stack_bound,
        isa_profile,
        spec_id: *spec.spec_id().as_bytes(),
        target_root: X86_ROOT,
        nld1_bytes: nld1,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec.spec_id().as_bytes(),
        contract_id: *spec.contract_id(),
        abi_id: *spec.abi_id(),
        metadata_bytes: b"{}",
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build .npkg v3");
    let stream = encode_bao_stream(&npkg).expect("encode 4 KiB bao stream");
    (npkg, stream)
}

fn build_verified_candidate_bundle(
    fixture: &CodeBindFixture,
    spec: &FrozenFoundrySpec,
    isa_profile: NpkgCoreIsaProfile,
    code: &[u8],
    stack_bound: u32,
    payload_tag: u8,
) -> (Vec<u8>, BaoEncodedStream, VerifiedReplayEvidence) {
    let (npkg, stream) = build_candidate_stream_raw(
        spec,
        isa_profile,
        code,
        &fixture.proof_for(code).nld1,
        stack_bound,
        payload_tag,
    );
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fixture.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: spec.expected_statements(),
        symbol_bindings: spec.symbol_bindings(),
        limits: fixture.limits,
    };
    let code_bound = verify_npkg_v3_and_replay_code_bound(
        &npkg,
        &NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*spec.spec_id().as_bytes()),
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        },
        &policy,
    )
    .expect("extract code-bound replay evidence");
    let ev = VerifiedReplayEvidence::from_code_bound_replay(&code_bound);
    (npkg, stream, ev)
}

#[test]
fn rsi_market_4round_pareto_hotswap_and_lms_revocation_rollback_e2e() {
    let fixture = CodeBindFixture::get();
    let spec_id = FrozenSpecId::from_bytes(*blake3::hash(b"noble-rsi-loop6-frozen-spec/v1").as_bytes());
    let contract_id = *blake3::hash(b"noble-rsi-loop6-contract/v1").as_bytes();
    let abi_id = *blake3::hash(b"noble-rsi-loop6-abi/v1").as_bytes();

    // Consumer policy covers BOTH Baseline (Round 1) and AVX2 (Round 2) for the exact same frozen spec_id.
    let (expected_statements, symbol_bindings) = fixture.x86_policy_maps(&[
        (NpkgCoreIsaProfile::X86_64Baseline.as_str(), MARKET_SYMBOL),
        (NpkgCoreIsaProfile::X86_64Avx2.as_str(), MARKET_SYMBOL),
    ]);

    let spec = FrozenFoundrySpec::from_verified_parts(FrozenFoundrySpecParams {
        spec_id,
        contract_id,
        abi_id,
        standard_id: "rsi_loop6_superopt_market".to_string(),
        lean_module: "NobleCodeBind".to_string(),
        lean_theorem_name: X86_ROOT.to_string(),
        standard_spec_theorem_blake3: *blake3::hash(X86_ROOT.as_bytes()).as_bytes(),
        standards_lib_blake3: fixture.x86_pin,
        mutation_kill_rate_bps: 10_000,
        max_stack_bytes: 512,
        target_isa: TargetIsa::X86_64,
        objective: SelectionObjective::ParetoDominates,
        expected_statements,
        symbol_bindings,
    })
    .expect("construct FrozenFoundrySpec");

    let prod_signer = MarketH5Signer::new(*b"RSI-MKT-PROD0001", [0x52u8; 32]);
    let prod_pk = prod_signer.public_key();
    let dev_signer = MarketH5Signer::dev_ci_default();
    let dev_pk = dev_signer.public_key();
    let rev_authority = MarketH5Signer::new(*b"RSI-MKT-REVA0001", [0x72u8; 32]);
    let rev_pk = rev_authority.public_key();
    let attacker = MarketH5Signer::new(*b"RSI-MKT-ATTK0001", [0x92u8; 32]);

    let mem = RevocableInMemoryExecPort::new(DEFAULT_FOUNDRY_WX_MEMORY_CAP);
    let mut controller = RsiMarketHotswapController::new(
        spec.clone(),
        mem,
        HardwareProfile::Zen5Avx512,
        "rsi-loop6-test",
    )
    .with_revocation_authority(rev_pk);

    let v3_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id.as_bytes()),
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };

    // =========================================================================
    // ROUND 1: Baseline verified scalar `.npkg` v3 -> Generation 1
    // =========================================================================
    let round1_code = x86_nop_padded(48);
    let round1_stack = 256u32;
    let round1_fuel = 10_000u64;
    let round1_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 950,
        peak_stack_bytes: round1_stack,
    };
    let round1_contract = build_contract(u64::from(round1_stack), round1_fuel);
    let (_r1_npkg, r1_stream, r1_ev) = build_verified_candidate_bundle(
        fixture,
        &spec,
        NpkgCoreIsaProfile::X86_64Baseline,
        &round1_code,
        round1_stack,
        0x11,
    );
    let r1_msg = canonical_candidate_signing_message(
        &r1_ev,
        TargetIsa::X86_64,
        round1_perf,
        round1_fuel,
        &round1_contract,
    )
    .expect("round1 signing msg");
    let r1_sig = prod_signer.sign(0, [0x01u8; 32], &r1_msg);

    let r1_step = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 1,
                candidate_label: "round1_scalar_baseline".to_string(),
                consumer_perf: round1_perf,
                fuel_bound: round1_fuel,
                callee_contract: round1_contract.clone(),
                expected_bao_root: r1_stream.root_hash,
                stream: &r1_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &r1_sig,
                },
            },
        )
        .expect("Round 1 baseline install must succeed");
    assert_eq!(r1_step.outcome, RsiMarketStepOutcome::InstalledBaseline);
    assert_eq!(r1_step.logical_generation, 1);
    assert_eq!(r1_step.active_rx_region_count, 1);
    assert_eq!(r1_step.revoked_rx_region_count, 0);
    let r1_artifact = controller
        .active_artifact_blake3()
        .expect("active artifact after Round 1");
    assert_eq!(r1_artifact, *r1_ev.artifact_blake3());

    // =========================================================================
    // ROUND 2: Faster/smaller AVX2 superopt `.npkg` v3 -> Live W^X Hot-Swap to Generation 2!
    // =========================================================================
    let round2_code = x86_nop_padded(16);
    let round2_stack = 192u32;
    let round2_fuel = 4_000u64;
    let round2_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 140,
        peak_stack_bytes: round2_stack,
    };
    let round2_contract = build_contract(u64::from(round2_stack), round2_fuel);
    let (_r2_npkg, r2_stream, r2_ev) = build_verified_candidate_bundle(
        fixture,
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &round2_code,
        round2_stack,
        0x22,
    );
    let r2_msg = canonical_candidate_signing_message(
        &r2_ev,
        TargetIsa::X86_64,
        round2_perf,
        round2_fuel,
        &round2_contract,
    )
    .expect("round2 signing msg");
    let r2_sig = prod_signer.sign(1, [0x02u8; 32], &r2_msg);

    let r2_step = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 2,
                candidate_label: "round2_avx2_superopt".to_string(),
                consumer_perf: round2_perf,
                fuel_bound: round2_fuel,
                callee_contract: round2_contract.clone(),
                expected_bao_root: r2_stream.root_hash,
                stream: &r2_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &r2_sig,
                },
            },
        )
        .expect("Round 2 Pareto hot-swap must succeed");
    assert_eq!(r2_step.outcome, RsiMarketStepOutcome::HotswappedParetoWinner);
    assert_eq!(r2_step.logical_generation, 2);
    assert_eq!(r2_step.active_rx_region_count, 1);
    assert_eq!(r2_step.revoked_rx_region_count, 1);
    let r2_artifact = controller
        .active_artifact_blake3()
        .expect("active artifact after Round 2");
    assert_eq!(r2_artifact, *r2_ev.artifact_blake3());
    assert_ne!(r2_artifact, r1_artifact);

    // Hardware-adaptive late binding resolves AVX2 winner on Zen5Avx512 and scalar baseline on X86_64Scalar!
    let resolved_zen5 = controller
        .resolve_pareto_for_profile(HardwareProfile::Zen5Avx512)
        .expect("Zen5Avx512 late bind");
    assert_eq!(resolved_zen5.cert.artifact_blake3(), &r2_artifact);
    assert!(!resolved_zen5.failed_over);

    let resolved_scalar = controller
        .resolve_pareto_for_profile(HardwareProfile::X86_64Scalar)
        .expect("X86_64Scalar late bind");
    assert_eq!(resolved_scalar.cert.artifact_blake3(), &r1_artifact);

    // =========================================================================
    // ROUND 3: 7 Adversarial / Forged / Worse-Pareto Candidates -> ALL REJECTED! Gen stays 2!
    // =========================================================================
    // 3a. 1-bit Bao chunk-#0 tamper -> rejected on packet #1!
    let mut tampered_stream = r2_stream.clone();
    tampered_stream.packets[0].data[0] ^= 0x01;
    let sig_3a = prod_signer.sign(2, [0x03u8; 32], &r2_msg);
    let s3a = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_bao_tamper".to_string(),
                consumer_perf: round2_perf,
                fuel_bound: round2_fuel,
                callee_contract: round2_contract.clone(),
                expected_bao_root: r2_stream.root_hash,
                stream: &tampered_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &sig_3a,
                },
            },
        )
        .expect("3a evaluated");
    assert_eq!(s3a.outcome, RsiMarketStepOutcome::RejectedCandidate);
    assert_eq!(s3a.error_code.as_deref(), Some(E_BAO_ROOT_MISMATCH));
    assert_eq!(s3a.packets_processed, 1);

    // 3b. Swapped code bytes (proof about other bytes) -> E_NPKG_V3_CODE_BINDING_MISMATCH!
    let mut swapped_code = x86_nop_padded(32);
    swapped_code[0] = 0xcc;
    let (_sw_npkg, sw_stream) = build_candidate_stream_raw(
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &swapped_code,
        &fixture.proof_for(&x86_nop_padded(32)).nld1,
        128,
        0x33,
    );
    let sig_3b = prod_signer.sign(3, [0x04u8; 32], &r2_msg);
    let s3b = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_swapped_code".to_string(),
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 50,
                    peak_stack_bytes: 128,
                },
                fuel_bound: 2_000,
                callee_contract: build_contract(128, 2_000),
                expected_bao_root: sw_stream.root_hash,
                stream: &sw_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &sig_3b,
                },
            },
        )
        .expect("3b evaluated");
    assert_eq!(s3b.outcome, RsiMarketStepOutcome::RejectedCandidate);
    assert_eq!(
        s3b.error_code.as_deref(),
        Some(E_NPKG_V3_CODE_BINDING_MISMATCH)
    );

    // 3c. Sabotaged semantics (redefined meaning closure) -> E_NPKG_V3_MEANING_CLOSURE_MISMATCH!
    let (_sab_npkg, sab_stream) = build_candidate_stream_raw(
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &SABOTAGED_X86_CODE,
        &fixture.sabotaged_nld1,
        128,
        0x44,
    );
    let sig_3c = prod_signer.sign(4, [0x05u8; 32], &r2_msg);
    let s3c = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_sabotaged_semantics".to_string(),
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 10,
                    peak_stack_bytes: 128,
                },
                fuel_bound: 1_000,
                callee_contract: build_contract(128, 1_000),
                expected_bao_root: sab_stream.root_hash,
                stream: &sab_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &sig_3c,
                },
            },
        )
        .expect("3c evaluated");
    assert_eq!(s3c.outcome, RsiMarketStepOutcome::RejectedCandidate);
    assert_eq!(
        s3c.error_code.as_deref(),
        Some(E_NPKG_V3_MEANING_CLOSURE_MISMATCH)
    );

    // 3d. DEV_CI_LMS_PUBKEY_BLAKE3 dev-key signed candidate -> E_RELEASE_DEV_KEY_FORBIDDEN!
    let dev_code = x86_nop_padded(8);
    let dev_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 60,
        peak_stack_bytes: 128,
    };
    let dev_contract = build_contract(128, 2_000);
    let (_dev_npkg, dev_stream, dev_ev) = build_verified_candidate_bundle(
        fixture,
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &dev_code,
        128,
        0x55,
    );
    let dev_msg = canonical_candidate_signing_message(
        &dev_ev,
        TargetIsa::X86_64,
        dev_perf,
        2_000,
        &dev_contract,
    )
    .expect("dev signing msg");
    let dev_sig = dev_signer.sign(0, [0x06u8; 32], &dev_msg);
    let s3d = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_dev_key".to_string(),
                consumer_perf: dev_perf,
                fuel_bound: 2_000,
                callee_contract: dev_contract,
                expected_bao_root: dev_stream.root_hash,
                stream: &dev_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &dev_pk,
                    signature: &dev_sig,
                },
            },
        )
        .expect("3d evaluated");
    assert_eq!(s3d.outcome, RsiMarketStepOutcome::RejectedCandidate);
    assert_eq!(s3d.error_code.as_deref(), Some(E_RELEASE_DEV_KEY_FORBIDDEN));

    // 3e. Worse-Pareto candidate (slower latency 500 ns vs active 140 ns) -> E_MARKET_NOT_STRICTLY_IMPROVING!
    let slow_code = x86_nop_padded(36);
    let slow_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 500,
        peak_stack_bytes: round2_stack,
    };
    let (_slow_npkg, slow_stream, slow_ev) = build_verified_candidate_bundle(
        fixture,
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &slow_code,
        round2_stack,
        0x66,
    );
    let slow_msg = canonical_candidate_signing_message(
        &slow_ev,
        TargetIsa::X86_64,
        slow_perf,
        round2_fuel,
        &round2_contract,
    )
    .expect("slow signing msg");
    let slow_sig = prod_signer.sign(5, [0x07u8; 32], &slow_msg);
    let s3e = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_worse_pareto_regression".to_string(),
                consumer_perf: slow_perf,
                fuel_bound: round2_fuel,
                callee_contract: round2_contract.clone(),
                expected_bao_root: slow_stream.root_hash,
                stream: &slow_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &slow_sig,
                },
            },
        )
        .expect("3e evaluated");
    assert_eq!(s3e.outcome, RsiMarketStepOutcome::RejectedCandidate);
    assert_eq!(
        s3e.error_code.as_deref(),
        Some(E_MARKET_NOT_STRICTLY_IMPROVING)
    );

    // 3f. Stack-widening candidate (256 B > active 192 B) -> E_MARKET_STACK_WIDENED!
    let wide_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 60,
        peak_stack_bytes: 256,
    };
    let wide_contract = build_contract(256, 2_000);
    let (_wide_npkg, wide_stream, wide_ev) = build_verified_candidate_bundle(
        fixture,
        &spec,
        NpkgCoreIsaProfile::X86_64Avx2,
        &dev_code,
        256,
        0x77,
    );
    let wide_msg = canonical_candidate_signing_message(
        &wide_ev,
        TargetIsa::X86_64,
        wide_perf,
        2_000,
        &wide_contract,
    )
    .expect("wide signing msg");
    let wide_sig = prod_signer.sign(6, [0x08u8; 32], &wide_msg);
    let s3f = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_stack_widening".to_string(),
                consumer_perf: wide_perf,
                fuel_bound: 2_000,
                callee_contract: wide_contract,
                expected_bao_root: wide_stream.root_hash,
                stream: &wide_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &wide_sig,
                },
            },
        )
        .expect("3f evaluated");
    assert_eq!(s3f.outcome, RsiMarketStepOutcome::RejectedCandidate);
    assert_eq!(s3f.error_code.as_deref(), Some(E_MARKET_STACK_WIDENED));

    // 3g. Exact LMS signature replay of Round 2's consumed signature -> E_FOUNDRY_SIGNATURE_REPLAY!
    let s3g = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 3,
                candidate_label: "r3_attack_sig_replay".to_string(),
                consumer_perf: round2_perf,
                fuel_bound: round2_fuel,
                callee_contract: round2_contract.clone(),
                expected_bao_root: r2_stream.root_hash,
                stream: &r2_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &r2_sig,
                },
            },
        )
        .expect("3g evaluated");
    assert_eq!(s3g.outcome, RsiMarketStepOutcome::RejectedCandidate);
    assert_eq!(s3g.error_code.as_deref(), Some(E_FOUNDRY_SIGNATURE_REPLAY));

    // Verify generation stayed 2, active artifact unchanged, and zero RX leaks across ALL 7 attacks!
    assert_eq!(controller.active_generation(), 2);
    assert_eq!(controller.active_artifact_blake3(), Some(r2_artifact));
    assert_eq!(controller.active_rx_region_count(), 1);
    assert_eq!(controller.revoked_rx_region_count(), 1);

    // =========================================================================
    // ROUND 4: LMS-Signed Revocation -> Atomic Rollback to Gen 3 (Round 1 Verified Fallback)!
    // =========================================================================
    let revoke_r2_payload = PolicyRevocationPayload {
        revocation_id: "REV-RSI-LOOP6-GEN2-001".to_string(),
        reason: "Revoke Round 2 AVX2 superopt winner; roll back to Round 1 verified baseline"
            .to_string(),
        revoked_artifact_blake3s: vec![encode_hex(&r2_artifact)],
        revoked_isas: Vec::new(),
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: Vec::new(),
        issued_epoch: 1,
    };

    // Negative control: forged revocation signed by unauthorized attacker -> E_REVOCATION_SIG_INVALID!
    let forged_rev = attacker.sign_revocation(revoke_r2_payload.clone(), 0, [0xAAu8; 32]);
    let forged_err = controller
        .apply_revocation_and_rollback(4, &forged_rev)
        .expect_err("forged revocation MUST fail closed");
    assert_eq!(forged_err.code(), E_REVOCATION_SIG_INVALID);
    assert_eq!(controller.active_generation(), 2);
    assert_eq!(controller.active_artifact_blake3(), Some(r2_artifact));

    // Valid SP 800-208 LMS-signed revocation of Round 2 winner -> atomic rollback 1 -> 2 -> 3!
    let valid_rev = rev_authority.sign_revocation(revoke_r2_payload, 0, [0xBBu8; 32]);
    let rb = controller
        .apply_revocation_and_rollback(4, &valid_rev)
        .expect("valid LMS revocation must atomically roll back to Round 1 baseline");

    assert_eq!(rb.revocation_id, "REV-RSI-LOOP6-GEN2-001");
    assert_eq!(rb.previous_generation, 2);
    assert_eq!(rb.new_generation, 3);
    assert_eq!(rb.revoked_artifact_blake3_hex, encode_hex(&r2_artifact));
    assert_eq!(rb.fallback_artifact_blake3_hex, encode_hex(&r1_artifact));
    assert_eq!(rb.active_rx_region_count, 1);
    assert_eq!(rb.revoked_rx_region_count, 2);
    assert!(rb.failed_over);
    assert_eq!(rb.revoked_candidates_skipped, 1);

    assert_eq!(controller.active_generation(), 3);
    assert_eq!(controller.active_artifact_blake3(), Some(r1_artifact));
    assert_eq!(controller.active_rx_region_count(), 1);
    assert_eq!(controller.revoked_rx_region_count(), 2);
    controller
        .handle()
        .expect("bound handle")
        .verify_executable()
        .expect("rolled-back W^X slot must be executable");

    // Market store now serves Round 1 fallback cleanly!
    let (served_cert, _served_stream) = controller
        .store()
        .serve_winner_bao_stream(spec_id, TargetIsa::X86_64)
        .expect("market store must serve non-revoked Round 1 fallback");
    assert_eq!(served_cert.artifact_blake3(), &r1_artifact);

    // Re-submitting the revoked Round 2 artifact with a fresh LMS leaf MUST fail closed (`E_NO_ADMITTED_IMPL`)!
    let fresh_r2_sig = prod_signer.sign(7, [0x09u8; 32], &r2_msg);
    let re_admit = controller
        .submit_round_candidate(
            &fixture.checkpoint,
            &fixture.limits,
            FoundryCandidatePacket {
                round: 4,
                candidate_label: "r4_revoked_resubmit_blocked".to_string(),
                consumer_perf: round2_perf,
                fuel_bound: round2_fuel,
                callee_contract: round2_contract,
                expected_bao_root: r2_stream.root_hash,
                stream: &r2_stream,
                v3_auth,
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &fresh_r2_sig,
                },
            },
        )
        .expect("revoked resubmit evaluated");
    assert_eq!(re_admit.outcome, RsiMarketStepOutcome::RejectedCandidate);
    assert_eq!(re_admit.error_code.as_deref(), Some(E_NO_ADMITTED_IMPL));
    assert_eq!(controller.active_generation(), 3);

    // Emit & verify complete BLAKE3-sealed report + underlying FoundryDaemon audit hash-chain!
    let report = controller.build_report().expect("build & verify report");
    assert_eq!(report.report_blake3, report.compute_canonical_blake3());
    assert_eq!(report.active_generation, 3);
    assert_eq!(report.active_rx_region_count, 1);
    assert_eq!(report.revoked_rx_region_count, 2);
    assert_eq!(report.installed_or_swapped_count, 2);
    assert_eq!(report.rejected_count, 8);
    assert_eq!(report.rollbacks_count, 1);

    eprintln!(
        "[RSI_MARKET_HOTSWAP_E2E] gen_trace=1->2->3 installed_or_swapped={} rejected={} rollbacks={} active_rx={} revoked_rx={} active_art={} audit_head={} report_blake3={}",
        report.installed_or_swapped_count,
        report.rejected_count,
        report.rollbacks_count,
        report.active_rx_region_count,
        report.revoked_rx_region_count,
        &encode_hex(&r1_artifact)[..16],
        &report.audit_log_head_blake3_hex[..16],
        &report.report_blake3[..16],
    );
}
