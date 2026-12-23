//! `noble-store-core` spec market admission tests against real Lean 4.35 code-bound fixtures.
//!
//! These lived in `spec_market.rs` until the market required code-bound replay evidence (audit
//! C1/C2). The fixtures compile Lean at test time, and the zero-POSIX `noble-store-core` manifest
//! may not carry dev-dependencies, so the tests run here against the crate's public API.

use std::collections::BTreeMap;

use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_replay_code_bound,
    NpkgV3AdmissionPolicy,
    NpkgV3Auth,
    E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::DeltaCodeBinding;
use noble_verify_core::pqc_lms::{
    shake256, HssPublicKey, HssSignature, LmsPublicKey, LmsSignature, LMOTS_P,
    LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract,
};

use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
use noble_store_core::spec_market::*;

const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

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

struct MiniH5Signer {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl MiniH5Signer {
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
        LmsPublicKey::from_bytes(&raw).expect("valid H5 LMS pubkey")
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
        LmsSignature::from_bytes(&sig_bytes).expect("valid H5 LMS signature")
    }
}

/// Real Lean 4.35 code-bound fixture: every candidate's theorem is about its exact bytes
/// against the consumer's pinned specification (audit C1/C2).
struct TestFixture {
    code: &'static CodeBindFixture,
    expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
    bindings: BTreeMap<(String, String), DeltaCodeBinding>,
}

impl TestFixture {
    fn policy(&self) -> NpkgV3AdmissionPolicy<'_> {
        NpkgV3AdmissionPolicy {
            base_checkpoint: &self.code.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &self.expected_stmts,
            symbol_bindings: &self.bindings,
            limits: self.code.limits,
        }
    }
}

fn build_test_fixture() -> TestFixture {
    let code = CodeBindFixture::get();
    let (expected_stmts, bindings) = code
        .x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), "noble_market_kernel")]);
    TestFixture {
        code,
        expected_stmts,
        bindings,
    }
}

fn build_bound_x86_64_elf64(exec_text: &[u8], ro_tag: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

    // PT_LOAD #0: PF_R [0..text_off)
    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    buf[p0 + 32..p0 + 40].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let tag_len = ro_tag.len().min(text_off - 256);
    buf[256..256 + tag_len].copy_from_slice(&ro_tag[..tag_len]);

    // PT_LOAD #1: PF_R | PF_X [text_off..text_off + exec_text.len())
    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn build_market_npkg(
    fx: &TestFixture,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    exec_text: &[u8],
    stack_bound: u32,
) -> Vec<u8> {
    let mut ro_tag = [0u8; 36];
    let exec_digest = *blake3::hash(exec_text).as_bytes();
    ro_tag[0..32].copy_from_slice(&exec_digest);
    ro_tag[32..36].copy_from_slice(&stack_bound.to_le_bytes());
    let payload = build_bound_x86_64_elf64(exec_text, &ro_tag);
    let syms = [NpkgV3BuildSymbol {
        name: "noble_market_kernel",
        exec_offset: 0,
        size_bytes: exec_text.len() as u32,
        stack_bound_bytes: stack_bound,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec_id.as_bytes(),
        target_root: X86_ROOT,
        nld1_bytes: &fx.code.proof_for(exec_text).nld1,
    }];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build npkg v3")
}

/// Keyless replay pinned to the spec only: the market authenticates candidates itself.
fn market_replay_auth(spec_id: FrozenSpecId) -> NpkgV3Auth<'static> {
    NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id.as_bytes()),
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    }
}

/// Code-bound replay of a candidate. Market evidence can only come from such a replay
/// (`VerifiedReplayEvidence::from_code_bound_replay` takes `NpkgV3CodeBound`).
fn make_replayed_evidence(
    fx: &TestFixture,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    exec_text: &[u8],
    stack_bound: u32,
) -> (Vec<u8>, VerifiedReplayEvidence) {
    let npkg = build_market_npkg(fx, spec_id, contract_id, abi_id, exec_text, stack_bound);
    let code_bound =
        verify_npkg_v3_and_replay_code_bound(&npkg, &market_replay_auth(spec_id), &fx.policy())
            .expect("code-bound replay v3");
    let evidence = VerifiedReplayEvidence::from_code_bound_replay(&code_bound);
    (npkg, evidence)
}

fn make_contract(
    in_pred: &str,
    out_pred: &str,
    max_stack_bytes: u64,
    max_insn_bound: u64,
) -> RefinementCalleeContract {
    RefinementCalleeContract {
        param_types: vec![parse_canonical_refined_type(RefinePrimType::U64, in_pred).unwrap()],
        return_type: parse_canonical_refined_type(RefinePrimType::U64, out_pred).unwrap(),
        max_stack_bytes,
        max_insn_bound,
    }
}

#[test]
fn market_tournament_enforces_subtype_monotonicity_pareto_and_rollback() {
    let fx = build_test_fixture();
    let spec_id = FrozenSpecId::from_bytes([0x42; 32]);
    let contract_id = [0x24; 32];
    let abi_id = [0x99; 32];

    let mut market = SpecMarketIndex::new();

    // v1 baseline: latency 500ns, verified code 64B, stack 128B, fuel 200
    let (_npkg1, ev1) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(64), 128);
    let c1 = make_contract("self <= 100", "self <= 50", 128, 200);
    let out1 = market
        .register_or_compete(
            SelectionObjective::ParetoDominates,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 500,
                    peak_stack_bytes: 128,
                },
                fuel_bound: 200,
                callee_contract: c1,
                replay_evidence: &ev1,
                auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: *ev1.artifact_blake3(),
                },
            },
        )
        .expect("v1 install");
    assert!(matches!(
        out1,
        MarketTournamentOutcome::InstalledInitial {
            key: _,
            generation: 1,
            cert_blake3: _,
            artifact_blake3: _,
        }
    ));
    assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(1));
    assert_eq!(market.winner(spec_id, TargetIsa::X86_64).unwrap().code_bytes(), 64);

    // Negative (audit C1/C2): a replay that is not code-bound cannot become market evidence.
    // `VerifiedReplayEvidence::from_code_bound_replay` takes `NpkgV3CodeBound`, so unbound and
    // statement-only replays do not compile there (see its compile_fail doctest); maps that miss
    // the symbol fail at replay, before any evidence exists.
    let unbound_npkg =
        build_market_npkg(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(32), 64);
    let no_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let err_unbound = verify_npkg_v3_and_replay_code_bound(
        &unbound_npkg,
        &market_replay_auth(spec_id),
        &NpkgV3AdmissionPolicy {
            expected_statements: &no_stmts,
            ..fx.policy()
        },
    )
    .expect_err("unbound replay must not yield evidence");
    assert_eq!(err_unbound.code, E_NPKG_V3_UNBOUND_STATEMENT);
    let no_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
    let err_code_unbound = verify_npkg_v3_and_replay_code_bound(
        &unbound_npkg,
        &market_replay_auth(spec_id),
        &NpkgV3AdmissionPolicy {
            symbol_bindings: &no_bindings,
            ..fx.policy()
        },
    )
    .expect_err("statement-only replay must not yield evidence");
    assert_eq!(err_code_unbound.code, E_NPKG_V3_BINDING_REQUIRED);
    assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(1));
    let c_fast = make_contract("self <= 200", "self <= 40", 64, 150);

    // Negative: widened peak_stack_bytes (256 > 128) rejected fail-closed
    let (_npkg_wide_stack, ev_wide_stack) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(48), 256);
    let c_wide_stack = make_contract("self <= 200", "self <= 40", 256, 150);
    let err_stack = market
        .register_or_compete(
            SelectionObjective::ParetoDominates,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 100,
                    peak_stack_bytes: 256,
                },
                fuel_bound: 150,
                callee_contract: c_wide_stack,
                replay_evidence: &ev_wide_stack,
                auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: *ev_wide_stack.artifact_blake3(),
                },
            },
        )
        .expect_err("widened stack must be rejected");
    assert_eq!(err_stack.code, E_MARKET_STACK_WIDENED);

    // Negative: widened fuel_bound (250 > 200) rejected fail-closed
    let (_npkg_wide_fuel, ev_wide_fuel) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(40), 64);
    let c_wide_fuel = make_contract("self <= 200", "self <= 40", 64, 250);
    let err_fuel = market
        .register_or_compete(
            SelectionObjective::ParetoDominates,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 100,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 250,
                callee_contract: c_wide_fuel,
                replay_evidence: &ev_wide_fuel,
                auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: *ev_wide_fuel.artifact_blake3(),
                },
            },
        )
        .expect_err("widened fuel must be rejected");
    assert_eq!(err_fuel.code, E_MARKET_FUEL_WIDENED);

    // Negative: weakened subtype variance (covariant output self <= 80 does NOT imply self <= 50)
    let (_npkg_bad_sub, ev_bad_sub) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(36), 64);
    let c_bad_sub = make_contract("self <= 200", "self <= 80", 64, 150);
    let err_sub = market
        .register_or_compete(
            SelectionObjective::ParetoDominates,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 150,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: c_bad_sub,
                replay_evidence: &ev_bad_sub,
                auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: *ev_bad_sub.artifact_blake3(),
                },
            },
        )
        .expect_err("weakened subtype variance must be rejected");
    assert_eq!(err_sub.code, E_MARKET_SUBTYPE_VARIANCE_VIOLATION);

    // Negative: non-dominating candidate (faster latency 200ns, but larger verified code 80 > 64)
    let (_npkg_nondom, ev_nondom) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(80), 64);
    let err_nondom = market
        .register_or_compete(
            SelectionObjective::ParetoDominates,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 200,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: c_fast.clone(),
                replay_evidence: &ev_nondom,
                auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: *ev_nondom.artifact_blake3(),
                },
            },
        )
        .expect_err("non-Pareto-dominating candidate must be rejected");
    assert_eq!(err_nondom.code, E_MARKET_NOT_STRICTLY_IMPROVING);

    // Positive: Pareto-dominating v2 with non-dev production LMS signature over canonical message
    let (_npkg2, ev2) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(32), 64);
    let v2_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 200,
        peak_stack_bytes: 64,
    };
    let canonical_msg_v2 = canonical_candidate_signing_message(
        &ev2,
        TargetIsa::X86_64,
        v2_perf,
        150,
        &c_fast,
    )
    .expect("canonical signing message");
    let prod_signer = MiniH5Signer::new([0x31; 16], [0x57; 32]);
    let prod_pk = prod_signer.public_key();
    assert!(!is_forbidden_dev_lms_pubkey(&prod_pk));
    let prod_sig = prod_signer.sign(0, [0x12; 32], &canonical_msg_v2);

    // First verify dev-CI key is rejected fail-closed with E_RELEASE_DEV_KEY_FORBIDDEN!
    let dev_signer = MiniH5Signer::dev_ci_default();
    let dev_pk = dev_signer.public_key();
    assert!(is_forbidden_dev_lms_pubkey(&dev_pk));
    let dev_sig = dev_signer.sign(0, [0x34; 32], &canonical_msg_v2);
    let err_dev = market
        .register_or_compete(
            SelectionObjective::ParetoDominates,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: v2_perf,
                fuel_bound: 150,
                callee_contract: c_fast.clone(),
                replay_evidence: &ev2,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &dev_pk,
                    signature: &dev_sig,
                },
            },
        )
        .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 must be rejected");
    assert_eq!(err_dev.code, E_MARKET_DEV_KEY_FORBIDDEN);

    // Now promote with production non-dev LMS key
    let out2 = market
        .register_or_compete(
            SelectionObjective::ParetoDominates,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: v2_perf,
                fuel_bound: 150,
                callee_contract: c_fast,
                replay_evidence: &ev2,
                auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &prod_sig,
                },
            },
        )
        .expect("v2 promotion");
    match out2 {
        MarketTournamentOutcome::Promoted {
            key: _,
            old_generation,
            new_generation,
            old_cert_blake3: _,
            new_cert_blake3: _,
            new_artifact_blake3: _,
            upgrade_cert_blake3: _,
            evicted_oldest_artifact_blake3: _,
        } => {
            assert_eq!(old_generation, 1);
            assert_eq!(new_generation, 2);
        }
        MarketTournamentOutcome::InstalledInitial {
            key: _,
            generation: _,
            cert_blake3: _,
            artifact_blake3: _,
        } => panic!("expected Promoted"),
    }
    assert_eq!(market.slot_generation(spec_id, TargetIsa::X86_64), Some(2));
    assert_eq!(market.rollback_depth(spec_id, TargetIsa::X86_64), 1);
    assert_eq!(
        market.winner(spec_id, TargetIsa::X86_64).unwrap().latency_ns(),
        200
    );
    assert_eq!(
        market.winner(spec_id, TargetIsa::X86_64).unwrap().code_bytes(),
        32
    );

    // Rollback restores v1 winner with strictly monotonic generation (2 -> 3)
    let rb = market
        .rollback(spec_id, TargetIsa::X86_64)
        .expect("rollback");
    assert_eq!(rb.previous_generation, 2);
    assert_eq!(rb.restored_from_generation, 1);
    assert_eq!(rb.new_generation, 3);
    assert_eq!(rb.rolled_back_artifact_blake3, *ev2.artifact_blake3());
    assert_eq!(rb.restored_artifact_blake3, *ev1.artifact_blake3());
    assert_eq!(
        market.winner(spec_id, TargetIsa::X86_64).unwrap().latency_ns(),
        500
    );
    assert_eq!(market.rollback_depth(spec_id, TargetIsa::X86_64), 0);
}

#[test]
fn p0_lms_and_hss_signature_replay_forgery_rejected_fail_closed() {
    let fx = build_test_fixture();
    let spec_id = FrozenSpecId::from_bytes([0x66; 32]);
    let contract_id = [0x77; 32];
    let abi_id = [0x88; 32];

    let (_npkg_a, ev_a) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(48), 64);
    let (_npkg_b, ev_b) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(40), 64);
    assert_ne!(ev_a.artifact_blake3(), ev_b.artifact_blake3());

    let perf_a = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 400,
        peak_stack_bytes: 64,
    };
    let contract_a = make_contract("self <= 100", "self <= 50", 64, 200);
    let canonical_a = canonical_candidate_signing_message(
        &ev_a,
        TargetIsa::X86_64,
        perf_a,
        200,
        &contract_a,
    )
    .expect("canonical A");

    // 1. Real production LMS key signs an UNRELATED message -> MUST reject fail-closed!
    let prod_lms = MiniH5Signer::new([0x41; 16], [0x61; 32]);
    let prod_lms_pk = prod_lms.public_key();
    assert!(!is_forbidden_dev_lms_pubkey(&prod_lms_pk));
    let unrelated_sig = prod_lms.sign(0, [0x01; 32], b"unrelated-arbitrary-message");
    let err_unrelated = admit_candidate(
        None,
        CandidateAdmissionInput {
            expected_spec_id: spec_id,
            expected_contract_id: contract_id,
            expected_abi_id: abi_id,
            target_isa: TargetIsa::X86_64,
            consumer_perf: perf_a,
            fuel_bound: 200,
            callee_contract: contract_a.clone(),
            replay_evidence: &ev_a,
            auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_lms_pk,
                signature: &unrelated_sig,
            },
        },
    )
    .expect_err("LMS signature over unrelated message MUST be rejected");
    assert_eq!(err_unrelated.code, E_MARKET_AUTH_FAILED);

    // 2. Real production LMS key signs Candidate A -> replay on Candidate B (different artifact_blake3) MUST fail!
    let sig_a = prod_lms.sign(1, [0x02; 32], &canonical_a);
    let err_cross_artifact = admit_candidate(
        None,
        CandidateAdmissionInput {
            expected_spec_id: spec_id,
            expected_contract_id: contract_id,
            expected_abi_id: abi_id,
            target_isa: TargetIsa::X86_64,
            consumer_perf: perf_a,
            fuel_bound: 200,
            callee_contract: contract_a.clone(),
            replay_evidence: &ev_b,
            auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_lms_pk,
                signature: &sig_a,
            },
        },
    )
    .expect_err("replaying Candidate A LMS sig on Candidate B MUST fail closed");
    assert_eq!(err_cross_artifact.code, E_MARKET_AUTH_FAILED);

    // 3. Forging consumer_measured_latency_ns = 0 with Candidate A's signature MUST fail!
    let err_forged_latency = admit_candidate(
        None,
        CandidateAdmissionInput {
            expected_spec_id: spec_id,
            expected_contract_id: contract_id,
            expected_abi_id: abi_id,
            target_isa: TargetIsa::X86_64,
            consumer_perf: ConsumerMeasuredPerf {
                consumer_measured_latency_ns: 0,
                peak_stack_bytes: 64,
            },
            fuel_bound: 200,
            callee_contract: contract_a.clone(),
            replay_evidence: &ev_a,
            auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_lms_pk,
                signature: &sig_a,
            },
        },
    )
    .expect_err("forging latency_ns = 0 under valid Candidate A LMS sig MUST fail closed");
    assert_eq!(err_forged_latency.code, E_MARKET_AUTH_FAILED);

    // 4. Forging fuel_bound = 1 (even updating callee_contract to match) under Candidate A's signature MUST fail!
    let contract_forged_fuel = make_contract("self <= 100", "self <= 50", 64, 1);
    let err_forged_fuel = admit_candidate(
        None,
        CandidateAdmissionInput {
            expected_spec_id: spec_id,
            expected_contract_id: contract_id,
            expected_abi_id: abi_id,
            target_isa: TargetIsa::X86_64,
            consumer_perf: perf_a,
            fuel_bound: 1,
            callee_contract: contract_forged_fuel,
            replay_evidence: &ev_a,
            auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_lms_pk,
                signature: &sig_a,
            },
        },
    )
    .expect_err("forging fuel_bound = 1 under valid Candidate A LMS sig MUST fail closed");
    assert_eq!(err_forged_fuel.code, E_MARKET_AUTH_FAILED);

    // 5. Real production 2-level HSS signature: positive on exact Candidate A, replay rejected on Candidate B / forged latency!
    let hss_root = MiniH5Signer::new([0x51; 16], [0x71; 32]);
    let hss_child = MiniH5Signer::new([0x52; 16], [0x72; 32]);
    let hss_pk = HssPublicKey::from_top_lms_pubkey(hss_root.public_key());
    let child_pk = hss_child.public_key();
    let sig0 = hss_root.sign(0, [0x03; 32], &child_pk.to_bytes());
    let sig1_a = hss_child.sign(0, [0x04; 32], &canonical_a);
    let hss_sig_a = HssSignature::from_parts(sig0, child_pk, sig1_a).expect("HSS sig A");

    let admitted_hss = admit_candidate(
        None,
        CandidateAdmissionInput {
            expected_spec_id: spec_id,
            expected_contract_id: contract_id,
            expected_abi_id: abi_id,
            target_isa: TargetIsa::X86_64,
            consumer_perf: perf_a,
            fuel_bound: 200,
            callee_contract: contract_a.clone(),
            replay_evidence: &ev_a,
            auth: CandidateAuthProof::PinnedHssSignature {
                pubkey: &hss_pk,
                signature: &hss_sig_a,
            },
        },
    )
    .expect("canonical HSS signature on Candidate A must succeed");
    assert_eq!(admitted_hss.auth_kind(), CandidateAuthKind::ProductionHssSignature);
    assert_eq!(admitted_hss.code_bytes(), 48);

    let err_hss_replay = admit_candidate(
        None,
        CandidateAdmissionInput {
            expected_spec_id: spec_id,
            expected_contract_id: contract_id,
            expected_abi_id: abi_id,
            target_isa: TargetIsa::X86_64,
            consumer_perf: perf_a,
            fuel_bound: 200,
            callee_contract: contract_a,
            replay_evidence: &ev_b,
            auth: CandidateAuthProof::PinnedHssSignature {
                pubkey: &hss_pk,
                signature: &hss_sig_a,
            },
        },
    )
    .expect_err("replaying Candidate A HSS sig on Candidate B MUST fail closed");
    assert_eq!(err_hss_replay.code, E_MARKET_AUTH_FAILED);
}

#[test]
fn market_enforces_bounded_slot_capacity_rejects_zero_caps_and_min_latency_objective() {
    // P1: with_caps(0, _) and with_caps(_, 0) MUST fail closed, never widen to MAX!
    assert_eq!(
        SpecMarketIndex::with_caps(0, 0).unwrap_err().code,
        E_MARKET_INVALID_CAPACITY
    );
    assert_eq!(
        SpecMarketIndex::with_caps(0, 2).unwrap_err().code,
        E_MARKET_INVALID_CAPACITY
    );
    assert_eq!(
        SpecMarketIndex::with_caps(2, 0).unwrap_err().code,
        E_MARKET_INVALID_CAPACITY
    );
    assert_eq!(
        SpecMarketIndex::with_caps(MAX_MARKET_SLOTS + 1, 1)
            .unwrap_err()
            .code,
        E_MARKET_INVALID_CAPACITY
    );
    assert_eq!(
        SpecMarketIndex::with_caps(1, MAX_ROLLBACK_HISTORY_PER_SLOT + 1)
            .unwrap_err()
            .code,
        E_MARKET_INVALID_CAPACITY
    );

    let fx = build_test_fixture();
    let contract_id = [0x11; 32];
    let abi_id = [0x22; 32];
    let mut market = SpecMarketIndex::with_caps(1, 2).expect("valid caps");

    let spec_a = FrozenSpecId::from_bytes([0xaa; 32]);
    let (_n1, ev1) =
        make_replayed_evidence(&fx, spec_a, contract_id, abi_id, &x86_nop_padded(48), 64);
    let c1 = make_contract("self <= 10", "self <= 10", 64, 100);
    market
        .register_or_compete(
            SelectionObjective::MinLatency,
            CandidateAdmissionInput {
                expected_spec_id: spec_a,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 400,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 100,
                callee_contract: c1.clone(),
                replay_evidence: &ev1,
                auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_a,
                    expected_artifact_blake3: *ev1.artifact_blake3(),
                },
            },
        )
        .expect("install slot A");

    // Second distinct slot exceeds max_slots=1 -> E_MARKET_CAPACITY_EXCEEDED
    let spec_b = FrozenSpecId::from_bytes([0xbb; 32]);
    let (_n2, ev2) =
        make_replayed_evidence(&fx, spec_b, contract_id, abi_id, &x86_nop_padded(48), 64);
    let cap_err = market
        .register_or_compete(
            SelectionObjective::MinLatency,
            CandidateAdmissionInput {
                expected_spec_id: spec_b,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 100,
                callee_contract: c1,
                replay_evidence: &ev2,
                auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_b,
                    expected_artifact_blake3: *ev2.artifact_blake3(),
                },
            },
        )
        .expect_err("slot capacity cap must fail closed");
    assert_eq!(cap_err.code, E_MARKET_CAPACITY_EXCEEDED);
}

#[test]
fn d4_verified_avx512_leaf_asm_wins_pareto_over_pure_nssa_and_rolls_back() {
    let fx = build_test_fixture();
    // Frozen Layer-1 spec_id (e.g., BLAKE3 compress / Adler-32 kernel), Layer-2 contract_id, Layer-3 abi_id.
    let spec_id = FrozenSpecId::from_bytes(*blake3::hash(b"spec:blake3_compress:v1").as_bytes());
    let contract_id = *blake3::hash(b"contract:blake3_compress:v1").as_bytes();
    let abi_id = *blake3::hash(b"abi:x86_64_sysv_max256:v1").as_bytes();

    let mut market = SpecMarketIndex::new();

    // 1. Install scalar PureNssa baseline at generation 1 (latency 480ns, 96B code, 128B stack, 300 fuel).
    let (_n_scalar, ev_scalar) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(96), 128);
    let c_scalar = make_contract("self <= 1024", "self <= 4096", 128, 300);
    let out_scalar = market
        .register_or_compete(
            SelectionObjective::ParetoDominates,
            CandidateAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 480,
                    peak_stack_bytes: 128,
                },
                fuel_bound: 300,
                callee_contract: c_scalar,
                replay_evidence: &ev_scalar,
                auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: *ev_scalar.artifact_blake3(),
                },
            },
        )
        .expect("install PureNssa scalar baseline");
    assert!(matches!(
        out_scalar,
        MarketTournamentOutcome::InstalledInitial {
            key: _,
            generation: 1,
            cert_blake3: _,
            artifact_blake3: _,
        }
    ));
    let scalar_winner = market.winner(spec_id, TargetIsa::X86_64).expect("scalar winner").clone();
    assert_eq!(scalar_winner.origin(), &CandidateOrigin::PureNssa);
    assert!(scalar_winner.leaf_asm_binding().is_none());

    // 2. Build verified AVX-512VL + AVX-512VNNI leaf-asm candidate competing under the EXACT SAME
    //    frozen spec_id + contract_id + abi_id (latency 85ns, 64B code, 64B stack, 120 fuel).
    let (_n_avx512, ev_avx512) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(64), 64);
    let c_avx512 = make_contract("self <= 2048", "self <= 2048", 64, 120);
    let avx512_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 85,
        peak_stack_bytes: 64,
    };
    let cpuid_fallback = CpuidFallbackTarget::from_pure_nssa_incumbent(
        CPUID_FEAT_X86_AVX512F | CPUID_FEAT_X86_AVX512VL | CPUID_FEAT_X86_AVX512VNNI,
        &scalar_winner,
    )
    .expect("pin scalar PureNssa baseline as CPUID fallback");

    let leaf_evidence = LeafAsmEvidenceInput {
        red_zone_bytes: 0,
        abi_max_stack_bytes: 256,
        arbitrary_stack_mem0_proved: true,
        refinement_proof_kind: RefinementProofKind::BehavioralSpecRefinement,
        independent_kernel_verified: true,
        zen5_prot_none_calls: 10_000,
        cpuid_fallback: Some(cpuid_fallback),
        portable_encodings_verified: true,
        vendor_nan_payload_free: true,
    };

    // Sign with non-dev production LMS key over `noble-spec-market-leaf-asm-sig/v1`.
    let leaf_sig_msg = canonical_leaf_asm_signing_message(
        &ev_avx512,
        TargetIsa::X86_64,
        avx512_perf,
        120,
        &c_avx512,
        &leaf_evidence,
    )
    .expect("canonical leaf-asm signing message");
    assert!(leaf_sig_msg.starts_with(SPEC_MARKET_LEAF_ASM_SIG_DOMAIN.as_bytes()));

    let prod_signer = MiniH5Signer::new([0xA1; 16], [0xB2; 32]);
    let prod_pk = prod_signer.public_key();
    assert!(!is_forbidden_dev_lms_pubkey(&prod_pk));
    let prod_sig = prod_signer.sign(0, [0x7E; 32], &leaf_sig_msg);

    // 3. Compete in Pareto tournament directly against PureNssa incumbent -> PROMOTED to gen 2!
    let out_avx512 = market
        .register_or_compete_leaf_asm(
            SelectionObjective::ParetoDominates,
            LeafAsmAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: avx512_perf,
                fuel_bound: 120,
                callee_contract: c_avx512.clone(),
                replay_evidence: &ev_avx512,
                leaf_asm: leaf_evidence,
                auth: LeafAsmAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &prod_sig,
                },
            },
        )
        .expect("verified AVX-512 leaf-asm must win Pareto tournament over scalar PureNssa");
    match out_avx512 {
        MarketTournamentOutcome::Promoted {
            key,
            old_generation,
            new_generation,
            old_cert_blake3,
            new_cert_blake3,
            new_artifact_blake3,
            upgrade_cert_blake3: _,
            evicted_oldest_artifact_blake3,
        } => {
            assert_eq!(key, MarketSlotKey::new(spec_id, TargetIsa::X86_64));
            assert_eq!(old_generation, 1);
            assert_eq!(new_generation, 2);
            assert_eq!(old_cert_blake3, *scalar_winner.cert_blake3());
            assert_ne!(new_cert_blake3, old_cert_blake3);
            assert_eq!(new_artifact_blake3, *ev_avx512.artifact_blake3());
            assert_eq!(evicted_oldest_artifact_blake3, None);
        }
        MarketTournamentOutcome::InstalledInitial {
            key: _,
            generation: _,
            cert_blake3: _,
            artifact_blake3: _,
        } => panic!("expected Promoted outcome when leaf-asm beats PureNssa"),
    }

    let avx512_winner = market.winner(spec_id, TargetIsa::X86_64).expect("leaf-asm winner");
    assert!(avx512_winner.origin().is_leaf_asm());
    assert_eq!(avx512_winner.latency_ns(), 85);
    assert_eq!(avx512_winner.code_bytes(), 64);
    let binding = avx512_winner.leaf_asm_binding().expect("sealed binding");
    assert_eq!(binding.red_zone_bytes(), 0);
    assert_eq!(binding.abi_max_stack_bytes(), 256);
    assert!(binding.arbitrary_stack_mem0_proved());
    assert_eq!(
        binding.refinement_proof_kind(),
        RefinementProofKind::BehavioralSpecRefinement
    );
    assert!(binding.independent_kernel_verified());
    assert_eq!(binding.zen5_prot_none_calls(), 10_000);
    assert_eq!(
        binding.cpuid_fallback().fallback_impl_cert_blake3(),
        scalar_winner.cert_blake3()
    );
    assert!(binding.portable_encoding().portable_encodings_verified());
    assert!(binding.portable_encoding().vendor_nan_payload_free());

    // Refusing to chain another VerifiedLeafAsm as a CPUID fallback prevents SIGILL loops.
    let chain_err = CpuidFallbackTarget::from_pure_nssa_incumbent(
        CPUID_FEAT_X86_AVX512VL,
        avx512_winner,
    )
    .expect_err("must reject VerifiedLeafAsm as CPUID fallback target");
    assert_eq!(chain_err.code, E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK);

    // 4. Verify 2-level production HSS signature also promotes an even faster leaf-asm (gen 2 -> 3).
    let (_n_avx512_v2, ev_avx512_v2) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(48), 64);
    let avx512_v2_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 60,
        peak_stack_bytes: 64,
    };
    let leaf_v2_msg = canonical_leaf_asm_signing_message(
        &ev_avx512_v2,
        TargetIsa::X86_64,
        avx512_v2_perf,
        120,
        &c_avx512,
        &leaf_evidence,
    )
    .expect("leaf v2 msg");
    let hss_root = MiniH5Signer::new([0xC1; 16], [0xD1; 32]);
    let hss_child = MiniH5Signer::new([0xC2; 16], [0xD2; 32]);
    let hss_pk = HssPublicKey::from_top_lms_pubkey(hss_root.public_key());
    let child_pk = hss_child.public_key();
    let sig0 = hss_root.sign(0, [0x11; 32], &child_pk.to_bytes());
    let sig1 = hss_child.sign(0, [0x22; 32], &leaf_v2_msg);
    let hss_sig = HssSignature::from_parts(sig0, child_pk, sig1).expect("HSS sig");

    let out_v2 = market
        .register_or_compete_leaf_asm(
            SelectionObjective::ParetoDominates,
            LeafAsmAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: avx512_v2_perf,
                fuel_bound: 120,
                callee_contract: c_avx512,
                replay_evidence: &ev_avx512_v2,
                leaf_asm: leaf_evidence,
                auth: LeafAsmAuthProof::PinnedHssSignature {
                    pubkey: &hss_pk,
                    signature: &hss_sig,
                },
            },
        )
        .expect("HSS-signed AVX-512 v2 promotes to gen 3");
    assert!(matches!(
        out_v2,
        MarketTournamentOutcome::Promoted {
            key: _,
            old_generation: 2,
            new_generation: 3,
            old_cert_blake3: _,
            new_cert_blake3: _,
            new_artifact_blake3: _,
            upgrade_cert_blake3: _,
            evicted_oldest_artifact_blake3: None,
        }
    ));
    assert_eq!(
        market.winner(spec_id, TargetIsa::X86_64).expect("v2").auth_kind(),
        CandidateAuthKind::ProductionHssSignature
    );

    // 5. Rollback twice cleanly restores scalar PureNssa baseline (gen 3 -> 4 -> 5).
    let _rb1 = market.rollback(spec_id, TargetIsa::X86_64).expect("rb1");
    let rb2 = market.rollback(spec_id, TargetIsa::X86_64).expect("rb2");
    assert_eq!(rb2.new_generation, 5);
    assert_eq!(
        market.winner(spec_id, TargetIsa::X86_64).expect("restored").origin(),
        &CandidateOrigin::PureNssa
    );
}

#[test]
fn d4_leaf_asm_all_red_team_hard_guards_and_sig_tamper_fail_closed() {
    let fx = build_test_fixture();
    let spec_id = FrozenSpecId::from_bytes(*blake3::hash(b"spec:adler32_vnni:v1").as_bytes());
    let other_spec_id =
        FrozenSpecId::from_bytes(*blake3::hash(b"spec:other_kernel:v1").as_bytes());
    let contract_id = *blake3::hash(b"contract:adler32:v1").as_bytes();
    let abi_id = *blake3::hash(b"abi:adler32:v1").as_bytes();
    let baseline_cert_b3 = *blake3::hash(b"cert:adler32:pure_nssa_baseline").as_bytes();

    let (_npkg, ev) =
        make_replayed_evidence(&fx, spec_id, contract_id, abi_id, &x86_nop_padded(48), 64);
    let contract = make_contract("self <= 1000", "self <= 500", 64, 100);
    let perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 90,
        peak_stack_bytes: 64,
    };
    let valid_fallback = CpuidFallbackTarget::new(
        CPUID_FEAT_X86_AVX512VL | CPUID_FEAT_X86_AVX512VNNI,
        spec_id,
        baseline_cert_b3,
    )
    .expect("valid fallback");

    let valid_leaf = LeafAsmEvidenceInput {
        red_zone_bytes: 0,
        abi_max_stack_bytes: 128,
        arbitrary_stack_mem0_proved: true,
        refinement_proof_kind: RefinementProofKind::BehavioralSpecRefinement,
        independent_kernel_verified: true,
        zen5_prot_none_calls: MIN_LEAF_ASM_ZEN5_PROT_NONE_CALLS,
        cpuid_fallback: Some(valid_fallback),
        portable_encodings_verified: true,
        vendor_nan_payload_free: true,
    };

    let prod_signer = MiniH5Signer::new([0xE1; 16], [0xF1; 32]);
    let prod_pk = prod_signer.public_key();
    assert!(!is_forbidden_dev_lms_pubkey(&prod_pk));
    let valid_msg = canonical_leaf_asm_signing_message(
        &ev,
        TargetIsa::X86_64,
        perf,
        100,
        &contract,
        &valid_leaf,
    )
    .expect("valid leaf msg");
    let valid_sig = prod_signer.sign(0, [0x44; 32], &valid_msg);

    let submit_with = |leaf_asm: LeafAsmEvidenceInput,
                       perf_override: ConsumerMeasuredPerf,
                       sig: &LmsSignature,
                       pk: &LmsPublicKey| {
        admit_leaf_asm_candidate(
            None,
            LeafAsmAdmissionInput {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                consumer_perf: perf_override,
                fuel_bound: 100,
                callee_contract: contract.clone(),
                replay_evidence: &ev,
                leaf_asm,
                auth: LeafAsmAuthProof::PinnedLmsSignature {
                    pubkey: pk,
                    signature: sig,
                },
            },
        )
    };

    // Positive sanity: valid leaf-asm candidate admits cleanly.
    let ok_cert = submit_with(valid_leaf, perf, &valid_sig, &prod_pk)
        .expect("valid leaf-asm candidate must admit");
    assert!(ok_cert.origin().is_leaf_asm());

    // Guard (a.1): red_zone_bytes > 0 -> E_MARKET_LEAF_ASM_RED_ZONE_FORBIDDEN
    let mut bad_rz = valid_leaf;
    bad_rz.red_zone_bytes = 128;
    assert_eq!(
        submit_with(bad_rz, perf, &valid_sig, &prod_pk).unwrap_err().code,
        E_MARKET_LEAF_ASM_RED_ZONE_FORBIDDEN
    );

    // Guard (a.2): peak_stack_bytes > abi_max_stack_bytes -> E_MARKET_LEAF_ASM_STACK_EXCEEDS_ABI
    let mut bad_abi_stack = valid_leaf;
    bad_abi_stack.abi_max_stack_bytes = 32;
    assert_eq!(
        submit_with(bad_abi_stack, perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_LEAF_ASM_STACK_EXCEEDS_ABI
    );

    // Guard (a.3): arbitrary_stack_mem0_proved == false -> E_MARKET_LEAF_ASM_ARBITRARY_STACK_MEM0_UNPROVED
    let mut bad_mem0 = valid_leaf;
    bad_mem0.arbitrary_stack_mem0_proved = false;
    assert_eq!(
        submit_with(bad_mem0, perf, &valid_sig, &prod_pk).unwrap_err().code,
        E_MARKET_LEAF_ASM_ARBITRARY_STACK_MEM0_UNPROVED
    );

    // Guard (b.1): missing CpuidFallbackTarget (None) -> E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    let mut missing_fb = valid_leaf;
    missing_fb.cpuid_fallback = None;
    assert_eq!(
        submit_with(missing_fb, perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    );

    // Guard (b.2): empty isa_required_mask (0) & zero fallback digest rejected by private-ctor newtype!
    assert_eq!(
        CpuidFallbackTarget::new(0, spec_id, baseline_cert_b3)
            .unwrap_err()
            .code,
        E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    );
    assert_eq!(
        CpuidFallbackTarget::new(CPUID_FEAT_X86_AVX512VL, spec_id, [0u8; 32])
            .unwrap_err()
            .code,
        E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    );

    // Guard (b.3): fallback pinned to wrong spec_id -> E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    let wrong_spec_fb =
        CpuidFallbackTarget::new(CPUID_FEAT_X86_AVX512VL, other_spec_id, baseline_cert_b3)
            .expect("constructible with other_spec_id");
    let mut bad_fb_spec = valid_leaf;
    bad_fb_spec.cpuid_fallback = Some(wrong_spec_fb);
    assert_eq!(
        submit_with(bad_fb_spec, perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    );

    // Guard (b.4): cross-ISA CPUID feature mask (Aarch64 NEON bit on X86_64 candidate) -> E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    let cross_isa_fb =
        CpuidFallbackTarget::new(CPUID_FEAT_AARCH64_NEON, spec_id, baseline_cert_b3)
            .expect("valid aarch64 mask");
    let mut bad_fb_isa = valid_leaf;
    bad_fb_isa.cpuid_fallback = Some(cross_isa_fb);
    assert_eq!(
        submit_with(bad_fb_isa, perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    );

    // Guard (b.5): self-referential fallback pointing to own artifact -> E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    let self_fb = CpuidFallbackTarget::new(
        CPUID_FEAT_X86_AVX512VL,
        spec_id,
        *ev.artifact_blake3(),
    )
    .expect("self artifact digest");
    let mut bad_self_fb = valid_leaf;
    bad_self_fb.cpuid_fallback = Some(self_fb);
    assert_eq!(
        submit_with(bad_self_fb, perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_LEAF_ASM_MISSING_CPUID_FALLBACK
    );

    // Guard (c.1): tautological `bytes = bytes` stub -> E_MARKET_LEAF_ASM_TAUTOLOGICAL_PROOF
    let mut bad_taut = valid_leaf;
    bad_taut.refinement_proof_kind = RefinementProofKind::StructuralBytesOnlyNonAdmissible;
    assert_eq!(
        submit_with(bad_taut, perf, &valid_sig, &prod_pk).unwrap_err().code,
        E_MARKET_LEAF_ASM_TAUTOLOGICAL_PROOF
    );

    // Guard (c.2): independent_kernel_verified == false -> E_MARKET_LEAF_ASM_KERNEL_UNVERIFIED
    let mut bad_kernel = valid_leaf;
    bad_kernel.independent_kernel_verified = false;
    assert_eq!(
        submit_with(bad_kernel, perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_LEAF_ASM_KERNEL_UNVERIFIED
    );

    // Guard (c.3): zen5_prot_none_calls < 5_000 (4_999) -> E_MARKET_LEAF_ASM_INSUFFICIENT_SILICON_FUZZ
    let mut bad_fuzz = valid_leaf;
    bad_fuzz.zen5_prot_none_calls = 4_999;
    assert_eq!(
        submit_with(bad_fuzz, perf, &valid_sig, &prod_pk).unwrap_err().code,
        E_MARKET_LEAF_ASM_INSUFFICIENT_SILICON_FUZZ
    );

    // Guard (d.1): portable_encodings_verified == false -> E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING
    let mut bad_port = valid_leaf;
    bad_port.portable_encodings_verified = false;
    assert_eq!(
        submit_with(bad_port, perf, &valid_sig, &prod_pk).unwrap_err().code,
        E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING
    );
    assert_eq!(
        PortableEncodingEvidence::new(false, true).unwrap_err().code,
        E_MARKET_LEAF_ASM_NON_PORTABLE_ENCODING
    );

    // Guard (d.2): vendor_nan_payload_free == false -> E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE
    let mut bad_nan = valid_leaf;
    bad_nan.vendor_nan_payload_free = false;
    assert_eq!(
        submit_with(bad_nan, perf, &valid_sig, &prod_pk).unwrap_err().code,
        E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE
    );
    assert_eq!(
        PortableEncodingEvidence::new(true, false).unwrap_err().code,
        E_MARKET_LEAF_ASM_VENDOR_NAN_UNSAFE
    );

    // LMS Signature Tamper #1: bumping zen5_prot_none_calls (5000 -> 5001) under valid_sig -> E_MARKET_AUTH_FAILED
    let mut tampered_calls = valid_leaf;
    tampered_calls.zen5_prot_none_calls = 5_001;
    assert_eq!(
        submit_with(tampered_calls, perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_AUTH_FAILED
    );

    // LMS Signature Tamper #2: swapping fallback_impl_cert_blake3 under valid_sig -> E_MARKET_AUTH_FAILED
    let mut tampered_fb = valid_leaf;
    tampered_fb.cpuid_fallback = Some(
        CpuidFallbackTarget::new(
            CPUID_FEAT_X86_AVX512VL | CPUID_FEAT_X86_AVX512VNNI,
            spec_id,
            *blake3::hash(b"cert:other_fallback").as_bytes(),
        )
        .expect("other fb"),
    );
    assert_eq!(
        submit_with(tampered_fb, perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_AUTH_FAILED
    );

    // LMS Signature Tamper #3: forging latency_ns (90 -> 1) under valid_sig -> E_MARKET_AUTH_FAILED
    let forged_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 1,
        peak_stack_bytes: 64,
    };
    assert_eq!(
        submit_with(valid_leaf, forged_perf, &valid_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_AUTH_FAILED
    );

    // LMS Signature Tamper #4: cross-domain replay of PureNssa signature (`noble-spec-market-candidate-sig/v1`)
    // onto VerifiedLeafAsm (`noble-spec-market-leaf-asm-sig/v1`) -> E_MARKET_AUTH_FAILED
    let pure_nssa_msg =
        canonical_candidate_signing_message(&ev, TargetIsa::X86_64, perf, 100, &contract)
            .expect("pure nssa msg");
    let pure_nssa_sig = prod_signer.sign(1, [0x55; 32], &pure_nssa_msg);
    assert_eq!(
        submit_with(valid_leaf, perf, &pure_nssa_sig, &prod_pk)
            .unwrap_err()
            .code,
        E_MARKET_AUTH_FAILED
    );

    // Dev-CI LMS key rejected fail-closed with E_MARKET_DEV_KEY_FORBIDDEN!
    let dev_signer = MiniH5Signer::dev_ci_default();
    let dev_pk = dev_signer.public_key();
    let dev_sig = dev_signer.sign(0, [0x66; 32], &valid_msg);
    assert_eq!(
        submit_with(valid_leaf, perf, &dev_sig, &dev_pk)
            .unwrap_err()
            .code,
        E_MARKET_DEV_KEY_FORBIDDEN
    );
}
