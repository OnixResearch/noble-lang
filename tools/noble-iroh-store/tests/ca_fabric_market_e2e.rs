#![forbid(unsafe_code)]
//! Live E2E Integration Test Suite for `noble-ca-fabric` Wired Into `noble-iroh-store::superopt_market`.
//!
//! Verifies hardware-profile-aware Pareto resolution (`ParetoResolver` + `HardwareLateBinder`)
//! and SP 800-208 LMS-signed revocation failover (`LmsRevocationFailover`) on REAL code-bound
//! `NoStdLeanKernel`-replayed `.npkg` v3 candidates delivered over 4 KiB Bao streaming:
//! 1. Submits real code-bound `.npkg` v3 candidates for the SAME `FrozenSpecId`:
//!    - `X86_64Baseline` (480 ns)
//!    - `X86_64Avx2` (120 ns)
//!    - `X86_64Avx512Vl` (42 ns)
//! 2. Verifies hardware-profile late binding:
//!    - `HardwareProfile::Zen5Avx512` selects the fastest AVX-512 candidate (42 ns).
//!    - `HardwareProfile::X86_64Scalar` selects ONLY the baseline scalar candidate (480 ns),
//!      refusing AVX2/AVX-512 candidates unsupported by scalar hardware.
//!    - `HardwareProfile::Wasm32` fails closed (`E_NO_ADMITTED_IMPL`) when no Wasm32 impl exists.
//! 3. Verifies SP 800-208 LMS-signed revocation failover:
//!    - Forged (wrong LMS key) and 1-bit tampered revocations fail closed (`E_REVOCATION_SIG_INVALID`).
//!    - Valid LMS revocation banning `x86_64_avx512`:
//!      - `Zen5Avx512` automatically fails over to `X86_64Avx2` (120 ns) and serves its verified Bao stream!
//!      - Direct `serve_winner_bao_stream` on the revoked slot winner fails closed (`E_NO_ADMITTED_IMPL`).
//!      - Re-submitting an already-revoked candidate fails closed (`E_NO_ADMITTED_IMPL`).
//!    - Valid LMS revocation banning `x86_64_avx2` by `artifact_blake3`:
//!      - `Zen5Avx512` fails over cleanly to `X86_64Baseline` (480 ns)!
//!    - Valid LMS revocation quarantining `MARKET_CHECKER_ID`:
//!      - ALL hardware profiles fail closed with `E_NO_ADMITTED_IMPL`!

use noble_ca_fabric::late_binder::HardwareProfile;
use noble_ca_fabric::revocation::{PolicyRevocationPayload, SignedPolicyRevocation};
use noble_ca_fabric::{E_NO_ADMITTED_IMPL, E_REVOCATION_SIG_INVALID};
use noble_code_bind_fixture::{x86_code_variants, CodeBindFixture, X86_ROOT};
use noble_iroh_store::bao_stream_verify::{encode_bao_stream, BaoStreamVerifier};
use noble_iroh_store::spec_market::{
    CandidateAuthProof, ConsumerMeasuredPerf, FrozenSpecId, SelectionObjective, TargetIsa,
};
use noble_iroh_store::superopt_market::{
    SuperoptCandidateSubmission, SuperoptMarketStore, MARKET_CHECKER_ID,
};
use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes,
    NpkgV3AdmissionPolicy,
    NpkgV3Auth,
    ReleaseKeyCustodyProfile,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::pqc_lms::{
    shake256, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
    LMS_TREE_HEIGHT,
};
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract,
};
use noble_verify_core::KernelCheckLimits;

const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

const MARKET_SYM: &str = "noble_ca_market_fn";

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

struct MarketLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl MarketLmsSigner {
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

    fn sign_revocation(
        &self,
        payload: PolicyRevocationPayload,
        q: u32,
        c: [u8; 32],
    ) -> SignedPolicyRevocation {
        let msg = payload
            .canonical_signing_message()
            .expect("revocation signing message");
        let sig = self.sign(q, c, &msg);
        SignedPolicyRevocation::from_lms_parts(payload, &self.public_key(), &sig)
    }
}

fn build_bound_x86_64_elf64(exec_text: &[u8], ro_end: usize, payload_tag: u8) -> Vec<u8> {
    let mut buf = vec![0u8; ro_end + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&62u16.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[256..ro_end].fill(payload_tag);

    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(ro_end as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[ro_end..ro_end + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn default_callee_contract(stack_bound: u32) -> RefinementCalleeContract {
    RefinementCalleeContract {
        param_types: vec![
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024")
                .expect("refined param"),
        ],
        return_type: parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024")
            .expect("refined ret"),
        max_stack_bytes: u64::from(stack_bound),
        max_insn_bound: 1000,
    }
}

struct SubmitCandArgs<'a> {
    fixture: &'a CodeBindFixture,
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    isa_profile: NpkgCoreIsaProfile,
    code: &'a [u8],
    latency_ns: u64,
    stack_bound: u32,
    payload_tag: u8,
    pkg_signer: &'a MarketLmsSigner,
    pkg_q: u32,
}

fn submit_code_bound_candidate(
    store: &mut SuperoptMarketStore,
    args: SubmitCandArgs<'_>,
) -> Result<[u8; 32], noble_iroh_store::superopt_market::SuperoptMarketError> {
    let SubmitCandArgs {
        fixture,
        spec_id,
        contract_id,
        abi_id,
        isa_profile,
        code,
        latency_ns,
        stack_bound,
        payload_tag,
        pkg_signer,
        pkg_q,
    } = args;
    let payload = build_bound_x86_64_elf64(code, 8192, payload_tag);
    let artifact_blake3 = *blake3::hash(&payload).as_bytes();
    let syms = [NpkgV3BuildSymbol {
        name: MARKET_SYM,
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: stack_bound,
        isa_profile,
        spec_id: *spec_id.as_bytes(),
        target_root: X86_ROOT,
        nld1_bytes: &fixture.proof_for(code).nld1,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id,
        abi_id,
        metadata_bytes: format!("{{\"isa\":\"{}\"}}", isa_profile.as_str()).as_bytes(),
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build .npkg v3");

    let structural = verify_npkg_v3_structural_bytes(&npkg).expect("structural v3");
    let v3_msg = structural.canonical_lms_signing_message_v3();
    let v3_sig = pkg_signer.sign(pkg_q, *blake3::hash(&v3_msg).as_bytes(), &v3_msg);
    let pkg_pk = pkg_signer.public_key();

    let (expected_stmts, bindings) = fixture.x86_policy_maps(&[(isa_profile.as_str(), MARKET_SYM)]);
    let stream = encode_bao_stream(&npkg).expect("encode bao stream");

    let receipt = store.submit_candidate_bao_stream(SuperoptCandidateSubmission {
        expected_spec_id: spec_id,
        expected_contract_id: contract_id,
        expected_abi_id: abi_id,
        target_isa: TargetIsa::X86_64,
        objective: SelectionObjective::MinLatency,
        consumer_perf: ConsumerMeasuredPerf {
            consumer_measured_latency_ns: latency_ns,
            peak_stack_bytes: stack_bound,
        },
        fuel_bound: 1000,
        callee_contract: default_callee_contract(stack_bound),
        expected_bao_root: stream.root_hash,
        stream: &stream,
        v3_auth: NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &pkg_pk,
            signature: &v3_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        },
        policy: NpkgV3AdmissionPolicy {
            base_checkpoint: &fixture.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &expected_stmts,
            symbol_bindings: &bindings,
            limits: KernelCheckLimits::default_nostd(),
        },
        market_auth: CandidateAuthProof::PinnedSpecProofReplay {
            expected_spec_id: spec_id,
            expected_artifact_blake3: artifact_blake3,
        },
    })?;
    Ok(receipt.artifact_blake3)
}

#[test]
fn hardware_profile_pareto_selection_and_lms_revocation_failover_on_code_bound_candidates() {
    let fixture = CodeBindFixture::get();
    let variants = x86_code_variants();
    assert!(variants.len() >= 3, "need at least 3 distinct code-bound x86 variants");

    let spec_id = FrozenSpecId::from_bytes([0x55u8; 32]);
    let contract_id = [0x66u8; 32];
    let abi_id = [0x77u8; 32];

    let pkg_signer = MarketLmsSigner::new(*b"MKT-CA-PKG-KEY01", [0x21u8; 32]);
    let rev_authority = MarketLmsSigner::new(*b"MKT-CA-REV-AUTH1", [0x31u8; 32]);
    let attacker = MarketLmsSigner::new(*b"MKT-CA-ATTACKER!", [0x41u8; 32]);

    let mut store = SuperoptMarketStore::new().with_revocation_authority(rev_authority.public_key());

    // Submit 3 progressively faster REAL code-bound candidates for the exact same FrozenSpecId:
    // 1) Scalar baseline (480 ns)
    let scalar_art = submit_code_bound_candidate(
        &mut store,
        SubmitCandArgs {
            fixture,
            spec_id,
            contract_id,
            abi_id,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            code: &variants[0],
            latency_ns: 480,
            stack_bound: 256,
            payload_tag: 0x11,
            pkg_signer: &pkg_signer,
            pkg_q: 0,
        },
    )
    .expect("admit scalar baseline");

    // 2) AVX2 (120 ns)
    let avx2_art = submit_code_bound_candidate(
        &mut store,
        SubmitCandArgs {
            fixture,
            spec_id,
            contract_id,
            abi_id,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            code: &variants[1],
            latency_ns: 120,
            stack_bound: 256,
            payload_tag: 0x22,
            pkg_signer: &pkg_signer,
            pkg_q: 2,
        },
    )
    .expect("admit avx2");

    // 3) AVX-512 (42 ns)
    let avx512_art = submit_code_bound_candidate(
        &mut store,
        SubmitCandArgs {
            fixture,
            spec_id,
            contract_id,
            abi_id,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx512Vl,
            code: &variants[2],
            latency_ns: 42,
            stack_bound: 256,
            payload_tag: 0x33,
            pkg_signer: &pkg_signer,
            pkg_q: 4,
        },
    )
    .expect("admit avx512");

    // === Part 1: Hardware-Profile-Aware Pareto Late Binding ===
    // Zen5Avx512 selects AVX-512 (42 ns)
    let zen5_res = store
        .resolve_pareto_for_hardware_profile(spec_id, HardwareProfile::Zen5Avx512)
        .expect("Zen5Avx512 resolution");
    assert_eq!(zen5_res.isa_profile, NpkgCoreIsaProfile::X86_64Avx512Vl);
    assert_eq!(*zen5_res.cert.artifact_blake3(), avx512_art);
    assert_eq!(zen5_res.cert.latency_ns(), 42);
    assert!(!zen5_res.failed_over);

    // X86_64Scalar selects ONLY X86_64Baseline (480 ns), skipping AVX2 & AVX-512!
    let scalar_res = store
        .resolve_pareto_for_hardware_profile(spec_id, HardwareProfile::X86_64Scalar)
        .expect("X86_64Scalar resolution");
    assert_eq!(scalar_res.isa_profile, NpkgCoreIsaProfile::X86_64Baseline);
    assert_eq!(*scalar_res.cert.artifact_blake3(), scalar_art);
    assert_eq!(scalar_res.cert.latency_ns(), 480);

    // Wasm32 fails closed with E_NO_ADMITTED_IMPL when only x86_64 candidates exist!
    let wasm_err = store
        .resolve_pareto_for_hardware_profile(spec_id, HardwareProfile::Wasm32)
        .expect_err("Wasm32 profile must fail closed without Wasm32 candidates");
    assert_eq!(wasm_err.code, E_NO_ADMITTED_IMPL);

    // === Part 2: Forged / Tampered Revocation Negative Controls ===
    let avx512_erratum = PolicyRevocationPayload {
        revocation_id: "REV-MKT-AVX512-ERRATUM-001".to_string(),
        reason: "CPU erratum banning AVX-512".to_string(),
        revoked_artifact_blake3s: Vec::new(),
        revoked_isas: vec!["x86_64_avx512".to_string()],
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: Vec::new(),
        issued_epoch: 1,
    };
    let forged = attacker.sign_revocation(avx512_erratum.clone(), 0, [0xA1u8; 32]);
    let forged_err = store
        .apply_signed_revocation(&forged)
        .expect_err("forged revocation must be rejected");
    assert_eq!(forged_err.code, E_REVOCATION_SIG_INVALID);

    let mut tampered = rev_authority.sign_revocation(avx512_erratum.clone(), 0, [0xA2u8; 32]);
    tampered.payload.issued_epoch = 777;
    let tampered_err = store
        .apply_signed_revocation(&tampered)
        .expect_err("1-bit tampered revocation must be rejected");
    assert_eq!(tampered_err.code, E_REVOCATION_SIG_INVALID);

    // Active Zen5 resolution still untouched after rejected forged/tampered revocations!
    assert_eq!(
        *store
            .resolve_pareto_for_hardware_profile(spec_id, HardwareProfile::Zen5Avx512)
            .expect("still avx512")
            .cert
            .artifact_blake3(),
        avx512_art
    );

    // === Part 3: Valid LMS Revocation -> Automatic Failover (AVX-512 -> AVX2 -> Scalar -> Closed) ===
    let valid_avx512_rev = rev_authority.sign_revocation(avx512_erratum, 1, [0xB1u8; 32]);
    store
        .apply_signed_revocation(&valid_avx512_rev)
        .expect("valid AVX-512 revocation must apply");

    // Direct slot winner serving fails closed because active slot winner was AVX-512!
    let direct_err = store
        .serve_winner_bao_stream(spec_id, TargetIsa::X86_64)
        .expect_err("direct serve of revoked active winner must fail closed");
    assert_eq!(direct_err.code, E_NO_ADMITTED_IMPL);

    // Hardware-profile Pareto resolution automatically fails over to AVX2 (120 ns) & streams Bao!
    let (zen5_failover_1, bao_stream) = store
        .serve_pareto_winner_for_hardware_profile(spec_id, HardwareProfile::Zen5Avx512)
        .expect("Zen5Avx512 must fail over cleanly to AVX2");
    assert_eq!(zen5_failover_1.isa_profile, NpkgCoreIsaProfile::X86_64Avx2);
    assert_eq!(*zen5_failover_1.cert.artifact_blake3(), avx2_art);
    assert!(zen5_failover_1.failed_over);
    assert_eq!(zen5_failover_1.revoked_candidates_skipped, 1);

    // Re-verify the served 4 KiB Bao stream end-to-end!
    let mut bv = BaoStreamVerifier::new(bao_stream.root_hash, bao_stream.total_len).expect("bv");
    for pkt in &bao_stream.packets {
        bv.verify_chunk(pkt).expect("verify bao chunk");
    }
    let reassembled = bv.finish().expect("finish bao stream");
    assert!(!reassembled.is_empty());

    // Attempting to re-submit a revoked AVX-512 candidate fails closed!
    let resub_err = submit_code_bound_candidate(
        &mut store,
        SubmitCandArgs {
            fixture,
            spec_id,
            contract_id,
            abi_id,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx512Vl,
            code: &variants[2],
            latency_ns: 10,
            stack_bound: 256,
            payload_tag: 0x44,
            pkg_signer: &pkg_signer,
            pkg_q: 6,
        },
    )
    .expect_err("submitting revoked ISA candidate must fail closed");
    assert_eq!(resub_err.code, E_NO_ADMITTED_IMPL);

    // Revoke AVX2 by exact artifact_blake3 -> Zen5Avx512 fails over cleanly to X86_64Baseline!
    let avx2_rev = rev_authority.sign_revocation(
        PolicyRevocationPayload {
            revocation_id: "REV-MKT-AVX2-ARTIFACT-002".to_string(),
            reason: "Revoke specific AVX2 artifact_blake3".to_string(),
            revoked_artifact_blake3s: vec![hex::encode(avx2_art)],
            revoked_isas: Vec::new(),
            revoked_target_sem_ids: Vec::new(),
            revoked_checker_ids: Vec::new(),
            issued_epoch: 2,
        },
        2,
        [0xB2u8; 32],
    );
    store
        .apply_signed_revocation(&avx2_rev)
        .expect("apply AVX2 artifact revocation");

    let zen5_failover_2 = store
        .resolve_pareto_for_hardware_profile(spec_id, HardwareProfile::Zen5Avx512)
        .expect("Zen5Avx512 must fail over cleanly to X86_64Baseline");
    assert_eq!(
        zen5_failover_2.isa_profile,
        NpkgCoreIsaProfile::X86_64Baseline
    );
    assert_eq!(*zen5_failover_2.cert.artifact_blake3(), scalar_art);
    assert!(zen5_failover_2.failed_over);
    assert_eq!(zen5_failover_2.revoked_candidates_skipped, 2);

    // Quarantine checker_id -> ALL profiles fail closed with E_NO_ADMITTED_IMPL!
    let checker_rev = rev_authority.sign_revocation(
        PolicyRevocationPayload {
            revocation_id: "REV-MKT-CHECKER-ALL-003".to_string(),
            reason: "Quarantine checker across all profiles".to_string(),
            revoked_artifact_blake3s: Vec::new(),
            revoked_isas: Vec::new(),
            revoked_target_sem_ids: Vec::new(),
            revoked_checker_ids: vec![MARKET_CHECKER_ID.to_string()],
            issued_epoch: 3,
        },
        3,
        [0xB3u8; 32],
    );
    store
        .apply_signed_revocation(&checker_rev)
        .expect("apply checker quarantine");

    let closed_zen5 = store
        .resolve_pareto_for_hardware_profile(spec_id, HardwareProfile::Zen5Avx512)
        .expect_err("all-revoked Zen5 must fail closed");
    assert_eq!(closed_zen5.code, E_NO_ADMITTED_IMPL);
    let closed_scalar = store
        .resolve_pareto_for_hardware_profile(spec_id, HardwareProfile::X86_64Scalar)
        .expect_err("all-revoked scalar must fail closed");
    assert_eq!(closed_scalar.code, E_NO_ADMITTED_IMPL);
}
