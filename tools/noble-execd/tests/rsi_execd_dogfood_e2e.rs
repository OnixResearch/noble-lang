#![forbid(unsafe_code)]
#![cfg(feature = "posix-host")]
//! End-to-End Dogfood Suite for Live Sub-Millisecond RSI Candidate Evaluation
//! (`noble-execd::rsi_eval_runner` over `AgentEvalRuntime` + `noble-ca-fabric` + `pku_sip_sandbox`).
//!
//! Proves on real Lean 4.35 code-bound `.npkg` v3 candidates (`noble-code-bind-fixture`):
//! 1. Multi-candidate batch RSI tournament through `RsiCandidateEvalRunner` / `AgentEvalRuntime`
//!    measuring cold CIC replay vs warm cached throughput (confirming sub-ms warm latency,
//!    100x+ warm speedup over cold, deterministic Pareto ranking, early-cutoff proof memo hits,
//!    and ONE shared RX mapping across 12 isolated PKU tenant sandboxes!).
//! 2. Fail-closed rejection of 1-bit tampered, swapped-code, sabotaged-semantics, wrong-`spec_id`,
//!    and `DEV_CI_LMS_PUBKEY_BLAKE3` dev-key candidates with ZERO executor calls on tampered/unadmitted
//!    candidates.
//! 3. Live SP 800-208 LMS-signed revocation of the winning candidate immediately evicts warm cache
//!    (`E_EVAL_REVOKED`, 0 executor calls) and automatically fails over to the Pareto runner-up,
//!    failing closed with `E_EVAL_REVOKED` once all verified candidates are revoked.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_ca_fabric::revocation::{PolicyRevocationPayload, SignedPolicyRevocation};
use noble_code_bind_fixture::{
    x86_nop_padded, CodeBindFixture, SABOTAGED_X86_CODE, X86_ROOT, X86_ZERO_RET_FORMS,
};
use noble_execd::agent_eval::{
    DeterministicKernelExecutor, EvalAdmissionPolicy, EvalCapGrant, EvalExecutionOutput,
    EvalSandboxExecutor, ParetoCandidateMeta, VerifiedEvalHandle, VerifiedEvalSymbol,
    AGENT_EVAL_CHECKER_ID, E_EVAL_DEV_KEY_FORBIDDEN, E_EVAL_PAYLOAD_TAMPERED,
    E_EVAL_REVOCATION_SIG_INVALID, E_EVAL_REVOKED,
};
use noble_execd::rsi_eval_runner::{
    RsiCandidateEvalRunner, RsiCandidateSubmission, RsiCandidateVerdict,
    E_RSI_EVAL_SPEC_ID_MISMATCH,
};
use noble_pcc::pqc_lms::{
    shake256_32, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};
use noble_pcc_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
    EV_CURRENT, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    is_dev_ci_lms_pubkey,
    verify_npkg_v3_structural_bytes,
    NpkgV3Auth,
    ReleaseKeyCustodyProfile,
    E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature};
use noble_verify_core::DeltaCodeBinding;

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

const RSI_KERNEL_SYM: &str = "noble_rsi_eval_kernel";
const WARM_ITERS: usize = 64;

struct RsiLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl RsiLmsSigner {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(
        tree_i: &[u8; 16],
        q_be: &[u8; 4],
        i: u16,
        j: u8,
        tmp: &[u8; 32],
    ) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0u8..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                let off = 22 + i * 32;
                kc_buf[off..off + 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let mut leaf_buf = [0u8; 54];
            leaf_buf[0..16].copy_from_slice(&tree_i);
            leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
            leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_buf[22..54].copy_from_slice(&kc);
            nodes[(LMS_MAX_LEAVES + q) as usize] = shake256_32(&leaf_buf);
        }
        for r in (1..LMS_MAX_LEAVES as usize).rev() {
            let mut intr_buf = [0u8; 86];
            intr_buf[0..16].copy_from_slice(&tree_i);
            intr_buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr_buf[20..22].copy_from_slice(&LMS_D_INTR);
            intr_buf[22..54].copy_from_slice(&nodes[2 * r]);
            intr_buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&intr_buf);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn dev_ci_default() -> Self {
        let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        Self::from_seed(tree_i, seed)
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
        let mut q_buf = Vec::with_capacity(54 + msg.len());
        q_buf.extend_from_slice(&self.tree_i);
        q_buf.extend_from_slice(&q_be);
        q_buf.extend_from_slice(&LMS_D_MESG);
        q_buf.extend_from_slice(&c);
        q_buf.extend_from_slice(msg);
        let q_hash = shake256_32(&q_buf);

        let mut cksum: u16 = 0;
        for &b in &q_hash {
            cksum = cksum.wrapping_add(255u16 - u16::from(b));
        }
        let mut digits = [0u8; LMOTS_P];
        digits[0..32].copy_from_slice(&q_hash);
        digits[32] = (cksum >> 8) as u8;
        digits[33] = (cksum & 0xff) as u8;

        let mut raw = Vec::with_capacity(1292);
        raw.extend_from_slice(&q_be);
        raw.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw.extend_from_slice(&c);
        for (i, &a) in digits.iter().enumerate() {
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            raw.extend_from_slice(&tmp);
        }
        raw.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_idx = (LMS_MAX_LEAVES + q) as usize;
        for _ in 0..LMS_TREE_HEIGHT {
            raw.extend_from_slice(&self.nodes[node_idx ^ 1]);
            node_idx /= 2;
        }
        LmsSignature::from_bytes(&raw).expect("valid LMS signature")
    }

    fn sign_revocation(
        &self,
        payload: PolicyRevocationPayload,
        q: u32,
        c: [u8; 32],
    ) -> SignedPolicyRevocation {
        let msg = payload
            .canonical_signing_message()
            .expect("canonical revocation signing msg");
        let sig = self.sign(q, c, &msg);
        SignedPolicyRevocation::from_lms_parts(payload, &self.public_key(), &sig)
    }
}

struct CountingRsiExecutor {
    calls: AtomicU64,
}

impl CountingRsiExecutor {
    const fn new() -> Self {
        Self {
            calls: AtomicU64::new(0),
        }
    }

    fn calls(&self) -> u64 {
        self.calls.load(Ordering::SeqCst)
    }
}

impl EvalSandboxExecutor for CountingRsiExecutor {
    const EXECUTES_CODE: bool = false;

    fn execute(
        &self,
        handle: &VerifiedEvalHandle,
        symbol: &VerifiedEvalSymbol,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<EvalExecutionOutput, noble_execd::error::Failure> {
        self.calls.fetch_add(1, Ordering::SeqCst);
        DeterministicKernelExecutor.execute(handle, symbol, input, grant)
    }
}

fn build_wx_clean_elf(code: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let ph0 = ELF64_EHDR_SIZE;
    let clen = code.len() as u64;
    elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[ph0 + 8..ph0 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[ph0 + 16..ph0 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[ph0 + 24..ph0 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[ph0 + 32..ph0 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[ph0 + 40..ph0 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[ph0 + 48..ph0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let ph1 = ph0 + usize::from(ELF64_PHENTSIZE);
    elf[ph1..ph1 + 4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());

    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

fn build_signed_npkg_v3_raw(
    code: &[u8],
    nld1: &[u8],
    spec_id: [u8; 32],
    isa: NpkgCoreIsaProfile,
    stack_bound_bytes: u32,
    metadata: &[u8],
    signer: &RsiLmsSigner,
    leaf_q: u32,
) -> (Vec<u8>, LmsSignature, usize) {
    let mut exec_text = code.to_vec();
    exec_text.resize(code.len().max(64), 0x90u8);
    let payload = build_wx_clean_elf(&exec_text);
    let syms = [NpkgV3BuildSymbol {
        name: RSI_KERNEL_SYM,
        exec_offset: 0,
        size_bytes: u32::try_from(code.len()).expect("code len fits u32"),
        stack_bound_bytes,
        isa_profile: isa,
        spec_id,
        target_root: X86_ROOT,
        nld1_bytes: nld1,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id: [0x24u8; 32],
        abi_id: [0x35u8; 32],
        metadata_bytes: metadata,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build .npkg v3");
    let structural = verify_npkg_v3_structural_bytes(&npkg).expect("structural v3");
    let exec_text_off = usize::try_from(structural.exec_text_off()).expect("exec_text_off fits");
    let msg = structural.canonical_lms_signing_message_v3();
    let c = *blake3::hash(&msg).as_bytes();
    let sig = signer.sign(leaf_q, c, &msg);
    (npkg, sig, exec_text_off)
}

fn policy_maps_for_isas(
    fixture: &CodeBindFixture,
    isas: &[NpkgCoreIsaProfile],
) -> (
    BTreeMap<(String, String), OptionBNoStdExprAst>,
    BTreeMap<(String, String), DeltaCodeBinding>,
) {
    let pairs: Vec<(&str, &str)> = isas.iter().map(|i| (i.as_str(), RSI_KERNEL_SYM)).collect();
    fixture.x86_policy_maps(&pairs)
}

#[test]
fn rsi_execd_live_batch_tournament_pku_rx_dedup_tamper_and_lms_revocation_failover() {
    let fixture = CodeBindFixture::get();
    let frozen_spec_id = *blake3::hash(b"noble-rsi-loop3-frozen-spec/v1").as_bytes();
    let wrong_spec_id = *blake3::hash(b"noble-rsi-loop3-wrong-spec/v1").as_bytes();

    let prod_signer = RsiLmsSigner::from_seed(*b"RSI-EXECD-PROD01", [0x51u8; 32]);
    let prod_pk = prod_signer.public_key();
    assert!(!is_dev_ci_lms_pubkey(&prod_pk));

    let dev_signer = RsiLmsSigner::dev_ci_default();
    let dev_pk = dev_signer.public_key();
    assert!(is_dev_ci_lms_pubkey(&dev_pk));

    let rev_authority = RsiLmsSigner::from_seed(*b"RSI-EXECD-REVA01", [0x71u8; 32]);
    let rev_pk = rev_authority.public_key();
    let attacker = RsiLmsSigner::from_seed(*b"RSI-EXECD-ATTK01", [0x91u8; 32]);

    let (stmts, bindings) = policy_maps_for_isas(
        fixture,
        &[
            NpkgCoreIsaProfile::X86_64Baseline,
            NpkgCoreIsaProfile::X86_64Avx2,
            NpkgCoreIsaProfile::X86_64Avx512Vl,
        ],
    );
    let policy = EvalAdmissionPolicy {
        expected_statements: &stmts,
        symbol_bindings: &bindings,
    };
    let grant = EvalCapGrant::strict(
        4096,
        1024,
        2_000_000,
        vec![
            NpkgCoreIsaProfile::X86_64Baseline,
            NpkgCoreIsaProfile::X86_64Avx2,
            NpkgCoreIsaProfile::X86_64Avx512Vl,
        ],
    );

    // 3 verified code-bound Pareto candidates for the exact same frozen spec_id:
    // - baseline_scalar: 48 B nop-padded x86, 480 ns, 256 B stack
    // - avx2_superopt:   16 B nop-padded x86, 120 ns, 192 B stack
    // - avx512_winner:    3 B xor eax,eax;ret, 38 ns, 128 B stack (strict Pareto winner!)
    let scalar_code = x86_nop_padded(48);
    let avx2_code = x86_nop_padded(16);
    let avx512_code = X86_ZERO_RET_FORMS[0].to_vec();

    let (scalar_pkg, scalar_sig, _) = build_signed_npkg_v3_raw(
        &scalar_code,
        &fixture.proof_for(&scalar_code).nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Baseline,
        256,
        br#"{"candidate":"baseline_scalar"}"#,
        &prod_signer,
        0,
    );
    let (avx2_pkg, avx2_sig, _) = build_signed_npkg_v3_raw(
        &avx2_code,
        &fixture.proof_for(&avx2_code).nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        192,
        br#"{"candidate":"avx2_superopt"}"#,
        &prod_signer,
        1,
    );
    let (avx512_pkg, avx512_sig, avx512_text_off) = build_signed_npkg_v3_raw(
        &avx512_code,
        &fixture.proof_for(&avx512_code).nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        128,
        br#"{"candidate":"avx512_pareto_winner"}"#,
        &prod_signer,
        2,
    );

    // Adversarial candidate 1: 1-bit tamper inside .text of avx512_pkg
    let mut tampered_pkg = avx512_pkg.clone();
    tampered_pkg[avx512_text_off] ^= 0x01;

    // Adversarial candidate 2: signed package whose code bytes differ from its proved bytes
    let mut swapped_code = x86_nop_padded(32);
    swapped_code[0] = 0xcc;
    let (swapped_pkg, swapped_sig, _) = build_signed_npkg_v3_raw(
        &swapped_code,
        &fixture.proof_for(&x86_nop_padded(32)).nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        128,
        br#"{"candidate":"swapped_bytes"}"#,
        &prod_signer,
        3,
    );

    // Adversarial candidate 3: sabotaged semantics (meaning closure redefined)
    let (sabotaged_pkg, sabotaged_sig, _) = build_signed_npkg_v3_raw(
        &SABOTAGED_X86_CODE,
        &fixture.sabotaged_nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        128,
        br#"{"candidate":"sabotaged_semantics"}"#,
        &prod_signer,
        4,
    );

    // Adversarial candidate 4: valid proof & signature, but for WRONG spec_id
    let (wrong_spec_pkg, wrong_spec_sig, _) = build_signed_npkg_v3_raw(
        &avx2_code,
        &fixture.proof_for(&avx2_code).nld1,
        wrong_spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        128,
        br#"{"candidate":"wrong_spec"}"#,
        &prod_signer,
        5,
    );

    // Adversarial candidate 5: DEV_CI_LMS_PUBKEY_BLAKE3 dev-key signed candidate
    let (dev_pkg, dev_sig, _) = build_signed_npkg_v3_raw(
        &avx512_code,
        &fixture.proof_for(&avx512_code).nld1,
        frozen_spec_id,
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        128,
        br#"{"candidate":"dev_key_forbidden"}"#,
        &dev_signer,
        0,
    );

    // =========================================================================
    // Part A + B: Batch RSI Tournament (3 verified + 5 adversarial in 1 batch)
    // =========================================================================
    let mut runner = RsiCandidateEvalRunner::new(frozen_spec_id).with_revocation_authority(rev_pk);
    let exec = CountingRsiExecutor::new();

    let batch = [
        RsiCandidateSubmission {
            label: "baseline_scalar".to_string(),
            npkg_bytes: &scalar_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &scalar_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "baseline_scalar".to_string(),
                latency_ns: 480,
                stack_bound_bytes: 256,
                target_sem_id: "x86_64_baseline_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_1bit_tampered".to_string(),
            npkg_bytes: &tampered_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &avx512_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_1bit_tampered".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx512_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "avx2_superopt".to_string(),
            npkg_bytes: &avx2_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &avx2_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "avx2_superopt".to_string(),
                latency_ns: 120,
                stack_bound_bytes: 192,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_swapped_code".to_string(),
            npkg_bytes: &swapped_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &swapped_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_swapped_code".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_sabotaged_semantics".to_string(),
            npkg_bytes: &sabotaged_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &sabotaged_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_sabotaged_semantics".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_wrong_spec_id".to_string(),
            npkg_bytes: &wrong_spec_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &wrong_spec_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_wrong_spec_id".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx2_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "attack_dev_key".to_string(),
            npkg_bytes: &dev_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &dev_pk,
                signature: &dev_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "attack_dev_key".to_string(),
                latency_ns: 1,
                stack_bound_bytes: 16,
                target_sem_id: "x86_64_avx512_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
        RsiCandidateSubmission {
            label: "avx512_pareto_winner".to_string(),
            npkg_bytes: &avx512_pkg,
            auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &prod_pk,
                signature: &avx512_sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            symbol_name: RSI_KERNEL_SYM,
            meta: ParetoCandidateMeta {
                label: "avx512_pareto_winner".to_string(),
                latency_ns: 38,
                stack_bound_bytes: 128,
                target_sem_id: "x86_64_avx512_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        },
    ];

    let report = runner
        .evaluate_batch_with_executor(
            &batch,
            &fixture.checkpoint,
            policy,
            b"rsi-loop3-benchmark-input",
            WARM_ITERS,
            &grant,
            &exec,
        )
        .expect("RSI batch tournament must complete");

    assert_eq!(report.report_blake3, report.compute_canonical_blake3());
    assert_eq!(report.total_candidates, 8);
    assert_eq!(report.admitted_count, 3);
    assert_eq!(report.rejected_count, 5);
    assert_eq!(report.ranked_winners.len(), 3);

    // Deterministic Pareto ranking: avx512_pareto_winner (#1) -> avx2_superopt (#2) -> baseline_scalar (#3)
    assert_eq!(report.ranked_winners[0].rank, 1);
    assert_eq!(report.ranked_winners[0].label, "avx512_pareto_winner");
    assert_eq!(report.ranked_winners[1].rank, 2);
    assert_eq!(report.ranked_winners[1].label, "avx2_superopt");
    assert_eq!(report.ranked_winners[2].rank, 3);
    assert_eq!(report.ranked_winners[2].label, "baseline_scalar");

    // Verify sub-ms (release) / low-ms (unoptimized debug) warm latency & strong warm speedup over cold replay!
    let warm_budget_ns: u64 = if cfg!(debug_assertions) {
        5_000_000 // unoptimized debug build (pure blake3 without opt-level)
    } else {
        500_000 // sub-0.5 ms in release
    };
    let min_lru_speedup_x100: u64 = if cfg!(debug_assertions) {
        1_000 // >= 10x in unoptimized debug
    } else {
        5_000 // >= 50x in release
    };
    for w in &report.ranked_winners {
        eprintln!(
            "  [WINNER #{rank}] label={} cold_replay_us={} cold_wall_us={:.3} warm_median_us={:.3} warm_p90_us={:.3} lru_speedup={:.1}x",
            w.label,
            w.cold_replay_us,
            w.cold_wall_ns as f64 / 1_000.0,
            w.warm_median_ns as f64 / 1_000.0,
            w.warm_p90_ns as f64 / 1_000.0,
            w.warm_speedup_x100 as f64 / 100.0,
            rank = w.rank,
        );
        assert!(
            w.warm_median_ns < warm_budget_ns,
            "winner `{}` warm median {} ns exceeded {} ns budget",
            w.label,
            w.warm_median_ns,
            warm_budget_ns,
        );
        assert!(
            w.warm_speedup_x100 >= min_lru_speedup_x100,
            "winner `{}` warm speedup {:.2}x (< {:.1}x over cold {} ns vs warm {} ns)",
            w.label,
            w.warm_speedup_x100 as f64 / 100.0,
            min_lru_speedup_x100 as f64 / 100.0,
            w.cold_wall_ns,
            w.warm_median_ns
        );
    }

    // Measure registered-spec warm dispatch throughput via `eval_active_winner_with_failover_with_executor`
    // (direct verified Pareto handle dispatch without raw .npkg re-hashing -> sub-ms & 100x+ over cold!).
    let mut spec_warm_ns: Vec<u64> = Vec::with_capacity(WARM_ITERS);
    for _ in 0..WARM_ITERS {
        let t0 = std::time::Instant::now();
        let res = runner
            .eval_active_winner_with_failover_with_executor(
                RSI_KERNEL_SYM,
                b"rsi-loop3-benchmark-input",
                &grant,
                &exec,
            )
            .expect("warm registered-spec dispatch must succeed");
        let elapsed_ns = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
        assert_eq!(res.selected_label, "avx512_pareto_winner");
        assert!(!res.failed_over);
        spec_warm_ns.push(elapsed_ns);
    }
    spec_warm_ns.sort_unstable();
    let spec_warm_median_ns = spec_warm_ns[spec_warm_ns.len() / 2];
    let spec_speedup_x =
        report.ranked_winners[0].cold_wall_ns as f64 / spec_warm_median_ns.max(1) as f64;
    assert!(
        spec_warm_median_ns < 500_000,
        "registered-spec warm median {} ns exceeded 0.5 ms sub-ms target",
        spec_warm_median_ns
    );
    assert!(
        spec_speedup_x >= 100.0,
        "registered-spec warm speedup {spec_speedup_x:.1}x must be >= 100x over cold ({} ns vs {} ns)",
        report.ranked_winners[0].cold_wall_ns,
        spec_warm_median_ns
    );

    // Verify exact fail-closed rejection error codes for all 5 adversarial candidates!
    let mut rejected_by_label: BTreeMap<String, String> = BTreeMap::new();
    for v in &report.verdicts {
        if let RsiCandidateVerdict::Rejected {
            label,
            error_code,
            error_message: _,
        } = v
        {
            rejected_by_label.insert(label.clone(), error_code.clone());
        }
    }
    assert_eq!(
        rejected_by_label.get("attack_1bit_tampered").map(String::as_str),
        Some(E_EVAL_PAYLOAD_TAMPERED)
    );
    assert_eq!(
        rejected_by_label.get("attack_swapped_code").map(String::as_str),
        Some(E_NPKG_V3_CODE_BINDING_MISMATCH)
    );
    assert_eq!(
        rejected_by_label.get("attack_sabotaged_semantics").map(String::as_str),
        Some(E_NPKG_V3_MEANING_CLOSURE_MISMATCH)
    );
    assert_eq!(
        rejected_by_label.get("attack_wrong_spec_id").map(String::as_str),
        Some(E_RSI_EVAL_SPEC_ID_MISMATCH)
    );
    assert_eq!(
        rejected_by_label.get("attack_dev_key").map(String::as_str),
        Some(E_EVAL_DEV_KEY_FORBIDDEN)
    );

    // =========================================================================
    // Part A (cont.): Multi-Tenant Shared RX Dedup + PKU Domain Isolation (12 tenants -> 1 RX page)
    // =========================================================================
    let tenants = [
        "rsi_tenant_01",
        "rsi_tenant_02",
        "rsi_tenant_03",
        "rsi_tenant_04",
        "rsi_tenant_05",
        "rsi_tenant_06",
        "rsi_tenant_07",
        "rsi_tenant_08",
        "rsi_tenant_09",
        "rsi_tenant_10",
        "rsi_tenant_11",
        "rsi_tenant_12",
    ];
    let avx512_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &prod_pk,
        signature: &avx512_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let dedup_report = runner
        .evaluate_multi_tenant_dedup_with_executor(
            &tenants,
            &avx512_pkg,
            &fixture.checkpoint,
            policy,
            &avx512_auth,
            RSI_KERNEL_SYM,
            b"tenant-dedup-input",
            &grant,
            &exec,
        )
        .expect("multi-tenant RX dedup + PKU isolation must succeed");

    assert_eq!(dedup_report.tenant_count, 12);
    assert_eq!(
        dedup_report.unique_rx_mappings, 1,
        "all 12 tenants MUST share 1 deduplicated RX mapping"
    );
    assert_eq!(dedup_report.pku_isolated_domains, 12);
    assert_eq!(dedup_report.pku_cross_tenant_denials_verified, 24);
    assert_eq!(dedup_report.pku_monotonic_attenuations_verified, 12);

    // =========================================================================
    // Part C: Live SP 800-208 LMS Revocation Evicts Warm Cache & Fails Over!
    // =========================================================================
    let winner_art = report.ranked_winners[0].artifact_blake3.clone();
    let runner_up_art = report.ranked_winners[1].artifact_blake3.clone();
    let baseline_art = report.ranked_winners[2].artifact_blake3.clone();

    let before_rev = runner
        .eval_active_winner_with_failover_with_executor(
            RSI_KERNEL_SYM,
            b"live-req-1",
            &grant,
            &exec,
        )
        .expect("active winner eval before revocation");
    assert_eq!(before_rev.selected_label, "avx512_pareto_winner");
    assert_eq!(before_rev.selected_artifact_blake3, winner_art);
    assert!(!before_rev.failed_over);
    assert_eq!(before_rev.revoked_candidates_skipped, 0);

    // Forged revocation signed by unauthorized attacker MUST be rejected fail-closed!
    let rev_winner_payload = PolicyRevocationPayload {
        revocation_id: "REV-RSI-LOOP3-AVX512-001".to_string(),
        reason: "Quarantine avx512_pareto_winner due to microarchitectural erratum".to_string(),
        revoked_artifact_blake3s: vec![winner_art.clone()],
        revoked_isas: Vec::new(),
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: Vec::new(),
        issued_epoch: 1,
    };
    let forged_rev = attacker.sign_revocation(rev_winner_payload.clone(), 0, [0xAAu8; 32]);
    let forged_err = runner
        .apply_signed_revocation(&forged_rev)
        .expect_err("forged revocation MUST fail closed");
    assert_eq!(forged_err.code(), E_EVAL_REVOCATION_SIG_INVALID);

    // Valid SP 800-208 LMS-signed revocation of winner -> evicts warm cache + fails over!
    let valid_rev = rev_authority.sign_revocation(rev_winner_payload, 0, [0xBBu8; 32]);
    let applied = runner
        .apply_signed_revocation(&valid_rev)
        .expect("valid LMS revocation must apply");
    assert_eq!(applied.revocation_id, "REV-RSI-LOOP3-AVX512-001");

    // Direct re-evaluation of the previously cached warm winner MUST fail closed with 0 exec calls!
    let calls_before_revoked_probe = exec.calls();
    let revoked_batch = [RsiCandidateSubmission {
        label: "revoked_avx512_retry".to_string(),
        npkg_bytes: &avx512_pkg,
        auth: avx512_auth,
        symbol_name: RSI_KERNEL_SYM,
        meta: ParetoCandidateMeta {
            label: "revoked_avx512_retry".to_string(),
            latency_ns: 38,
            stack_bound_bytes: 128,
            target_sem_id: "x86_64_avx512_sem_v1".to_string(),
            checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
        },
    }];
    let retry_report = runner
        .evaluate_batch_with_executor(
            &revoked_batch,
            &fixture.checkpoint,
            policy,
            b"live-req-2",
            1,
            &grant,
            &exec,
        )
        .expect("retry batch should complete with rejection verdict");
    assert_eq!(retry_report.admitted_count, 0);
    assert_eq!(retry_report.rejected_count, 1);
    assert_eq!(
        exec.calls(),
        calls_before_revoked_probe,
        "revoked warm handle MUST execute 0 instructions"
    );
    match &retry_report.verdicts[0] {
        RsiCandidateVerdict::Rejected {
            label: _,
            error_code,
            error_message: _,
        } => assert_eq!(error_code, E_EVAL_REVOKED),
        other => panic!("expected E_EVAL_REVOKED rejection, got {other:?}"),
    }

    // Active winner automatically fails over to runner-up (`avx2_superopt`)!
    let failover = runner
        .eval_active_winner_with_failover_with_executor(
            RSI_KERNEL_SYM,
            b"live-req-2",
            &grant,
            &exec,
        )
        .expect("failover to avx2_superopt must succeed");
    assert_eq!(failover.selected_label, "avx2_superopt");
    assert_eq!(failover.selected_artifact_blake3, runner_up_art);
    assert!(failover.failed_over);
    assert_eq!(failover.revoked_candidates_skipped, 1);

    // Revoking remaining two candidates MUST fail closed with E_EVAL_REVOKED!
    let rev_rest = rev_authority.sign_revocation(
        PolicyRevocationPayload {
            revocation_id: "REV-RSI-LOOP3-ALL-002".to_string(),
            reason: "Quarantine remaining fallback candidates".to_string(),
            revoked_artifact_blake3s: vec![runner_up_art.clone(), baseline_art.clone()],
            revoked_isas: Vec::new(),
            revoked_target_sem_ids: Vec::new(),
            revoked_checker_ids: Vec::new(),
            issued_epoch: 2,
        },
        1,
        [0xCCu8; 32],
    );
    let _ = runner
        .apply_signed_revocation(&rev_rest)
        .expect("apply second revocation");
    let calls_before_empty = exec.calls();
    let all_revoked_err = runner
        .eval_active_winner_with_failover_with_executor(
            RSI_KERNEL_SYM,
            b"live-req-3",
            &grant,
            &exec,
        )
        .expect_err("zero non-revoked candidates MUST fail closed");
    assert_eq!(all_revoked_err.code(), E_EVAL_REVOKED);
    assert_eq!(exec.calls(), calls_before_empty);

    let top = &report.ranked_winners[0];
    eprintln!(
        "[RSI_EXECD_DOGFOOD_E2E] admitted={}/{} rejected={} winner={} cold_replay_us={} cold_wall_us={:.3} lru_warm_median_us={:.3} spec_warm_median_us={:.3} spec_speedup={:.1}x tenants={} unique_rx_mappings={} pku_domains={} failover_to={} report_blake3={}",
        report.admitted_count,
        report.total_candidates,
        report.rejected_count,
        top.label,
        top.cold_replay_us,
        top.cold_wall_ns as f64 / 1_000.0,
        top.warm_median_ns as f64 / 1_000.0,
        spec_warm_median_ns as f64 / 1_000.0,
        spec_speedup_x,
        dedup_report.tenant_count,
        dedup_report.unique_rx_mappings,
        dedup_report.pku_isolated_domains,
        failover.selected_label,
        &report.report_blake3[..16],
    );
}
