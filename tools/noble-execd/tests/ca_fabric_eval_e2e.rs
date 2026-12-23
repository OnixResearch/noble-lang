#![forbid(unsafe_code)]
//! Live E2E Integration Test Suite for `noble-ca-fabric` Wired Into `noble-execd::agent_eval`.
//!
//! Proves all 3 live CA-Fabric superpowers on real Lean 4.35 code-bound `.npkg` v3 containers:
//! 1. Early-cutoff proof memoization (`ProofMemoCache`) with strict auth/cap/tamper enforcement.
//! 2. Multi-tenant shared RX deduplication (`SharedRxDedupTable`: 1 RX mapping across N tenants
//!    with independent non-widening capability checks + zero diamond dependency hell).
//! 3. SP 800-208 LMS-signed revocation (`LmsRevocationFailover`) immediately blocking cached warm
//!    handles (`E_EVAL_REVOKED`) and failing over cleanly to the next highest-ranked verified
//!    Pareto candidate — or failing closed with `E_EVAL_REVOKED` when no fallback remains.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_ca_fabric::revocation::{PolicyRevocationPayload, SignedPolicyRevocation};
use noble_code_bind_fixture::{x86_code_variants, CodeBindFixture, X86_ROOT};
use noble_execd::agent_eval::{
    AgentEvalRuntime, DeterministicKernelExecutor, EvalAdmissionPolicy, EvalCapGrant,
    EvalExecutionOutput, EvalSandboxExecutor, ParetoCandidateMeta, VerifiedEvalHandle,
    VerifiedEvalSymbol, AGENT_EVAL_CHECKER_ID, E_EVAL_CAP_INPUT_EXCEEDED,
    E_EVAL_CAP_STEPS_EXCEEDED, E_EVAL_ISA_FORBIDDEN, E_EVAL_REVOCATION_SIG_INVALID, E_EVAL_REVOKED,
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
    verify_npkg_v3_structural_bytes,
    NpkgV3Auth,
    ReleaseKeyCustodyProfile,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature};
use noble_verify_core::DeltaCodeBinding;

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

const KERNEL_SYM: &str = "noble_ca_eval_kernel";

struct E2eLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl E2eLmsSigner {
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

struct CountingExecutor {
    calls: AtomicU64,
}

impl CountingExecutor {
    const fn new() -> Self {
        Self {
            calls: AtomicU64::new(0),
        }
    }

    fn calls(&self) -> u64 {
        self.calls.load(Ordering::SeqCst)
    }
}

impl EvalSandboxExecutor for CountingExecutor {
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

fn build_signed_npkg_v3(
    fixture: &CodeBindFixture,
    code: &[u8],
    spec_id: [u8; 32],
    isa: NpkgCoreIsaProfile,
    metadata: &[u8],
    signer: &E2eLmsSigner,
    leaf_q: u32,
) -> (Vec<u8>, LmsSignature) {
    let mut exec_text = code.to_vec();
    exec_text.resize(code.len().max(32), 0x90u8);
    let payload = build_wx_clean_elf(&exec_text);
    let syms = [NpkgV3BuildSymbol {
        name: KERNEL_SYM,
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 256,
        isa_profile: isa,
        spec_id,
        target_root: X86_ROOT,
        nld1_bytes: &fixture.proof_for(code).nld1,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id: [0x22u8; 32],
        abi_id: [0x33u8; 32],
        metadata_bytes: metadata,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build .npkg v3");
    let structural = verify_npkg_v3_structural_bytes(&npkg).expect("structural v3");
    let msg = structural.canonical_lms_signing_message_v3();
    let c = *blake3::hash(&msg).as_bytes();
    let sig = signer.sign(leaf_q, c, &msg);
    (npkg, sig)
}

fn policy_maps_for_isas(
    fixture: &CodeBindFixture,
    isas: &[NpkgCoreIsaProfile],
) -> (
    BTreeMap<(String, String), OptionBNoStdExprAst>,
    BTreeMap<(String, String), DeltaCodeBinding>,
) {
    let pairs: Vec<(&str, &str)> = isas.iter().map(|i| (i.as_str(), KERNEL_SYM)).collect();
    fixture.x86_policy_maps(&pairs)
}

#[test]
fn early_cutoff_proof_memo_warm_hit_preserves_strict_auth_and_caps() {
    let fixture = CodeBindFixture::get();
    let variants = x86_code_variants();
    let code = &variants[0];
    let spec_id = [0x41u8; 32];

    let prod_signer = E2eLmsSigner::from_seed(*b"EXECD-MEMO-PROD!", [0x51u8; 32]);
    let prod_pk = prod_signer.public_key();
    let other_signer = E2eLmsSigner::from_seed(*b"EXECD-MEMO-OTHR!", [0x61u8; 32]);
    let other_pk = other_signer.public_key();

    let (stmts, bindings) = policy_maps_for_isas(fixture, &[NpkgCoreIsaProfile::X86_64Avx2]);
    let policy = EvalAdmissionPolicy {
        expected_statements: &stmts,
        symbol_bindings: &bindings,
    };

    // Container 1 & Container 2 carry DIFFERENT metadata (different npkg_blake3!) but IDENTICAL
    // verified (spec_id, contract_id, abi_id, exec_text, symbols, NLD1) signed by the same key.
    let (pkg1, sig1) = build_signed_npkg_v3(
        fixture,
        code,
        spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        br#"{"revision":"v1-original"}"#,
        &prod_signer,
        0,
    );
    let (pkg2, sig2) = build_signed_npkg_v3(
        fixture,
        code,
        spec_id,
        NpkgCoreIsaProfile::X86_64Avx2,
        br#"{"revision":"v2-alpha-renamed-metadata"}"#,
        &prod_signer,
        1,
    );
    assert_ne!(blake3::hash(&pkg1), blake3::hash(&pkg2));

    let auth1 = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &prod_pk,
        signature: &sig1,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let auth2 = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &prod_pk,
        signature: &sig2,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let grant = EvalCapGrant::strict(1024, 1024, 50_000, vec![NpkgCoreIsaProfile::X86_64Avx2]);

    let mut rt = AgentEvalRuntime::new();
    let exec = CountingExecutor::new();

    // Cold admission of pkg1 -> 1 full NoStdLeanKernel CIC replay.
    let r1 = rt
        .eval_with_executor(
            &pkg1,
            &fixture.checkpoint,
            policy,
            &auth1,
            KERNEL_SYM,
            b"hello-early-cutoff",
            &grant,
            &exec,
        )
        .expect("cold admission of pkg1 must succeed");
    assert!(!r1.cache_hit);
    assert_eq!(rt.cold_admissions(), 1);
    assert_eq!(rt.early_cutoff_hits(), 0);
    assert_eq!(exec.calls(), 1);

    // Repackaged pkg2 (different npkg_blake3!) hits ProofMemoCache early-cutoff -> ZERO extra CIC replay!
    let r2 = rt
        .eval_with_executor(
            &pkg2,
            &fixture.checkpoint,
            policy,
            &auth2,
            KERNEL_SYM,
            b"hello-early-cutoff",
            &grant,
            &exec,
        )
        .expect("early-cutoff warm hit on repackaged pkg2 must succeed");
    assert!(r2.cache_hit);
    assert_eq!(r2.output_hex, r1.output_hex);
    assert_eq!(rt.cold_admissions(), 1, "must NOT re-run CIC replay on early-cutoff hit");
    assert_eq!(rt.early_cutoff_hits(), 1);
    assert_eq!(rt.proof_memo_cache().cache_hits(), 1);
    assert_eq!(exec.calls(), 2);

    // Negative control 1: 1-bit tamper in pkg2 MUST fail closed (never hits ProofMemoCache!).
    let mut tampered = pkg2.clone();
    let mid = tampered.len() / 2;
    tampered[mid] ^= 0x01;
    let calls_before = exec.calls();
    assert!(
        rt.eval_with_executor(
            &tampered,
            &fixture.checkpoint,
            policy,
            &auth2,
            KERNEL_SYM,
            b"hello-early-cutoff",
            &grant,
            &exec,
        )
        .is_err(),
        "1-bit tampered container must never hit early-cutoff memo"
    );
    assert_eq!(exec.calls(), calls_before);

    // Negative control 2: wrong signer auth on pkg2 MUST fail closed.
    let wrong_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &other_pk,
        signature: &sig2,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    assert!(
        rt.eval_with_executor(
            &pkg2,
            &fixture.checkpoint,
            policy,
            &wrong_auth,
            KERNEL_SYM,
            b"hello-early-cutoff",
            &grant,
            &exec,
        )
        .is_err(),
        "wrong LMS pubkey must never hit early-cutoff memo"
    );
    assert_eq!(exec.calls(), calls_before);

    // Negative control 3: tighter capability grant (disallowed ISA) MUST still fail closed on warm/memo hit!
    let scalar_only_grant =
        EvalCapGrant::strict(1024, 1024, 50_000, vec![NpkgCoreIsaProfile::X86_64Baseline]);
    let isa_err = rt
        .eval_with_executor(
            &pkg2,
            &fixture.checkpoint,
            policy,
            &auth2,
            KERNEL_SYM,
            b"hello-early-cutoff",
            &scalar_only_grant,
            &exec,
        )
        .expect_err("disallowed ISA must fail closed even on cached/memoized handle");
    assert_eq!(isa_err.code(), E_EVAL_ISA_FORBIDDEN);
    assert_eq!(exec.calls(), calls_before);
}

#[test]
fn multi_tenant_shared_rx_dedup_maps_one_page_with_independent_cap_checks() {
    let fixture = CodeBindFixture::get();
    let variants = x86_code_variants();
    let code_a = &variants[0];
    let code_b = &variants[1];
    let spec_a = [0xA1u8; 32];
    let spec_b = [0xB2u8; 32];

    let signer = E2eLmsSigner::from_seed(*b"EXECD-RX-TENANT!", [0x71u8; 32]);
    let pk = signer.public_key();
    let (stmts, bindings) = policy_maps_for_isas(fixture, &[NpkgCoreIsaProfile::X86_64Avx2]);
    let policy = EvalAdmissionPolicy {
        expected_statements: &stmts,
        symbol_bindings: &bindings,
    };

    let (pkg_a, sig_a) = build_signed_npkg_v3(
        fixture,
        code_a,
        spec_a,
        NpkgCoreIsaProfile::X86_64Avx2,
        b"{}",
        &signer,
        0,
    );
    let auth_a = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pk,
        signature: &sig_a,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };

    let mut rt = AgentEvalRuntime::new();
    let exec = CountingExecutor::new();
    let base_grant = EvalCapGrant::strict(1024, 1024, 50_000, vec![NpkgCoreIsaProfile::X86_64Avx2]);

    // 32 independent tenants invoke the same verified exec_text -> ONE shared RX mapping!
    let mut first_mapping_id = None;
    for t in 0..32usize {
        let tid = format!("tenant_{t:02}");
        let input = format!("tenant-payload-{t}");
        let res = rt
            .eval_for_tenant_with_executor(
                &tid,
                &pkg_a,
                &fixture.checkpoint,
                policy,
                &auth_a,
                KERNEL_SYM,
                input.as_bytes(),
                &base_grant,
                &exec,
            )
            .expect("tenant eval must succeed");
        assert_eq!(res.unique_rx_mappings, 1);
        match first_mapping_id {
            None => first_mapping_id = Some(res.rx_mapping_id),
            Some(id) => assert_eq!(res.rx_mapping_id, id, "all 32 tenants must share mapping_id"),
        }
    }
    assert_eq!(rt.cold_admissions(), 1);
    assert_eq!(rt.rx_dedup_table().unique_rx_mappings(), 1);
    assert_eq!(rt.rx_dedup_table().total_tenants(), 32);

    // Re-evaluating an existing tenant is idempotent (does not duplicate tenant slot).
    let repeat = rt
        .eval_for_tenant_with_executor(
            "tenant_00",
            &pkg_a,
            &fixture.checkpoint,
            policy,
            &auth_a,
            KERNEL_SYM,
            b"repeat",
            &base_grant,
            &exec,
        )
        .expect("repeat tenant eval");
    assert_eq!(repeat.rx_mapping_id, first_mapping_id.unwrap());
    assert_eq!(rt.rx_dedup_table().total_tenants(), 32);

    // Independent capability checks per tenant: restricted tenants fail closed with 0 exec calls!
    let calls_before = exec.calls();
    let tiny_input_grant =
        EvalCapGrant::strict(4, 1024, 50_000, vec![NpkgCoreIsaProfile::X86_64Avx2]);
    let err_in = rt
        .eval_for_tenant_with_executor(
            "tenant_restricted_input",
            &pkg_a,
            &fixture.checkpoint,
            policy,
            &auth_a,
            KERNEL_SYM,
            b"exceeds-4-bytes",
            &tiny_input_grant,
            &exec,
        )
        .expect_err("tighter tenant input cap must fail closed");
    assert_eq!(err_in.code(), E_EVAL_CAP_INPUT_EXCEEDED);

    let tiny_steps_grant =
        EvalCapGrant::strict(1024, 1024, 1, vec![NpkgCoreIsaProfile::X86_64Avx2]);
    let err_steps = rt
        .eval_for_tenant_with_executor(
            "tenant_restricted_steps",
            &pkg_a,
            &fixture.checkpoint,
            policy,
            &auth_a,
            KERNEL_SYM,
            b"ok",
            &tiny_steps_grant,
            &exec,
        )
        .expect_err("tighter tenant step cap must fail closed");
    assert_eq!(err_steps.code(), E_EVAL_CAP_STEPS_EXCEEDED);
    assert_eq!(exec.calls(), calls_before);
    assert_eq!(
        rt.rx_dedup_table().total_tenants(),
        32,
        "denied tenants must never be bound into SharedRxDedupTable"
    );

    // Second distinct spec_id gets a distinct RX mapping (zero diamond dependency collision!).
    let (pkg_b, sig_b) = build_signed_npkg_v3(
        fixture,
        code_b,
        spec_b,
        NpkgCoreIsaProfile::X86_64Avx2,
        b"{}",
        &signer,
        1,
    );
    let auth_b = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pk,
        signature: &sig_b,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let res_b = rt
        .eval_for_tenant_with_executor(
            "tenant_other_spec",
            &pkg_b,
            &fixture.checkpoint,
            policy,
            &auth_b,
            KERNEL_SYM,
            b"spec-b",
            &base_grant,
            &exec,
        )
        .expect("second spec eval must succeed");
    assert_ne!(res_b.rx_mapping_id, first_mapping_id.unwrap());
    assert_eq!(res_b.unique_rx_mappings, 2);
}

#[test]
fn lms_signed_revocation_blocks_warm_handle_and_fails_over_cleanly() {
    let fixture = CodeBindFixture::get();
    let variants = x86_code_variants();
    let fast_code = &variants[0];
    let safe_code = &variants[1];
    let spec_id = [0xC3u8; 32];

    let pkg_signer = E2eLmsSigner::from_seed(*b"EXECD-PKG-SIGNER", [0x81u8; 32]);
    let pkg_pk = pkg_signer.public_key();
    let rev_authority = E2eLmsSigner::from_seed(*b"EXECD-REV-AUTH01", [0x91u8; 32]);
    let rev_pk = rev_authority.public_key();
    let attacker = E2eLmsSigner::from_seed(*b"EXECD-ATTACKER01", [0xA1u8; 32]);

    let (stmts, bindings) = policy_maps_for_isas(
        fixture,
        &[
            NpkgCoreIsaProfile::X86_64Avx512Vl,
            NpkgCoreIsaProfile::X86_64Baseline,
        ],
    );
    let policy = EvalAdmissionPolicy {
        expected_statements: &stmts,
        symbol_bindings: &bindings,
    };

    let (fast_pkg, fast_sig) = build_signed_npkg_v3(
        fixture,
        fast_code,
        spec_id,
        NpkgCoreIsaProfile::X86_64Avx512Vl,
        br#"{"tier":"avx512-fast"}"#,
        &pkg_signer,
        0,
    );
    let (safe_pkg, safe_sig) = build_signed_npkg_v3(
        fixture,
        safe_code,
        spec_id,
        NpkgCoreIsaProfile::X86_64Baseline,
        br#"{"tier":"scalar-safe"}"#,
        &pkg_signer,
        1,
    );

    let fast_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pkg_pk,
        signature: &fast_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let safe_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &pkg_pk,
        signature: &safe_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let grant = EvalCapGrant::strict(
        1024,
        1024,
        50_000,
        vec![
            NpkgCoreIsaProfile::X86_64Avx512Vl,
            NpkgCoreIsaProfile::X86_64Baseline,
        ],
    );

    let mut rt = AgentEvalRuntime::new().with_revocation_authority(rev_pk);
    let exec = CountingExecutor::new();

    // Register BOTH real code-bound Pareto candidates for the exact same `spec_id`.
    let fast_handle = rt
        .register_verified_pareto_candidate(
            &fast_pkg,
            &fixture.checkpoint,
            policy,
            &fast_auth,
            &grant,
            ParetoCandidateMeta {
                label: "avx512_fast".to_string(),
                latency_ns: 42,
                stack_bound_bytes: 256,
                target_sem_id: "x86_64_avx512_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        )
        .expect("register avx512_fast");
    let safe_handle = rt
        .register_verified_pareto_candidate(
            &safe_pkg,
            &fixture.checkpoint,
            policy,
            &safe_auth,
            &grant,
            ParetoCandidateMeta {
                label: "scalar_safe".to_string(),
                latency_ns: 480,
                stack_bound_bytes: 256,
                target_sem_id: "x86_64_scalar_sem_v1".to_string(),
                checker_id: AGENT_EVAL_CHECKER_ID.to_string(),
            },
        )
        .expect("register scalar_safe");

    let fast_art_hex = noble_verify_core::encode_hex(fast_handle.artifact_blake3());
    let safe_art_hex = noble_verify_core::encode_hex(safe_handle.artifact_blake3());
    assert_ne!(fast_art_hex, safe_art_hex);

    // Before revocation: warm direct eval hits cache, and Pareto failover selects `avx512_fast`.
    let warm_ok = rt
        .eval_with_executor(
            &fast_pkg,
            &fixture.checkpoint,
            policy,
            &fast_auth,
            KERNEL_SYM,
            b"req-1",
            &grant,
            &exec,
        )
        .expect("warm eval before revocation");
    assert!(warm_ok.cache_hit);

    let before_rev = rt
        .eval_spec_with_failover_with_executor(&spec_id, KERNEL_SYM, b"req-1", &grant, &exec)
        .expect("pareto eval before revocation");
    assert_eq!(before_rev.selected_label, "avx512_fast");
    assert!(!before_rev.failed_over);
    assert_eq!(before_rev.revoked_candidates_skipped, 0);

    // Negative control 1: Forged revocation signed by unauthorized attacker LMS key -> REJECTED!
    let revoke_fast_payload = PolicyRevocationPayload {
        revocation_id: "REV-EXECD-FAST-001".to_string(),
        reason: "Revoke compromised avx512_fast artifact_blake3".to_string(),
        revoked_artifact_blake3s: vec![fast_art_hex.clone()],
        revoked_isas: Vec::new(),
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: Vec::new(),
        issued_epoch: 1,
    };
    let forged = attacker.sign_revocation(revoke_fast_payload.clone(), 0, [0x11u8; 32]);
    let forged_err = rt
        .apply_signed_revocation(&forged)
        .expect_err("forged revocation must be rejected");
    assert_eq!(forged_err.code(), E_EVAL_REVOCATION_SIG_INVALID);

    // Negative control 2: 1-bit tampered payload on valid authority signature -> REJECTED!
    let mut tampered_rev =
        rev_authority.sign_revocation(revoke_fast_payload.clone(), 0, [0x22u8; 32]);
    tampered_rev.payload.issued_epoch = 999;
    let tampered_err = rt
        .apply_signed_revocation(&tampered_rev)
        .expect_err("tampered revocation must be rejected");
    assert_eq!(tampered_err.code(), E_EVAL_REVOCATION_SIG_INVALID);

    // Valid SP 800-208 LMS-signed revocation of `avx512_fast`!
    let valid_rev = rev_authority.sign_revocation(revoke_fast_payload, 1, [0x33u8; 32]);
    let applied = rt
        .apply_signed_revocation(&valid_rev)
        .expect("valid LMS revocation must apply");
    assert_eq!(applied.revocation_id, "REV-EXECD-FAST-001");

    // 1. Direct eval on the previously cached warm `fast_pkg` MUST immediately fail closed (`E_EVAL_REVOKED`)!
    let calls_before = exec.calls();
    let blocked_err = rt
        .eval_with_executor(
            &fast_pkg,
            &fixture.checkpoint,
            policy,
            &fast_auth,
            KERNEL_SYM,
            b"req-2",
            &grant,
            &exec,
        )
        .expect_err("revoked warm/cold handle must be rejected immediately");
    assert_eq!(blocked_err.code(), E_EVAL_REVOKED);
    assert_eq!(exec.calls(), calls_before, "revoked handle must execute 0 instructions");

    // 2. Spec failover automatically fails over to `scalar_safe`!
    let failover = rt
        .eval_spec_with_failover_with_executor(&spec_id, KERNEL_SYM, b"req-2", &grant, &exec)
        .expect("failover to scalar_safe must succeed");
    assert_eq!(failover.selected_label, "scalar_safe");
    assert_eq!(failover.selected_artifact_blake3, safe_art_hex);
    assert!(failover.failed_over);
    assert_eq!(failover.revoked_candidates_skipped, 1);
    assert_eq!(rt.revocation_failovers(), 1);

    // 3. Revoking the last remaining fallback (`scalar_safe`) MUST fail closed with `E_EVAL_REVOKED`!
    let revoke_all_payload = PolicyRevocationPayload {
        revocation_id: "REV-EXECD-ALL-002".to_string(),
        reason: "Quarantine remaining scalar_safe fallback".to_string(),
        revoked_artifact_blake3s: vec![safe_art_hex],
        revoked_isas: Vec::new(),
        revoked_target_sem_ids: Vec::new(),
        revoked_checker_ids: Vec::new(),
        issued_epoch: 2,
    };
    let valid_rev_all = rev_authority.sign_revocation(revoke_all_payload, 2, [0x44u8; 32]);
    let _ = rt
        .apply_signed_revocation(&valid_rev_all)
        .expect("apply second valid revocation");

    let calls_before_fail_closed = exec.calls();
    let no_fallback_err = rt
        .eval_spec_with_failover_with_executor(&spec_id, KERNEL_SYM, b"req-3", &grant, &exec)
        .expect_err("all-revoked spec must fail closed");
    assert_eq!(no_fallback_err.code(), E_EVAL_REVOKED);
    assert_eq!(exec.calls(), calls_before_fail_closed);
}
