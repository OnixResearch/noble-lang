#![forbid(unsafe_code)]
//! Flagship Drop-In Proof-Carrying `AgentEvalRuntime` End-to-End Proof (`Leap #6`).
//!
//! Exercises the full `.npkg` v3 proof-carrying admission & execution path:
//! 1. Packages a real `.npkg` v3 container with embedded `NLD1` proof delta,
//!    W^X-clean ELF64 carrier (`PF_R | PF_X` + non-exec `PT_GNU_STACK`), and
//!    production SP 800-208 `LMS_SHAKE_M32_H5` signature.
//! 2. Runs a real cold proof-carrying `eval()` (full `#![no_std]` `NoStdLeanKernel`
//!    CIC replay + consumer-owned statement binding + W^X / zero-RX-gap check +
//!    LMS verification + execution) and measures exact cold replay latency (`ms`).
//! 3. Runs 100 warm cached `eval()` calls and measures exact warm median latency (`us`).
//! 4. Executes 3 live adversarial tamper attacks through a zero-`unsafe` counting
//!    executor (`AtomicU64`), proving 100% fail-closed rejection with ZERO executed
//!    instructions before `PROT_EXEC`:
//!    - Attack 1: 1-bit flip inside `.text` (`exec_text`) bytes;
//!    - Attack 2: mismatched (and empty) consumer-pinned `expected_statements`;
//!    - Attack 3: `DEV_CI_LMS_PUBKEY_BLAKE3` dev-key rejection under strict grant.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_execd::agent_eval::{
    AgentEvalRuntime, DeterministicKernelExecutor, EvalCapGrant, EvalExecutionOutput,
    EvalSandboxExecutor, VerifiedEvalHandle, VerifiedEvalSymbol, E_EVAL_DEV_KEY_FORBIDDEN,
    E_EVAL_PAYLOAD_TAMPERED, E_EVAL_UNBOUND_STATEMENT,
};
use noble_pcc::pqc_lms::{
    shake256_32, LmsPublicKey as PccLmsPk, LmsSignature as PccLmsSig, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};
use noble_pcc_core::elf64_loader::{
    ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
    EV_CURRENT, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
};
use noble_verify_core::lean_kernel_nostd::{BaseEnvCheckpoint, KernelCheckLimits};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    build_npkg_v3_bytes, is_dev_ci_lms_pubkey, verify_npkg_v3_structural_bytes, NpkgV3Auth,
    NpkgV3BuildInputs, NpkgV3BuildSymbol, ReleaseKeyCustodyProfile,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::pqc_lms::{LmsPublicKey as CoreLmsPk, LmsSignature as CoreLmsSig};
use noble_verify_core::{checkpoint_base_env, encode_delta_from_text_export, BaseCheckpointRoots};

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

const FLAGSHIP_SYMBOL: &str = "noble_adler32_eval";
const WARM_ITERS: usize = 100;

struct FlagshipLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl FlagshipLmsSigner {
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

    /// Reconstructs the exact CI dev keypair matching `DEV_CI_LMS_PUBKEY_BLAKE3`.
    fn dev_ci_default() -> Self {
        let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        Self::from_seed(tree_i, seed)
    }

    fn public_key_core(&self) -> CoreLmsPk {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        let _ = PccLmsPk::from_bytes(&raw).expect("pcc lms pk");
        CoreLmsPk::from_bytes(&raw).expect("core lms pk")
    }

    fn sign_core(&self, q: u32, c: [u8; 32], msg: &[u8]) -> CoreLmsSig {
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
        let _ = PccLmsSig::from_bytes(&raw).expect("pcc lms sig");
        CoreLmsSig::from_bytes(&raw).expect("core lms sig")
    }
}

/// Counting wrapper around [`DeterministicKernelExecutor`] proving that ZERO
/// instructions execute whenever admission rejects a tampered container or policy.
struct CountingEvalExecutor {
    executions: AtomicU64,
}

impl CountingEvalExecutor {
    const fn new() -> Self {
        Self {
            executions: AtomicU64::new(0),
        }
    }

    fn executions(&self) -> u64 {
        self.executions.load(Ordering::SeqCst)
    }
}

impl EvalSandboxExecutor for CountingEvalExecutor {
    fn execute(
        &self,
        handle: &VerifiedEvalHandle,
        symbol: &VerifiedEvalSymbol,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<EvalExecutionOutput, noble_execd::error::Failure> {
        self.executions.fetch_add(1, Ordering::SeqCst);
        DeterministicKernelExecutor.execute(handle, symbol, input, grant)
    }
}

fn build_clean_wx_elf64_carrier() -> Vec<u8> {
    let mut elf = vec![0u8; 4096];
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

    // PHDR[0]: RX PT_LOAD (strict W^X)
    let ph0 = ELF64_EHDR_SIZE;
    elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    elf[ph0 + 4..ph0 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    elf[ph0 + 8..ph0 + 16].copy_from_slice(&0u64.to_le_bytes());
    elf[ph0 + 16..ph0 + 24].copy_from_slice(&0u64.to_le_bytes());
    elf[ph0 + 24..ph0 + 32].copy_from_slice(&0u64.to_le_bytes());
    elf[ph0 + 32..ph0 + 40].copy_from_slice(&4096u64.to_le_bytes());
    elf[ph0 + 40..ph0 + 48].copy_from_slice(&4096u64.to_le_bytes());
    elf[ph0 + 48..ph0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR[1]: Non-executable PT_GNU_STACK (RW only)
    let ph1 = ph0 + usize::from(ELF64_PHENTSIZE);
    elf[ph1..ph1 + 4].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
    elf[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
    elf
}

struct FlagshipFixture {
    checkpoint: BaseEnvCheckpoint,
    nld1_delta: Vec<u8>,
    expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
    prod_signer: FlagshipLmsSigner,
    prod_pk: CoreLmsPk,
    dev_signer: FlagshipLmsSigner,
    dev_pk: CoreLmsPk,
}

fn build_flagship_fixture() -> FlagshipFixture {
    let base_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleFlagshipBaseId\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
    );
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint flagship base env");
    let base_decls: BTreeSet<String> = ["NobleFlagshipBaseId".to_string()].into_iter().collect();
    let full_ndjson = format!(
        "{base_ndjson}{{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"FlagshipAdlerEvalThm\"}}}}\n\
         {{\"ie\":7,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
         {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":4,\"value\":7}}}}\n"
    );
    let nld1_delta =
        encode_delta_from_text_export(&full_ndjson, &base_decls, checkpoint.closure_blake3())
            .expect("encode flagship NLD1 delta");
    let expected_stmt = OptionBNoStdExprAst::ForallE {
        ty: Box::new(OptionBNoStdExprAst::Sort(0)),
        body: Box::new(OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::BVar(0)),
            body: Box::new(OptionBNoStdExprAst::BVar(1)),
        }),
    };
    let mut expected_stmts = BTreeMap::new();
    expected_stmts.insert(
        (
            NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string(),
            FLAGSHIP_SYMBOL.to_string(),
        ),
        expected_stmt,
    );
    let prod_signer = FlagshipLmsSigner::from_seed([0x61; 16], [0x92; 32]);
    let prod_pk = prod_signer.public_key_core();
    assert!(
        !is_dev_ci_lms_pubkey(&prod_pk),
        "production fixture signer must not collide with DEV_CI_LMS_PUBKEY_BLAKE3"
    );
    let dev_signer = FlagshipLmsSigner::dev_ci_default();
    let dev_pk = dev_signer.public_key_core();
    assert!(
        is_dev_ci_lms_pubkey(&dev_pk),
        "dev fixture signer must match DEV_CI_LMS_PUBKEY_BLAKE3"
    );
    FlagshipFixture {
        checkpoint,
        nld1_delta,
        expected_stmts,
        prod_signer,
        prod_pk,
        dev_signer,
        dev_pk,
    }
}

fn build_flagship_npkg_v3(
    fx: &FlagshipFixture,
    spec_salt: u8,
    signer: &FlagshipLmsSigner,
) -> (Vec<u8>, CoreLmsSig, usize) {
    // 64-byte executable section: 48-byte verified x86-64 symbol span + 16-byte 0x90 NOP pad.
    let mut exec_text = [0x90u8; 64];
    // Deterministic scalar x86-64 prologue/body/ret bytes (covered 100% by symbol span).
    let stub: [u8; 48] = [
        0x48, 0x89, 0xd0, // mov rax, rdx
        0x48, 0x81, 0xe0, 0xff, 0xff, 0x00, 0x00, // and rax, 0xffff
        0x48, 0x89, 0xd1, // mov rcx, rdx
        0x48, 0xc1, 0xe9, 0x10, // shr rcx, 16
        0x48, 0x81, 0xe1, 0xff, 0xff, 0x00, 0x00, // and rcx, 0xffff
        0x48, 0xc1, 0xe1, 0x10, // shl rcx, 16
        0x48, 0x09, 0xc8, // or rax, rcx
        0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90,
        0x90, 0x90, 0xc3, // ret
    ];
    exec_text[..48].copy_from_slice(&stub);
    let payload = build_clean_wx_elf64_carrier();
    let syms = [NpkgV3BuildSymbol {
        name: FLAGSHIP_SYMBOL,
        exec_offset: 0,
        size_bytes: 48,
        stack_bound_bytes: 80,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: [spec_salt; 32],
        target_root: "FlagshipAdlerEvalThm",
        nld1_bytes: &fx.nld1_delta,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [spec_salt; 32],
        contract_id: [0x2a; 32],
        abi_id: [0x3b; 32],
        metadata_bytes: b"{\"kernel\":\"adler32_swar\",\"tier\":\"T1_NATIVE_BYTES\"}",
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build flagship .npkg v3");
    let structural = verify_npkg_v3_structural_bytes(&npkg).expect("structural verify .npkg v3");
    let exec_text_off = usize::try_from(structural.exec_text_off()).expect("exec_text_off fits");
    assert_eq!(structural.exec_text_len(), 64);
    let msg = structural.canonical_lms_signing_message_v3();
    let sig = signer.sign_core(0, [spec_salt; 32], &msg);
    (npkg, sig, exec_text_off)
}

#[test]
fn flagship_agent_eval_cold_replay_100x_warm_bench_and_3x_adversarial_tamper_proof() {
    let fx = build_flagship_fixture();
    let (npkg, prod_sig, exec_text_off) = build_flagship_npkg_v3(&fx, 0x41, &fx.prod_signer);
    let grant = EvalCapGrant::strict(
        4096,
        256,
        100_000,
        vec![NpkgCoreIsaProfile::X86_64Baseline],
    );
    let prod_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &fx.prod_pk,
        signature: &prod_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let sample_input = b"Wikipedia";

    // =========================================================================
    // 1. Real Cold Proof-Carrying `eval()` (Full NoStdLeanKernel CIC Replay)
    // =========================================================================
    let mut rt = AgentEvalRuntime::new();
    let cold_wall_t0 = Instant::now();
    let cold = rt
        .eval(
            &npkg,
            &fx.checkpoint,
            &fx.expected_stmts,
            &prod_auth,
            FLAGSHIP_SYMBOL,
            sample_input,
            &grant,
        )
        .expect("cold statement-bound proof-carrying eval must succeed");
    let cold_wall_us = cold_wall_t0.elapsed().as_nanos() as f64 / 1_000.0;
    let cold_replay_ms = cold.cold_replay_us as f64 / 1_000.0;
    let cold_wall_ms = cold_wall_us / 1_000.0;

    assert!(!cold.cache_hit, "first eval must be a cold CIC replay");
    assert!(cold.admitted, "cold eval must produce admitted receipt");
    assert!(
        !cold.independent_kernel_verified,
        "in-process NoStdLeanKernel replay must honestly report independent_kernel_verified=false"
    );
    assert!(cold.kernel_steps_used > 0, "CIC replay must execute kernel steps");
    assert_eq!(cold.output_bytes, 32);
    assert_eq!(rt.cold_admissions(), 1);
    assert_eq!(rt.warm_hits(), 0);

    // =========================================================================
    // 2. 100 Warm Cached `eval()` Calls — Exact Median (`us`) Measurement
    // =========================================================================
    let mut warm_latencies_us: Vec<f64> = Vec::with_capacity(WARM_ITERS);
    for _ in 0..WARM_ITERS {
        let t0 = Instant::now();
        let warm = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                &fx.expected_stmts,
                &prod_auth,
                FLAGSHIP_SYMBOL,
                sample_input,
                &grant,
            )
            .expect("warm cached eval must succeed");
        let elapsed_us = t0.elapsed().as_nanos() as f64 / 1_000.0;
        assert!(warm.cache_hit, "warm call must hit bounded LRU cache");
        assert!(warm.admitted);
        assert_eq!(warm.output_hex, cold.output_hex);
        warm_latencies_us.push(elapsed_us);
    }
    assert_eq!(rt.cold_admissions(), 1);
    assert_eq!(rt.warm_hits(), WARM_ITERS as u64);

    warm_latencies_us.sort_by(|a, b| a.total_cmp(b));
    let warm_p10_us = warm_latencies_us[WARM_ITERS / 10];
    let warm_median_us = (warm_latencies_us[WARM_ITERS / 2 - 1]
        + warm_latencies_us[WARM_ITERS / 2])
        / 2.0;
    let warm_p90_us = warm_latencies_us[(WARM_ITERS * 9) / 10];
    let warm_max_us = warm_latencies_us[WARM_ITERS - 1];
    assert!(
        warm_median_us < 2_000.0,
        "warm median eval latency {warm_median_us:.3} us exceeded 2,000 us target"
    );

    // =========================================================================
    // 3. Three Live Adversarial Tamper Attacks — 100% Fail-Closed, 0 Execs
    // =========================================================================
    let counting_exec = CountingEvalExecutor::new();
    let mut fresh_rt = AgentEvalRuntime::new();

    // Attack 1: 1-bit flip inside `.text` (`exec_text`) BEFORE PROT_EXEC / execute
    let mut tampered_text_npkg = npkg.clone();
    tampered_text_npkg[exec_text_off + 3] ^= 0x01;
    let err_bitflip_fresh = fresh_rt
        .eval_with_executor(
            &tampered_text_npkg,
            &fx.checkpoint,
            &fx.expected_stmts,
            &prod_auth,
            FLAGSHIP_SYMBOL,
            sample_input,
            &grant,
            &counting_exec,
        )
        .expect_err("1-bit .text flip MUST fail closed on fresh runtime");
    assert_eq!(err_bitflip_fresh.code(), E_EVAL_PAYLOAD_TAMPERED);
    let err_bitflip_warm = rt
        .eval_with_executor(
            &tampered_text_npkg,
            &fx.checkpoint,
            &fx.expected_stmts,
            &prod_auth,
            FLAGSHIP_SYMBOL,
            sample_input,
            &grant,
            &counting_exec,
        )
        .expect_err("1-bit .text flip MUST fail closed even with warm cache populated");
    assert_eq!(err_bitflip_warm.code(), E_EVAL_PAYLOAD_TAMPERED);
    assert_eq!(
        counting_exec.executions(),
        0,
        "ZERO instructions may execute after 1-bit .text flip"
    );

    // Attack 2: Mismatched (and empty) consumer-pinned `expected_statement`
    let mut wrong_stmts = BTreeMap::new();
    wrong_stmts.insert(
        (
            NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string(),
            FLAGSHIP_SYMBOL.to_string(),
        ),
        OptionBNoStdExprAst::Sort(0),
    );
    let err_stmt_mismatch = rt
        .eval_with_executor(
            &npkg,
            &fx.checkpoint,
            &wrong_stmts,
            &prod_auth,
            FLAGSHIP_SYMBOL,
            sample_input,
            &grant,
            &counting_exec,
        )
        .expect_err("mismatched expected_statement MUST fail closed");
    assert_eq!(err_stmt_mismatch.code(), E_EVAL_UNBOUND_STATEMENT);

    let empty_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let err_stmt_empty = rt
        .eval_with_executor(
            &npkg,
            &fx.checkpoint,
            &empty_stmts,
            &prod_auth,
            FLAGSHIP_SYMBOL,
            sample_input,
            &grant,
            &counting_exec,
        )
        .expect_err("empty expected_statements MUST fail closed");
    assert_eq!(err_stmt_empty.code(), E_EVAL_UNBOUND_STATEMENT);
    assert_eq!(
        counting_exec.executions(),
        0,
        "ZERO instructions may execute on mismatched/empty expected_statement"
    );

    // Attack 3: `DEV_CI_LMS_PUBKEY_BLAKE3` rejection under strict EvalCapGrant
    let (dev_npkg, dev_sig, _) = build_flagship_npkg_v3(&fx, 0x42, &fx.dev_signer);
    let dev_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
        pubkey: &fx.dev_pk,
        signature: &dev_sig,
        custody: ReleaseKeyCustodyProfile::ProductionRelease,
    };
    let err_dev_key = rt
        .eval_with_executor(
            &dev_npkg,
            &fx.checkpoint,
            &fx.expected_stmts,
            &dev_auth,
            FLAGSHIP_SYMBOL,
            sample_input,
            &grant,
            &counting_exec,
        )
        .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 MUST fail closed under strict grant");
    assert_eq!(err_dev_key.code(), E_EVAL_DEV_KEY_FORBIDDEN);
    assert_eq!(
        counting_exec.executions(),
        0,
        "ZERO instructions may execute for DEV_CI_LMS_PUBKEY_BLAKE3"
    );

    eprintln!(
        "[FLAGSHIP_AGENT_EVAL_E2E] npkg_bytes={} nld1_bytes={} cold_replay_ms={:.3} cold_wall_ms={:.3} kernel_steps={} warm_iters={} warm_p10_us={:.3} warm_median_us={:.3} warm_p90_us={:.3} warm_max_us={:.3} tamper_rejections=3/3 zero_exec_on_tamper=true",
        npkg.len(),
        fx.nld1_delta.len(),
        cold_replay_ms,
        cold_wall_ms,
        cold.kernel_steps_used,
        WARM_ITERS,
        warm_p10_us,
        warm_median_us,
        warm_p90_us,
        warm_max_us,
    );
}
