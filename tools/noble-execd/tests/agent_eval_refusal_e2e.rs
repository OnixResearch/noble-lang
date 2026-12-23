//! Gate 17 `.npkg` v3 unauthenticated/warm-cache refusal e2e test (Lean 4.35 CodeBindFixture).
//! Pure sandbox/RPC invariants are Verus-proved in `crates/noble-verified-cores/src/tools_runtime_core.rs`.

mod agent_eval_refusal_e2e {
    use noble_execd::agent_eval::*;
    use std::collections::BTreeMap;
    use noble_code_bind_fixture::{x86_code_variants, CodeBindFixture, X86_ROOT};

    use noble_pcc::pqc_lms::{
        shake256_32, LmsPublicKey as PccLmsPk, LmsSignature as PccLmsSig, LMOTS_P,
        LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
    };
    use noble_pcc_core::elf64_loader::{
        ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_DYN,
        EV_CURRENT, PF_R, PF_W, PF_X, PT_LOAD,
    };
    use noble_verify_core::lean_kernel_nostd::{BaseEnvCheckpoint, DeltaCodeBinding};
    use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        verify_npkg_v3_structural_bytes,
        NpkgV3Auth,
        ReleaseKeyCustodyProfile,
    };
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    use noble_verify_core::pqc_lms::{LmsPublicKey as CoreLmsPk, LmsSignature as CoreLmsSig};

    fn build_forged_zero_lms_sig() -> CoreLmsSig {
        let mut raw = vec![0u8; 1292];
        raw[0..4].copy_from_slice(&0u32.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[1128..1132].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        CoreLmsSig::from_bytes(&raw).expect("parse structurally valid forged zero LMS sig")
    }

    const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
    const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
    const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
    const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

    pub(crate) struct TestSigner {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: [[u8; 32]; 64],
    }

    impl TestSigner {
        fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(q_be);
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = j;
            buf[23..55].copy_from_slice(tmp);
            shake256_32(&buf)
        }

        pub(crate) fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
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
            Self { tree_i, seed, nodes }
        }

        fn dev_ci_default() -> Self {
            let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
            let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
            Self::from_seed(tree_i, seed)
        }

        pub(crate) fn public_key_core(&self) -> CoreLmsPk {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            let _ = PccLmsPk::from_bytes(&raw).expect("pcc pk");
            CoreLmsPk::from_bytes(&raw).expect("core pk")
        }

        pub(crate) fn sign_core(&self, q: u32, c: [u8; 32], msg: &[u8]) -> CoreLmsSig {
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
            let _ = PccLmsSig::from_bytes(&raw).expect("pcc sig");
            CoreLmsSig::from_bytes(&raw).expect("core sig")
        }
    }

    fn build_minimal_elf_carrier(wx_violation: bool, code: &[u8]) -> Vec<u8> {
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
        elf[56..58].copy_from_slice(&1u16.to_le_bytes());

        // Single PT_LOAD covering `code` at page 0x1000
        let ph = ELF64_EHDR_SIZE;
        let flags = if wx_violation { PF_R | PF_W | PF_X } else { PF_R | PF_X };
        let clen = code.len() as u64;
        elf[ph..ph + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph + 4..ph + 8].copy_from_slice(&flags.to_le_bytes());
        elf[ph + 8..ph + 16].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_offset
        elf[ph + 16..ph + 24].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_vaddr
        elf[ph + 24..ph + 32].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_paddr
        elf[ph + 32..ph + 40].copy_from_slice(&clen.to_le_bytes()); // p_filesz
        elf[ph + 40..ph + 48].copy_from_slice(&clen.to_le_bytes()); // p_memsz
        elf[ph + 48..ph + 56].copy_from_slice(&4096u64.to_le_bytes()); // p_align
        elf[text_off..text_off + code.len()].copy_from_slice(code);
        elf
    }

    /// Real Lean 4.35 code-bound fixture (audit C1/C2): every package's symbol is a fixture
    /// code variant with a theorem about exactly those bytes.
    struct EvalFixture {
        checkpoint: &'static BaseEnvCheckpoint,
        code: &'static CodeBindFixture,
        expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
        bindings: BTreeMap<(String, String), DeltaCodeBinding>,
        prod_signer: TestSigner,
        prod_pk: CoreLmsPk,
        dev_signer: TestSigner,
        dev_pk: CoreLmsPk,
    }

    impl EvalFixture {
        fn policy(&self) -> EvalAdmissionPolicy<'_> {
            EvalAdmissionPolicy {
                expected_statements: &self.expected_stmts,
                symbol_bindings: &self.bindings,
            }
        }
    }

    fn build_eval_fixture() -> EvalFixture {
        let code = CodeBindFixture::get();
        let (expected_stmts, bindings) = code
            .x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), "ai_eval_kernel")]);
        let prod_signer = TestSigner::from_seed([0x77; 16], [0x88; 32]);
        let prod_pk = prod_signer.public_key_core();
        let dev_signer = TestSigner::dev_ci_default();
        let dev_pk = dev_signer.public_key_core();
        EvalFixture {
            checkpoint: &code.checkpoint,
            code,
            expected_stmts,
            bindings,
            prod_signer,
            prod_pk,
            dev_signer,
            dev_pk,
        }
    }

    /// Fixture code variant for a package salt, so distinct salts give distinct artifacts.
    fn eval_code_for_salt(spec_salt: u8) -> Vec<u8> {
        let variants = x86_code_variants();
        variants[usize::from(spec_salt) % variants.len()].clone()
    }

    fn build_signed_v3_pkg(
        fx: &EvalFixture,
        spec_salt: u8,
        isa: NpkgCoreIsaProfile,
        _unused_payload: &[u8],
        signer: &TestSigner,
    ) -> (Vec<u8>, CoreLmsSig) {
        let code = eval_code_for_salt(spec_salt);
        let mut exec_text = code.clone();
        exec_text.resize(code.len().max(32), 0x90u8);
        let payload = build_minimal_elf_carrier(false, &exec_text);
        let syms = [NpkgV3BuildSymbol {
            name: "ai_eval_kernel",
            exec_offset: 0,
            size_bytes: code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: isa,
            spec_id: [spec_salt; 32],
            target_root: X86_ROOT,
            nld1_bytes: &fx.code.proof_for(&code).nld1,
        }];
        let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [spec_salt; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("build npkg v3");
        let msg = verify_npkg_v3_structural_bytes(&npkg)
            .expect("structural v3")
            .canonical_lms_signing_message_v3();
        let sig = signer.sign_core(0, [spec_salt; 32], &msg);
        (npkg, sig)
    }

    #[test]
    fn p0_warm_cache_hit_never_bypasses_lms_signature_or_optional_pins() {
        let _lean_fx_dir = std::env::temp_dir();
        let fx = build_eval_fixture();
        let clean_elf = build_minimal_elf_carrier(false, &[0x90u8; 32]);
        let (npkg, valid_sig) = build_signed_v3_pkg(
            &fx,
            0x71,
            NpkgCoreIsaProfile::X86_64Avx2,
            &clean_elf,
            &fx.prod_signer,
        );
        let grant = EvalCapGrant::strict(
            4096,
            256,
            2_000_000,
            vec![NpkgCoreIsaProfile::X86_64Avx2],
        );
        let mut rt = AgentEvalRuntime::new();

        // 0. H1: keyless replay without an exec-text or artifact pin authenticates nothing.
        let unpinned_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };
        let unpinned_err = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &unpinned_auth,
                "ai_eval_kernel",
                b"unpinned",
                &grant,
            )
            .expect_err("unpinned keyless replay MUST fail closed");
        assert_eq!(
            unpinned_err.code(),
            noble_verify_core::npkg_v3_core::E_NPKG_V3_UNAUTHENTICATED
        );
        let spec_only_err = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some([0x71; 32]),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: None,
                },
                "ai_eval_kernel",
                b"spec-only",
                &grant,
            )
            .expect_err("a spec_id pin alone does not authenticate bytes");
        assert_eq!(
            spec_only_err.code(),
            noble_verify_core::npkg_v3_core::E_NPKG_V3_UNAUTHENTICATED
        );
        assert_eq!(rt.cold_admissions(), 0);

        // 1. Warm the cache with a valid keyless call pinned to both exec-text and artifact bytes.
        let st = verify_npkg_v3_structural_bytes(&npkg).expect("structural");
        let exec_text_pin = *st.exec_text_blake3();
        let artifact_pin = *st.artifact_blake3();
        let keyless_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(exec_text_pin),
            expected_artifact_blake3: Some(artifact_pin),
        };
        let cold = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &keyless_auth,
                "ai_eval_kernel",
                b"warm-keyless",
                &grant,
            )
            .expect("keyless cold replay must succeed");
        assert!(!cold.cache_hit);
        assert_eq!(rt.cold_admissions(), 1);
        assert_eq!(rt.warm_hits(), 0);

        let warm_keyless = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &keyless_auth,
                "ai_eval_kernel",
                b"warm-keyless",
                &grant,
            )
            .expect("identical keyless auth hits cache");
        assert!(warm_keyless.cache_hit);
        assert_eq!(rt.warm_hits(), 1);

        // 2. EXPLOIT 1: PinnedLmsSignatureV3 with an all-zero forged signature MUST fail closed!
        let forged_sig = build_forged_zero_lms_sig();
        let forged_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.prod_pk,
            signature: &forged_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let forged_err = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &forged_auth,
                "ai_eval_kernel",
                b"exploit-forged-lms",
                &grant,
            )
            .expect_err("forged LMS signature MUST NEVER hit keyless warm cache");
        assert_eq!(forged_err.code(), E_EVAL_LMS_INVALID);
        assert_eq!(rt.warm_hits(), 1);

        // 3. EXPLOIT 2: ProofReplayWithOptionalPins with mismatched expected_spec_id MUST fail closed!
        let wrong_spec_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some([0xee; 32]),
            expected_exec_text_blake3: Some(exec_text_pin),
            expected_artifact_blake3: Some(artifact_pin),
        };
        let pin_err = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &wrong_spec_auth,
                "ai_eval_kernel",
                b"exploit-wrong-spec-pin",
                &grant,
            )
            .expect_err("mismatched expected_spec_id pin MUST fail closed even on warm cache");
        assert_eq!(pin_err.code(), E_EVAL_PAYLOAD_TAMPERED);

        let wrong_exec_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some([0xdd; 32]),
            expected_artifact_blake3: Some(artifact_pin),
        };
        assert_eq!(
            rt.eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &wrong_exec_auth,
                "ai_eval_kernel",
                b"exploit-wrong-exec-pin",
                &grant,
            )
            .expect_err("mismatched expected_exec_text_blake3 MUST fail closed")
            .code(),
            E_EVAL_PAYLOAD_TAMPERED
        );

        let wrong_art_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(exec_text_pin),
            expected_artifact_blake3: Some([0xcc; 32]),
        };
        assert_eq!(
            rt.eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &wrong_art_auth,
                "ai_eval_kernel",
                b"exploit-wrong-artifact-pin",
                &grant,
            )
            .expect_err("mismatched expected_artifact_blake3 MUST fail closed")
            .code(),
            E_EVAL_PAYLOAD_TAMPERED
        );

        // 4. Valid PinnedLmsSignatureV3 MUST NOT reuse keyless entry (must cold-verify LMS first).
        let valid_lms_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.prod_pk,
            signature: &valid_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let lms_cold = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &valid_lms_auth,
                "ai_eval_kernel",
                b"valid-lms",
                &grant,
            )
            .expect("valid LMS signature succeeds via cold verification");
        assert!(!lms_cold.cache_hit);
        assert_eq!(rt.cold_admissions(), 2);

        let lms_warm = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &valid_lms_auth,
                "ai_eval_kernel",
                b"valid-lms",
                &grant,
            )
            .expect("identical valid LMS auth hits its own cache entry");
        assert!(lms_warm.cache_hit);
        assert_eq!(rt.warm_hits(), 2);
    }

}
