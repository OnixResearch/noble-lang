//! End-to-end `.npkg` v3 code-bound admission, Lean 4.35 fixture replay, and RX sealing tests.
//! Pure W^X hot-swap, I-cache witness, and fat-ISA invariants are Verus-proved in
//! `crates/noble-verified-cores/src/embed_core.rs`.

extern crate alloc;

mod npkg_v3_e2e {
    use noble_embed::npkg_v3::*;
    use noble_verify_core::npkg_v3_core::{
        NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3ReplayPolicy,
    };
    use noble_verify_core::ports::ExecMemoryPort;

        use alloc::collections::BTreeSet;
    use alloc::string::ToString;
    use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
    use noble_verify_core::npkg_v3_core::{
        verify_npkg_v3_structural_bytes,
        E_NPKG_V3_CODE_BINDING_MISMATCH,
        E_NPKG_V3_REPLAY_FAILED,
    };
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
    use noble_verify_core::ports::{SimulatedWxMemoryPort, WxPageState};
    use noble_verify_core::{
        checkpoint_base_env,
        BaseCheckpointRoots,
        KernelCheckLimits,
        NpkgCoreIsaProfile,
        NpkgElfKind,
        NpkgFatLayoutMode,
    };
    use noble_verify_ext::encode_delta_from_text_export;

    #[test]
    fn embed_v3_enforces_default_spec_verified_and_blocks_rx_before_replay() {
        // Default policy refuses unreplayed auth fail-closed
        let def_err =
            enforce_embed_default_spec_verified_policy(EmbedReleaseAdmissionPolicy::RequireSpecVerified)
                .expect_err("default embed policy must reject unreplayed auth");
        assert_eq!(def_err.code, EMBED_E_RELEASE_UNREPLAYED_FORBIDDEN_BY_DEFAULT);
        enforce_embed_default_spec_verified_policy(
            EmbedReleaseAdmissionPolicy::AllowUnreplayedAuthOnly,
        )
        .expect("explicit opt-in allowed");

        let base_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleBaseId\"}}\n",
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
        .expect("checkpoint");
        let base_decls: BTreeSet<alloc::string::String> =
            ["NobleBaseId".to_string()].into_iter().collect();
        let full = alloc::format!(
            "{base_ndjson}{{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"EmbedV3Thm\"}}}}\n\
             {{\"ie\":7,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":4,\"value\":7}}}}\n"
        );
        let nld1 = encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
            .expect("nld1");

        let exec_text = [0xc3u8; 16];
        let syms = [NpkgV3BuildSymbol {
            name: "noble_embed_v3_fn",
            exec_offset: 0,
            size_bytes: 16,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: [0x11; 32],
            target_root: "EmbedV3Thm",
            nld1_bytes: &nld1,
        }];
        let valid_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &exec_text,
            payload_bytes: &exec_text,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("valid v3");

        let expected_stmt_ast = noble_verify_core::option_b_dag::OptionBNoStdExprAst::ForallE {
            ty: alloc::boxed::Box::new(noble_verify_core::option_b_dag::OptionBNoStdExprAst::Sort(0)),
            body: alloc::boxed::Box::new(
                noble_verify_core::option_b_dag::OptionBNoStdExprAst::ForallE {
                    ty: alloc::boxed::Box::new(
                        noble_verify_core::option_b_dag::OptionBNoStdExprAst::BVar(0),
                    ),
                    body: alloc::boxed::Box::new(
                        noble_verify_core::option_b_dag::OptionBNoStdExprAst::BVar(1),
                    ),
                },
            ),
        };
        let mut expected_stmts = alloc::collections::BTreeMap::new();
        expected_stmts.insert(
            (
                NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
                "noble_embed_v3_fn".to_string(),
            ),
            expected_stmt_ast,
        );

        let unbound_policy = NpkgV3ReplayPolicy {
            symbol_bindings: None,
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            limits: KernelCheckLimits::default_nostd(),
        };
        let policy = NpkgV3ReplayPolicy {
            symbol_bindings: None,
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: Some(&expected_stmts),
            limits: KernelCheckLimits::default_nostd(),
        };
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };

        // Negative (P0-1): unbound replay (`expected_statements: None`) MUST NEVER seal RX or mark admitted!
        let unbound_view = noble_verify_core::npkg_v3_core::verify_npkg_v3_and_replay_nld1(
            &valid_v3,
            &auth,
            &unbound_policy,
        )
        .expect("unbound inspection returns unadmitted view");
        assert!(!unbound_view.statement_bound());
        assert!(!unbound_view.admitted());
        assert!(!unbound_view.spec_verified());
        // Sealing takes `NpkgV3Admitted`, so this view cannot reach RX at all (compile-time; see
        // the `seal_admitted_npkg_v3_rx` compile_fail doctest).

        // Negative (audit C2/H1): `∀ P, P → P` matches the statement but says nothing about the
        // 16 RET bytes, and the keyless auth checked no byte pin. Replay succeeds; sealing never.
        let stmt_view = noble_verify_core::npkg_v3_core::verify_npkg_v3_and_replay_nld1(
            &valid_v3,
            &auth,
            &policy,
        )
        .expect("statement-only replay inspection");
        assert!(stmt_view.statement_bound());
        assert!(!stmt_view.code_bound() && !stmt_view.authenticated());
        assert!(!stmt_view.spec_verified() && !stmt_view.admitted());
        // Admission needs a binding map; one that misses the symbol fails before any allocation,
        // even with the bytes pinned.
        let no_bindings = alloc::collections::BTreeMap::new();
        let missing_binding = NpkgV3AdmissionPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &expected_stmts,
            symbol_bindings: &no_bindings,
            limits: KernelCheckLimits::default_nostd(),
        };
        let valid_st = verify_npkg_v3_structural_bytes(&valid_v3).expect("structural");
        let valid_pin = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(*valid_st.exec_text_blake3()),
            expected_artifact_blake3: Some(*valid_st.artifact_blake3()),
        };
        let mut stmt_port = SimulatedWxMemoryPort::new(64 * 1024);
        let stmt_err =
            verify_npkg_v3_and_seal_rx(&mut stmt_port, &valid_v3, &valid_pin, &missing_binding)
                .expect_err("statement-only theorems must never seal RX");
        assert_eq!(stmt_err.code, EMBED_E_NPKG_V3_BINDING_REQUIRED);
        assert_eq!(stmt_port.allocated_bytes(), 0);

        // Positive: a real Lean 4.35 theorem about the exact symbol bytes, consumer-pinned
        // semantics, and a byte pin -> seals RX.
        let fx = CodeBindFixture::get();
        let code: &[u8] = X86_ZERO_RET_FORMS[0];
        let build_bound = |exec: &[u8], proof_code: &[u8], root: &'static str| {
            build_npkg_v3_bytes(&NpkgV3BuildInputs {
                layout: NpkgFatLayoutMode::SingleIsa,
                elf_kind: NpkgElfKind::Dyn,
                spec_id: [0x11; 32],
                contract_id: [0x22; 32],
                abi_id: [0x33; 32],
                metadata_bytes: b"{}",
                exec_text_bytes: exec,
                payload_bytes: exec,
                witness_bytes: &[],
                approval_bytes: &[],
                symbols: &[NpkgV3BuildSymbol {
                    name: "noble_embed_v3_fn",
                    exec_offset: 0,
                    size_bytes: exec.len() as u32,
                    stack_bound_bytes: 0,
                    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                    spec_id: [0x11; 32],
                    target_root: root,
                    nld1_bytes: &fx.proof_for(proof_code).nld1,
                }],
            })
            .expect("code-bound v3")
        };
        let pinned = |npkg: &[u8]| {
            let st = verify_npkg_v3_structural_bytes(npkg).expect("structural");
            NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: None,
                expected_exec_text_blake3: Some(*st.exec_text_blake3()),
                expected_artifact_blake3: Some(*st.artifact_blake3()),
            }
        };
        let (bound_stmts, bindings) = fx.x86_policy_maps(&[(
            NpkgCoreIsaProfile::X86_64Avx2.as_str(),
            "noble_embed_v3_fn",
        )]);
        let bound_policy = NpkgV3AdmissionPolicy {
            base_checkpoint: &fx.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &bound_stmts,
            symbol_bindings: &bindings,
            limits: fx.limits,
        };
        let bound_v3 = build_bound(code, code, X86_ROOT);
        let mut port = SimulatedWxMemoryPort::new(64 * 1024);
        let (binding, sealed) =
            verify_npkg_v3_and_seal_rx(&mut port, &bound_v3, &pinned(&bound_v3), &bound_policy)
                .expect("seal RX");
        assert!(binding.statement_bound() && binding.code_bound() && binding.authenticated());
        assert!(binding.admitted());
        assert!(binding.spec_verified());
        assert!(!binding.independent_kernel_verified());
        assert_eq!(binding.replayed_symbol_count(), 1);
        assert!(port.allocated_bytes() > 0);
        assert_eq!(port.region_state(sealed.region_id()).unwrap(), WxPageState::RxClean);

        // Negative (H1): the same code-bound package without a byte pin is unauthenticated.
        let mut unauth_port = SimulatedWxMemoryPort::new(64 * 1024);
        let unauth_err =
            verify_npkg_v3_and_seal_rx(&mut unauth_port, &bound_v3, &auth, &bound_policy)
                .expect_err("unauthenticated keyless package must never seal RX");
        assert_eq!(unauth_err.code, EMBED_E_NPKG_V3_UNAUTHENTICATED);
        assert_eq!(unauth_port.allocated_bytes(), 0);

        // Negative (C2/M1): a valid proof about other bytes, pinned to the new bytes.
        let swapped_v3 = build_bound(X86_ZERO_RET_FORMS[1], code, X86_ROOT);
        let mut swap_port = SimulatedWxMemoryPort::new(64 * 1024);
        let swap_err = verify_npkg_v3_and_seal_rx(
            &mut swap_port,
            &swapped_v3,
            &pinned(&swapped_v3),
            &bound_policy,
        )
        .expect_err("proof about other bytes must never seal RX");
        assert_eq!(swap_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
        assert_eq!(swap_port.allocated_bytes(), 0);

        // Negative: forged theorem root MUST fail BEFORE any RW alloc or RX seal!
        let forged_v3 = build_bound(code, code, "EmbedV3Forged");
        let mut bad_port = SimulatedWxMemoryPort::new(64 * 1024);
        let forged_err =
            verify_npkg_v3_and_seal_rx(&mut bad_port, &forged_v3, &pinned(&forged_v3), &bound_policy)
                .expect_err("forged v3 must never seal RX");
        assert_eq!(forged_err.code, E_NPKG_V3_REPLAY_FAILED);
        assert_eq!(bad_port.allocated_bytes(), 0);
    }

    #[test]
    fn f5_fat_package_seals_only_the_host_architecture_code() {
        let _lean_fx_dir = std::env::temp_dir();
        use noble_verify_core::npkg_v3_core::{NpkgExecArch, E_NPKG_V3_EXEC_ARCH_ABSENT};

        let fx = CodeBindFixture::get();
        let x86 = X86_ZERO_RET_FORMS[0];
        let fat = fx.fat_npkg_v3(x86, "noble_embed_v3_fat");
        let structural = verify_npkg_v3_structural_bytes(&fat.bytes).expect("structural");
        let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(*structural.exec_text_blake3()),
            expected_artifact_blake3: Some(*structural.artifact_blake3()),
        };
        let policy = NpkgV3AdmissionPolicy {
            base_checkpoint: &fx.checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &fat.statements,
            symbol_bindings: &fat.bindings,
            limits: fx.limits,
        };
        let mut port = SimulatedWxMemoryPort::new(64 * 1024);
        let (binding, sealed) = verify_npkg_v3_and_seal_rx(&mut port, &fat.bytes, &auth, &policy)
            .expect("fat code-bound package seals");
        assert!(binding.admitted());
        assert_eq!(binding.replayed_symbol_count(), 2);

        let exec_text = structural.exec_text_slice();
        let mapped = port.read_sealed_bytes(sealed.region_id()).expect("sealed bytes");
        assert_eq!(mapped.len(), exec_text.len());
        assert_ne!(mapped, exec_text, "the other ISA's bytes must not be mapped");
        let native = structural.native_exec_image().expect("native image");
        assert_eq!(mapped, &native[..]);
        assert_eq!(&sealed.code_blake3(), blake3::hash(&native).as_bytes());
        match NpkgExecArch::native() {
            Some(NpkgExecArch::X86_64) => {
                assert_eq!(&mapped[..x86.len()], x86);
                assert!(mapped[x86.len()..].iter().all(|&b| b == 0xCC));
            }
            Some(NpkgExecArch::Aarch64) => {
                assert!(mapped[..fat.a64_offset].iter().all(|&b| b == 0x00));
            }
            Some(NpkgExecArch::Riscv64) | None => {}
        }

        // A package with no code for the host architecture never reaches RW allocation.
        let foreign = if NpkgExecArch::native() == Some(NpkgExecArch::Riscv64) {
            NpkgExecArch::X86_64
        } else {
            NpkgExecArch::Riscv64
        };
        let err = structural
            .exec_image_for_arch(foreign)
            .expect_err("no code for this architecture");
        assert_eq!(err.code, E_NPKG_V3_EXEC_ARCH_ABSENT);
    }
}

mod spec_hotswap_e2e {
    use alloc::{string::String, vec::Vec};
    use noble_embed::npkg_v3::*;
    use noble_embed::spec_hotswap::*;
    use noble_verify_core::npkg_v3_core::{NpkgV3AdmissionPolicy, NpkgV3Auth};
    use noble_verify_core::ports::{ExecMemoryPort, SealedExecRegion};
    use noble_verify_ext::vcgen_refine_pipeline::refinements::RefinementCalleeContract;

        use alloc::{collections::BTreeMap, vec};
    use std::time::Instant;

    use noble_pcc_elf_core::wx_hotswap_core::{wx_seal_rx_after_verify, PagePermState};

    use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
    use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
    use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
    use noble_verify_core::npkg_v3_core::{
        verify_npkg_v3_structural_bytes,
        ReleaseKeyCustodyProfile,
        E_NPKG_V3_BINDING_REQUIRED,
        E_NPKG_V3_CODE_BINDING_MISMATCH,
        E_NPKG_V3_REPLAY_FAILED,
        E_NPKG_V3_UNAUTHENTICATED,
        E_NPKG_V3_UNBOUND_STATEMENT,
        E_RELEASE_DEV_KEY_FORBIDDEN,
    };
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    use noble_verify_core::ports::WxPageState;
    use noble_verify_core::pqc_lms::{
        shake256, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
        LMS_TREE_HEIGHT,
    };
    use noble_verify_ext::vcgen_refine_pipeline::refinements::RefinePrimType;
    use noble_verify_core::DeltaCodeBinding;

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

    fn dev_ci_lms_key_and_sig(msg: &[u8]) -> (LmsPublicKey, LmsSignature) {
        let mut tree_i = [0u8; 16];
        for (i, b) in tree_i.iter_mut().enumerate() {
            *b = ((i * 11 + 3) & 0xff) as u8;
        }
        let mut seed = [0u8; 32];
        for (i, b) in seed.iter_mut().enumerate() {
            *b = ((i * 17 + 5) & 0xff) as u8;
        }
        let derive_secret = |q: u32, i: u16| -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(&seed);
            shake256_32(&buf)
        };
        let mut nodes = vec![[0u8; 32]; 64];
        for q in 0..32u32 {
            let q_be = q.to_be_bytes();
            let mut kc_in = Vec::with_capacity(22 + LMOTS_P * 32);
            kc_in.extend_from_slice(&tree_i);
            kc_in.extend_from_slice(&q_be);
            kc_in.extend_from_slice(&D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = derive_secret(q, i as u16);
                for j in 0..255u8 {
                    tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc_in.extend_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_in);
            let mut leaf_in = [0u8; 54];
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&(32 + q).to_be_bytes());
            leaf_in[20..22].copy_from_slice(&D_LEAF);
            leaf_in[22..54].copy_from_slice(&kc);
            nodes[(32 + q) as usize] = shake256_32(&leaf_in);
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
        let mut pk_raw = [0u8; 56];
        pk_raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        pk_raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        pk_raw[8..24].copy_from_slice(&tree_i);
        pk_raw[24..56].copy_from_slice(&nodes[1]);
        let pk = LmsPublicKey::from_bytes(&pk_raw).expect("dev pk");

        let q = 0u32;
        let q_be = q.to_be_bytes();
        let c = [0x44u8; 32];
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_cksm = lmots_q_with_cksm(&shake256_32(&q_in));
        let mut sig_bytes = Vec::with_capacity(1292);
        sig_bytes.extend_from_slice(&q_be);
        sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_bytes.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = derive_secret(q, i as u16);
            for j in 0..a {
                tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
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
            sig_bytes.extend_from_slice(&nodes[sibling]);
            node_num /= 2;
        }
        let sig = LmsSignature::from_bytes(&sig_bytes).expect("dev sig");
        (pk, sig)
    }

    const HOTSWAP_SYMBOL: &str = "noble_hotswap_kernel";

    /// Real Lean 4.35 code-bound fixture: every package version below carries a theorem about
    /// its exact bytes against the consumer's pinned specification.
    struct HotSwapFixture {
        code: &'static CodeBindFixture,
        expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
        bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    }

    impl HotSwapFixture {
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

    fn build_hotswap_fixture() -> HotSwapFixture {
        let code = CodeBindFixture::get();
        let (expected_stmts, bindings) = code
            .x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), HOTSWAP_SYMBOL)]);
        HotSwapFixture {
            code,
            expected_stmts,
            bindings,
        }
    }

    /// Keyless auth pinned to this package's spec_id AND exact exec text + artifact BLAKE3
    /// (audit H1 + S1 dual-pin requirement: both code and container payload must be pinned).
    fn pinned_auth(npkg: &[u8]) -> NpkgV3Auth<'static> {
        let s = verify_npkg_v3_structural_bytes(npkg).expect("structural v3");
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*s.spec_id()),
            expected_exec_text_blake3: Some(*s.exec_text_blake3()),
            expected_artifact_blake3: Some(*s.artifact_blake3()),
        }
    }

    fn build_bound_x86_64_elf64(exec_text: &[u8], ro_end: usize, payload_tag: u8) -> Vec<u8> {
        assert!(ro_end >= 4096 && ro_end % 4096 == 0);
        let mut buf = vec![0u8; ro_end + exec_text.len()];
        buf[0..4].copy_from_slice(b"\x7fELF");
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
        buf[24..32].copy_from_slice(&(ro_end as u64).to_le_bytes()); // e_entry
        buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

        // PT_LOAD #0: PF_R [0..ro_end)
        let p0 = 64usize;
        buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
        buf[p0 + 32..p0 + 40].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p0 + 40..p0 + 48].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
        buf[256..ro_end].fill(payload_tag);

        // PT_LOAD #1: PF_R | PF_X [ro_end..ro_end + exec_text.len())
        let p1 = p0 + 56;
        let clen = exec_text.len() as u64;
        buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
        buf[p1 + 8..p1 + 16].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p1 + 16..p1 + 24].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p1 + 24..p1 + 32].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
        buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
        buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
        buf[ro_end..ro_end + exec_text.len()].copy_from_slice(exec_text);
        buf
    }

    fn build_npkg_v3_with_stack(
        fx: &HotSwapFixture,
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        exec_text: &[u8],
        stack_bound_bytes: u32,
        target_root: &str,
        payload_tag: u8,
    ) -> Vec<u8> {
        build_npkg_v3_with_proof(
            fx,
            PackageIds {
                spec_id,
                contract_id,
                abi_id,
            },
            exec_text,
            exec_text,
            stack_bound_bytes,
            target_root,
            payload_tag,
        )
    }

    /// The three identity digests a test package is built under.
    struct PackageIds {
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
    }

    /// Package `exec_text` with the fixture proof of `proof_code` (which may differ).
    fn build_npkg_v3_with_proof(
        fx: &HotSwapFixture,
        ids: PackageIds,
        exec_text: &[u8],
        proof_code: &[u8],
        stack_bound_bytes: u32,
        target_root: &str,
        payload_tag: u8,
    ) -> Vec<u8> {
        let PackageIds {
            spec_id,
            contract_id,
            abi_id,
        } = ids;
        let payload = build_bound_x86_64_elf64(exec_text, 8192, payload_tag);
        let syms = [NpkgV3BuildSymbol {
            name: HOTSWAP_SYMBOL,
            exec_offset: 0,
            size_bytes: exec_text.len() as u32,
            stack_bound_bytes,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: *spec_id.as_bytes(),
            target_root,
            nld1_bytes: &fx.code.proof_for(proof_code).nld1,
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
    fn spec_handle_live_wx_hotswap_code_bound_replay_tamper_rejection_zero_rx_leaks_and_monotonic_rollback() {
        let _lean_fx_dir = std::env::temp_dir();
        let fx = build_hotswap_fixture();
        let spec_id = FrozenSpecId::from_bytes([0x7a; 32]);
        let contract_id = [0x8b; 32];
        let abi_id = [0x9c; 32];

        let mut mem = RevocableInMemoryExecPort::new(256 * 1024);

        let policy = fx.policy();

        // 1. Bind baseline v1 .npkg v3 -> execute (gen = 1, active RX regions == 1, single CIC replay)
        let v1_code: &[u8] = X86_ZERO_RET_FORMS[0];
        let v1_npkg = build_npkg_v3_with_stack(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            v1_code,
            128,
            X86_ROOT,
            0x11,
        );
        let v1_auth = pinned_auth(&v1_npkg);
        let c_v1 = make_contract("self <= 100", "self <= 50", 128, 300);
        let mut handle = SpecHandle::bind_initial(
            &mut mem,
            spec_id,
            contract_id,
            abi_id,
            &v1_npkg,
            c_v1,
            &v1_auth,
            &policy,
        )
        .expect("bind initial v1");
        assert_eq!(handle.spec_id(), spec_id);
        assert_eq!(handle.generation(), 1);
        assert_eq!(handle.wx_epoch(), 1);
        assert_eq!(handle.cic_replay_count(), 1);
        assert_eq!(handle.active_wx_slot().perm(), PagePermState::RxClean);
        assert_eq!(mem.active_rx_region_count(), 1);
        assert_eq!(mem.revoked_rx_region_count(), 0);

        let v1_region_id = handle
            .execute(|view| {
                assert_eq!(view.spec_id, spec_id);
                assert_eq!(view.logical_generation, 1);
                assert_eq!(
                    mem.region_state(view.sealed_region.region_id()).unwrap(),
                    WxPageState::RxClean
                );
                assert_eq!(view.code_bytes, v1_code);
                view.sealed_region.region_id()
            })
            .expect("execute v1");

        // 2. Stream faster & tighter v2 .npkg v3 over 4 KiB Bao -> measure replay + hot-swap.
        let v2_code: &[u8] = X86_ZERO_RET_FORMS[1];
        let v2_npkg = build_npkg_v3_with_stack(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            v2_code,
            64,
            X86_ROOT,
            0x22,
        );
        let v2_auth = pinned_auth(&v2_npkg);
        let v2_stream = encode_spec_bao_stream(&v2_npkg).expect("encode v2 bao");
        assert!(v2_stream.chunk_count >= 3);

        // Measure one full code-bound replay of a real Lean 4.35 `decide` proof over `Init`
        // (structure, kernel replay, statement + code + meaning binding, axiom closure). The
        // previous 2 ms target timed a trivial `∀ P, P → P` delta that proved nothing about the
        // code; this bound is a regression guard with headroom for slow CI hosts, not a claim.
        let replay_t0 = Instant::now();
        let (_replayed_binding, _admitted) = verify_npkg_v3_embed_admitted(&v2_npkg, &v2_auth, &policy)
            .expect("live v2 NLD1 admission");
        let replay_elapsed = replay_t0.elapsed();
        let max_replay_us: u128 = if cfg!(debug_assertions) { 100_000 } else { 15_000 };
        assert!(
            replay_elapsed.as_micros() < max_replay_us,
            "code-bound embedded NLD1 replay took {} us (limit {} us)",
            replay_elapsed.as_micros(),
            max_replay_us
        );

        let c_v2 = make_contract("self <= 200", "self <= 40", 64, 150);
        let swap_receipt = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v2_stream.root_hash,
                &v2_stream,
                c_v2.clone(),
                &v2_auth,
                &policy,
            )
            .expect("atomic W^X hot-swap 1 -> 2");
        assert_eq!(swap_receipt.old_generation, 1);
        assert_eq!(swap_receipt.new_generation, 2);
        assert_eq!(swap_receipt.wx_epoch, 2);
        assert_eq!(swap_receipt.revoked_old_slot.perm(), PagePermState::Revoked);
        assert_eq!(swap_receipt.active_new_slot.perm(), PagePermState::RxClean);
        assert_eq!(handle.generation(), 2);
        assert_eq!(handle.cic_replay_count(), 2); // Single CIC replay per transition!
        assert_eq!(handle.revoked_slots().len(), 1);
        // P0: Old v1 RX region was immediately revoked -> active_rx_region_count == 1!
        assert_eq!(mem.active_rx_region_count(), 1);
        assert_eq!(mem.revoked_rx_region_count(), 1);
        assert_eq!(
            mem.revocable_state(v1_region_id),
            Some(RevocableRxState::GuardUnmapped)
        );
        assert_eq!(
            mem.read_sealed_bytes(v1_region_id).unwrap_err().code,
            E_EXEC_MEM_ALREADY_REVOKED
        );

        let v2_region_id = handle
            .execute(|view| {
                assert_eq!(view.logical_generation, 2);
                assert_eq!(view.code_bytes, v2_code);
                view.sealed_region.region_id()
            })
            .expect("execute v2");

        let alloc_before_attacks = mem.allocated_bytes();

        // 3a. Reject tampered v3 candidate: 1-bit Bao chunk-0 flip -> rejected on packet #1!
        let v3_code: &[u8] = X86_ZERO_RET_FORMS[2];
        let v3_npkg = build_npkg_v3_with_stack(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            v3_code,
            64,
            X86_ROOT,
            0x33,
        );
        let v3_auth = pinned_auth(&v3_npkg);
        let v3_stream = encode_spec_bao_stream(&v3_npkg).expect("encode v3 bao");
        let mut tampered_v3_stream = v3_stream.clone();
        tampered_v3_stream.packets[0].data[0] ^= 0x01;
        let err_bao = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v3_stream.root_hash,
                &tampered_v3_stream,
                c_v2.clone(),
                &v3_auth,
                &policy,
            )
            .expect_err("1-bit Bao chunk-0 tamper must fail closed");
        assert_eq!(err_bao.code, E_BAO_ROOT_MISMATCH);
        assert_eq!(err_bao.packets_processed, 1);

        // 3b. Reject forged NLD1 proof root
        let forged_v3 = build_npkg_v3_with_stack(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            v3_code,
            64,
            "ForgedThm",
            0x34,
        );
        let forged_stream = encode_spec_bao_stream(&forged_v3).expect("encode forged");
        let err_forged = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &forged_stream.root_hash,
                &forged_stream,
                c_v2.clone(),
                &pinned_auth(&forged_v3),
                &policy,
            )
            .expect_err("forged proof must fail closed");
        assert_eq!(err_forged.code, E_NPKG_V3_REPLAY_FAILED);

        // 3c. Statements that miss the symbol are refused. Omitting the statements entirely
        //     does not compile (`NpkgV3AdmissionPolicy` requires them).
        let no_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
        let unbound_policy = NpkgV3AdmissionPolicy {
            expected_statements: &no_stmts,
            ..fx.policy()
        };
        let err_unbound = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v3_stream.root_hash,
                &v3_stream,
                c_v2.clone(),
                &v3_auth,
                &unbound_policy,
            )
            .expect_err("unbound replay must fail closed");
        assert_eq!(err_unbound.code, E_NPKG_V3_UNBOUND_STATEMENT);

        // 3c-1. Bindings that miss the symbol are refused (audit C2). Omitting the bindings
        //       entirely does not compile.
        let no_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
        let stmt_only_policy = NpkgV3AdmissionPolicy {
            symbol_bindings: &no_bindings,
            ..fx.policy()
        };
        let err_stmt_only = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v3_stream.root_hash,
                &v3_stream,
                c_v2.clone(),
                &v3_auth,
                &stmt_only_policy,
            )
            .expect_err("statement-only policy must fail closed");
        assert_eq!(err_stmt_only.code, E_NPKG_V3_BINDING_REQUIRED);

        // 3c-2. Keyless with only a spec_id pin authenticates nothing (audit H1).
        let spec_only_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*spec_id.as_bytes()),
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };
        let err_unauth = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v3_stream.root_hash,
                &v3_stream,
                c_v2.clone(),
                &spec_only_auth,
                &policy,
            )
            .expect_err("unauthenticated keyless hot-swap must fail closed");
        assert_eq!(err_unauth.code, E_NPKG_V3_UNAUTHENTICATED);

        // 3c-3. Valid proof of DIFFERENT bytes, authenticated by a pin on the new bytes: the
        //       theorem is not about the RX bytes, so the code binding refuses it (audit C2/M1).
        let swapped_npkg = build_npkg_v3_with_proof(
            &fx,
            PackageIds {
                spec_id,
                contract_id,
                abi_id,
            },
            v3_code,
            v2_code,
            64,
            X86_ROOT,
            0x37,
        );
        let swapped_stream = encode_spec_bao_stream(&swapped_npkg).expect("encode swapped");
        let err_swapped = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &swapped_stream.root_hash,
                &swapped_stream,
                c_v2.clone(),
                &pinned_auth(&swapped_npkg),
                &policy,
            )
            .expect_err("proof about other bytes must fail closed");
        assert_eq!(err_swapped.code, E_NPKG_V3_CODE_BINDING_MISMATCH);

        // 3d. Reject wrong spec_id
        let wrong_spec = FrozenSpecId::from_bytes([0xff; 32]);
        let wrong_v3 = build_npkg_v3_with_stack(
            &fx,
            wrong_spec,
            contract_id,
            abi_id,
            v3_code,
            64,
            X86_ROOT,
            0x35,
        );
        let wrong_stream = encode_spec_bao_stream(&wrong_v3).expect("encode wrong");
        let err_wrong_spec = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &wrong_stream.root_hash,
                &wrong_stream,
                c_v2.clone(),
                &pinned_auth(&wrong_v3),
                &policy,
            )
            .expect_err("wrong spec_id must fail closed");
        assert_eq!(err_wrong_spec.code, E_SPEC_HOTSWAP_SPEC_ID_MISMATCH);

        // 3e. Reject DEV_CI_LMS_PUBKEY_BLAKE3
        let (dev_pk, dev_sig) = dev_ci_lms_key_and_sig(b"dev-test");
        let dev_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &dev_pk,
            signature: &dev_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let err_dev = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v3_stream.root_hash,
                &v3_stream,
                c_v2.clone(),
                &dev_auth,
                &policy,
            )
            .expect_err("dev CI LMS key must fail closed");
        assert_eq!(err_dev.code, E_RELEASE_DEV_KEY_FORBIDDEN);

        // 3f. P1: Reject widened stack bound (128 > incumbent 64) inside hotswap_from_bao_stream!
        let wide_stack_npkg = build_npkg_v3_with_stack(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            v3_code,
            128,
            X86_ROOT,
            0x36,
        );
        let wide_stack_stream = encode_spec_bao_stream(&wide_stack_npkg).expect("encode wide stack");
        let c_wide_stack = make_contract("self <= 200", "self <= 40", 128, 150);
        let err_wide_stack = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &wide_stack_stream.root_hash,
                &wide_stack_stream,
                c_wide_stack,
                &pinned_auth(&wide_stack_npkg),
                &policy,
            )
            .expect_err("widened stack must fail closed");
        assert_eq!(err_wide_stack.code, E_SPEC_HOTSWAP_STACK_WIDENED);

        // 3g. P1: Reject widened fuel bound (250 > incumbent 150) inside hotswap_from_bao_stream!
        let c_wide_fuel = make_contract("self <= 200", "self <= 40", 64, 250);
        let err_wide_fuel = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v3_stream.root_hash,
                &v3_stream,
                c_wide_fuel,
                &v3_auth,
                &policy,
            )
            .expect_err("widened fuel must fail closed");
        assert_eq!(err_wide_fuel.code, E_SPEC_HOTSWAP_FUEL_WIDENED);

        // 3h. P1: Reject weakened subtype variance (covariant output self <= 80 does NOT imply self <= 40)!
        let c_weak_sub = make_contract("self <= 200", "self <= 80", 64, 150);
        let err_weak_sub = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v3_stream.root_hash,
                &v3_stream,
                c_weak_sub,
                &v3_auth,
                &policy,
            )
            .expect_err("weakened subtype variance must fail closed");
        assert_eq!(err_weak_sub.code, E_SPEC_HOTSWAP_SUBTYPE_VARIANCE_VIOLATION);

        // Zero service interruption & zero RX allocation leaked across all 11 rejected attacks!
        assert_eq!(handle.generation(), 2);
        assert_eq!(handle.rejected_upgrades(), 11);
        assert_eq!(mem.allocated_bytes(), alloc_before_attacks);
        assert_eq!(mem.active_rx_region_count(), 1);
        let still_v2 = handle
            .execute(|view| {
                assert_eq!(view.logical_generation, 2);
                assert_eq!(view.code_bytes, v2_code);
                view.code_bytes.len()
            })
            .expect("v2 still executing seamlessly");
        assert_eq!(still_v2, v2_code.len());

        // 4. Atomic rollback: logical generation advances MONOTONICALLY 2 -> 3 (NEVER backwards 2 -> 1!),
        // fresh disjoint W^X slot at wx_epoch = 3, v2 RX region immediately revoked -> active_rx_region_count == 1!
        let replays_before_rb = handle.cic_replay_count();
        let rb = handle
            .rollback(&mut mem, &v1_auth, &policy)
            .expect("atomic monotonic rollback 2 -> 3");
        assert_eq!(rb.from_generation, 2);
        assert_eq!(rb.restored_from_generation, 1);
        assert_eq!(rb.new_generation, 3);
        assert_eq!(rb.wx_epoch, 3);
        assert_eq!(rb.revoked_slot.perm(), PagePermState::Revoked);
        assert_eq!(rb.active_restored_slot.perm(), PagePermState::RxClean);
        assert_ne!(
            rb.active_restored_slot.base_vaddr(),
            swap_receipt.revoked_old_slot.base_vaddr()
        );
        assert_ne!(
            rb.active_restored_slot.base_vaddr(),
            rb.revoked_slot.base_vaddr()
        );
        assert_eq!(handle.generation(), 3);
        assert_eq!(handle.wx_epoch(), 3);
        assert_eq!(handle.cic_replay_count(), replays_before_rb + 1); // Single CIC replay!
        assert_eq!(handle.revoked_slots().len(), 2);
        assert_eq!(mem.active_rx_region_count(), 1);
        assert_eq!(mem.revoked_rx_region_count(), 2);
        assert_eq!(
            mem.revocable_state(v2_region_id),
            Some(RevocableRxState::GuardUnmapped)
        );

        let restored_region_id = handle
            .execute(|view| {
                assert_eq!(view.logical_generation, 3);
                assert_eq!(view.code_bytes, v1_code);
                view.sealed_region.region_id()
            })
            .expect("v1 executes after monotonic rollback");

        // 5. Subsequent hotswap after rollback advances monotonically 3 -> 4 with active_rx_region_count == 1!
        let swap_after_rb = handle
            .hotswap_from_bao_stream(
                &mut mem,
                &v3_stream.root_hash,
                &v3_stream,
                c_v2,
                &v3_auth,
                &policy,
            )
            .expect("hotswap after rollback 3 -> 4");
        assert_eq!(swap_after_rb.old_generation, 3);
        assert_eq!(swap_after_rb.new_generation, 4);
        assert_eq!(swap_after_rb.wx_epoch, 4);
        assert_eq!(handle.generation(), 4);
        assert_eq!(mem.active_rx_region_count(), 1);
        assert_eq!(mem.revoked_rx_region_count(), 3);
        assert_eq!(
            mem.revocable_state(restored_region_id),
            Some(RevocableRxState::GuardUnmapped)
        );
    }

    /// Seals raw bytes straight through the port. This test exercises
    /// `commit_wx_and_revoke_old`, not admission, so it needs no `.npkg`.
    fn seal_raw_rx_for_commit_test(
        mem: &mut RevocableInMemoryExecPort,
        code: &[u8],
    ) -> SealedExecRegion {
        let region = mem.alloc_rw_pages(code.len()).expect("alloc RW");
        mem.write_code(region, 0, code).expect("write code");
        mem.seal_rx_and_flush(region).expect("seal RX")
    }

}
