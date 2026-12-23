//! Gate 17 superopt-market `.npkg` v3 refusal e2e test (Lean 4.35 CodeBindFixture + 4 KiB Bao stream).
//! Pure Bao/mesh invariants are Verus-proved in `crates/noble-verified-cores/src/tools_runtime_core.rs`.

mod superopt_market_refusal_e2e {
    use std::collections::BTreeMap;
    use noble_iroh_store::superopt_market::*;
    use noble_iroh_store::bao_stream_verify::*;
    use noble_verify_core::npkg_v3_core::{
        NpkgV3AdmissionPolicy, NpkgV3Auth, E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_UNBOUND_STATEMENT,
    };
    use noble_store_core::spec_market::{
        CandidateAuthProof, ConsumerMeasuredPerf, FrozenSpecId, SelectionObjective, TargetIsa,
    };
    use noble_verify_ext::vcgen_refine_pipeline::refinements::RefinementCalleeContract;

    use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT};

    use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
    use noble_store_core::spec_market::{
        E_MARKET_AUTH_FAILED, E_MARKET_DEV_KEY_FORBIDDEN, E_MARKET_INVALID_CAPACITY,
        E_MARKET_NOT_STRICTLY_IMPROVING, E_MARKET_SPEC_ID_MISMATCH, E_MARKET_STACK_WIDENED,
    };
    use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        ReleaseKeyCustodyProfile,
        E_NPKG_V3_CODE_BINDING_MISMATCH,
        E_NPKG_V3_REPLAY_FAILED,
        E_NPKG_V3_SPEC_ID_MISMATCH,
        E_RELEASE_DEV_KEY_FORBIDDEN,
    };
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    use noble_verify_core::pqc_lms::{
        shake256, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
        LMS_TREE_HEIGHT,
    };
    use noble_verify_ext::vcgen_refine_pipeline::refinements::RefinePrimType;
    use noble_verify_core::{BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits};

    use noble_iroh_store::bao_stream_verify::E_BAO_ROOT_MISMATCH;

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

    /// Real Lean 4.35 code-bound fixture: every candidate's symbol is a fixture code variant with
    /// a theorem about exactly those bytes under the consumer's pinned definitions.
    struct MarketFixture {
        code: &'static CodeBindFixture,
        checkpoint: &'static BaseEnvCheckpoint,
        expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
        bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    }

    fn build_fixture() -> MarketFixture {
        let code = CodeBindFixture::get();
        let (expected_stmts, bindings) = code.x86_policy_maps(&[(
            NpkgCoreIsaProfile::X86_64Avx2.as_str(),
            "noble_superopt_fn",
        )]);
        MarketFixture {
            code,
            checkpoint: &code.checkpoint,
            expected_stmts,
            bindings,
        }
    }

    fn build_npkg_v3_candidate(
        fx: &MarketFixture,
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        exec_text: &[u8],
        stack_bound: u32,
        target_root: &str,
        payload_tag: u8,
    ) -> (Vec<u8>, [u8; 32]) {
        build_npkg_v3_candidate_with_proof(
            fx,
            spec_id,
            contract_id,
            abi_id,
            exec_text,
            exec_text,
            stack_bound,
            target_root,
            payload_tag,
        )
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

        let p0 = 64usize;
        buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
        buf[p0 + 32..p0 + 40].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p0 + 40..p0 + 48].copy_from_slice(&(ro_end as u64).to_le_bytes());
        buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
        buf[256..ro_end].fill(payload_tag);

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

    /// Like [`build_npkg_v3_candidate`], but carries the proof built for `proof_code`, so a test
    /// can pair bytes with a theorem about other bytes.
    fn build_npkg_v3_candidate_with_proof(
        fx: &MarketFixture,
        spec_id: FrozenSpecId,
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        exec_text: &[u8],
        proof_code: &[u8],
        stack_bound: u32,
        target_root: &str,
        payload_tag: u8,
    ) -> (Vec<u8>, [u8; 32]) {
        // Make payload > 8 KiB ELF64 bound to exact exec_text so Bao spans >= 3 4 KiB chunks.
        let payload = build_bound_x86_64_elf64(exec_text, 8192, payload_tag);
        let artifact_blake3 = *blake3::hash(&payload).as_bytes();
        let syms = [NpkgV3BuildSymbol {
            name: "noble_superopt_fn",
            exec_offset: 0,
            size_bytes: exec_text.len() as u32,
            stack_bound_bytes: stack_bound,
            isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
            spec_id: *spec_id.as_bytes(),
            target_root,
            nld1_bytes: &fx.code.proof_for(proof_code).nld1,
        }];
        let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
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
        .expect("build npkg v3");
        (npkg, artifact_blake3)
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
    fn superopt_market_end_to_end_admission_and_all_fail_closed_rejections() {
        let _lean_fx_dir = std::env::temp_dir();
        let fx = build_fixture();
        let spec_id = FrozenSpecId::from_bytes([0x51; 32]);
        let contract_id = [0x62; 32];
        let abi_id = [0x73; 32];

        let mut store = SuperoptMarketStore::new();

        // 1. Baseline v1 submission over multi-chunk 4 KiB Bao stream
        let (v1_bytes, v1_artifact) = build_npkg_v3_candidate(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(64),
            128,
            X86_ROOT,
            0x01,
        );
        let v1_stream = encode_bao_stream(&v1_bytes).expect("encode v1 bao");
        assert!(v1_stream.chunk_count >= 3);

        let r1 = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 900,
                    peak_stack_bytes: 128,
                },
                fuel_bound: 300,
                callee_contract: make_contract("self <= 100", "self <= 50", 128, 300),
                expected_bao_root: v1_stream.root_hash,
                stream: &v1_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v1_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v1_artifact,
                },
            })
            .expect("v1 install");
        assert_eq!(r1.generation, 1);
        assert_eq!(r1.replayed_symbol_count, 1);

        // 2. Reject 1-bit Bao chunk-0 tamper IMMEDIATELY on packet #1!
        let (v2_bytes, v2_artifact) = build_npkg_v3_candidate(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            64,
            X86_ROOT,
            0x02,
        );
        let v2_stream = encode_bao_stream(&v2_bytes).expect("encode v2 bao");
        let mut tampered_stream = v2_stream.clone();
        tampered_stream.packets[0].data[7] ^= 0x01;
        let err_bao = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &tampered_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect_err("1-bit Bao chunk-0 tamper must fail on packet #1");
        assert_eq!(err_bao.code, E_BAO_ROOT_MISMATCH);
        assert_eq!(err_bao.packets_processed_before_reject, 1);

        // 3. Reject a candidate whose statements the consumer did not supply (omitting the
        //    statements entirely does not compile).
        let err_unbound = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &BTreeMap::new(),
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect_err("unbound candidate must be rejected");
        assert_eq!(err_unbound.code, E_NPKG_V3_UNBOUND_STATEMENT);

        // 3b. Reject a statement-only candidate (no code binding for its symbol): the theorem
        // need not mention the candidate's bytes (audit C1). Omitting the bindings entirely does
        // not compile.
        let err_statement_only = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &BTreeMap::new(),
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect_err("statement-only candidate must be rejected");
        assert_eq!(err_statement_only.code, E_NPKG_V3_BINDING_REQUIRED);

        // 3c. Reject a candidate whose bytes differ from the bytes its proof is about.
        let honest_32 = x86_nop_padded(32);
        let mut swapped_32 = honest_32.clone();
        swapped_32[0] = 0xcc;
        let (swapped_bytes, swapped_artifact) = build_npkg_v3_candidate_with_proof(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &swapped_32,
            &honest_32,
            64,
            X86_ROOT,
            0x0a,
        );
        let swapped_stream = encode_bao_stream(&swapped_bytes).expect("encode swapped");
        let err_swapped = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: swapped_stream.root_hash,
                stream: &swapped_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(swapped_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: swapped_artifact,
                },
            })
            .expect_err("candidate with bytes other than the proved bytes must be rejected");
        assert_eq!(err_swapped.code, E_NPKG_V3_CODE_BINDING_MISMATCH);

        // 4. Reject forged NLD1 theorem root
        let (forged_bytes, forged_artifact) = build_npkg_v3_candidate(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            64,
            "ForgedRootThm",
            0x03,
        );
        let forged_stream = encode_bao_stream(&forged_bytes).expect("encode forged");
        let err_forged = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: forged_stream.root_hash,
                stream: &forged_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(forged_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: forged_artifact,
                },
            })
            .expect_err("forged proof root must fail replay");
        assert_eq!(err_forged.code, E_NPKG_V3_REPLAY_FAILED);

        // 5. Reject DEV_CI_LMS_PUBKEY_BLAKE3 (both at v3_auth and market_auth)
        let dev_signer = MiniH5Signer::dev_ci_default();
        let dev_pk = dev_signer.public_key();
        let dev_sig = dev_signer.sign(0, [0x77; 32], b"dev-msg");
        let err_dev_v3 = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::PinnedLmsSignatureV3 {
                    pubkey: &dev_pk,
                    signature: &dev_sig,
                    custody: ReleaseKeyCustodyProfile::ProductionRelease,
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &dev_pk,
                    signature: &dev_sig,
                },
            })
            .expect_err("dev key must fail closed");
        assert_eq!(err_dev_v3.code, E_RELEASE_DEV_KEY_FORBIDDEN);
        assert_eq!(err_dev_v3.code, E_MARKET_DEV_KEY_FORBIDDEN);

        // 6. Reject wrong spec_id candidate
        let wrong_spec = FrozenSpecId::from_bytes([0xee; 32]);
        let (wrong_bytes, wrong_artifact) = build_npkg_v3_candidate(
            &fx,
            wrong_spec,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            64,
            X86_ROOT,
            0x04,
        );
        let wrong_stream = encode_bao_stream(&wrong_bytes).expect("encode wrong spec");
        let err_wrong_spec = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: wrong_stream.root_hash,
                stream: &wrong_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: None,
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(wrong_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: wrong_artifact,
                },
            })
            .expect_err("wrong spec_id must fail closed");
        assert!(
            err_wrong_spec.code == E_MARKET_SPEC_ID_MISMATCH
                || err_wrong_spec.code == E_NPKG_V3_SPEC_ID_MISMATCH
        );

        // 7. Reject non-dominating / regressing candidate (slower latency 950 > 900)
        let err_regress = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 950,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect_err("regressing candidate must be rejected");
        assert_eq!(err_regress.code, E_MARKET_NOT_STRICTLY_IMPROVING);

        // 8. Reject widened stack candidate
        let (wide_bytes, wide_artifact) = build_npkg_v3_candidate(
            &fx,
            spec_id,
            contract_id,
            abi_id,
            &x86_nop_padded(32),
            256,
            X86_ROOT,
            0x05,
        );
        let wide_stream = encode_bao_stream(&wide_bytes).expect("encode wide");
        let err_wide = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 200,
                    peak_stack_bytes: 256,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 256, 150),
                expected_bao_root: wide_stream.root_hash,
                stream: &wide_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(wide_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: wide_artifact,
                },
            })
            .expect_err("widened stack must be rejected");
        assert_eq!(err_wide.code, E_MARKET_STACK_WIDENED);

        // 9. Reject forged/unrelated production LMS signature replay over v2
        let prod_signer = MiniH5Signer::new([0x21; 16], [0x43; 32]);
        let prod_pk = prod_signer.public_key();
        let unrelated_sig = prod_signer.sign(0, [0x99; 32], b"unrelated-signed-message");
        let err_replay = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &unrelated_sig,
                },
            })
            .expect_err("unrelated LMS signature replay must be rejected fail-closed");
        assert_eq!(err_replay.code, E_MARKET_AUTH_FAILED);

        // 10. Positive promotion: verified faster v2 promotes generation 1 -> 2 and serves over Bao!
        let r2 = store
            .submit_candidate_bao_stream(SuperoptCandidateSubmission {
                expected_spec_id: spec_id,
                expected_contract_id: contract_id,
                expected_abi_id: abi_id,
                target_isa: TargetIsa::X86_64,
                objective: SelectionObjective::ParetoDominates,
                consumer_perf: ConsumerMeasuredPerf {
                    consumer_measured_latency_ns: 300,
                    peak_stack_bytes: 64,
                },
                fuel_bound: 150,
                callee_contract: make_contract("self <= 200", "self <= 40", 64, 150),
                expected_bao_root: v2_stream.root_hash,
                stream: &v2_stream,
                v3_auth: NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some(*spec_id.as_bytes()),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: Some(v2_artifact),
                },
                policy: NpkgV3AdmissionPolicy {
                    base_checkpoint: &fx.checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: &fx.expected_stmts,
                    symbol_bindings: &fx.bindings,
                    limits: KernelCheckLimits::default_nostd(),
                },
                market_auth: CandidateAuthProof::PinnedSpecProofReplay {
                    expected_spec_id: spec_id,
                    expected_artifact_blake3: v2_artifact,
                },
            })
            .expect("v2 promotion");
        assert_eq!(r2.generation, 2);
        assert_eq!(store.slot_generation(spec_id, TargetIsa::X86_64), Some(2));
        assert_eq!(store.rejected_submissions(), 10);
        assert_eq!(store.accepted_submissions(), 2);

        // Serve winner over verified 4 KiB Bao stream
        let (winner_cert, served_stream) = store
            .serve_winner_bao_stream(spec_id, TargetIsa::X86_64)
            .expect("serve winner");
        assert_eq!(winner_cert.latency_ns(), 300);
        assert_eq!(winner_cert.code_bytes(), 32);
        assert_eq!(served_stream.root_hash, v2_stream.root_hash);

        // Rollback 2 -> 3 (restoring v1 artifact), evicting unreferenced v2 blob, and serving v1
        let rb = store
            .rollback_slot(spec_id, TargetIsa::X86_64)
            .expect("rollback");
        assert_eq!(rb.restored_from_generation, 1);
        assert_eq!(rb.new_generation, 3);
        assert_eq!(store.cached_artifact_count(), 1);
        let (restored_cert, restored_stream) = store
            .serve_winner_bao_stream(spec_id, TargetIsa::X86_64)
            .expect("serve restored");
        assert_eq!(restored_cert.latency_ns(), 900);
        assert_eq!(restored_stream.root_hash, v1_stream.root_hash);
    }

}
