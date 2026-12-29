//! Gate 17 C-ABI `.npkg` v3 refusal e2e test (Lean 4.35 CodeBindFixture).
//! Pure C-ABI/W^X invariants are Verus-proved in `crates/noble-verified-cores/src/tools_runtime_core.rs`.

mod stdlib_cabi_refusal_e2e {
    use noble_verify_abi::stdlib_cabi::*;
    use noble_verify_abi::{AbiStatus, NobleNpkgNld1VerifyOut};
    
    use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_CODE_DEF, X86_ROOT};
    use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        verify_npkg_v3_structural_bytes,
    };
    use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
    use noble_verify_core::pqc_lms::{
        shake256_32, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
    };

    const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
    const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
    const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
    const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

    struct TestSigner {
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
            Self { tree_i, seed, nodes }
        }

        fn pubkey_bytes(&self) -> [u8; 56] {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            raw
        }

        fn sign_bytes(&self, q: u32, c: [u8; 32], msg: &[u8]) -> Vec<u8> {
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
            raw
        }
    }

    #[test]
    fn stdlib_lms_verify_and_admit_npkg_v3_enforce_dev_key_firewall_and_statement_binding() {
        let _lean_fx_dir = std::env::temp_dir();
        let prod_signer = TestSigner::from_seed([0x77; 16], [0x88; 32]);
        let prod_pk = prod_signer.pubkey_bytes();
        let dev_tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let dev_seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        let dev_signer = TestSigner::from_seed(dev_tree_i, dev_seed);
        let dev_pk = dev_signer.pubkey_bytes();

        let msg = b"verified-stdlib-lms-msg";
        let prod_sig = prod_signer.sign_bytes(0, [0x99; 32], msg);
        let dev_sig = dev_signer.sign_bytes(0, [0x99; 32], msg);

        let mut lout = NobleStdlibLmsOut::zeroed();
        assert_eq!(
            unsafe {
                noble_stdlib_lms_verify(
                    prod_pk.as_ptr(),
                    prod_pk.len(),
                    msg.as_ptr(),
                    msg.len(),
                    prod_sig.as_ptr(),
                    prod_sig.len(),
                    &mut lout,
                )
            },
            0
        );
        assert_eq!(lout.verified, 1);

        // Dev key MUST fail closed with ReleaseDevKeyForbidden!
        assert_eq!(
            unsafe {
                noble_stdlib_lms_verify(
                    dev_pk.as_ptr(),
                    dev_pk.len(),
                    msg.as_ptr(),
                    msg.len(),
                    dev_sig.as_ptr(),
                    dev_sig.len(),
                    &mut lout,
                )
            },
            AbiStatus::ReleaseDevKeyForbidden.as_i32()
        );
        assert_eq!(lout.verified, 0);

        // Consumer-statement- and code-bound .npkg v3 admission over a real Lean 4.35 proof
        // about the symbol's exact bytes (noble-code-bind-fixture).
        let fixture = CodeBindFixture::get();
        let base_ndjson = fixture.base_ndjson.as_str();
        let honest = x86_nop_padded(16);
        let elf64_dyn_x86 = |code: &[u8]| -> Vec<u8> {
            const EHDR: usize = 64;
            const PHENT: usize = 56;
            let text_off = 4096usize;
            let mut buf = vec![0u8; text_off + code.len()];
            buf[0..4].copy_from_slice(b"\x7fELF");
            buf[4] = 2;
            buf[5] = 1;
            buf[6] = 1;
            buf[16..18].copy_from_slice(&3u16.to_le_bytes());
            buf[18..20].copy_from_slice(&62u16.to_le_bytes());
            buf[20..24].copy_from_slice(&1u32.to_le_bytes());
            buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
            buf[32..40].copy_from_slice(&(EHDR as u64).to_le_bytes());
            buf[52..54].copy_from_slice(&(EHDR as u16).to_le_bytes());
            buf[54..56].copy_from_slice(&(PHENT as u16).to_le_bytes());
            buf[56..58].copy_from_slice(&2u16.to_le_bytes());
            let ro_sz = (EHDR + 2 * PHENT) as u64;
            let p0 = EHDR;
            buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
            buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
            buf[p0 + 32..p0 + 40].copy_from_slice(&ro_sz.to_le_bytes());
            buf[p0 + 40..p0 + 48].copy_from_slice(&ro_sz.to_le_bytes());
            buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
            let p1 = EHDR + PHENT;
            let code_sz = code.len() as u64;
            buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
            buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
            buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
            buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
            buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
            buf[p1 + 32..p1 + 40].copy_from_slice(&code_sz.to_le_bytes());
            buf[p1 + 40..p1 + 48].copy_from_slice(&code_sz.to_le_bytes());
            buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
            buf[text_off..text_off + code.len()].copy_from_slice(code);
            buf
        };
        let build_pkg = |code: &[u8], nld1: &[u8]| {
            let mut exec_text = code.to_vec();
            exec_text.resize(32, 0x90u8);
            let payload_elf = elf64_dyn_x86(&exec_text);
            let syms = [NpkgV3BuildSymbol {
                name: "stdlib_v3_sym",
                exec_offset: 0,
                size_bytes: code.len() as u32,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                spec_id: [0x33; 32],
                target_root: X86_ROOT,
                nld1_bytes: nld1,
            }];
            build_npkg_v3_bytes(&NpkgV3BuildInputs {
                layout: NpkgFatLayoutMode::SingleIsa,
                elf_kind: NpkgElfKind::Dyn,
                spec_id: [0x33; 32],
                contract_id: [0x44; 32],
                abi_id: [0x55; 32],
                metadata_bytes: b"{}",
                exec_text_bytes: &exec_text,
                payload_bytes: &payload_elf,
                witness_bytes: &[],
                approval_bytes: &[],
                symbols: &syms,
            })
            .expect("npkg v3")
        };
        let npkg = build_pkg(&honest, &fixture.proof_for(&honest).nld1);
        let sign_pkg = |npkg: &[u8], q: u32| {
            let msg = verify_npkg_v3_structural_bytes(npkg)
                .expect("v3 struct")
                .canonical_lms_signing_message_v3();
            prod_signer.sign_bytes(q, [0x44; 32], &msg)
        };
        let v3_sig = sign_pkg(&npkg, 1);

        let isa = b"x86_64-avx2";
        let sym = b"stdlib_v3_sym";
        let stmt_json = stmt_to_json(&CodeBindFixture::x86_statement()).into_bytes();
        let code_def = X86_CODE_DEF.as_bytes();
        let pin = fixture.x86_pin;
        let desc_with = |stmt: &[u8], pin: &[u8; 32]| NobleStdlibExpectedStmtDesc {
            isa_ptr: isa.as_ptr(),
            isa_len: isa.len(),
            symbol_ptr: sym.as_ptr(),
            symbol_len: sym.len(),
            stmt_json_ptr: stmt.as_ptr(),
            stmt_json_len: stmt.len(),
            code_def_ptr: code_def.as_ptr(),
            code_def_len: code_def.len(),
            code_layout: 0,
            reserved0: 0,
            meaning_closure_blake3_32: pin.as_ptr(),
        };
        let desc = desc_with(&stmt_json, &pin);
        let admit = |npkg: &[u8], desc: &NobleStdlibExpectedStmtDesc, sig: Option<&[u8]>, out: &mut NobleNpkgNld1VerifyOut| {
            let (pk_ptr, pk_len, sig_ptr, sig_len) = match sig {
                Some(sig) => (prod_pk.as_ptr(), prod_pk.len(), sig.as_ptr(), sig.len()),
                None => (core::ptr::null(), 0, core::ptr::null(), 0),
            };
            unsafe {
                noble_stdlib_admit_npkg_v3(
                    npkg.as_ptr(),
                    npkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    desc,
                    1,
                    pk_ptr,
                    pk_len,
                    sig_ptr,
                    sig_len,
                    out,
                )
            }
        };

        let mut vout = NobleNpkgNld1VerifyOut::zeroed();
        assert_eq!(admit(&npkg, &desc, Some(&v3_sig), &mut vout), 0);
        assert_eq!(vout.admitted, 1);

        // Wrong expected statement MUST fail closed with NpkgV3UnboundStatement!
        let bad_stmt = br#"{"kind":"sort","level":0}"#;
        assert_eq!(
            admit(&npkg, &desc_with(bad_stmt, &pin), Some(&v3_sig), &mut vout),
            AbiStatus::NpkgV3UnboundStatement.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // A statement without a code binding MUST fail closed (audit C1/C2).
        let mut no_binding = desc;
        no_binding.code_def_ptr = core::ptr::null();
        no_binding.code_def_len = 0;
        no_binding.meaning_closure_blake3_32 = core::ptr::null();
        assert_eq!(
            admit(&npkg, &no_binding, Some(&v3_sig), &mut vout),
            AbiStatus::NpkgV3BindingRequired.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // A different meaning pin (redefined semantics) MUST fail closed.
        let wrong_pin = [0xa5u8; 32];
        assert_eq!(
            admit(&npkg, &desc_with(&stmt_json, &wrong_pin), Some(&v3_sig), &mut vout),
            AbiStatus::NpkgV3MeaningClosureMismatch.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // Signed bytes that differ from the proved bytes MUST fail closed.
        let mut swapped = honest.clone();
        swapped[0] = 0xcc;
        let swapped_npkg = build_pkg(&swapped, &fixture.proof_for(&honest).nld1);
        let swapped_sig = sign_pkg(&swapped_npkg, 2);
        assert_eq!(
            admit(&swapped_npkg, &desc, Some(&swapped_sig), &mut vout),
            AbiStatus::NpkgV3CodeBindingMismatch.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // P1 regression: (NULL, non-zero len) MUST reject with NullArg (never silent keyless fallback!)
        assert_eq!(
            unsafe {
                noble_stdlib_admit_npkg_v3(
                    npkg.as_ptr(),
                    npkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    &desc,
                    1,
                    core::ptr::null(),
                    prod_pk.len(),
                    core::ptr::null(),
                    v3_sig.len(),
                    &mut vout,
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // (non-NULL, 0 len) MUST reject with InvalidArg!
        assert_eq!(
            unsafe {
                noble_stdlib_admit_npkg_v3(
                    npkg.as_ptr(),
                    npkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    &desc,
                    1,
                    prod_pk.as_ptr(),
                    0,
                    v3_sig.as_ptr(),
                    v3_sig.len(),
                    &mut vout,
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // Half-supplied pair (pubkey provided, sig NULL+0) MUST reject with NullArg!
        assert_eq!(
            unsafe {
                noble_stdlib_admit_npkg_v3(
                    npkg.as_ptr(),
                    npkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    &desc,
                    1,
                    prod_pk.as_ptr(),
                    prod_pk.len(),
                    core::ptr::null(),
                    0,
                    &mut vout,
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // Keyless mode (BOTH ptrs NULL AND BOTH lens == 0) authenticates nothing (audit H1).
        assert_eq!(
            admit(&npkg, &desc, None, &mut vout),
            AbiStatus::NpkgV3Unauthenticated.as_i32()
        );
        assert_eq!(vout.admitted, 0);
    }

    #[test]
    fn minimal_admit_lms_and_hss_reject_nonzero_keyless_pin_pointers_r2_p2_6() {
        use noble_verify_abi::{
            noble_verify_abi_admit_npkg_v3_minimal, NobleMinimalAdmitOut,
            NOBLE_MINIMAL_AUTH_HSS_L2_V3, NOBLE_MINIMAL_AUTH_LMS_V3,
        };
        let dummy_npkg = [0x4eu8; 64];
        let dummy_base = [0x4eu8; 64];
        let dummy_pk = [0x11u8; 56];
        let dummy_sig = [0x22u8; 64];
        let pin = [0xabu8; 32];

        for mode in [NOBLE_MINIMAL_AUTH_LMS_V3, NOBLE_MINIMAL_AUTH_HSS_L2_V3] {
            for (spec_ptr, exec_ptr, art_ptr) in [
                (pin.as_ptr(), core::ptr::null(), core::ptr::null()),
                (core::ptr::null(), pin.as_ptr(), core::ptr::null()),
                (core::ptr::null(), core::ptr::null(), pin.as_ptr()),
                (pin.as_ptr(), pin.as_ptr(), pin.as_ptr()),
            ] {
                let mut out = NobleMinimalAdmitOut::zeroed();
                let rc = unsafe {
                    noble_verify_abi_admit_npkg_v3_minimal(
                        dummy_npkg.as_ptr(),
                        dummy_npkg.len(),
                        dummy_base.as_ptr(),
                        dummy_base.len(),
                        mode,
                        spec_ptr,
                        exec_ptr,
                        art_ptr,
                        dummy_pk.as_ptr(),
                        dummy_pk.len(),
                        dummy_sig.as_ptr(),
                        dummy_sig.len(),
                        core::ptr::null(),
                        0,
                        &mut out,
                    )
                };
                assert_eq!(
                    rc,
                    AbiStatus::InvalidArg.as_i32(),
                    "mode {mode} must reject non-NULL keyless pin pointers with InvalidArg"
                );
                assert_eq!(out.admitted, 0);
            }
        }
    }

    /// Render a statement AST in the `stmt_json_parser` format.
    fn stmt_to_json(ast: &noble_verify_core::option_b_dag::OptionBNoStdExprAst) -> String {
        use noble_verify_core::option_b_dag::OptionBNoStdExprAst as A;
        match ast {
            A::BVar(i) => format!(r#"{{"kind":"bvar","idx":{i}}}"#),
            A::Sort(l) => format!(r#"{{"kind":"sort","level":{l}}}"#),
            A::Const(n) | A::ConstLevels(n, _) => format!(r#"{{"kind":"const","name":"{n}"}}"#),
            A::App(f, a) => format!(
                r#"{{"kind":"app","fn":{},"arg":{}}}"#,
                stmt_to_json(f),
                stmt_to_json(a)
            ),
            A::Lam { ty, body } => format!(
                r#"{{"kind":"lam","ty":{},"body":{}}}"#,
                stmt_to_json(ty),
                stmt_to_json(body)
            ),
            A::ForallE { ty, body } => format!(
                r#"{{"kind":"forall","ty":{},"body":{}}}"#,
                stmt_to_json(ty),
                stmt_to_json(body)
            ),
            A::LetE { ty, val, body } => format!(
                r#"{{"kind":"let","ty":{},"val":{},"body":{}}}"#,
                stmt_to_json(ty),
                stmt_to_json(val),
                stmt_to_json(body)
            ),
            A::Proj { type_name, idx, struct_expr } => format!(
                r#"{{"kind":"proj","type_name":"{type_name}","idx":{idx},"struct_expr":{}}}"#,
                stmt_to_json(struct_expr)
            ),
            A::NatVal(v) => format!(r#"{{"kind":"nat","value":"{v}"}}"#),
            A::StrVal(v) => format!(r#"{{"kind":"str","value":"{v}"}}"#),
        }
    }

}
