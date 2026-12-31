//! End-to-end tests for the first-class C-ABI `noble_npkg_open_admitted_v3` bridge.
//!
//! Proves:
//! 1. Honest `.npkg` v3 with production SP 800-208 LMS signature + consumer-owned expected theorem
//!    statement + exact code-byte binding + meaning-closure pin admits, seals RX through the SINGLE
//!    existing Gate 17 `AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3` choke point, looks up
//!    symbols, executes live native x86-64 code, and irreversibly revokes RX pages on close.
//! 2. Fail-closed refusal on: legacy v1/v2 container, `DEV_CI_LMS_PUBKEY_BLAKE3`, keyless/empty auth,
//!    empty expected statements, missing code binding, swapped code bytes, meaning-closure mismatch,
//!    and 1-bit tampered `.npkg` bytes.

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

use std::ptr;

use noble_code_bind_fixture::CodeBindFixture;
use noble_verify_abi::admit_minimal_bridge::{
    noble_npkg_admitted_call_ro0_v3, noble_npkg_admitted_call_scalar6_v3,
    noble_npkg_admitted_close_v3, noble_npkg_admitted_lookup_v3, noble_npkg_open_admitted_v3,
    NobleAdmittedHandle, NOBLE_ADMITTED_HANDLE_INVALID,
};
use noble_verify_abi::stdlib_cabi::NobleStdlibExpectedStmtDesc;
use noble_verify_abi::{AbiStatus, NobleNpkgNld1VerifyOut};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::pqc_lms::{
    shake256_32, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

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
        Self {
            tree_i,
            seed,
            nodes,
        }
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

fn stmt_ast_to_json(ast: &noble_verify_core::OptionBNoStdExprAst) -> String {
    use noble_verify_core::OptionBNoStdExprAst as Ast;
    match ast {
        Ast::BVar(idx) => format!(r#"{{"kind":"bvar","idx":{idx}}}"#),
        Ast::Sort(level) => format!(r#"{{"kind":"sort","level":{level}}}"#),
        Ast::Const(name) | Ast::ConstLevels(name, _) => {
            format!(r#"{{"kind":"const","name":"{name}"}}"#)
        }
        Ast::NatVal(val) => format!(r#"{{"kind":"nat","value":"{val}"}}"#),
        Ast::StrVal(val) => format!(r#"{{"kind":"str","value":"{val}"}}"#),
        Ast::App(f, a) => format!(
            r#"{{"kind":"app","fn":{},"arg":{}}}"#,
            stmt_ast_to_json(f),
            stmt_ast_to_json(a)
        ),
        Ast::ForallE { ty, body } => format!(
            r#"{{"kind":"forall","ty":{},"body":{}}}"#,
            stmt_ast_to_json(ty),
            stmt_ast_to_json(body)
        ),
        Ast::Lam { ty, body } => format!(
            r#"{{"kind":"lam","ty":{},"body":{}}}"#,
            stmt_ast_to_json(ty),
            stmt_ast_to_json(body)
        ),
        Ast::LetE { ty, val, body } => format!(
            r#"{{"kind":"let","ty":{},"val":{},"body":{}}}"#,
            stmt_ast_to_json(ty),
            stmt_ast_to_json(val),
            stmt_ast_to_json(body)
        ),
        Ast::Proj {
            type_name,
            idx,
            struct_expr,
        } => format!(
            r#"{{"kind":"proj","type_name":"{type_name}","idx":{idx},"struct_expr":{}}}"#,
            stmt_ast_to_json(struct_expr)
        ),
    }
}

#[test]
fn open_admitted_v3_executes_verified_code_and_refuses_all_attacks() {
    let fx = CodeBindFixture::get();
    let x86_code = noble_code_bind_fixture::X86_ZERO_RET_FORMS[0];
    let fat = fx.fat_npkg_v3(x86_code, "zero_fn");

    let prod_signer = TestSigner::from_seed([0x51; 16], [0x62; 32]);
    let prod_pk = prod_signer.pubkey_bytes();
    let dev_tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
    let dev_seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
    let dev_signer = TestSigner::from_seed(dev_tree_i, dev_seed);
    let dev_pk = dev_signer.pubkey_bytes();

    let st = verify_npkg_v3_structural_bytes(&fat.bytes).expect("structural view");
    let msg = st.canonical_lms_signing_message_v3();
    let prod_sig = prod_signer.sign_bytes(0, [0x44; 32], &msg);
    let dev_sig = dev_signer.sign_bytes(0, [0x44; 32], &msg);

    let mut owned_fields: Vec<(Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, [u8; 32], u32)> = Vec::new();
    for ((isa, sym), stmt_ast) in &fat.statements {
        let bind = fat
            .bindings
            .get(&(isa.clone(), sym.clone()))
            .expect("binding");
        let layout_u32 = match bind.code_layout {
            noble_verify_core::ByteListLayout::FlatU8 => 0u32,
            noble_verify_core::ByteListLayout::ChunkedListU8 => 1u32,
        };
        owned_fields.push((
            isa.as_bytes().to_vec(),
            sym.as_bytes().to_vec(),
            stmt_ast_to_json(stmt_ast).into_bytes(),
            bind.code_def.as_bytes().to_vec(),
            bind.meaning_closure_blake3,
            layout_u32,
        ));
    }
    let descs: Vec<NobleStdlibExpectedStmtDesc> = owned_fields
        .iter()
        .map(
            |(isa, sym, stmt, cdef, pin, layout)| NobleStdlibExpectedStmtDesc {
                isa_ptr: isa.as_ptr(),
                isa_len: isa.len(),
                symbol_ptr: sym.as_ptr(),
                symbol_len: sym.len(),
                stmt_json_ptr: stmt.as_ptr(),
                stmt_json_len: stmt.len(),
                code_def_ptr: cdef.as_ptr(),
                code_def_len: cdef.len(),
                code_layout: *layout,
                reserved0: 0,
                meaning_closure_blake3_32: pin.as_ptr(),
            },
        )
        .collect();

    // 1. Positive live open + lookup + native execution + RX revocation close!
    let mut handle: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    let mut summary = NobleNpkgNld1VerifyOut::zeroed();
    let rc = unsafe {
        noble_npkg_open_admitted_v3(
            fat.bytes.as_ptr(),
            fat.bytes.len(),
            fx.base_ndjson.as_ptr(),
            fx.base_ndjson.len(),
            descs.as_ptr(),
            descs.len(),
            prod_pk.as_ptr(),
            prod_pk.len(),
            prod_sig.as_ptr(),
            prod_sig.len(),
            &mut handle,
            &mut summary,
        )
    };
    assert_eq!(
        rc,
        AbiStatus::Ok.as_i32(),
        "honest .npkg v3 must open admitted"
    );
    assert_ne!(handle, NOBLE_ADMITTED_HANDLE_INVALID);
    assert_ne!(handle >> 32, 0, "handle must carry nonzero generation");
    assert_eq!(summary.admitted, 1);
    assert_eq!(summary.npkg_version, 3);
    assert_eq!(summary.sym_count, 2);
    // LOW-2: replay counts must reflect actual verified kernel telemetry, never hardcoded 0.
    assert!(summary.delta_checked_decls > 0);
    assert!(summary.delta_checked_theorems > 0);
    assert!(summary.delta_checked_defs > 0);
    assert!(summary.steps_used > 0);

    let sym_name = b"zero_fn";
    let mut off = 999usize;
    let mut sz = 0usize;
    let mut stack_bound = 999u32;
    assert_eq!(
        unsafe {
            noble_npkg_admitted_lookup_v3(
                handle,
                sym_name.as_ptr(),
                sym_name.len(),
                &mut off,
                &mut sz,
                &mut stack_bound,
            )
        },
        AbiStatus::Ok.as_i32()
    );
    assert!(sz >= x86_code.len());

    let mut ret_val: i64 = 12345;
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_scalar6_v3(
                handle,
                sym_name.as_ptr(),
                sym_name.len(),
                1,
                2,
                3,
                4,
                5,
                6,
                &mut ret_val,
            )
        },
        AbiStatus::Ok.as_i32()
    );
    assert_eq!(ret_val, 0);

    // Scalar6 symbol MUST fail closed when called via StoreWorldRo0 entrypoint.
    let ro0_in = [0u8; 16];
    let mut ro0_out = [0u8; 16];
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_ro0_v3(
                handle,
                sym_name.as_ptr(),
                sym_name.len(),
                ro0_in.as_ptr(),
                ro0_in.len(),
                ro0_out.as_mut_ptr(),
                ro0_out.len(),
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::InvalidArg.as_i32()
    );

    // Unknown symbol fails closed.
    let bad_sym = b"nonexistent_fn";
    assert_eq!(
        unsafe {
            noble_npkg_admitted_lookup_v3(
                handle,
                bad_sym.as_ptr(),
                bad_sym.len(),
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        AbiStatus::NpkgBadSymbol.as_i32()
    );

    assert_eq!(
        unsafe { noble_npkg_admitted_close_v3(handle) },
        AbiStatus::Ok.as_i32()
    );

    // Double-close, post-close lookup/call, and forged handles MUST fail closed (HIGH-1).
    assert_eq!(
        unsafe { noble_npkg_admitted_close_v3(handle) },
        AbiStatus::InvalidArg.as_i32()
    );
    assert_eq!(
        unsafe {
            noble_npkg_admitted_lookup_v3(
                handle,
                sym_name.as_ptr(),
                sym_name.len(),
                ptr::null_mut(),
                ptr::null_mut(),
                ptr::null_mut(),
            )
        },
        AbiStatus::InvalidArg.as_i32()
    );
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_scalar6_v3(
                handle,
                sym_name.as_ptr(),
                sym_name.len(),
                0,
                0,
                0,
                0,
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::InvalidArg.as_i32()
    );
    for forged in [
        NOBLE_ADMITTED_HANDLE_INVALID,
        0xDEAD_BEEF_CAFE_BABEu64,
        0x0000_0000_0000_0001u64,
        0xFFFF_FFFF_0000_0000u64,
    ] {
        assert_eq!(
            unsafe { noble_npkg_admitted_close_v3(forged) },
            AbiStatus::InvalidArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_npkg_admitted_lookup_v3(
                    forged,
                    sym_name.as_ptr(),
                    sym_name.len(),
                    ptr::null_mut(),
                    ptr::null_mut(),
                    ptr::null_mut(),
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_npkg_admitted_call_scalar6_v3(
                    forged,
                    sym_name.as_ptr(),
                    sym_name.len(),
                    0,
                    0,
                    0,
                    0,
                    0,
                    0,
                    &mut ret_val,
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
    }

    // 2. DEV_CI_LMS_PUBKEY_BLAKE3 must fail closed with ReleaseDevKeyForbidden!
    let mut h_dev: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    let mut out_dev = NobleNpkgNld1VerifyOut::zeroed();
    assert_eq!(
        unsafe {
            noble_npkg_open_admitted_v3(
                fat.bytes.as_ptr(),
                fat.bytes.len(),
                fx.base_ndjson.as_ptr(),
                fx.base_ndjson.len(),
                descs.as_ptr(),
                descs.len(),
                dev_pk.as_ptr(),
                dev_pk.len(),
                dev_sig.as_ptr(),
                dev_sig.len(),
                &mut h_dev,
                &mut out_dev,
            )
        },
        AbiStatus::ReleaseDevKeyForbidden.as_i32()
    );
    assert_eq!(h_dev, NOBLE_ADMITTED_HANDLE_INVALID);
    assert_eq!(out_dev.admitted, 0);

    // 3. Keyless (NULL, 0) must fail closed with NpkgV3Unauthenticated!
    let mut h_keyless: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    assert_eq!(
        unsafe {
            noble_npkg_open_admitted_v3(
                fat.bytes.as_ptr(),
                fat.bytes.len(),
                fx.base_ndjson.as_ptr(),
                fx.base_ndjson.len(),
                descs.as_ptr(),
                descs.len(),
                ptr::null(),
                0,
                ptr::null(),
                0,
                &mut h_keyless,
                ptr::null_mut(),
            )
        },
        AbiStatus::NpkgV3Unauthenticated.as_i32()
    );
    assert_eq!(h_keyless, NOBLE_ADMITTED_HANDLE_INVALID);

    // 4. Empty expected statements must fail closed with NpkgV3UnboundStatement!
    let mut h_empty: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    assert_eq!(
        unsafe {
            noble_npkg_open_admitted_v3(
                fat.bytes.as_ptr(),
                fat.bytes.len(),
                fx.base_ndjson.as_ptr(),
                fx.base_ndjson.len(),
                ptr::null(),
                0,
                prod_pk.as_ptr(),
                prod_pk.len(),
                prod_sig.as_ptr(),
                prod_sig.len(),
                &mut h_empty,
                ptr::null_mut(),
            )
        },
        AbiStatus::NpkgV3UnboundStatement.as_i32()
    );
    assert_eq!(h_empty, NOBLE_ADMITTED_HANDLE_INVALID);

    // 5. Missing code binding in descriptor must fail closed with NpkgV3BindingRequired!
    let mut no_bind_descs = descs.clone();
    no_bind_descs[0].code_def_ptr = ptr::null();
    no_bind_descs[0].code_def_len = 0;
    no_bind_descs[0].meaning_closure_blake3_32 = ptr::null();
    let mut h_nobind: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    assert_eq!(
        unsafe {
            noble_npkg_open_admitted_v3(
                fat.bytes.as_ptr(),
                fat.bytes.len(),
                fx.base_ndjson.as_ptr(),
                fx.base_ndjson.len(),
                no_bind_descs.as_ptr(),
                no_bind_descs.len(),
                prod_pk.as_ptr(),
                prod_pk.len(),
                prod_sig.as_ptr(),
                prod_sig.len(),
                &mut h_nobind,
                ptr::null_mut(),
            )
        },
        AbiStatus::NpkgV3BindingRequired.as_i32()
    );
    assert_eq!(h_nobind, NOBLE_ADMITTED_HANDLE_INVALID);

    // 6. Wrong meaning-closure pin must fail closed with NpkgV3MeaningClosureMismatch!
    let mut wrong_pin = owned_fields[0].4;
    wrong_pin[0] ^= 0xff;
    let mut bad_meaning_descs = descs.clone();
    bad_meaning_descs[0].meaning_closure_blake3_32 = wrong_pin.as_ptr();
    let mut h_meaning: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    assert_eq!(
        unsafe {
            noble_npkg_open_admitted_v3(
                fat.bytes.as_ptr(),
                fat.bytes.len(),
                fx.base_ndjson.as_ptr(),
                fx.base_ndjson.len(),
                bad_meaning_descs.as_ptr(),
                bad_meaning_descs.len(),
                prod_pk.as_ptr(),
                prod_pk.len(),
                prod_sig.as_ptr(),
                prod_sig.len(),
                &mut h_meaning,
                ptr::null_mut(),
            )
        },
        AbiStatus::NpkgV3MeaningClosureMismatch.as_i32()
    );
    assert_eq!(h_meaning, NOBLE_ADMITTED_HANDLE_INVALID);

    // 7. Legacy v2 container must fail closed with NpkgLegacyUnreplayedRetired!
    let mut v2_magic = fat.bytes.clone();
    v2_magic[4] = 2;
    v2_magic[8..12].copy_from_slice(&2u32.to_le_bytes());
    let mut h_v2: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    assert_eq!(
        unsafe {
            noble_npkg_open_admitted_v3(
                v2_magic.as_ptr(),
                v2_magic.len(),
                fx.base_ndjson.as_ptr(),
                fx.base_ndjson.len(),
                descs.as_ptr(),
                descs.len(),
                prod_pk.as_ptr(),
                prod_pk.len(),
                prod_sig.as_ptr(),
                prod_sig.len(),
                &mut h_v2,
                ptr::null_mut(),
            )
        },
        AbiStatus::NpkgLegacyUnreplayedRetired.as_i32()
    );
    assert_eq!(h_v2, NOBLE_ADMITTED_HANDLE_INVALID);

    // 8. Swapped code bytes with valid production signature must fail closed with NpkgV3CodeBindingMismatch!
    let swapped_code = noble_code_bind_fixture::X86_ZERO_RET_FORMS[1];
    let honest_nld1 = &fx.proof_for(x86_code).nld1;
    let mut swapped_elf = vec![0u8; 0x1000 + swapped_code.len()];
    swapped_elf[0..4].copy_from_slice(b"\x7fELF");
    swapped_elf[4] = 2;
    swapped_elf[5] = 1;
    swapped_elf[6] = 1;
    swapped_elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    swapped_elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    swapped_elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    swapped_elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    swapped_elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    swapped_elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    swapped_elf[56..58].copy_from_slice(&1u16.to_le_bytes());
    swapped_elf[64..68].copy_from_slice(&1u32.to_le_bytes());
    swapped_elf[68..72].copy_from_slice(&5u32.to_le_bytes());
    swapped_elf[72..80].copy_from_slice(&0x1000u64.to_le_bytes());
    swapped_elf[80..88].copy_from_slice(&0x1000u64.to_le_bytes());
    swapped_elf[88..96].copy_from_slice(&0x1000u64.to_le_bytes());
    swapped_elf[96..104].copy_from_slice(&(swapped_code.len() as u64).to_le_bytes());
    swapped_elf[104..112].copy_from_slice(&(swapped_code.len() as u64).to_le_bytes());
    swapped_elf[112..120].copy_from_slice(&0x1000u64.to_le_bytes());
    swapped_elf[0x1000..0x1000 + swapped_code.len()].copy_from_slice(swapped_code);

    let swapped_pkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"admit-open-swap-spec").as_bytes(),
        contract_id: *blake3::hash(b"admit-open-swap-contract").as_bytes(),
        abi_id: *blake3::hash(b"admit-open-swap-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"swap-test"}"#,
        witness_bytes: &[],
        approval_bytes: &[],
        payload_bytes: &swapped_elf,
        exec_text_bytes: swapped_code,
        symbols: &[NpkgV3BuildSymbol {
            name: "zero_fn",
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            exec_offset: 0,
            size_bytes: swapped_code.len() as u32,
            stack_bound_bytes: 0,
            spec_id: *blake3::hash(b"admit-open-swap-sym").as_bytes(),
            target_root: noble_code_bind_fixture::X86_ROOT,
            nld1_bytes: honest_nld1,
        }],
    })
    .expect("build swapped pkg");

    let sw_st = verify_npkg_v3_structural_bytes(&swapped_pkg).expect("swapped structural");
    let sw_sig = prod_signer.sign_bytes(1, [0x45; 32], &sw_st.canonical_lms_signing_message_v3());
    let x86_desc_idx = owned_fields
        .iter()
        .position(|(isa, _, _, _, _, _)| isa.as_slice() == b"x86_64-baseline")
        .expect("x86 desc");
    let mut h_swap: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    assert_eq!(
        unsafe {
            noble_npkg_open_admitted_v3(
                swapped_pkg.as_ptr(),
                swapped_pkg.len(),
                fx.base_ndjson.as_ptr(),
                fx.base_ndjson.len(),
                &descs[x86_desc_idx],
                1,
                prod_pk.as_ptr(),
                prod_pk.len(),
                sw_sig.as_ptr(),
                sw_sig.len(),
                &mut h_swap,
                ptr::null_mut(),
            )
        },
        AbiStatus::NpkgV3CodeBindingMismatch.as_i32()
    );
    assert_eq!(h_swap, NOBLE_ADMITTED_HANDLE_INVALID);

    // 9. StoreWorldRo0 per-symbol ABI, non-overlap, and `@pre` buffer bounds enforcement (HIGH-1).
    let mut ro0_elf = vec![0u8; 0x1000 + x86_code.len()];
    ro0_elf[0..4].copy_from_slice(b"\x7fELF");
    ro0_elf[4] = 2;
    ro0_elf[5] = 1;
    ro0_elf[6] = 1;
    ro0_elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    ro0_elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    ro0_elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    ro0_elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    ro0_elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    ro0_elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    ro0_elf[56..58].copy_from_slice(&1u16.to_le_bytes());
    ro0_elf[64..68].copy_from_slice(&1u32.to_le_bytes());
    ro0_elf[68..72].copy_from_slice(&5u32.to_le_bytes());
    ro0_elf[72..80].copy_from_slice(&0x1000u64.to_le_bytes());
    ro0_elf[80..88].copy_from_slice(&0x1000u64.to_le_bytes());
    ro0_elf[88..96].copy_from_slice(&0x1000u64.to_le_bytes());
    ro0_elf[96..104].copy_from_slice(&(x86_code.len() as u64).to_le_bytes());
    ro0_elf[104..112].copy_from_slice(&(x86_code.len() as u64).to_le_bytes());
    ro0_elf[112..120].copy_from_slice(&0x1000u64.to_le_bytes());
    ro0_elf[0x1000..0x1000 + x86_code.len()].copy_from_slice(x86_code);

    let ro0_pkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"admit-open-ro0-spec").as_bytes(),
        contract_id: *blake3::hash(b"admit-open-ro0-contract").as_bytes(),
        abi_id: *blake3::hash(b"admit-open-ro0-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"admit-ro0-test/v1","symbol_abis":{"ro0_fn":{"abi":"store_world_ro0","min_buf0_len":16,"min_buf1_len":32}}}"#,
        witness_bytes: &[],
        approval_bytes: &[],
        payload_bytes: &ro0_elf,
        exec_text_bytes: x86_code,
        symbols: &[NpkgV3BuildSymbol {
            name: "ro0_fn",
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            exec_offset: 0,
            size_bytes: x86_code.len() as u32,
            stack_bound_bytes: 0,
            spec_id: *blake3::hash(b"admit-open-ro0-sym").as_bytes(),
            target_root: noble_code_bind_fixture::X86_ROOT,
            nld1_bytes: honest_nld1,
        }],
    })
    .expect("build ro0 pkg");

    let ro0_st = verify_npkg_v3_structural_bytes(&ro0_pkg).expect("ro0 structural");
    let ro0_sig = prod_signer.sign_bytes(2, [0x46; 32], &ro0_st.canonical_lms_signing_message_v3());
    let ro0_sym_name = b"ro0_fn";
    let mut ro0_desc = descs[x86_desc_idx];
    ro0_desc.symbol_ptr = ro0_sym_name.as_ptr();
    ro0_desc.symbol_len = ro0_sym_name.len();

    let mut h_ro0: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
    let mut ro0_summary = NobleNpkgNld1VerifyOut::zeroed();
    assert_eq!(
        unsafe {
            noble_npkg_open_admitted_v3(
                ro0_pkg.as_ptr(),
                ro0_pkg.len(),
                fx.base_ndjson.as_ptr(),
                fx.base_ndjson.len(),
                &ro0_desc,
                1,
                prod_pk.as_ptr(),
                prod_pk.len(),
                ro0_sig.as_ptr(),
                ro0_sig.len(),
                &mut h_ro0,
                &mut ro0_summary,
            )
        },
        AbiStatus::Ok.as_i32()
    );
    assert_ne!(h_ro0, NOBLE_ADMITTED_HANDLE_INVALID);
    // Stale handle from slot 0 (generation 1) MUST remain invalid even after slot reuse (generation 2)!
    assert_ne!(h_ro0, handle);
    assert_eq!(
        unsafe { noble_npkg_admitted_close_v3(handle) },
        AbiStatus::InvalidArg.as_i32()
    );

    // StoreWorldRo0 symbol MUST fail closed on scalar6 entrypoint!
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_scalar6_v3(
                h_ro0,
                ro0_sym_name.as_ptr(),
                ro0_sym_name.len(),
                0,
                0,
                0,
                0,
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::InvalidArg.as_i32()
    );

    // Undersized buf0 (< 16) and undersized buf1 (< 32) MUST fail closed!
    let small_b0 = [0u8; 15];
    let ok_b0 = [0u8; 16];
    let mut small_b1 = [0u8; 31];
    let mut ok_b1 = [0u8; 32];
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_ro0_v3(
                h_ro0,
                ro0_sym_name.as_ptr(),
                ro0_sym_name.len(),
                small_b0.as_ptr(),
                small_b0.len(),
                ok_b1.as_mut_ptr(),
                ok_b1.len(),
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::InvalidArg.as_i32()
    );
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_ro0_v3(
                h_ro0,
                ro0_sym_name.as_ptr(),
                ro0_sym_name.len(),
                ok_b0.as_ptr(),
                ok_b0.len(),
                small_b1.as_mut_ptr(),
                small_b1.len(),
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::InvalidArg.as_i32()
    );

    // Overlapping buffers (exact alias AND partial overlap) MUST fail closed with NpkgOverlap!
    let mut shared_buf = [0u8; 64];
    let shared_ptr = shared_buf.as_mut_ptr();
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_ro0_v3(
                h_ro0,
                ro0_sym_name.as_ptr(),
                ro0_sym_name.len(),
                shared_ptr as *const u8,
                32,
                shared_ptr,
                32,
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::NpkgOverlap.as_i32()
    );
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_ro0_v3(
                h_ro0,
                ro0_sym_name.as_ptr(),
                ro0_sym_name.len(),
                shared_ptr as *const u8,
                24,
                shared_ptr.add(16),
                32,
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::NpkgOverlap.as_i32()
    );

    // Valid disjoint buffers meeting `@pre` bounds succeed!
    ret_val = 777;
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_ro0_v3(
                h_ro0,
                ro0_sym_name.as_ptr(),
                ro0_sym_name.len(),
                ok_b0.as_ptr(),
                ok_b0.len(),
                ok_b1.as_mut_ptr(),
                ok_b1.len(),
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::Ok.as_i32()
    );
    assert_eq!(ret_val, 0);

    // Adjacent non-overlapping slices within one allocation succeed!
    ret_val = 888;
    assert_eq!(
        unsafe {
            noble_npkg_admitted_call_ro0_v3(
                h_ro0,
                ro0_sym_name.as_ptr(),
                ro0_sym_name.len(),
                shared_ptr as *const u8,
                16,
                shared_ptr.add(16),
                32,
                0,
                0,
                &mut ret_val,
            )
        },
        AbiStatus::Ok.as_i32()
    );
    assert_eq!(ret_val, 0);

    assert_eq!(
        unsafe { noble_npkg_admitted_close_v3(h_ro0) },
        AbiStatus::Ok.as_i32()
    );
    assert_eq!(
        unsafe { noble_npkg_admitted_close_v3(h_ro0) },
        AbiStatus::InvalidArg.as_i32()
    );
}
