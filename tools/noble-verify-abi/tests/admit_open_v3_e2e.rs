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

use std::path::PathBuf;
use std::process::Command;
use std::ptr;

use noble_code_bind_fixture::CodeBindFixture;
use noble_pcc_elf_core::blake3_core::{blake3_hash_256, Blake3CoreHasher};
use noble_verify_abi::admit_minimal_bridge::{
    noble_npkg_admitted_call_ro0_v3, noble_npkg_admitted_call_scalar6_v3,
    noble_npkg_admitted_close_v3, noble_npkg_admitted_lookup_v3, noble_npkg_open_admitted_v3,
    noble_npkg_open_integrity_v3, NobleAdmittedHandle, NOBLE_ADMITTED_HANDLE_INVALID,
};
use noble_verify_abi::stdlib_cabi::NobleStdlibExpectedStmtDesc;
use noble_verify_abi::{AbiStatus, NobleNpkgNld1VerifyOut};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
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
            noble_verify_core::ByteListLayout::Blake3ByteArrayRef => 2u32,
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
            spec_id: *blake3::hash(b"admit-open-swap-spec").as_bytes(),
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
            spec_id: *blake3::hash(b"admit-open-ro0-spec").as_bytes(),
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

const NLD1_PAYLOAD_DOMAIN: &str = "noble-lean-delta-export/v1";

fn lower_hex32(d: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in d {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn push_var_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_str(out: &mut Vec<u8>, s: &str) {
    push_var_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

fn find_lean_bin_dir() -> Option<String> {
    if let Some(dir) = std::env::var("NOBLE_LEAN_BIN_DIR")
        .ok()
        .filter(|d| !d.trim().is_empty())
    {
        let p = PathBuf::from(&dir);
        if p.join("lean").is_file() && p.join("leanexport").is_file() {
            return Some(dir);
        }
    }
    std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .find(|dir| dir.join("lean").is_file() && dir.join("leanexport").is_file())
            .map(|dir| dir.to_string_lossy().into_owned())
    })
}

fn export_real_lean435_bytearray_ref_base(bin: &str) -> String {
    let proofs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs")
        .canonicalize()
        .expect("canonicalize verification/gpu-lower/proofs");
    let src_path = proofs_dir.join("NobleByteArrayReflectSem.lean");
    assert!(
        src_path.is_file(),
        "real NobleByteArrayReflectSem.lean missing at {}",
        src_path.display()
    );
    let pid = std::process::id();
    let tag_digest = blake3_hash_256(format!("noble-abi-bref-{pid}").as_bytes());
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble-abi-bref-{pid}-{}",
        &lower_hex32(&tag_digest)[..12]
    ));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let olean_path = tmp_dir.join("NobleByteArrayReflectSem.olean");

    let path_env = format!("{bin}:{}", std::env::var("PATH").unwrap_or_default());
    let c_out = Command::new(format!("{bin}/lean"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp_dir)
        .arg("-R")
        .arg(&proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&src_path)
        .output()
        .expect("run lean 4.35 on NobleByteArrayReflectSem.lean");
    assert!(
        c_out.status.success(),
        "lean 4.35 compile failed:\n{}\n{}",
        String::from_utf8_lossy(&c_out.stdout),
        String::from_utf8_lossy(&c_out.stderr)
    );
    let e_out = Command::new(format!("{bin}/leanexport"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp_dir)
        .arg("NobleByteArrayReflectSem")
        .arg("--")
        .arg("NobleByteArrayReflect.byteArrayRefWireAnchor")
        .arg("NobleByteArrayReflect.byteArrayRefWireAnchor_eq")
        .output()
        .expect("run leanexport 4.35");
    let _ = std::fs::remove_dir_all(&tmp_dir);
    assert!(
        e_out.status.success(),
        "leanexport 4.35 failed:\n{}",
        String::from_utf8_lossy(&e_out.stderr)
    );
    String::from_utf8(e_out.stdout).expect("leanexport UTF-8")
}

fn build_bytearray_ref_delta_nld1(cp: &BaseEnvCheckpoint, len_str: &str, hex_str: &str) -> Vec<u8> {
    let mut body: Vec<u8> = Vec::new();
    let strs = [
        "Eq",                    // 0
        "refl",                  // 1
        "Nat",                   // 2
        "zero",                  // 3
        "NobleByteArrayReflect", // 4
        "ByteArrayRef",          // 5
        "mk",                    // 6
        "NobleReflectAbiTest",   // 7
        "codeSpec",              // 8
        "kernelCodeRef",         // 9
        "kernel_bound",          // 10
        "r",                     // 11
        len_str,                 // 12
        hex_str,                 // 13
    ];
    for s in strs {
        push_str(&mut body, s);
    }

    let name_entries: [(u32, u32); 12] = [
        (0, 0),  // 1: Eq
        (1, 1),  // 2: Eq.refl
        (0, 2),  // 3: Nat
        (3, 3),  // 4: Nat.zero
        (0, 4),  // 5: NobleByteArrayReflect
        (5, 5),  // 6: NobleByteArrayReflect.ByteArrayRef
        (6, 6),  // 7: NobleByteArrayReflect.ByteArrayRef.mk
        (0, 7),  // 8: NobleReflectAbiTest
        (8, 8),  // 9: NobleReflectAbiTest.codeSpec
        (8, 9),  // 10: NobleReflectAbiTest.kernelCodeRef
        (8, 10), // 11: NobleReflectAbiTest.kernel_bound
        (0, 11), // 12: r
    ];
    for (p, si) in name_entries {
        body.push(1u8);
        push_var_u32(&mut body, p);
        push_var_u32(&mut body, si);
    }

    body.push(1u8);
    push_var_u32(&mut body, 0);

    // Exprs 0..27
    body.push(1);
    push_var_u32(&mut body, 0); // 0: Prop
    body.push(0);
    push_var_u32(&mut body, 0); // 1: b0
    body.push(2);
    push_var_u32(&mut body, 6);
    push_var_u32(&mut body, 0); // 2: Const ByteArrayRef []
    body.push(2);
    push_var_u32(&mut body, 7);
    push_var_u32(&mut body, 0); // 3: Const ByteArrayRef.mk []
    body.push(2);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1); // 4: Const Eq [1]
    body.push(2);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 1);
    push_var_u32(&mut body, 1); // 5: Const Eq.refl [1]
    body.push(2);
    push_var_u32(&mut body, 3);
    push_var_u32(&mut body, 0); // 6: Const Nat []
    body.push(2);
    push_var_u32(&mut body, 4);
    push_var_u32(&mut body, 0); // 7: Const Nat.zero []
    body.push(5);
    push_var_u32(&mut body, 12);
    body.push(0);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 0); // 8: ByteArrayRef -> Prop
    body.push(3);
    push_var_u32(&mut body, 4);
    push_var_u32(&mut body, 2); // 9: Eq ByteArrayRef
    body.push(3);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 1); // 10: Eq ByteArrayRef b0
    body.push(3);
    push_var_u32(&mut body, 10);
    push_var_u32(&mut body, 1); // 11: Eq ByteArrayRef b0 b0
    body.push(3);
    push_var_u32(&mut body, 4);
    push_var_u32(&mut body, 6); // 12: Eq Nat
    body.push(3);
    push_var_u32(&mut body, 12);
    push_var_u32(&mut body, 7); // 13: Eq Nat 0
    body.push(3);
    push_var_u32(&mut body, 13);
    push_var_u32(&mut body, 7); // 14: Eq Nat 0 0
    body.push(4);
    push_var_u32(&mut body, 12);
    body.push(0);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 11); // 15: fun (r : ByteArrayRef) => Eq ByteArrayRef r r
    body.push(7);
    push_var_u32(&mut body, 12); // 16: NatLit(len_str)
    body.push(8);
    push_var_u32(&mut body, 13); // 17: StrLit(hex_str)
    body.push(3);
    push_var_u32(&mut body, 3);
    push_var_u32(&mut body, 16); // 18: ByteArrayRef.mk len
    body.push(3);
    push_var_u32(&mut body, 18);
    push_var_u32(&mut body, 17); // 19: ByteArrayRef.mk len hex
    body.push(2);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 0); // 20: Const codeSpec []
    body.push(2);
    push_var_u32(&mut body, 10);
    push_var_u32(&mut body, 0); // 21: Const kernelCodeRef []
    body.push(3);
    push_var_u32(&mut body, 20);
    push_var_u32(&mut body, 21); // 22: codeSpec kernelCodeRef
    body.push(3);
    push_var_u32(&mut body, 5);
    push_var_u32(&mut body, 2); // 23: Eq.refl ByteArrayRef
    body.push(3);
    push_var_u32(&mut body, 23);
    push_var_u32(&mut body, 21); // 24: Eq.refl ByteArrayRef kernelCodeRef
    body.push(3);
    push_var_u32(&mut body, 5);
    push_var_u32(&mut body, 6); // 25: Eq.refl Nat
    body.push(3);
    push_var_u32(&mut body, 25);
    push_var_u32(&mut body, 7); // 26: Eq.refl Nat 0

    // Decl 0: Def NobleReflectAbiTest.codeSpec
    body.push(1);
    push_var_u32(&mut body, 9);
    push_var_u32(&mut body, 0);
    push_var_u32(&mut body, 8);
    push_var_u32(&mut body, 15);
    body.push(1);

    // Decl 1: Def NobleReflectAbiTest.kernelCodeRef
    body.push(1);
    push_var_u32(&mut body, 10);
    push_var_u32(&mut body, 0);
    push_var_u32(&mut body, 2);
    push_var_u32(&mut body, 19);
    body.push(1);

    // Decl 2: Thm NobleReflectAbiTest.kernel_bound
    body.push(2);
    push_var_u32(&mut body, 11);
    push_var_u32(&mut body, 0);
    push_var_u32(&mut body, 22);
    push_var_u32(&mut body, 24);

    let mut wire = Vec::with_capacity(96 + body.len());
    wire.extend_from_slice(b"NLD1");
    wire.extend_from_slice(&1u16.to_le_bytes());
    wire.extend_from_slice(&0u16.to_le_bytes());
    wire.extend_from_slice(&cp.closure_blake3());
    wire.extend_from_slice(&(cp.base_decl_count() as u32).to_le_bytes());
    wire.extend_from_slice(&3u32.to_le_bytes());
    wire.extend_from_slice(&(strs.len() as u32).to_le_bytes());
    wire.extend_from_slice(&(name_entries.len() as u32).to_le_bytes());
    wire.extend_from_slice(&1u32.to_le_bytes());
    wire.extend_from_slice(&27u32.to_le_bytes());
    let mut h = Blake3CoreHasher::new();
    h.update(NLD1_PAYLOAD_DOMAIN.as_bytes());
    h.update_byte(0u8);
    h.update(&wire);
    h.update(&body);
    let payload_digest = h.finalize();
    wire.extend_from_slice(&payload_digest);
    wire.extend_from_slice(&body);
    wire
}

fn build_x86_64_dyn_elf(code: &[u8]) -> Vec<u8> {
    let mut elf = vec![0u8; 0x1000 + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&1u16.to_le_bytes());
    elf[64..68].copy_from_slice(&1u32.to_le_bytes());
    elf[68..72].copy_from_slice(&5u32.to_le_bytes());
    elf[72..80].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[80..88].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[88..96].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[96..104].copy_from_slice(&(code.len() as u64).to_le_bytes());
    elf[104..112].copy_from_slice(&(code.len() as u64).to_le_bytes());
    elf[112..120].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[0x1000..0x1000 + code.len()].copy_from_slice(code);
    elf
}

#[test]
fn open_admitted_v3_bytearray_ref_code_layout_2_live_exec_and_tamper() {
    let Some(bin) = find_lean_bin_dir() else {
        assert!(
            std::env::var("NOBLE_REQUIRE_LEAN").ok().as_deref() != Some("1"),
            "NOBLE_REQUIRE_LEAN=1 set but Lean 4.35 not found"
        );
        eprintln!("SKIP: Lean 4.35 not found in NOBLE_LEAN_BIN_DIR or PATH");
        return;
    };
    let base_ndjson = export_real_lean435_bytearray_ref_base(&bin);
    let lim = KernelCheckLimits::default_nostd();
    let cp = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        64 * 1024 * 1024,
        &lim,
    )
    .expect("checkpoint real Lean 4.35 ByteArrayRef base environment");

    let expected_stmt = OptionBNoStdExprAst::App(
        Box::new(OptionBNoStdExprAst::Const(
            "NobleReflectAbiTest.codeSpec".to_string(),
        )),
        Box::new(OptionBNoStdExprAst::Const(
            "NobleReflectAbiTest.kernelCodeRef".to_string(),
        )),
    );
    let spec_nld1 = build_bytearray_ref_delta_nld1(&cp, "0", &lower_hex32(&[0x19u8; 32]));
    let mc_pin = derive_delta_meaning_closure_blake3(
        &cp,
        &spec_nld1,
        &expected_stmt,
        "NobleReflectAbiTest.kernelCodeRef",
        ByteListLayout::Blake3ByteArrayRef,
        lim,
    )
    .expect("derive ByteArrayRef meaning_closure_blake3");

    // Real 64 KiB and 128 KiB native x86-64 functions:
    //   lea rax, [rdi + rsi] ; 48 8d 04 37
    //   add rax, rdx         ; 48 01 d0
    //   add rax, rcx         ; 48 01 c8
    //   ret                  ; c3
    // followed by INT3 (0xcc) padding.
    let sum4_body: [u8; 11] = [
        0x48, 0x8d, 0x04, 0x37, 0x48, 0x01, 0xd0, 0x48, 0x01, 0xc8, 0xc3,
    ];
    let prod_signer = TestSigner::from_seed([0x71; 16], [0x82; 32]);
    let prod_pk = prod_signer.pubkey_bytes();
    let isa_bytes = b"x86_64-baseline";
    let sym_bytes = b"bref_sum4_fn";
    let stmt_json = stmt_ast_to_json(&expected_stmt).into_bytes();
    let code_def_bytes = b"NobleReflectAbiTest.kernelCodeRef";
    let desc = NobleStdlibExpectedStmtDesc {
        isa_ptr: isa_bytes.as_ptr(),
        isa_len: isa_bytes.len(),
        symbol_ptr: sym_bytes.as_ptr(),
        symbol_len: sym_bytes.len(),
        stmt_json_ptr: stmt_json.as_ptr(),
        stmt_json_len: stmt_json.len(),
        code_def_ptr: code_def_bytes.as_ptr(),
        code_def_len: code_def_bytes.len(),
        code_layout: 2, // ByteListLayout::Blake3ByteArrayRef
        reserved0: 0,
        meaning_closure_blake3_32: mc_pin.as_ptr(),
    };

    for (size_idx, &code_size) in [65_536usize, 131_072usize].iter().enumerate() {
        let mut x86_code = vec![0xccu8; code_size];
        x86_code[..sum4_body.len()].copy_from_slice(&sum4_body);

        let code_digest = blake3_hash_256(&x86_code);
        let code_hex = lower_hex32(&code_digest);
        let nld1 = build_bytearray_ref_delta_nld1(&cp, &code_size.to_string(), &code_hex);
        let elf = build_x86_64_dyn_elf(&x86_code);

        let pkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: *blake3::hash(b"abi-bref-spec").as_bytes(),
            contract_id: *blake3::hash(b"abi-bref-contract").as_bytes(),
            abi_id: *blake3::hash(b"abi-bref-abi").as_bytes(),
            metadata_bytes: br#"{"schema":"abi-bref-code-layout-2/v1","symbol_abis":{"bref_sum4_fn":{"abi":"scalar6"}}}"#,
            witness_bytes: &[],
            approval_bytes: &[],
            payload_bytes: &elf,
            exec_text_bytes: &x86_code,
            symbols: &[NpkgV3BuildSymbol {
                name: "bref_sum4_fn",
                isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
                exec_offset: 0,
                size_bytes: x86_code.len() as u32,
                stack_bound_bytes: 0,
                spec_id: *blake3::hash(b"abi-bref-spec").as_bytes(),
                target_root: "NobleReflectAbiTest.kernel_bound",
                nld1_bytes: &nld1,
            }],
        })
        .expect("build ByteArrayRef .npkg v3");

        let st = verify_npkg_v3_structural_bytes(&pkg).expect("structural view");
        let prod_sig = prod_signer.sign_bytes(
            (size_idx as u32) * 2,
            [(0x91 + size_idx) as u8; 32],
            &st.canonical_lms_signing_message_v3(),
        );

        // 0. FullIsaAdmit C-ABI (`noble_npkg_open_admitted_v3`) MUST refuse `code_layout = 2`
        //    fail-closed with `NpkgV3IntegrityOnlyNotIsaRefinement` (`-140`)!
        let mut rejected_handle: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
        let mut rejected_summary = NobleNpkgNld1VerifyOut::zeroed();
        let isa_rc = unsafe {
            noble_npkg_open_admitted_v3(
                pkg.as_ptr(),
                pkg.len(),
                base_ndjson.as_bytes().as_ptr(),
                base_ndjson.len(),
                &desc,
                1,
                prod_pk.as_ptr(),
                prod_pk.len(),
                prod_sig.as_ptr(),
                prod_sig.len(),
                &mut rejected_handle,
                &mut rejected_summary,
            )
        };
        assert_eq!(
            isa_rc,
            AbiStatus::NpkgV3IntegrityOnlyNotIsaRefinement.as_i32(),
            "FullIsaAdmit noble_npkg_open_admitted_v3 MUST reject code_layout=2 ({code_size}B)"
        );
        assert_eq!(rejected_handle, NOBLE_ADMITTED_HANDLE_INVALID);
        assert_eq!(rejected_summary.admitted, 0);

        // 1. Integrity-only C-ABI (`noble_npkg_open_integrity_v3`) MUST admit `code_layout = 2`
        //    in exact 148 CIC steps for both 64 KiB and 128 KiB payloads!
        let mut handle: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
        let mut summary = NobleNpkgNld1VerifyOut::zeroed();
        let rc = unsafe {
            noble_npkg_open_integrity_v3(
                pkg.as_ptr(),
                pkg.len(),
                base_ndjson.as_bytes().as_ptr(),
                base_ndjson.len(),
                &desc,
                1,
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
            "C-ABI noble_npkg_open_integrity_v3 with code_layout=2 MUST admit ({code_size}B)"
        );
        assert_ne!(handle, NOBLE_ADMITTED_HANDLE_INVALID);
        assert_eq!(summary.admitted, 1);
        assert_eq!(summary.npkg_version, 3);
        assert_eq!(summary.sym_count, 1);
        assert_eq!(summary.exec_text_len, code_size as u64);
        assert_eq!(
            summary.steps_used, 148,
            "C-ABI code_layout=2 ByteArrayRef admission MUST take exact 148 CIC steps"
        );

        // 2. Lookup & live native x86-64 invocation of admitted 64 KiB / 128 KiB symbol!
        let mut off = 999usize;
        let mut sz = 0usize;
        let mut stack_bound = 999u32;
        assert_eq!(
            unsafe {
                noble_npkg_admitted_lookup_v3(
                    handle,
                    sym_bytes.as_ptr(),
                    sym_bytes.len(),
                    &mut off,
                    &mut sz,
                    &mut stack_bound,
                )
            },
            AbiStatus::Ok.as_i32()
        );
        assert_eq!(off, 0);
        assert_eq!(sz, code_size);
        assert_eq!(stack_bound, 0);

        let mut ret_val: i64 = -1;
        assert_eq!(
            unsafe {
                noble_npkg_admitted_call_scalar6_v3(
                    handle,
                    sym_bytes.as_ptr(),
                    sym_bytes.len(),
                    10,
                    20,
                    30,
                    40,
                    0,
                    0,
                    &mut ret_val,
                )
            },
            AbiStatus::Ok.as_i32()
        );
        assert_eq!(ret_val, 100);

        assert_eq!(
            unsafe {
                noble_npkg_admitted_call_scalar6_v3(
                    handle,
                    sym_bytes.as_ptr(),
                    sym_bytes.len(),
                    1_000,
                    -250,
                    77,
                    173,
                    0,
                    0,
                    &mut ret_val,
                )
            },
            AbiStatus::Ok.as_i32()
        );
        assert_eq!(ret_val, 1_000);

        assert_eq!(
            unsafe { noble_npkg_admitted_close_v3(handle) },
            AbiStatus::Ok.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_npkg_admitted_call_scalar6_v3(
                    handle,
                    sym_bytes.as_ptr(),
                    sym_bytes.len(),
                    1,
                    2,
                    3,
                    4,
                    0,
                    0,
                    &mut ret_val,
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );

        // 3. Fail-closed 1-bit tamper in `.text` (re-packed & re-signed with honest NLD1)
        //    MUST fail with NpkgV3CodeBindingMismatch!
        let mut tampered_code = x86_code.clone();
        tampered_code[code_size / 2] ^= 0x01;
        let tampered_elf = build_x86_64_dyn_elf(&tampered_code);
        let tampered_pkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: *blake3::hash(b"abi-bref-spec").as_bytes(),
            contract_id: *blake3::hash(b"abi-bref-contract").as_bytes(),
            abi_id: *blake3::hash(b"abi-bref-abi").as_bytes(),
            metadata_bytes: br#"{"schema":"abi-bref-code-layout-2/v1","symbol_abis":{"bref_sum4_fn":{"abi":"scalar6"}}}"#,
            witness_bytes: &[],
            approval_bytes: &[],
            payload_bytes: &tampered_elf,
            exec_text_bytes: &tampered_code,
            symbols: &[NpkgV3BuildSymbol {
                name: "bref_sum4_fn",
                isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
                exec_offset: 0,
                size_bytes: tampered_code.len() as u32,
                stack_bound_bytes: 0,
                spec_id: *blake3::hash(b"abi-bref-spec").as_bytes(),
                target_root: "NobleReflectAbiTest.kernel_bound",
                nld1_bytes: &nld1,
            }],
        })
        .expect("build tampered ByteArrayRef .npkg v3");
        let t_st = verify_npkg_v3_structural_bytes(&tampered_pkg).expect("tampered structural");
        let t_sig = prod_signer.sign_bytes(
            (size_idx as u32) * 2 + 1,
            [(0x95 + size_idx) as u8; 32],
            &t_st.canonical_lms_signing_message_v3(),
        );
        let mut h_tamper: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
        let mut s_tamper = NobleNpkgNld1VerifyOut::zeroed();
        assert_eq!(
            unsafe {
                noble_npkg_open_integrity_v3(
                    tampered_pkg.as_ptr(),
                    tampered_pkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    &desc,
                    1,
                    prod_pk.as_ptr(),
                    prod_pk.len(),
                    t_sig.as_ptr(),
                    t_sig.len(),
                    &mut h_tamper,
                    &mut s_tamper,
                )
            },
            AbiStatus::NpkgV3CodeBindingMismatch.as_i32()
        );
        assert_eq!(h_tamper, NOBLE_ADMITTED_HANDLE_INVALID);
        assert_eq!(s_tamper.admitted, 0);

        // 4. Fail-closed raw 1-bit tamper in admitted container `.text`!
        let mut raw_tampered = pkg.clone();
        raw_tampered[st.exec_text_off() as usize + 128] ^= 0x04;
        let mut h_raw: NobleAdmittedHandle = NOBLE_ADMITTED_HANDLE_INVALID;
        let raw_rc = unsafe {
            noble_npkg_open_integrity_v3(
                raw_tampered.as_ptr(),
                raw_tampered.len(),
                base_ndjson.as_bytes().as_ptr(),
                base_ndjson.len(),
                &desc,
                1,
                prod_pk.as_ptr(),
                prod_pk.len(),
                prod_sig.as_ptr(),
                prod_sig.len(),
                &mut h_raw,
                ptr::null_mut(),
            )
        };
        assert_ne!(raw_rc, AbiStatus::Ok.as_i32());
        assert_eq!(h_raw, NOBLE_ADMITTED_HANDLE_INVALID);
    }
}
