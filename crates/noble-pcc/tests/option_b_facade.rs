#![forbid(unsafe_code)]
//! Public Option B Certification Façade Integration Tests (`crates/noble-pcc/tests/option_b_facade.rs`).
//!
//! Exercises ONLY the public `noble_pcc::release` façade (`certify_option_b`,
//! `certify_option_b_export`, `ReleaseChecker::certify_option_b`,
//! `ReleaseChecker::certify_option_b_export`, `ReleaseChecker::certify_verified_option_b`,
//! `OptionBCertifyRequest`, `OptionBExportCertifyRequest`, `ReleaseReceipt`,
//! `UntrustedReceipt::revalidate_against`) — zero `pub(crate)` internals!
//!
//! Covers:
//! 1. Fast fail-closed negative controls via public API:
//!    - wrong caller-pinned `&LmsPublicKey` (`E_MANIFEST_SIGNATURE_INVALID`)
//!    - tampered manifest digest / field (`E_MANIFEST_DIGEST_MISMATCH`)
//!    - mismatched manifest `spec_id` / `semantics_closure_blake3` (`E_RELEASE_OPTB_MANIFEST_MISMATCH`)
//!    - forged / malformed NDJSON export (`E_OPTB_*`)
//!    - unpinned base declaration injected into protected `X86_64StoreWorldSem` namespace
//!      (`E_OPTB_UNPINNED_BASE_DECL`)
//! 2. `#[ignore]` live end-to-end `certify_option_b` admission on RFC 8439 ChaCha20
//!    (`NobleRfc8439LoopByteProof.lean`, 4,226 B StoreWorld x86-64 binary):
//!    - real LMS-signed `UntrustedSpecProfileManifest` + caller-pinned `&LmsPublicKey`
//!    - live `bwrap` + `prlimit` + `seccomp` Lean 4.35 elaboration & export
//!    - live `ExportDag` verification against `OptionBPinnedBaseClosure::compiled_in_store_world()`
//!      + triple-kernel replay (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` +
//!        `leanchecker-paranoid --fresh`)
//!    - genuine `ReleaseReceipt` minted via `ReleaseChecker::certify(Subject::OptionBVerifiedExport)`
//!    - JSON round-trip through `UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435_legacy_compat())`
//!      (positive pass + 1-byte tamper negative control)
//!    - live sandbox negative controls rejecting tampered `target_theorem_ast_blake3`
//!      (`E_RELEASE_OPTB_MANIFEST_MISMATCH`) and unpinned `X86_64StoreWorldSem` injection
//!      (`E_OPTB_UNPINNED_BASE_DECL`).

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{
    canonical_spec_manifest_signing_message, encode_hex, shake256_32, LmsPublicKey, LmsSignature,
    LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox, verify_option_b_export, OptionBExpectedDef,
    OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBSandboxPolicy,
    OptionBTargetBinding, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
    OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, HardeningPolicy, SpecProfileIdentityInput,
    UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    certify_option_b_export, certify_option_b_export_from_ssa,
    certify_option_b_from_ssa, ArtifactByteListLayout, BaseOleanCachePolicy, BaseOleanClosure,
    ConsumerStoreWorldSpec, OptionBCertifyRequest, OptionBConsumerSsaCertifyRequest,
    OptionBExportCertifyRequest, OptionBExportConsumerSsaCertifyRequest, OptionBProgBindingMode,
    OptionBStatementAuthority, PinnedToolchain, ReleaseChecker, ReleasePolicy, UntrustedReceipt,
    VerifiedBaseOleanStage, ENV_NOBLE_PCC_BASE_OLEANS_DIR, RELEASE_NANODA_STACK_BYTES,
    RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL,
};
use noble_ssa_ast::{BuiltinCalleeResolver, LoadWidth, ScalarBinOp};
use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, MemRegionClass, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, WritableTableExtent,
};

const OPTB_BINDING_THM_PROG_EQ: &str = "optb_chacha20BlockProg_eq";
const OPTB_BINDING_THM_NONVACUOUS: &str = "optb_chacha20_entry_pre_nonvacuous";
const OPTB_BINDING_THM_VALIDATED_SOUND: &str = "optb_chacha20_sw_pcc_sound_validated";

const CHACHA20_ARTIFACT_BLAKE3_HEX: &str =
    "b04f52c48eb5bddd950d41f669854f601ebfeefd05a395250ad1876480fe8f4c";
const CHACHA20_ARTIFACT_LEN: usize = 4226;
const CHACHA20_MAX_STACK_BYTES: u64 = 1032;

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];
const LMS_TREE_H: usize = 5;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

/// Deterministic test-only NIST SP 800-208 `LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8` signer
/// built solely on public `noble_pcc::pqc_lms` primitives.
struct TestLmsSigner {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsSigner {
    fn derive_ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 1 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
        let mut sum: u16 = 0;
        for &b in q_hash {
            sum += 255 - u16::from(b);
        }
        let mut out = [0u8; LMOTS_P];
        out[0..32].copy_from_slice(q_hash);
        out[32..34].copy_from_slice(&sum.to_be_bytes());
        out
    }

    fn derive_kc(tree_i: &[u8; 16], q_be: &[u8; 4], zs: &[[u8; 32]; LMOTS_P]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + LMOTS_P * 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&LMS_D_PBLC);
        for (idx, z) in zs.iter().enumerate() {
            let start = 22 + idx * 32;
            buf[start..start + 32].copy_from_slice(z);
        }
        shake256_32(&buf)
    }

    fn leaf_hash(tree_i: &[u8; 16], q: u32, kc: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_LEAF);
        buf[22..54].copy_from_slice(kc);
        shake256_32(&buf)
    }

    fn internal_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 16 + 4 + 2 + 32 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&r.to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_INTR);
        buf[22..54].copy_from_slice(left);
        buf[54..86].copy_from_slice(right);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, z_slot) in zs.iter_mut().enumerate() {
                let i_u16 = u16::try_from(i).expect("LMOTS_P fits in u16");
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                *z_slot = tmp;
            }
            let kc = Self::derive_kc(&tree_i, &q_be, &zs);
            let leaf_idx = usize::try_from(LMS_MAX_LEAVES + q).expect("leaf index fits");
            nodes[leaf_idx] = Self::leaf_hash(&tree_i, q, &kc);
        }
        let max_leaves_usize = usize::try_from(LMS_MAX_LEAVES).expect("LMS_MAX_LEAVES fits");
        for r in (1..max_leaves_usize).rev() {
            let r_u32 = u32::try_from(r).expect("tree node index fits");
            nodes[r] = Self::internal_hash(&tree_i, r_u32, &nodes[2 * r], &nodes[2 * r + 1]);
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
        LmsPublicKey::from_bytes(&raw).expect("valid LMS public key")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        assert!(q < LMS_MAX_LEAVES, "LMS leaf index q out of range");
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(16 + 4 + 2 + 32 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = Self::q_with_cksm(&q_hash);

        let mut sig_bytes = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + LMS_TREE_H * 32);
        sig_bytes.extend_from_slice(&q_be);
        sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_bytes.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let i_u16 = u16::try_from(i).expect("LMOTS_P fits in u16");
            let mut tmp = Self::derive_ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            sig_bytes.extend_from_slice(&tmp);
        }
        sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("node_num fits");
        for _ in 0..LMS_TREE_H {
            sig_bytes.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig_bytes).expect("valid LMS signature")
    }
}

fn sign_manifest(
    signer: &TestLmsSigner,
    q: u32,
    (spec_id, contract_id, abi_id): ([u8; 32], [u8; 32], [u8; 32]),
    semantics_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: [u8; 32],
    max_stack_bytes: u64,
) -> UntrustedSpecProfileManifest {
    let id_in = SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        allowed_sw_imports: Vec::new(),
        max_stack_bytes,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
    };
    let mb3 = compute_spec_profile_manifest_blake3(&id_in);
    let msg = canonical_spec_manifest_signing_message(&mb3, &spec_id, &contract_id, &abi_id);
    let nonce_byte = u8::try_from(q).expect("small q");
    let sig = signer.sign(q, [nonce_byte; 32], &msg);
    UntrustedSpecProfileManifest {
        schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        semantics_closure_blake3: encode_hex(&semantics_closure_blake3),
        target_theorem_ast_blake3: encode_hex(&target_theorem_ast_blake3),
        allowed_sw_imports: Vec::new(),
        max_stack_bytes,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
        manifest_blake3: encode_hex(&mb3),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        lms_signature_hex: sig.to_hex(),
        display_metadata: None,
    }
}

fn decode_hex32(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64, "expected 64-char hex digest");
    let mut out = [0u8; 32];
    let bytes = hex.as_bytes();
    for i in 0..32 {
        let hi = char::from(bytes[2 * i]).to_digit(16).expect("valid hex hi");
        let lo = char::from(bytes[2 * i + 1])
            .to_digit(16)
            .expect("valid hex lo");
        out[i] = u8::try_from((hi << 4) | lo).expect("nibble pair fits in u8");
    }
    out
}

fn render_binding_defs_lean(binding: &OptionBTargetBinding) -> String {
    format!(
        "def {OPTB_BINDING_DEF_SPEC_ID} : String := \"{}\"\n\
         def {OPTB_BINDING_DEF_CONTRACT_ID} : String := \"{}\"\n\
         def {OPTB_BINDING_DEF_ABI_ID} : String := \"{}\"\n\
         def {OPTB_BINDING_DEF_CANDIDATE_SSA} : String := \"{}\"\n\
         def {OPTB_BINDING_DEF_ARTIFACT} : String := \"{}\"\n",
        encode_hex(&binding.spec_id),
        encode_hex(&binding.contract_id),
        encode_hex(&binding.abi_id),
        encode_hex(&binding.candidate_ssa_blake3),
        encode_hex(&binding.artifact_blake3),
    )
}

fn ast_const(name: &str) -> OptionBExprAst {
    OptionBExprAst::Const(name.to_string())
}

fn ast_nat_lit(n: u64) -> OptionBExprAst {
    let s = n.to_string();
    OptionBExprAst::app_chain(
        ast_const("OfNat.ofNat"),
        vec![
            ast_const("Nat"),
            OptionBExprAst::NatVal(s.clone()),
            OptionBExprAst::app(ast_const("instOfNatNat"), OptionBExprAst::NatVal(s)),
        ],
    )
}

fn ast_usize_lit(n: usize) -> OptionBExprAst {
    ast_nat_lit(u64::try_from(n).expect("usize fits in u64"))
}

fn ast_bv64_lit(imm: u64) -> OptionBExprAst {
    OptionBExprAst::app_chain(ast_const("BitVec.ofNat"), vec![ast_nat_lit(64), ast_nat_lit(imm)])
}

fn ast_bool(v: bool) -> OptionBExprAst {
    ast_const(if v { "Bool.true" } else { "Bool.false" })
}

fn ast_list(elem_ty: OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = OptionBExprAst::app(ast_const("List.nil"), elem_ty.clone());
    for elem in elems.into_iter().rev() {
        acc = OptionBExprAst::app_chain(ast_const("List.cons"), vec![elem_ty.clone(), elem, acc]);
    }
    acc
}

fn ast_prod_ty(a: OptionBExprAst, b: OptionBExprAst) -> OptionBExprAst {
    OptionBExprAst::app_chain(ast_const("Prod"), vec![a, b])
}

fn ast_prod_mk(
    a_ty: OptionBExprAst,
    b_ty: OptionBExprAst,
    a: OptionBExprAst,
    b: OptionBExprAst,
) -> OptionBExprAst {
    OptionBExprAst::app_chain(ast_const("Prod.mk"), vec![a_ty, b_ty, a, b])
}

fn scalar_binop_lean_name(op: ScalarBinOp) -> &'static str {
    match op {
        ScalarBinOp::Add => "X86_64CallLinkSem.ScalarBinOp.add",
        ScalarBinOp::Sub => "X86_64CallLinkSem.ScalarBinOp.sub",
        ScalarBinOp::Mul => "X86_64CallLinkSem.ScalarBinOp.mul",
        ScalarBinOp::Band => "X86_64CallLinkSem.ScalarBinOp.band",
        ScalarBinOp::Bor => "X86_64CallLinkSem.ScalarBinOp.bor",
        ScalarBinOp::Bxor => "X86_64CallLinkSem.ScalarBinOp.bxor",
        ScalarBinOp::Shl => "X86_64CallLinkSem.ScalarBinOp.shl",
        ScalarBinOp::Shr => "X86_64CallLinkSem.ScalarBinOp.shr",
        ScalarBinOp::Eq => "X86_64CallLinkSem.ScalarBinOp.eq",
        ScalarBinOp::Ne => "X86_64CallLinkSem.ScalarBinOp.ne",
        ScalarBinOp::Ult => "X86_64CallLinkSem.ScalarBinOp.ult",
        ScalarBinOp::Ule => "X86_64CallLinkSem.ScalarBinOp.ule",
        ScalarBinOp::Slt => "X86_64CallLinkSem.ScalarBinOp.slt",
        ScalarBinOp::Sle => "X86_64CallLinkSem.ScalarBinOp.sle",
    }
}

fn mem_region_class_lean_name(rc: MemRegionClass) -> &'static str {
    match rc {
        MemRegionClass::Ram => "X86_64StoreWorldSem.MemRegionClass.ram",
        MemRegionClass::MmioVolatile => "X86_64StoreWorldSem.MemRegionClass.mmioVolatile",
    }
}

fn load_width_lean_name(w: LoadWidth) -> &'static str {
    match w {
        LoadWidth::U8 => "X86_64CallLinkSem.LoadWidth.u8",
        LoadWidth::U16 => "X86_64CallLinkSem.LoadWidth.u16",
        LoadWidth::U32 => "X86_64CallLinkSem.LoadWidth.u32",
        LoadWidth::U64 => "X86_64CallLinkSem.LoadWidth.u64",
    }
}

fn store_width_lean_name(w: StoreWidth) -> &'static str {
    match w {
        StoreWidth::U8 => "X86_64StoreWorldSem.StoreWidth.u8",
        StoreWidth::U16 => "X86_64StoreWorldSem.StoreWidth.u16",
        StoreWidth::U32 => "X86_64StoreWorldSem.StoreWidth.u32",
        StoreWidth::U64 => "X86_64StoreWorldSem.StoreWidth.u64",
    }
}

fn store_world_stmt_to_option_b_ast(stmt: &StoreWorldStmt) -> OptionBExprAst {
    match stmt {
        StoreWorldStmt::Nop => ast_const("X86_64StoreWorldSem.StoreWorldStmt.nop"),
        StoreWorldStmt::SetConst { dst, imm } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.setConst"),
            vec![ast_usize_lit(*dst), ast_bv64_lit(*imm)],
        ),
        StoreWorldStmt::Copy { dst, src } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.copy"),
            vec![ast_usize_lit(*dst), ast_usize_lit(*src)],
        ),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.binOp"),
            vec![
                ast_const(scalar_binop_lean_name(*op)),
                ast_usize_lit(*dst),
                ast_usize_lit(*lhs),
                ast_usize_lit(*rhs),
            ],
        ),
        StoreWorldStmt::Load { rc, width, dst, base, idx } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.load"),
            vec![
                ast_const(mem_region_class_lean_name(*rc)),
                ast_const(load_width_lean_name(*width)),
                ast_usize_lit(*dst),
                ast_usize_lit(*base),
                ast_usize_lit(*idx),
            ],
        ),
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.loadBE"),
            vec![
                ast_const(mem_region_class_lean_name(*rc)),
                ast_const(load_width_lean_name(*width)),
                ast_usize_lit(*dst),
                ast_usize_lit(*base),
                ast_usize_lit(*idx),
            ],
        ),
        StoreWorldStmt::Store { rc, width, base, idx, val } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.store"),
            vec![
                ast_const(mem_region_class_lean_name(*rc)),
                ast_const(store_width_lean_name(*width)),
                ast_usize_lit(*base),
                ast_usize_lit(*idx),
                ast_usize_lit(*val),
            ],
        ),
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.storeBE"),
            vec![
                ast_const(mem_region_class_lean_name(*rc)),
                ast_const(store_width_lean_name(*width)),
                ast_usize_lit(*base),
                ast_usize_lit(*idx),
                ast_usize_lit(*val),
            ],
        ),
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.call"),
            vec![
                ast_usize_lit(*dst),
                ast_usize_lit(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                ast_list(ast_const("Nat"), args.iter().map(|&a| ast_usize_lit(a)).collect()),
            ],
        ),
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.callSW"),
            vec![
                ast_usize_lit(*dst),
                ast_usize_lit(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                ast_list(ast_const("Nat"), args.iter().map(|&a| ast_usize_lit(a)).collect()),
            ],
        ),
        StoreWorldStmt::IfNz { cond, then_body, else_body } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.ifNz"),
            vec![
                ast_usize_lit(*cond),
                store_world_stmt_to_option_b_ast(then_body),
                store_world_stmt_to_option_b_ast(else_body),
            ],
        ),
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.forLoop"),
            vec![
                ast_usize_lit(*count_slot),
                ast_usize_lit(*iter_slot),
                store_world_stmt_to_option_b_ast(body),
            ],
        ),
        StoreWorldStmt::BreakIf { cond_slot } => OptionBExprAst::app_chain(
            ast_const("NobleBoundedBreakSem.SWBreakStmt.breakIf"),
            vec![ast_usize_lit(*cond_slot)],
        ),
        StoreWorldStmt::Pair(s1, s2) => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.pair"),
            vec![
                store_world_stmt_to_option_b_ast(s1),
                store_world_stmt_to_option_b_ast(s2),
            ],
        ),
    }
}

fn store_world_prog_to_option_b_ast(parsed: &StoreWorldSsaProgram) -> OptionBExprAst {
    OptionBExprAst::app_chain(
        ast_const("X86_64StoreWorldSem.StoreWorldProg.mk"),
        vec![
            ast_usize_lit(parsed.num_slots()),
            ast_usize_lit(parsed.frame_bytes()),
            store_world_stmt_to_option_b_ast(parsed.body()),
            ast_usize_lit(parsed.ret_slot()),
            ast_bool(true),
        ],
    )
}

fn store_world_entry_pre_to_option_b_ast(pre: &StoreWorldEntryPre) -> OptionBExprAst {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    let nat = ast_const("Nat");
    let nat_pair_ty = ast_prod_ty(nat.clone(), nat.clone());
    let nat_triple_ty = ast_prod_ty(nat.clone(), nat_pair_ty.clone());
    let mk_pairs = |xs: &[(usize, u64)]| {
        ast_list(
            nat_pair_ty.clone(),
            xs.iter()
                .map(|&(a, b)| ast_prod_mk(nat.clone(), nat.clone(), ast_usize_lit(a), ast_nat_lit(b)))
                .collect(),
        )
    };
    let readable_slices_ast = ast_list(
        nat_triple_ty.clone(),
        readable_slices
            .iter()
            .map(|&(p, l, m)| {
                ast_prod_mk(
                    nat.clone(),
                    nat_pair_ty.clone(),
                    ast_usize_lit(p),
                    ast_prod_mk(nat.clone(), nat.clone(), ast_usize_lit(l), ast_nat_lit(m)),
                )
            })
            .collect(),
    );
    let writable_tables_ast = ast_list(
        ast_const("X86_64CallLinkSem.TableExtentSpec"),
        writable_tables
            .iter()
            .map(|tbl| {
                let WritableTableExtent { ptr_arg, cap_arg, elem_stride: _, max_cap } = tbl;
                let stride_shift = tbl.stride_shift().expect("valid writable_table stride");
                let none_nat = OptionBExprAst::app(ast_const("Option.none"), nat.clone());
                OptionBExprAst::app_chain(
                    ast_const("X86_64CallLinkSem.TableExtentSpec.mk"),
                    vec![
                        ast_usize_lit(*ptr_arg),
                        ast_usize_lit(*cap_arg),
                        ast_usize_lit(stride_shift),
                        ast_nat_lit(*max_cap),
                        none_nat.clone(),
                        none_nat,
                    ],
                )
            })
            .collect(),
    );
    let arg_bounds_ast = ast_list(
        nat_triple_ty,
        arg_bounds
            .iter()
            .map(|&(a, lo, hi)| {
                ast_prod_mk(
                    nat.clone(),
                    nat_pair_ty.clone(),
                    ast_usize_lit(a),
                    ast_prod_mk(nat.clone(), nat.clone(), ast_nat_lit(lo), ast_nat_lit(hi)),
                )
            })
            .collect(),
    );
    OptionBExprAst::app_chain(
        ast_const("X86_64StoreWorldSem.StoreWorldEntryPre.mk"),
        vec![
            mk_pairs(readable_const),
            mk_pairs(writable_const),
            readable_slices_ast,
            writable_tables_ast,
            arg_bounds_ast,
            ast_bool(*has_world_token),
        ],
    )
}

fn render_store_world_stmt_lean(stmt: &StoreWorldStmt, out: &mut String) {
    match stmt {
        StoreWorldStmt::Nop => out.push_str("X86_64StoreWorldSem.StoreWorldStmt.nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.setConst {dst} (BitVec.ofNat 64 {imm}))"
            );
        }
        StoreWorldStmt::Copy { dst, src } => {
            let _ = write!(out, "(X86_64StoreWorldSem.StoreWorldStmt.copy {dst} {src})");
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.binOp {} {dst} {lhs} {rhs})",
                scalar_binop_lean_name(*op)
            );
        }
        StoreWorldStmt::Load { rc, width, dst, base, idx } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.load {} {} {dst} {base} {idx})",
                mem_region_class_lean_name(*rc),
                load_width_lean_name(*width)
            );
        }
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.loadBE {} {} {dst} {base} {idx})",
                mem_region_class_lean_name(*rc),
                load_width_lean_name(*width)
            );
        }
        StoreWorldStmt::Store { rc, width, base, idx, val } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.store {} {} {base} {idx} {val})",
                mem_region_class_lean_name(*rc),
                store_width_lean_name(*width)
            );
        }
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.storeBE {} {} {base} {idx} {val})",
                mem_region_class_lean_name(*rc),
                store_width_lean_name(*width)
            );
        }
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.call {dst} {callee_idx} \"{}\" [",
                callee_hash.as_str()
            );
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{a}");
            }
            out.push_str("])");
        }
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.callSW {dst} {callee_idx} \"{}\" [",
                callee_hash.as_str()
            );
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{a}");
            }
            out.push_str("])");
        }
        StoreWorldStmt::IfNz { cond, then_body, else_body } => {
            let _ = write!(out, "(X86_64StoreWorldSem.StoreWorldStmt.ifNz {cond} ");
            render_store_world_stmt_lean(then_body, out);
            out.push(' ');
            render_store_world_stmt_lean(else_body, out);
            out.push(')');
        }
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.forLoop {count_slot} {iter_slot} "
            );
            render_store_world_stmt_lean(body, out);
            out.push(')');
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.push_str(&format!("(NobleBoundedBreakSem.SWBreakStmt.breakIf {cond_slot})"));
        }
        StoreWorldStmt::Pair(s1, s2) => {
            out.push_str("(X86_64StoreWorldSem.StoreWorldStmt.pair ");
            render_store_world_stmt_lean(s1, out);
            out.push(' ');
            render_store_world_stmt_lean(s2, out);
            out.push(')');
        }
    }
}

fn render_chacha20_prog_eq_theorem_lean(parsed: &StoreWorldSsaProgram) -> String {
    let mut prog_str = String::with_capacity(8192);
    let _ = write!(
        prog_str,
        "(X86_64StoreWorldSem.StoreWorldProg.mk {} {} ",
        parsed.num_slots(),
        parsed.frame_bytes()
    );
    render_store_world_stmt_lean(parsed.body(), &mut prog_str);
    let _ = write!(prog_str, " {} true)", parsed.ret_slot());
    format!(
        "theorem {OPTB_BINDING_THM_PROG_EQ} :\n  \
         NobleRfc8439LoopByteProof.chacha20BlockProg = {prog_str} := rfl\n"
    )
}

fn expected_chacha20_prog_eq_ast(parsed: &StoreWorldSsaProgram) -> OptionBExprAst {
    OptionBExprAst::app_chain(
        ast_const("Eq"),
        vec![
            ast_const("X86_64StoreWorldSem.StoreWorldProg"),
            ast_const("NobleRfc8439LoopByteProof.chacha20BlockProg"),
            store_world_prog_to_option_b_ast(parsed),
        ],
    )
}

fn expected_chacha20_nonvacuous_ast() -> OptionBExprAst {
    let app = OptionBExprAst::app_chain;
    let init_rsp0 = app(
        ast_const("X86_64MemSem.MemAbiInitState.rsp0"),
        vec![OptionBExprAst::BVar(1)],
    );
    let init_readable = app(
        ast_const("X86_64MemSem.MemAbiInitState.readable"),
        vec![OptionBExprAst::BVar(1)],
    );
    let halign = app(
        ast_const("Eq"),
        vec![
            ast_const("Nat"),
            app(
                ast_const("HMod.hMod"),
                vec![
                    ast_const("Nat"),
                    ast_const("Nat"),
                    ast_const("Nat"),
                    app(ast_const("instHMod"), vec![ast_const("Nat"), ast_const("Nat.instMod")]),
                    app(ast_const("BitVec.toNat"), vec![ast_nat_lit(64), init_rsp0.clone()]),
                    ast_nat_lit(16),
                ],
            ),
            ast_nat_lit(8),
        ],
    );
    let hdisj = app(
        ast_const("X86_64CallLinkSem.StackMemDisjoint"),
        vec![init_rsp0, ast_nat_lit(CHACHA20_MAX_STACK_BYTES), init_readable, OptionBExprAst::BVar(0)],
    );
    let hpre = app(
        ast_const("X86_64StoreWorldSem.SWEntryPreSat"),
        vec![
            ast_const("NobleRfc8439LoopByteProof.chacha20BlockEntryPre"),
            OptionBExprAst::BVar(1),
            OptionBExprAst::BVar(0),
        ],
    );
    let body = app(ast_const("And"), vec![halign, app(ast_const("And"), vec![hdisj, hpre])]);
    let list_mr = app(ast_const("List"), vec![ast_const("NobleMemSem.MemRange")]);
    let inner_exists = app(
        ast_const("Exists"),
        vec![
            list_mr.clone(),
            OptionBExprAst::Lam {
                ty: Box::new(list_mr),
                body: Box::new(body),
            },
        ],
    );
    app(
        ast_const("Exists"),
        vec![
            ast_const("X86_64MemSem.MemAbiInitState"),
            OptionBExprAst::Lam {
                ty: Box::new(ast_const("X86_64MemSem.MemAbiInitState")),
                body: Box::new(inner_exists),
            },
        ],
    )
}

fn render_chacha20_nonvacuous_theorem_lean() -> String {
    format!(
        r#"
theorem {OPTB_BINDING_THM_NONVACUOUS} :
    ∃ (init : X86_64MemSem.MemAbiInitState) (writable : List NobleMemSem.MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      X86_64CallLinkSem.StackMemDisjoint init.rsp0 {CHACHA20_MAX_STACK_BYTES} init.readable writable ∧
      X86_64StoreWorldSem.SWEntryPreSat NobleRfc8439LoopByteProof.chacha20BlockEntryPre init writable := by
  let r0 : NobleMemSem.MemRange := (0x10000#64, 256#64)
  let r1 : NobleMemSem.MemRange := (0x20000#64, 2048#64)
  let rs : List NobleMemSem.MemRange := [r0, r1]
  let init : X86_64MemSem.MemAbiInitState :=
    {{ rdi := 0x10000#64, rsi := 0x20000#64, rdx := 0#64, rcx := 0#64,
       rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
       rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
       rsp0 := 0x80008#64, retAddr := 0#64,
       zf0 := false, sf0 := false, of0 := false, cf0 := false,
       mem0 := fun _ => 0, readable := rs }}
  refine ⟨init, rs, by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro r hr
      simp only [init, rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
    · intro r hr
      simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨by decide, by decide⟩
      · exact ⟨by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; cases hp
    · intro p hp
      simp only [NobleRfc8439LoopByteProof.chacha20BlockEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · intro s hs; cases hs
    · intro t ht; cases ht
    · intro b hb; cases hb
"#
    )
}

fn load_parsed_chacha20_ssa() -> (StoreWorldSsaProgram, [u8; 32]) {
    let ssa_src = fs::read_to_string(repo_root().join("kernels/crypto/chacha20_block.nssa"))
        .expect("read chacha20_block.nssa");
    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
        .expect("parse chacha20_block.nssa");
    let candidate_ssa_blake3 = decode_hex32(parsed.ssa_blake3());
    (parsed, candidate_ssa_blake3)
}

fn load_frozen_v2_rfc8439_spec_id() -> [u8; 32] {
    let path = repo_root().join("tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v2.json");
    let raw = fs::read_to_string(&path).expect("read frozen rfc8439 v2 dossier");
    let v: serde_json::Value = serde_json::from_str(&raw).expect("parse frozen rfc8439 v2 dossier");
    assert_eq!(
        v.get("schema").and_then(|s| s.as_str()),
        Some("noble-frozen-spec-dossier-artifact/v2")
    );
    let dossier = v.get("dossier").expect("dossier object");
    assert_eq!(
        dossier.get("schema").and_then(|s| s.as_str()),
        Some("noble-spec-dossier/v2")
    );
    let spec_id_hex = dossier
        .get("identity")
        .and_then(|id| id.get("spec_id"))
        .and_then(|s| s.as_str())
        .expect("identity.spec_id");
    decode_hex32(spec_id_hex)
}

fn chacha20_binding(
    parsed: &StoreWorldSsaProgram,
    candidate_ssa_blake3: [u8; 32],
) -> OptionBTargetBinding {
    let artifact_blake3 = decode_hex32(CHACHA20_ARTIFACT_BLAKE3_HEX);
    OptionBTargetBinding {
        spec_id: load_frozen_v2_rfc8439_spec_id(),
        contract_id: *blake3::hash(b"noble-contract/v1:rfc8439-chacha20-block:ctx256-io2048")
            .as_bytes(),
        abi_id: *blake3::hash(b"noble-abi/v1:x86_64-sysv-store-world:stack1032").as_bytes(),
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: OPTB_BINDING_THM_VALIDATED_SOUND.to_string(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: "NobleRfc8439LoopByteProof.chacha20BlockChunks".to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: true,
                    expected_blake3: artifact_blake3,
                    expected_len: CHACHA20_ARTIFACT_LEN,
                },
            },
            OptionBExpectedDef {
                name: OPTB_BINDING_THM_PROG_EQ.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    expected_chacha20_prog_eq_ast(parsed),
                ),
            },
            OptionBExpectedDef {
                name: "NobleRfc8439LoopByteProof.chacha20BlockEntryPre".to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(
                    store_world_entry_pre_to_option_b_ast(parsed.entry_pre()),
                ),
            },
            OptionBExpectedDef {
                name: OPTB_BINDING_THM_NONVACUOUS.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    expected_chacha20_nonvacuous_ast(),
                ),
            },
        ],
    }
}

fn expected_chacha20_sw_pcc_sound_ast() -> OptionBExprAst {
    let c = |name: &str| OptionBExprAst::Const(name.to_string());
    let app = OptionBExprAst::app_chain;
    let nat_lit = |n: &str| {
        app(
            c("OfNat.ofNat"),
            vec![
                c("Nat"),
                OptionBExprAst::NatVal(n.to_string()),
                app(c("instOfNatNat"), vec![OptionBExprAst::NatVal(n.to_string())]),
            ],
        )
    };
    let bv64 = || app(c("BitVec"), vec![nat_lit("64")]);
    let eq = |ty: OptionBExprAst, lhs: OptionBExprAst, rhs: OptionBExprAst| {
        app(c("Eq"), vec![ty, lhs, rhs])
    };
    let le_nat = |lhs: OptionBExprAst, rhs: OptionBExprAst| {
        app(c("LE.le"), vec![c("Nat"), c("instLENat"), lhs, rhs])
    };
    let forall_e = |ty: OptionBExprAst, body: OptionBExprAst| OptionBExprAst::ForallE {
        ty: Box::new(ty),
        body: Box::new(body),
    };
    let lam = |ty: OptionBExprAst, body: OptionBExprAst| OptionBExprAst::Lam {
        ty: Box::new(ty),
        body: Box::new(body),
    };
    let and_chain = |items: Vec<OptionBExprAst>| -> OptionBExprAst {
        let mut it = items.into_iter().rev();
        let mut acc = it.next().expect("non-empty and_chain");
        for item in it {
            acc = app(c("And"), vec![item, acc]);
        }
        acc
    };
    let init_field = |field: &str, init_idx: u64| {
        app(
            c(&format!("X86_64MemSem.MemAbiInitState.{field}")),
            vec![OptionBExprAst::BVar(init_idx)],
        )
    };
    let post_field = |field: &str, post_idx: u64| {
        app(
            c(&format!("X86_64CallLinkSem.CallLinkState.{field}")),
            vec![OptionBExprAst::BVar(post_idx)],
        )
    };

    let exec_conj = app(
        c("X86_64StoreWorldSem.ExecStoreWorldLinked"),
        vec![
            app(
                c("List.flatten"),
                vec![
                    c("UInt8"),
                    c("NobleRfc8439LoopByteProof.chacha20BlockChunks"),
                ],
            ),
            app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkedCallee")]),
            OptionBExprAst::BVar(2),
            OptionBExprAst::BVar(1),
            app(
                c("X86_64CallLinkSem.initCallLinkState"),
                vec![
                    OptionBExprAst::BVar(11),
                    OptionBExprAst::BVar(10),
                    OptionBExprAst::BVar(9),
                    OptionBExprAst::BVar(8),
                ],
            ),
            OptionBExprAst::BVar(0),
        ],
    );
    let steps_conj = le_nat(
        OptionBExprAst::BVar(1),
        app(
            c("X86_64StoreWorldSem.swStepBound"),
            vec![
                c("NobleRfc8439LoopByteProof.chacha20BlockProg"),
                app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]),
                OptionBExprAst::BVar(11),
            ],
        ),
    );
    let halted_conj = eq(c("Bool"), post_field("halted", 0), c("Bool.true"));
    let rax_conj = eq(
        bv64(),
        post_field("rax", 0),
        app(
            c("Prod.fst"),
            vec![bv64(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(3)],
        ),
    );
    let mem_conj = forall_e(
        bv64(),
        eq(
            c("UInt8"),
            app(
                c("X86_64CallLinkSem.CallLinkState.mem"),
                vec![OptionBExprAst::BVar(1), OptionBExprAst::BVar(0)],
            ),
            app(
                c("Prod.snd"),
                vec![
                    bv64(),
                    c("NobleMemSem.Mem"),
                    OptionBExprAst::BVar(4),
                    OptionBExprAst::BVar(0),
                ],
            ),
        ),
    );
    let frame_conj = app(
        c("NobleMemSem.memFramePreserved"),
        vec![
            init_field("mem0", 11),
            post_field("mem", 0),
            OptionBExprAst::BVar(10),
        ],
    );
    let rsp_plus_8 = app(
        c("HAdd.hAdd"),
        vec![
            bv64(),
            bv64(),
            bv64(),
            app(
                c("instHAdd"),
                vec![bv64(), app(c("BitVec.instAdd"), vec![nat_lit("64")])],
            ),
            init_field("rsp0", 11),
            app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_lit("8")]),
        ],
    );
    let body_conj = and_chain(vec![
        exec_conj,
        steps_conj,
        halted_conj,
        rax_conj,
        mem_conj,
        frame_conj,
        eq(bv64(), post_field("rbx", 0), init_field("rbx0", 11)),
        eq(bv64(), post_field("rbp", 0), init_field("rbp0", 11)),
        eq(bv64(), post_field("r12", 0), init_field("r12_0", 11)),
        eq(bv64(), post_field("r13", 0), init_field("r13_0", 11)),
        eq(bv64(), post_field("r14", 0), init_field("r14_0", 11)),
        eq(bv64(), post_field("r15", 0), init_field("r15_0", 11)),
        eq(bv64(), post_field("rsp", 0), rsp_plus_8),
        eq(bv64(), post_field("retPc", 0), init_field("retAddr", 11)),
        le_nat(post_field("maxStackUsed", 0), nat_lit("1032")),
    ]);

    let exists_post = app(
        c("Exists"),
        vec![
            c("X86_64CallLinkSem.CallLinkState"),
            lam(c("X86_64CallLinkSem.CallLinkState"), body_conj),
        ],
    );
    let exists_steps = app(c("Exists"), vec![c("Nat"), lam(c("Nat"), exists_post)]);
    let forall_havoc = forall_e(
        forall_e(c("Nat"), c("X86_64CallLinkSem.CallerSavedHavoc")),
        exists_steps,
    );
    let let_spec = OptionBExprAst::LetE {
        ty: Box::new(app(c("Prod"), vec![bv64(), c("NobleMemSem.Mem")])),
        val: Box::new(app(
            c("X86_64StoreWorldSem.evalStoreWorldProg"),
            vec![
                c("NobleRfc8439LoopByteProof.chacha20BlockProg"),
                app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]),
                init_field("rdi", 7),
                init_field("rsi", 7),
                init_field("rdx", 7),
                init_field("rcx", 7),
                init_field("mem0", 7),
            ],
        )),
        body: Box::new(forall_havoc),
    };

    let halign_ty = eq(
        c("Nat"),
        app(
            c("HMod.hMod"),
            vec![
                c("Nat"),
                c("Nat"),
                c("Nat"),
                app(c("instHMod"), vec![c("Nat"), c("Nat.instMod")]),
                app(c("BitVec.toNat"), vec![nat_lit("64"), init_field("rsp0", 3)]),
                nat_lit("16"),
            ],
        ),
        nat_lit("8"),
    );
    let hstack_ty = le_nat(nat_lit("1032"), OptionBExprAst::BVar(2));
    let hdisj_ty = app(
        c("X86_64CallLinkSem.StackMemDisjoint"),
        vec![
            init_field("rsp0", 5),
            OptionBExprAst::BVar(3),
            init_field("readable", 5),
            OptionBExprAst::BVar(4),
        ],
    );
    let hpre_ty = app(
        c("X86_64StoreWorldSem.SWEntryPreSat"),
        vec![
            c("NobleRfc8439LoopByteProof.chacha20BlockEntryPre"),
            OptionBExprAst::BVar(6),
            OptionBExprAst::BVar(5),
        ],
    );

    let exec_forall = forall_e(
        c("X86_64MemSem.MemAbiInitState"),
        forall_e(
            app(c("List"), vec![c("NobleMemSem.MemRange")]),
            forall_e(
                c("Nat"),
                forall_e(
                    c("NobleMemSem.Mem"),
                    forall_e(
                        halign_ty,
                        forall_e(
                            hstack_ty,
                            forall_e(hdisj_ty, forall_e(hpre_ty, let_spec)),
                        ),
                    ),
                ),
            ),
        ),
    );
    let validator_conj = eq(
        c("Bool"),
        app(
            c("X86_64StoreWorldSem.validateStoreWorldLinked"),
            vec![
                c("NobleRfc8439LoopByteProof.chacha20BlockProg"),
                app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkedCallee")]),
                c("NobleRfc8439LoopByteProof.chacha20BlockChunks"),
                c("NobleRfc8439LoopByteProof.chacha20BlockChunks"),
            ],
        ),
        c("Bool.true"),
    );
    app(c("And"), vec![validator_conj, exec_forall])
}

#[test]
fn facade_rejects_wrong_pubkey_tampered_manifest_forged_export_and_unpinned_base_decl() {
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), 
        DEFAULT_LEAN_BIN,
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 toolchain");
    let checker = ReleaseChecker::new(toolchain.clone(), 60_000, None);
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let (parsed_ssa, candidate_ssa_blake3) = load_parsed_chacha20_ssa();
    let binding = chacha20_binding(&parsed_ssa, candidate_ssa_blake3);
    let expected_ast = expected_chacha20_sw_pcc_sound_ast();

    let signer_good = TestLmsSigner::from_seed([0xA1u8; 16], [0xB2u8; 32]);
    let signer_other = TestLmsSigner::from_seed([0xC3u8; 16], [0xD4u8; 32]);
    let pubkey_good = signer_good.public_key();
    let pubkey_other = signer_other.public_key();

    let valid_manifest = sign_manifest(
        &signer_good,
        0,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_base.closure_blake3(),
        [0x77u8; 32],
        CHACHA20_MAX_STACK_BYTES,
    );

    // 1. Wrong caller-pinned LMS public key MUST fail closed before touching any export.
    let err_wrong_pk = checker
        .certify_option_b_export(&noble_os_port::StdHostIoPort::new(), OptionBExportCertifyRequest {
            raw_ndjson: b"not-even-parsed",
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &valid_manifest,
            pinned_lms_pubkey: &pubkey_other,
            admitted_sw_imports: &[],
        })
        .expect_err("wrong caller-pinned LMS public key MUST be rejected");
    assert_eq!(err_wrong_pk.code, "E_MANIFEST_SIGNATURE_INVALID");

    // 2. Tampered manifest field (max_stack_bytes altered after signing) MUST fail closed.
    let mut tampered_manifest = valid_manifest.clone();
    tampered_manifest.max_stack_bytes = 2048;
    let err_tampered = certify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        toolchain,
        60_000,
        OptionBExportCertifyRequest {
            raw_ndjson: b"not-even-parsed",
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &tampered_manifest,
            pinned_lms_pubkey: &pubkey_good,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("tampered manifest MUST be rejected");
    assert_eq!(err_tampered.code, "E_MANIFEST_DIGEST_MISMATCH");

    // 3. Valid LMS signature over mismatched spec_id MUST fail closed with
    //    E_RELEASE_OPTB_MANIFEST_MISMATCH before elaboration/replay.
    let wrong_spec_manifest = sign_manifest(
        &signer_good,
        1,
        ([0x99u8; 32], binding.contract_id, binding.abi_id),
        pinned_base.closure_blake3(),
        [0x77u8; 32],
        CHACHA20_MAX_STACK_BYTES,
    );
    let err_spec = checker
        .certify_option_b_export(&noble_os_port::StdHostIoPort::new(), OptionBExportCertifyRequest {
            raw_ndjson: b"not-even-parsed",
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &wrong_spec_manifest,
            pinned_lms_pubkey: &pubkey_good,
            admitted_sw_imports: &[],
        })
        .expect_err("manifest with mismatched spec_id MUST be rejected");
    assert_eq!(err_spec.code, "E_RELEASE_OPTB_MANIFEST_MISMATCH");

    // 4. Valid LMS signature over mismatched semantics_closure_blake3 MUST fail closed.
    let wrong_closure_manifest = sign_manifest(
        &signer_good,
        2,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        [0xEEu8; 32],
        [0x77u8; 32],
        CHACHA20_MAX_STACK_BYTES,
    );
    let err_closure = checker
        .certify_option_b_export(&noble_os_port::StdHostIoPort::new(), OptionBExportCertifyRequest {
            raw_ndjson: b"not-even-parsed",
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &wrong_closure_manifest,
            pinned_lms_pubkey: &pubkey_good,
            admitted_sw_imports: &[],
        })
        .expect_err("manifest with mismatched semantics_closure_blake3 MUST be rejected");
    assert_eq!(err_closure.code, "E_RELEASE_OPTB_MANIFEST_MISMATCH");

    // 5. Forged/corrupted NDJSON export MUST fail closed inside ExportDag parser.
    let err_forged = checker
        .certify_option_b_export(&noble_os_port::StdHostIoPort::new(), OptionBExportCertifyRequest {
            raw_ndjson: b"{\"forged\":true}\n",
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &valid_manifest,
            pinned_lms_pubkey: &pubkey_good,
            admitted_sw_imports: &[],
        })
        .expect_err("forged NDJSON export MUST be rejected");
    assert!(
        err_forged.code.starts_with("E_OPTB_"),
        "expected E_OPTB_* denial for forged NDJSON export, got {}",
        err_forged.code
    );

    // 6. Synthetic NDJSON declaring an unpinned `X86_64StoreWorldSem.evilInjected` in a protected
    //    base namespace MUST fail closed with E_OPTB_UNPINNED_BASE_DECL.
    let injected_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.1\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"X86_64StoreWorldSem\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"evilInjected\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"def\":{\"name\":2,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"opaque\",\"safety\":\"safe\",\"all\":[2]}}\n"
    );
    let err_unpinned = checker
        .certify_option_b_export(&noble_os_port::StdHostIoPort::new(), OptionBExportCertifyRequest {
            raw_ndjson: injected_ndjson.as_bytes(),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &valid_manifest,
            pinned_lms_pubkey: &pubkey_good,
            admitted_sw_imports: &[],
        })
        .expect_err("unpinned declaration in protected base namespace MUST be rejected");
    assert_eq!(err_unpinned.code, "E_OPTB_UNPINNED_BASE_DECL");
}

#[test]
#[ignore = "requires live Linux bubblewrap + prlimit + seccomp + pinned Lean 4.35 triple-kernel toolchain"]
fn live_option_b_facade_certifies_and_revalidates_receipt() {
    let base_policy =
        OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new()).expect("default hardened Option B sandbox policy");
    let policy = base_policy
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("hardened Option B quotas");
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), 
        DEFAULT_LEAN_BIN,
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 triple-kernel toolchain");

    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");

    // 1. Load or build verified content-addressed StoreWorld + RFC 8439 base `.olean` stage
    //    (zero `.olean` files ever written into verification/gpu-lower/proofs/).
    let prebuilt_root = std::env::var_os(ENV_NOBLE_PCC_BASE_OLEANS_DIR)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    let cache_root = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var_os("HOME").expect("HOME set for base olean cache"))
                .join(".cache")
        })
        .join("noble-pcc")
        .join("base-oleans");
    let staged_base = VerifiedBaseOleanStage::load_or_build(&noble_os_port::StdHostIoPort::new(), 
        &toolchain,
        proof_dir.to_str().unwrap(),
        BaseOleanClosure::StoreWorldRfc8439,
        BaseOleanCachePolicy::PrebuiltOrCacheRoot {
            prebuilt_root: prebuilt_root.map(|p| p.to_string_lossy().into_owned()), cache_root: cache_root.to_string_lossy().into_owned(),
        },
    )
    .expect("load or build verified StoreWorld+RFC8439 base olean stage");

    let (parsed_ssa, candidate_ssa_blake3) = load_parsed_chacha20_ssa();
    let binding = chacha20_binding(&parsed_ssa, candidate_ssa_blake3);
    let expected_ast = expected_chacha20_sw_pcc_sound_ast();
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let mut proof_src = fs::read_to_string(proof_dir.join("NobleRfc8439LoopByteProof.lean"))
        .expect("read NobleRfc8439LoopByteProof.lean");
    proof_src.push('\n');
    proof_src.push_str(&render_binding_defs_lean(&binding));
    proof_src.push_str(&render_chacha20_prog_eq_theorem_lean(&parsed_ssa));
    proof_src.push_str(&render_chacha20_nonvacuous_theorem_lean());
    proof_src.push_str(&format!(
        "\ntheorem {OPTB_BINDING_THM_VALIDATED_SOUND} :\n\
         \x20\x20X86_64StoreWorldSem.validateStoreWorldLinked NobleRfc8439LoopByteProof.chacha20BlockProg []\n\
         \x20\x20\x20\x20NobleRfc8439LoopByteProof.chacha20BlockChunks NobleRfc8439LoopByteProof.chacha20BlockChunks = true ∧\n\
         \x20\x20(∀ (init : X86_64MemSem.MemAbiInitState) (writable : List NobleMemSem.MemRange) (stackLimit : Nat)\n\
         \x20\x20\x20\x20(stackMem0 : NobleMemSem.Mem)\n\
         \x20\x20\x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20\x20\x20(hstack : 1032 ≤ stackLimit)\n\
         \x20\x20\x20\x20(hdisj : X86_64CallLinkSem.StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20\x20\x20(hpre : X86_64StoreWorldSem.SWEntryPreSat NobleRfc8439LoopByteProof.chacha20BlockEntryPre init writable),\n\
         \x20\x20\x20\x20let spec := X86_64StoreWorldSem.evalStoreWorldProg NobleRfc8439LoopByteProof.chacha20BlockProg []\n\
         \x20\x20\x20\x20\x20\x20init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20\x20\x20∀ (havoc : Nat → X86_64CallLinkSem.CallerSavedHavoc),\n\
         \x20\x20\x20\x20\x20\x20∃ (steps : Nat) (post : X86_64CallLinkSem.CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20\x20\x20X86_64StoreWorldSem.ExecStoreWorldLinked NobleRfc8439LoopByteProof.chacha20BlockChunks.flatten []\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20havoc steps (X86_64CallLinkSem.initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20steps ≤ X86_64StoreWorldSem.swStepBound NobleRfc8439LoopByteProof.chacha20BlockProg [] init ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20NobleMemSem.memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ 1032) :=\n\
         \x20\x20⟨NobleRfc8439LoopByteProof.chacha20Block_validate_linked, NobleRfc8439LoopByteProof.sw_store_world_pcc_sound⟩\n"
    ));

    let roots = [
        binding.theorem_name.as_str(),
        "NobleRfc8439LoopByteProof.chacha20BlockChunks",
        OPTB_BINDING_THM_PROG_EQ,
        "NobleRfc8439LoopByteProof.chacha20BlockEntryPre",
        OPTB_BINDING_THM_NONVACUOUS,
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];

    // Derive exact target_theorem_ast_blake3 for the frozen spec manifest.
    let probe_export = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleRfc8439LoopByteProof",
        &proof_src,
        &roots,
        Some(staged_base.path()),
    )
    .expect("probe sandbox export");
    let probe_verified =
        verify_option_b_export(&noble_os_port::StdHostIoPort::new(), probe_export.raw_ndjson(), &binding, &expected_ast, &pinned_base)
            .expect("verify probe export for theorem AST digest");
    let exact_ast_blake3 = probe_verified.target_theorem_ast_blake3();

    // Sign a real NIST SP 800-208 LMS SpecProfileManifest with the caller's LMS key.
    let signer = TestLmsSigner::from_seed([0x5Au8; 16], [0xA5u8; 32]);
    let pubkey = signer.public_key();
    let good_manifest = sign_manifest(
        &signer,
        0,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_base.closure_blake3(),
        exact_ast_blake3,
        CHACHA20_MAX_STACK_BYTES,
    );

    // 2. LIVE consumer-owned `certify_option_b_from_ssa` (sandboxed bwrap+prlimit+seccomp +
    //    consumer-built 15-conjunct AST + triple-kernel replay — ZERO caller-supplied AST!)
    let consumer_spec = ConsumerStoreWorldSpec {
        spec_id: binding.spec_id,
        contract_id: binding.contract_id,
        abi_id: binding.abi_id,
        parsed_ssa: &parsed_ssa,
        artifact_blake3: binding.artifact_blake3,
        artifact_len: CHACHA20_ARTIFACT_LEN,
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        max_stack_bytes: CHACHA20_MAX_STACK_BYTES,
        theorem_name: binding.theorem_name.as_str(),
        artifact_def_name: "NobleRfc8439LoopByteProof.chacha20BlockChunks",
        prog_def_name: "NobleRfc8439LoopByteProof.chacha20BlockProg",
        entry_pre_def_name: "NobleRfc8439LoopByteProof.chacha20BlockEntryPre",
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: OPTB_BINDING_THM_NONVACUOUS,
        behavioral_spec: None,
    };
    assert_eq!(noble_pcc::release::option_b_stmt_builder::build_store_world_nonvacuous_companion_ast(
        consumer_spec.entry_pre_def_name, CHACHA20_MAX_STACK_BYTES,
    ), expected_chacha20_nonvacuous_ast());
    let receipt_consumer = certify_option_b_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBConsumerSsaCertifyRequest {
            sandbox_policy: &policy,
            module_name: "NobleRfc8439LoopByteProof",
            untrusted_lean_source: &proof_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            consumer_spec: consumer_spec.clone(),
            pinned_base: &pinned_base,
            untrusted_manifest: &good_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect("live sandboxed certify_option_b_from_ssa MUST pass on ChaCha20");
    assert_eq!(receipt_consumer.schema(), RELEASE_RECEIPT_SCHEMA);
    assert_eq!(receipt_consumer.verification_depth(), noble_pcc::release::VerificationDepth::CompilationVerified);
    assert_eq!(receipt_consumer.subject_kind(), "option_b_verified_export");
    assert_eq!(receipt_consumer.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(
        receipt_consumer.statement_authority(),
        Some(OptionBStatementAuthority::ConsumerGenerated)
    );
    assert_eq!(receipt_consumer.artifact_blake3(), encode_hex(&binding.artifact_blake3));
    assert_eq!(receipt_consumer.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(receipt_consumer.con_ron_declarations_checked() > 4000);

    // 2b. Also exercise consumer-owned `certify_option_b_export_from_ssa` + legacy
    //     `certify_option_b_export` on `probe_export` to prove cryptographic authority separation!
    let receipt_export_consumer = certify_option_b_export_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBExportConsumerSsaCertifyRequest {
            raw_ndjson: probe_export.raw_ndjson(),
            consumer_spec,
            pinned_base: &pinned_base,
            untrusted_manifest: &good_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect("live certify_option_b_export_from_ssa MUST pass on ChaCha20");
    assert_eq!(
        receipt_export_consumer.statement_authority(),
        Some(OptionBStatementAuthority::ConsumerGenerated)
    );
    let receipt = certify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBExportCertifyRequest {
            raw_ndjson: probe_export.raw_ndjson(),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &good_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect("live legacy certify_option_b_export MUST mint LegacyCallerSupplied receipt");
    assert_eq!(receipt.verification_depth(), noble_pcc::release::VerificationDepth::StatementChecked);
    assert_eq!(
        receipt.statement_authority(),
        Some(OptionBStatementAuthority::LegacyCallerSupplied)
    );
    assert_ne!(
        receipt_consumer.receipt_blake3(),
        receipt.receipt_blake3(),
        "ConsumerGenerated receipt MUST be cryptographically distinct from LegacyCallerSupplied"
    );
    let consumer_receipt_json =
        receipt_consumer.to_json_string();
    let consumer_untrusted: UntrustedReceipt = UntrustedReceipt::from_json_str(&consumer_receipt_json).expect("decode consumer UntrustedReceipt");
    let consumer_claim_id = decode_hex32(receipt_consumer.claim_id());
    let validated_consumer = consumer_untrusted
        .revalidate_against(
            &ReleasePolicy::pinned_435_consumer_only(),
            binding.artifact_blake3,
            consumer_claim_id,
        )
        .expect("ConsumerGenerated receipt MUST pass strict pinned_435_consumer_only()");
    assert_eq!(
        validated_consumer.statement_authority(),
        Some(OptionBStatementAuthority::ConsumerGenerated)
    );

    // 3. Serialize ReleaseReceipt -> JSON -> UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435_legacy_compat())
    let receipt_json = receipt.to_json_string();
    let untrusted_receipt: UntrustedReceipt = UntrustedReceipt::from_json_str(&receipt_json).expect("decode UntrustedReceipt JSON");
    let expected_claim_id = decode_hex32(receipt.claim_id());
    let err_legacy_policy = untrusted_receipt
        .revalidate_against(
            &ReleasePolicy::pinned_435_consumer_only(),
            binding.artifact_blake3,
            expected_claim_id,
        )
        .expect_err("LegacyCallerSupplied receipt MUST fail pinned_435_consumer_only()");
    assert_eq!(err_legacy_policy.code, "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN");
    let validated = untrusted_receipt
        .revalidate_against(
            &ReleasePolicy::pinned_435_legacy_compat(),
            binding.artifact_blake3,
            expected_claim_id,
        )
        .expect("revalidating minted Option B ReleaseReceipt MUST pass");
    assert_eq!(validated.subject_kind(), "option_b_verified_export");
    assert_eq!(validated.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(
        validated.statement_authority(),
        Some(OptionBStatementAuthority::LegacyCallerSupplied)
    );
    assert!(!validated.is_live_replayed());

    // Tampering with the serialized receipt's export_blake3 MUST fail closed.
    let mut tampered_receipt = untrusted_receipt;
    tampered_receipt.export_blake3 = encode_hex(&[0xFFu8; 32]);
    let tamper_err = tampered_receipt
        .revalidate_against(
            &ReleasePolicy::pinned_435_legacy_compat(),
            binding.artifact_blake3,
            expected_claim_id,
        )
        .expect_err("tampered Option B ReleaseReceipt MUST fail revalidation");
    assert_eq!(tamper_err.code, "E_RELEASE_RECEIPT_TAMPERED");

    // 4. Live negative control: tampered target_theorem_ast_blake3 in signed manifest MUST fail closed!
    let bad_ast_manifest = sign_manifest(
        &signer,
        1,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_base.closure_blake3(),
        [0x88u8; 32],
        CHACHA20_MAX_STACK_BYTES,
    );
    let checker = ReleaseChecker::new(toolchain, 180_000, None);
    let err_bad_ast = checker
        .certify_option_b_export(&noble_os_port::StdHostIoPort::new(), OptionBExportCertifyRequest {
            raw_ndjson: probe_export.raw_ndjson(),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &bad_ast_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        })
        .expect_err("mismatched target_theorem_ast_blake3 MUST fail closed");
    assert_eq!(err_bad_ast.code, "E_RELEASE_OPTB_MANIFEST_MISMATCH");

    // 5. Live sandbox negative control: injecting an unpinned `X86_64StoreWorldSem.evilFacadeInjected`
    //    declaration inside the sandbox MUST fail closed with E_OPTB_UNPINNED_BASE_DECL!
    let injected_src = format!(
        "import X86_64StoreWorldSem\n\
         {defs}\n\
         def X86_64StoreWorldSem.evilFacadeInjected : Nat := 0\n\
         theorem optb_facade_injected_probe : X86_64StoreWorldSem.evilFacadeInjected = 0 := rfl\n",
        defs = render_binding_defs_lean(&binding),
    );
    let injected_roots = [
        "optb_facade_injected_probe",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let injected_binding = OptionBTargetBinding {
        spec_id: binding.spec_id,
        contract_id: binding.contract_id,
        abi_id: binding.abi_id,
        candidate_ssa_blake3: binding.candidate_ssa_blake3,
        artifact_blake3: binding.artifact_blake3,
        theorem_name: "optb_facade_injected_probe".to_string(),
        expected_defs: binding.expected_defs,
    };
    let err_injected = checker
        .certify_option_b(&noble_os_port::StdHostIoPort::new(), OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: "OptBFacadeInjectedMod",
            untrusted_lean_source: &injected_src,
            export_roots: &injected_roots,
            staged_base_olean_dir: Some(staged_base.path()),
            binding: &injected_binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &good_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        })
        .expect_err("live sandbox unpinned X86_64StoreWorldSem.* declaration MUST fail closed");
    assert_eq!(err_injected.code, "E_OPTB_UNPINNED_BASE_DECL");
}
