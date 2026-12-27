#![forbid(unsafe_code)]
//! Wave 23 Track 3: Live Sandboxed Triple-Kernel Option B T1_NATIVE_BYTES Proof
//! for Real AArch64+NEON `noble_blake3_compress` (448 B, 112 instructions, 0 B stack).
//!
//! Exercises the full hardened Option B certification pipeline LIVE on
//! `verification/gpu-lower/proofs/Aarch64Blake3ByteProof.lean`:
//! 1. Verifies the 448-byte AArch64+NEON machine-code kernel matches exact pinned BLAKE3
//!    `9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a` byte-for-byte.
//! 2. Elaborates & exports `Aarch64Blake3ByteProof.lean` (anchored strictly on `NobleBaseDefs`)
//!    inside `bwrap` + `prlimit` + cBPF `seccomp` via `elaborate_and_export_in_sandbox_sealed`.
//! 3. Runs `verify_option_b_export_file` enforcing:
//!    - Pinned `NobleBaseDefs` closure (`OptionBPinnedBaseClosure::compiled_in_noble_base_defs()`)
//!    - Exact chunked + flat byte-list evaluation (`ByteListMatchingBlake3`) matching the 448 B digest
//!    - Exact structural AST binding on the strengthened
//!      `Aarch64Blake3ByteProof.aarch64_blake3_option_b_cert`, whose conjuncts are the exact
//!      execution/instruction-derived-trace obligations, the instruction-derived CT obligation,
//!      and the 448 B / 0 B stack facts (frozen by transitive Merkle pins of the obligation defs)
//!    - All 5 four-layer identity defs (`spec_id`, `contract_id`, `abi_id`, `candidate_ssa`, `artifact`)
//!    - `StatementChecked` depth and `LegacyCallerSupplied` authority, never consumer authority
//!    - Fail-closed controls: 1-bit `artifact_blake3`, weak-target AST, missing-CT AST and
//!      falsified static-stack pin
//! 4. Replays ALL exported AArch64 theorems (machine-byte refinement, op=2 CV refinement,
//!    official empty/64B/multichunk KATs, instruction-derived CT security, invalid-op `-44`
//!    rejection, both 1-bit instruction-word tamper controls, 0 B stack bound, and Option B cert)
//!    LIVE across ALL THREE independent kernels:
//!    `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`, and
//!    `leanchecker-paranoid --fresh --from-export`.
//! 5. Mints and revalidates an SP 800-208 LMS-bound `ReleaseReceipt` under
//!    `ReleasePolicy::pinned_435_legacy_compat()`.

use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{
    canonical_spec_manifest_signing_message, encode_hex, shake256_32, LmsPublicKey, LmsSignature,
    LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox_sealed, replay_option_b_export_triple_kernel_with_jobs,
    verify_option_b_export_file, ConRonJobs, OptionBExpectedDef, OptionBExpectedDefValue,
    OptionBExprAst, OptionBPinnedBaseClosure, OptionBSandboxPolicy, OptionBStatementAuthority,
    OptionBTargetBinding, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
    OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, verify_spec_profile_manifest, HardeningPolicy,
    SpecProfileIdentityInput, UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    BaseOleanCachePolicy, BaseOleanClosure, PinnedToolchain, ReleaseChecker, ReleasePolicy,
    UntrustedReceipt, VerificationDepth, VerifiedBaseOleanStage, RELEASE_NANODA_STACK_BYTES,
    RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL,
};

/// Exact 448-byte (112 x 32-bit LE) ARMv8-A AArch64+NEON `noble_blake3_compress` machine code
/// embedded verbatim in both `Aarch64Blake3ByteProof.lean` and `libnoble_crypto_fat.npkg`.
const AARCH64_BLAKE3_BYTES: [u8; 448] = [
    0x5f, 0x04, 0x00, 0xf1, 0x60, 0x00, 0x00, 0x54, 0x5f, 0x08, 0x00, 0xf1, 0x61, 0x0d, 0x00, 0x54,
    0x00, 0x00, 0xc0, 0x3d, 0x01, 0x04, 0xc0, 0x3d, 0x14, 0x1c, 0xa0, 0x4e, 0x35, 0x1c, 0xa1, 0x4e,
    0xe4, 0xcc, 0x9c, 0xd2, 0x24, 0x41, 0xad, 0xf2, 0xa4, 0xd0, 0xd5, 0xf2, 0xe4, 0x6c, 0xf7, 0xf2,
    0x45, 0x6e, 0x9e, 0xd2, 0xc5, 0x8d, 0xa7, 0xf2, 0x45, 0xa7, 0xde, 0xf2, 0xe5, 0xa9, 0xf4, 0xf2,
    0x82, 0x1c, 0x08, 0x4e, 0xa2, 0x1c, 0x18, 0x4e, 0x03, 0x08, 0xc0, 0x3d, 0x24, 0x00, 0xc0, 0x3d,
    0x25, 0x04, 0xc0, 0x3d, 0x26, 0x08, 0xc0, 0x3d, 0x27, 0x0c, 0xc0, 0x3d, 0xe6, 0x00, 0x80, 0xd2,
    0x90, 0x18, 0x85, 0x4e, 0x91, 0x58, 0x85, 0x4e, 0x00, 0x84, 0xa1, 0x4e, 0x00, 0x84, 0xb0, 0x4e,
    0x63, 0x1c, 0x20, 0x6e, 0x63, 0x08, 0x60, 0x6e, 0x42, 0x84, 0xa3, 0x4e, 0x21, 0x1c, 0x22, 0x6e,
    0x36, 0x04, 0x34, 0x6f, 0x21, 0x54, 0x34, 0x4f, 0xc1, 0x1e, 0xa1, 0x4e, 0x00, 0x84, 0xa1, 0x4e,
    0x00, 0x84, 0xb1, 0x4e, 0x63, 0x1c, 0x20, 0x6e, 0x76, 0x04, 0x38, 0x6f, 0x63, 0x54, 0x38, 0x4f,
    0xc3, 0x1e, 0xa3, 0x4e, 0x42, 0x84, 0xa3, 0x4e, 0x21, 0x1c, 0x22, 0x6e, 0x36, 0x04, 0x39, 0x6f,
    0x21, 0x54, 0x39, 0x4f, 0xc1, 0x1e, 0xa1, 0x4e, 0x21, 0x20, 0x01, 0x6e, 0x42, 0x40, 0x02, 0x6e,
    0x63, 0x60, 0x03, 0x6e, 0xd0, 0x18, 0x87, 0x4e, 0xd1, 0x58, 0x87, 0x4e, 0x00, 0x84, 0xa1, 0x4e,
    0x00, 0x84, 0xb0, 0x4e, 0x63, 0x1c, 0x20, 0x6e, 0x63, 0x08, 0x60, 0x6e, 0x42, 0x84, 0xa3, 0x4e,
    0x21, 0x1c, 0x22, 0x6e, 0x36, 0x04, 0x34, 0x6f, 0x21, 0x54, 0x34, 0x4f, 0xc1, 0x1e, 0xa1, 0x4e,
    0x00, 0x84, 0xa1, 0x4e, 0x00, 0x84, 0xb1, 0x4e, 0x63, 0x1c, 0x20, 0x6e, 0x76, 0x04, 0x38, 0x6f,
    0x63, 0x54, 0x38, 0x4f, 0xc3, 0x1e, 0xa3, 0x4e, 0x42, 0x84, 0xa3, 0x4e, 0x21, 0x1c, 0x22, 0x6e,
    0x36, 0x04, 0x39, 0x6f, 0x21, 0x54, 0x39, 0x4f, 0xc1, 0x1e, 0xa1, 0x4e, 0x21, 0x60, 0x01, 0x6e,
    0x42, 0x40, 0x02, 0x6e, 0x63, 0x20, 0x03, 0x6e, 0x90, 0x44, 0x04, 0x6e, 0xb0, 0x44, 0x0c, 0x6e,
    0x90, 0x64, 0x14, 0x6e, 0xd0, 0x44, 0x1c, 0x6e, 0xb1, 0x64, 0x04, 0x6e, 0x91, 0x04, 0x0c, 0x6e,
    0xb1, 0x04, 0x14, 0x6e, 0xf1, 0x24, 0x1c, 0x6e, 0x92, 0x24, 0x04, 0x6e, 0xd2, 0x64, 0x0c, 0x6e,
    0xf2, 0x04, 0x14, 0x6e, 0xb2, 0x24, 0x1c, 0x6e, 0xd3, 0x24, 0x04, 0x6e, 0xf3, 0x44, 0x0c, 0x6e,
    0xf3, 0x64, 0x14, 0x6e, 0xd3, 0x04, 0x1c, 0x6e, 0x04, 0x1e, 0xb0, 0x4e, 0x25, 0x1e, 0xb1, 0x4e,
    0x46, 0x1e, 0xb2, 0x4e, 0x67, 0x1e, 0xb3, 0x4e, 0xc6, 0x04, 0x00, 0xf1, 0x21, 0xf7, 0xff, 0x54,
    0x00, 0x1c, 0x22, 0x6e, 0x21, 0x1c, 0x23, 0x6e, 0x20, 0x10, 0x80, 0x3d, 0x21, 0x14, 0x80, 0x3d,
    0x5f, 0x04, 0x00, 0xf1, 0xe1, 0x00, 0x00, 0x54, 0x42, 0x1c, 0x34, 0x6e, 0x63, 0x1c, 0x35, 0x6e,
    0x22, 0x18, 0x80, 0x3d, 0x23, 0x1c, 0x80, 0x3d, 0x00, 0x08, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6,
    0x00, 0x04, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6, 0x60, 0x05, 0x80, 0x92, 0xc0, 0x03, 0x5f, 0xd6,
];

const EXPECTED_AARCH64_BLAKE3_HEX: &str =
    "9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a";

const AARCH64_CERT_THM: &str = "Aarch64Blake3ByteProof.aarch64_blake3_option_b_cert";
const AARCH64_CHUNKS_DEF: &str = "Aarch64Blake3ByteProof.aarch64Blake3Chunks";
const AARCH64_BYTES_DEF: &str = "Aarch64Blake3ByteProof.aarch64Blake3Bytes";
const AARCH64_STATIC_STACK_DEF: &str = "Aarch64Blake3ByteProof.aarch64Blake3StaticStackBytes";
const AARCH64_OP1_EXEC_DEF: &str = "Aarch64Blake3ByteProof.aarch64Blake3Op1Obligation";
const AARCH64_OP2_EXEC_DEF: &str = "Aarch64Blake3ByteProof.aarch64Blake3Op2Obligation";
const AARCH64_CT_DEF: &str = "Aarch64Blake3ByteProof.aarch64Blake3CtObligation";
const AARCH64_OP1_EXEC_THM: &str = "Aarch64Blake3ByteProof.aarch64_blake3_op1_obligation";
const AARCH64_OP2_EXEC_THM: &str = "Aarch64Blake3ByteProof.aarch64_blake3_op2_obligation";
const AARCH64_CT_THM: &str = "Aarch64Blake3ByteProof.aarch64_blake3_ct_obligation";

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

fn cache_root() -> PathBuf {
    std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var_os("HOME").expect("HOME set for cache")).join(".cache")
        })
        .join("noble-pcc")
        .join("base-oleans")
}

fn decode_hex32(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64);
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for (idx, slot) in out.iter_mut().enumerate() {
        let nib = |b: u8| match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            other => panic!("invalid hex byte {other}"),
        };
        *slot = (nib(bytes[idx * 2]) << 4) | nib(bytes[idx * 2 + 1]);
    }
    out
}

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
            buf[22 + idx * 32..22 + (idx + 1) * 32].copy_from_slice(z);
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
        let mut buf = [0u8; 16 + 4 + 2 + 64];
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
                let i_u16 = u16::try_from(i).expect("LMOTS_P fits");
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                *z_slot = tmp;
            }
            let kc = Self::derive_kc(&tree_i, &q_be, &zs);
            nodes[usize::try_from(LMS_MAX_LEAVES + q).expect("leaf idx")] =
                Self::leaf_hash(&tree_i, q, &kc);
        }
        for r in (1..usize::try_from(LMS_MAX_LEAVES).expect("max leaves")).rev() {
            nodes[r] = Self::internal_hash(
                &tree_i,
                u32::try_from(r).expect("node idx"),
                &nodes[2 * r],
                &nodes[2 * r + 1],
            );
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS pk")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_cksm = Self::q_with_cksm(&shake256_32(&q_in));
        let mut sig = Vec::with_capacity(4 + 4 + 32 + LMOTS_P * 32 + 4 + LMS_TREE_H * 32);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let i_u16 = u16::try_from(i).expect("i fits");
            let mut tmp = Self::derive_ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("node");
        for _ in 0..LMS_TREE_H {
            sig.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS sig")
    }
}

fn sign_manifest(
    signer: &TestLmsSigner,
    q: u32,
    (spec_id, contract_id, abi_id): ([u8; 32], [u8; 32], [u8; 32]),
    semantics_closure_blake3: [u8; 32],
    target_theorem_ast_blake3: [u8; 32],
) -> UntrustedSpecProfileManifest {
    let id_in = SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        allowed_sw_imports: Vec::new(),
        max_stack_bytes: 0,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
    };
    let mb3 = compute_spec_profile_manifest_blake3(&id_in);
    let msg = canonical_spec_manifest_signing_message(&mb3, &spec_id, &contract_id, &abi_id);
    let sig = signer.sign(q, [u8::try_from(q).expect("small q"); 32], &msg);
    UntrustedSpecProfileManifest {
        schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        semantics_closure_blake3: encode_hex(&semantics_closure_blake3),
        target_theorem_ast_blake3: encode_hex(&target_theorem_ast_blake3),
        allowed_sw_imports: Vec::new(),
        max_stack_bytes: 0,
        max_unverified_rx_bytes: 0,
        hardening_policy: HardeningPolicy::strict_all(),
        manifest_blake3: encode_hex(&mb3),
        signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
        lms_signature_hex: sig.to_hex(),
        display_metadata: None,
    }
}

fn c(name: &str) -> OptionBExprAst {
    OptionBExprAst::Const(name.to_string())
}

fn nat_lit(n: u64) -> OptionBExprAst {
    let s = n.to_string();
    OptionBExprAst::app_chain(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBExprAst::NatVal(s.clone()),
            OptionBExprAst::app(c("instOfNatNat"), OptionBExprAst::NatVal(s)),
        ],
    )
}

fn bv64_ty() -> OptionBExprAst {
    OptionBExprAst::app(c("BitVec"), nat_lit(64))
}

fn bv64_lit(v: u64) -> OptionBExprAst {
    OptionBExprAst::app_chain(c("BitVec.ofNat"), vec![nat_lit(64), nat_lit(v)])
}

fn ast_list(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = OptionBExprAst::app(c("List.nil"), elem_ty.clone());
    for elem in elems.into_iter().rev() {
        acc = OptionBExprAst::app_chain(c("List.cons"), vec![elem_ty.clone(), elem, acc]);
    }
    acc
}

/// The superseded weak target: a length fact plus equality of a three-event *prescribed* trace
/// function on equal pairs. It never runs the machine. Kept only as a fail-closed negative
/// control: the strengthened target MUST NOT accept it.
fn old_weak_aarch64_cert_ast() -> OptionBExprAst {
    let bv64 = bv64_ty();
    let prod_bv = OptionBExprAst::app_chain(c("Prod"), vec![bv64.clone(), bv64.clone()]);
    let flat_bytes = OptionBExprAst::app_chain(
        c("List.flatten"),
        vec![c("UInt8"), c(AARCH64_CHUNKS_DEF)],
    );
    let len_eq = OptionBExprAst::app_chain(
        c("Eq"),
        vec![
            c("Nat"),
            OptionBExprAst::app_chain(c("List.length"), vec![c("UInt8"), flat_bytes]),
            nat_lit(448),
        ],
    );

    let pub_eq = OptionBExprAst::Lam {
        ty: Box::new(prod_bv.clone()),
        body: Box::new(OptionBExprAst::Lam {
            ty: Box::new(prod_bv.clone()),
            body: Box::new(OptionBExprAst::app_chain(
                c("Eq"),
                vec![
                    prod_bv.clone(),
                    OptionBExprAst::BVar(1),
                    OptionBExprAst::BVar(0),
                ],
            )),
        }),
    };

    let p_fst = OptionBExprAst::app_chain(
        c("Prod.fst"),
        vec![bv64.clone(), bv64.clone(), OptionBExprAst::BVar(0)],
    );
    let p_snd = OptionBExprAst::app_chain(
        c("Prod.snd"),
        vec![bv64.clone(), bv64.clone(), OptionBExprAst::BVar(0)],
    );
    let p_snd_plus_64 = OptionBExprAst::app_chain(
        c("HAdd.hAdd"),
        vec![
            bv64.clone(),
            bv64.clone(),
            bv64.clone(),
            OptionBExprAst::app_chain(
                c("instHAdd"),
                vec![bv64.clone(), OptionBExprAst::app(c("BitVec.instAdd"), nat_lit(64))],
            ),
            p_snd,
            bv64_lit(64),
        ],
    );
    let ev = c("NobleBaseDefs.CtLeakEvent");
    let events = ast_list(
        &ev,
        vec![
            OptionBExprAst::app(c("NobleBaseDefs.CtLeakEvent.fetchPc"), nat_lit(0)),
            OptionBExprAst::app_chain(
                c("NobleBaseDefs.CtLeakEvent.memLoad"),
                vec![p_fst, nat_lit(16)],
            ),
            OptionBExprAst::app_chain(
                c("NobleBaseDefs.CtLeakEvent.memStore"),
                vec![p_snd_plus_64, nat_lit(16)],
            ),
        ],
    );
    let trace_of = OptionBExprAst::Lam {
        ty: Box::new(prod_bv.clone()),
        body: Box::new(OptionBExprAst::app_chain(
            c("Option.some"),
            vec![c("NobleBaseDefs.CtTrace"), events],
        )),
    };
    let ct_thm = OptionBExprAst::app_chain(
        c("NobleBaseDefs.CtSecretIndependent"),
        vec![prod_bv, pub_eq, trace_of],
    );

    OptionBExprAst::app_chain(c("And"), vec![len_eq, ct_thm])
}

/// Consumer-owned exact Lean 4.35 AST of the strengthened target
/// `Aarch64Blake3ByteProof.aarch64_blake3_option_b_cert`:
/// `aarch64Blake3Op1Obligation ∧ aarch64Blake3Op2Obligation ∧ aarch64Blake3CtObligation ∧
///  aarch64Blake3Bytes.length = 448 ∧ aarch64Blake3StaticStackBytes = 0`
/// (right-associative `And`).
///
/// The obligation facts are named propositions whose content — exact `execAarch64Trace`
/// execution of the 448-byte artifact, equality with the instruction-derived
/// `aarch64Blake3ExpectedTraceOp1/Op2` traces, the `blake3CompressSpecBytes` result, AAPCS64
/// callee-saved preservation, frame/stack bounds, and instruction-derived trace independence —
/// is bound by their frozen transitive Merkle pins in `compiled_in_noble_base_defs()`. A theorem
/// that only states a length and a prescribed three-event trace no longer has this type.
fn expected_aarch64_cert_ast() -> OptionBExprAst {
    let and = |lhs: OptionBExprAst, rhs: OptionBExprAst| {
        OptionBExprAst::app_chain(c("And"), vec![lhs, rhs])
    };
    let len_eq = OptionBExprAst::app_chain(
        c("Eq"),
        vec![
            c("Nat"),
            OptionBExprAst::app_chain(
                c("List.length"),
                vec![c("UInt8"), c(AARCH64_BYTES_DEF)],
            ),
            nat_lit(448),
        ],
    );
    let stack_eq = OptionBExprAst::app_chain(
        c("Eq"),
        vec![c("Nat"), c(AARCH64_STATIC_STACK_DEF), nat_lit(0)],
    );
    and(
        c(AARCH64_OP1_EXEC_DEF),
        and(
            c(AARCH64_OP2_EXEC_DEF),
            and(c(AARCH64_CT_DEF), and(len_eq, stack_eq)),
        ),
    )
}

/// Negative-control AST: every strengthened obligation except the constant-time fact.
fn no_ct_aarch64_cert_ast() -> OptionBExprAst {
    let and = |lhs: OptionBExprAst, rhs: OptionBExprAst| {
        OptionBExprAst::app_chain(c("And"), vec![lhs, rhs])
    };
    let len_eq = OptionBExprAst::app_chain(
        c("Eq"),
        vec![
            c("Nat"),
            OptionBExprAst::app_chain(
                c("List.length"),
                vec![c("UInt8"), c(AARCH64_BYTES_DEF)],
            ),
            nat_lit(448),
        ],
    );
    let stack_eq = OptionBExprAst::app_chain(
        c("Eq"),
        vec![c("Nat"), c(AARCH64_STATIC_STACK_DEF), nat_lit(0)],
    );
    and(
        c(AARCH64_OP1_EXEC_DEF),
        and(c(AARCH64_OP2_EXEC_DEF), and(len_eq, stack_eq)),
    )
}

fn render_binding_defs(binding: &OptionBTargetBinding) -> String {
    format!(
        concat!(
            "\ndef {spec_def} : String := \"{spec}\"\n",
            "def {contract_def} : String := \"{contract}\"\n",
            "def {abi_def} : String := \"{abi}\"\n",
            "def {ssa_def} : String := \"{ssa}\"\n",
            "def {art_def} : String := \"{art}\"\n",
        ),
        spec_def = OPTB_BINDING_DEF_SPEC_ID,
        contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
        abi_def = OPTB_BINDING_DEF_ABI_ID,
        ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
        art_def = OPTB_BINDING_DEF_ARTIFACT,
        spec = encode_hex(&binding.spec_id),
        contract = encode_hex(&binding.contract_id),
        abi = encode_hex(&binding.abi_id),
        ssa = encode_hex(&binding.candidate_ssa_blake3),
        art = encode_hex(&binding.artifact_blake3),
    )
}

#[test]
fn live_aarch64_blake3_t1_native_bytes_triple_kernel_option_b_proof() {
    // 1. Assert verbatim 448-byte AArch64+NEON kernel matches pinned artifact_blake3!
    let artifact_blake3 = *blake3::hash(&AARCH64_BLAKE3_BYTES).as_bytes();
    assert_eq!(AARCH64_BLAKE3_BYTES.len(), 448);
    assert_eq!(
        encode_hex(&artifact_blake3),
        EXPECTED_AARCH64_BLAKE3_HEX,
        "AArch64 BLAKE3 448 B machine-code digest MUST match pinned artifact_blake3",
    );

    let lean_bin = Path::new(DEFAULT_LEAN_BIN);
    if !lean_bin.exists() || !Path::new("/run/current-system/sw/bin/bwrap").exists() {
        eprintln!("[W23-AARCH64-T1] pinned Lean 4.35 or bwrap unavailable; skipping live sandbox run");
        return;
    }

    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), lean_bin.to_str().unwrap(), &LeanTrustOptions::default())
        .expect("verify pinned Lean 4.35 triple-kernel toolchain");
    let proof_dir = repo_root().join("verification/gpu-lower/proofs");
    let staged_nbd = VerifiedBaseOleanStage::load_or_build(&noble_os_port::StdHostIoPort::new(), 
        &toolchain,
        proof_dir.to_str().unwrap(),
        BaseOleanClosure::NobleBaseDefs,
        BaseOleanCachePolicy::CustomCacheRoot(cache_root().to_string_lossy().into_owned()),
    )
    .expect("stage NobleBaseDefs verified base oleans");

    // Hardened bwrap + prlimit + cBPF seccomp policy with 180s CPU/wall headroom for full 7-round proof.
    let policy = OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new())
        .expect("default hardened sandbox policy")
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("valid hardened sandbox quotas");

    let proof_src_base = fs::read_to_string(proof_dir.join("Aarch64Blake3ByteProof.lean"))
        .expect("read Aarch64Blake3ByteProof.lean");
    let pinned_nbd = OptionBPinnedBaseClosure::compiled_in_noble_base_defs();

    let binding = OptionBTargetBinding {
        spec_id: *blake3::hash(b"noble-spec/v1:blake3-compress-7round").as_bytes(),
        contract_id: *blake3::hash(b"noble-contract/v1:blake3-compress:ctx48-io128").as_bytes(),
        abi_id: *blake3::hash(b"noble-abi/v1:aarch64-neon-aapcs64:stack0").as_bytes(),
        candidate_ssa_blake3: *blake3::hash(proof_src_base.as_bytes()).as_bytes(),
        artifact_blake3,
        theorem_name: AARCH64_CERT_THM.to_string(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: AARCH64_CHUNKS_DEF.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: true,
                    expected_blake3: artifact_blake3,
                    expected_len: AARCH64_BLAKE3_BYTES.len(),
                },
            },
            OptionBExpectedDef {
                name: AARCH64_BYTES_DEF.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: false,
                    expected_blake3: artifact_blake3,
                    expected_len: AARCH64_BLAKE3_BYTES.len(),
                },
            },
            OptionBExpectedDef {
                name: AARCH64_STATIC_STACK_DEF.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(nat_lit(0)),
            },
        ],
    };
    let expected_ast = expected_aarch64_cert_ast();
    let full_src = format!("{proof_src_base}{}", render_binding_defs(&binding));

    // Export pinned NobleBaseDefs roots + ALL AArch64 T1_NATIVE_BYTES theorems so ALL 3 independent kernels replay every single one!
    let export_roots: [&str; 44] = [
        "NobleBaseDefs.evalStoreWorldProg",
        "NobleBaseDefs.SWEntryPreSat",
        "NobleBaseDefs.CtSecretIndependent",
        "NobleBaseDefs.memFramePreserved",
        "NobleBaseDefs.MemAbiInitState",
        "NobleBaseDefs.EntryPreSat",
        "NobleBaseDefs.StackMemDisjoint",
        "NobleBaseDefs.linkTableWellFormed",
        "NobleBaseDefs.mkLinkEnv",
        "NobleBaseDefs.seqSWStmts",
        "NobleBaseDefs.condMem",
        "NobleBaseDefs.spanAuthorized",
        "NobleBaseDefs.readU64",
        "NobleBaseDefs.writeU64",
        "NobleBaseDefs.CtLeakEvent",
        "NobleBaseDefs.CtTrace",
        AARCH64_CERT_THM,
        "Aarch64Blake3ByteProof.aarch64_blake3_exec_refines_spec",
        "Aarch64Blake3ByteProof.aarch64_blake3_op2_refines_spec",
        "Aarch64Blake3ByteProof.aarch64_blake3_empty_kat",
        "Aarch64Blake3ByteProof.aarch64_blake3_64b_kat",
        "Aarch64Blake3ByteProof.aarch64_blake3_multichunk_kat",
        "Aarch64Blake3ByteProof.aarch64_blake3_ct_secret_independent",
        "Aarch64Blake3ByteProof.aarch64_blake3_invalid_op_fails_closed",
        "Aarch64Blake3ByteProof.aarch64_blake3_tamper_ret_1bit_rejected",
        "Aarch64Blake3ByteProof.aarch64_blake3_tamper_rev32_1bit_rejected",
        "Aarch64Blake3ByteProof.aarch64_blake3_static_stack_bound",
        "Aarch64Blake3ByteProof.aarch64_blake3_bytes_length",
        "Aarch64Blake3ByteProof.aarch64_blake3_all_112_words_decode",
        "Aarch64Blake3ByteProof.aarch64_blake3_decoded_inst_count",
        AARCH64_CHUNKS_DEF,
        AARCH64_BYTES_DEF,
        AARCH64_STATIC_STACK_DEF,
        AARCH64_OP1_EXEC_DEF,
        AARCH64_OP2_EXEC_DEF,
        AARCH64_CT_DEF,
        AARCH64_OP1_EXEC_THM,
        AARCH64_OP2_EXEC_THM,
        AARCH64_CT_THM,
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];

    // 2. Live sandboxed elaboration + export inside bwrap + prlimit + cBPF seccomp.
    let t_elab = Instant::now();
    let sandbox_export = elaborate_and_export_in_sandbox_sealed(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "Aarch64Blake3ByteProof",
        &full_src,
        &export_roots,
        Some(staged_nbd.path()),
    )
    .expect("sandboxed Lean 4.35 elaboration + export of Aarch64Blake3ByteProof MUST succeed");
    let elab_ms = t_elab.elapsed().as_millis();

    // 3. Exact ExportDag AST + ByteListMatchingBlake3 + NobleBaseDefs closure verification.
    let verified = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        sandbox_export.sealed_export(),
        &binding,
        &expected_ast,
        &pinned_nbd,
    )
    .expect("Option B ExportDag audit + 448 B AArch64 BLAKE3 binding MUST pass");
    assert_eq!(verified.binding().artifact_blake3, artifact_blake3);
    // Generic export checking is a statement/replay diagnostic, never consumer authority.
    assert_eq!(
        verified.verification_depth(),
        VerificationDepth::StatementChecked,
        "generic Option B export checking MUST stay diagnostics-only (statement_checked)"
    );
    assert_eq!(
        verified.statement_authority(),
        OptionBStatementAuthority::LegacyCallerSupplied,
        "generic Option B export checking MUST NOT claim a consumer-generated statement"
    );

    // Negative control: 1-bit flipped expected artifact_blake3 MUST fail closed!
    let mut bad_blake3 = artifact_blake3;
    bad_blake3[0] ^= 0x01;
    let mut bad_binding = binding.clone();
    bad_binding.artifact_blake3 = bad_blake3;
    bad_binding.expected_defs[0].expected = OptionBExpectedDefValue::ByteListMatchingBlake3 {
        is_chunked_list: true,
        expected_blake3: bad_blake3,
        expected_len: AARCH64_BLAKE3_BYTES.len(),
    };
    let bad_err = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        sandbox_export.sealed_export(),
        &bad_binding,
        &expected_ast,
        &pinned_nbd,
    )
    .expect_err("1-bit tampered artifact_blake3 MUST fail closed");
    assert_eq!(bad_err.code, "E_OPTB_BINDING_MISMATCH");

    // The superseded weak target (length + prescribed three-event trace) MUST NOT discharge the
    // strengthened claim.
    let weak_err = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        sandbox_export.sealed_export(),
        &binding,
        &old_weak_aarch64_cert_ast(),
        &pinned_nbd,
    )
    .expect_err("length + prescribed-trace weak target AST MUST be rejected");
    assert_eq!(
        weak_err.code, "E_OPTB_PROPOSITION_MISMATCH",
        "weak target MUST fail as a structural proposition mismatch: {weak_err}"
    );

    // Omitting the instruction-derived constant-time obligation MUST fail.
    let no_ct_err = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        sandbox_export.sealed_export(),
        &binding,
        &no_ct_aarch64_cert_ast(),
        &pinned_nbd,
    )
    .expect_err("target AST without the constant-time obligation MUST be rejected");
    assert_eq!(no_ct_err.code, "E_OPTB_PROPOSITION_MISMATCH", "err={no_ct_err}");

    // A falsified zero-byte static-stack pin MUST fail.
    let mut bad_stack_binding = binding.clone();
    bad_stack_binding.expected_defs[2].expected =
        OptionBExpectedDefValue::ExactDefValueAst(nat_lit(1));
    let stack_err = verify_option_b_export_file(&noble_os_port::StdHostIoPort::new(), 
        sandbox_export.sealed_export(),
        &bad_stack_binding,
        &expected_ast,
        &pinned_nbd,
    )
    .expect_err("wrong static-stack pin MUST fail closed");
    assert_eq!(
        stack_err.code, "E_OPTB_EXPECTED_DEF_VALUE_MISMATCH",
        "stack pin tamper MUST fail as a pinned-def value mismatch: {stack_err}"
    );

    // 4. Live triple-kernel independent replay: nanoda_bin (8 MiB) + con-ron --jobs=1 + leanchecker-paranoid!
    let t_replay = Instant::now();
    let verdict = replay_option_b_export_triple_kernel_with_jobs(&noble_os_port::StdHostIoPort::new(), 
        &verified,
        &toolchain,
        180_000,
        ConRonJobs::new(1).expect("valid con-ron jobs=1"),
    )
    .expect("live triple-kernel Option B replay of Aarch64Blake3ByteProof MUST pass");
    let replay_ms = t_replay.elapsed().as_millis();

    // 5. Mint & revalidate SP 800-208 LMS-bound ReleaseReceipt under ReleasePolicy::pinned_435_legacy_compat().
    let signer = TestLmsSigner::from_seed([0xA6u8; 16], [0x64u8; 32]);
    let pubkey = signer.public_key();
    let manifest_untrusted = sign_manifest(
        &signer,
        0,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_nbd.closure_blake3(),
        verified.target_theorem_ast_blake3(),
    );
    let verified_manifest = verify_spec_profile_manifest(&manifest_untrusted, &pubkey, &[])
        .expect("verify LMS spec profile manifest");
    let receipt = ReleaseChecker::new(toolchain, 180_000, None)
        .certify_verified_option_b(&verified, &verdict, &verified_manifest)
        .expect("mint AArch64 T1_NATIVE_BYTES ReleaseReceipt");

    assert_eq!(receipt.schema(), RELEASE_RECEIPT_SCHEMA);
    assert_eq!(receipt.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(receipt.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert_eq!(receipt.artifact_blake3(), EXPECTED_AARCH64_BLAKE3_HEX);
    assert_eq!(
        receipt.verification_depth(),
        VerificationDepth::StatementChecked,
        "the generic export route MUST NOT mint a compilation/spec-depth receipt"
    );
    assert_eq!(
        receipt.statement_authority(),
        Some(OptionBStatementAuthority::LegacyCallerSupplied),
        "the generic export route MUST NOT carry consumer statement authority"
    );

    let rjson = receipt.to_json_string();
    let untrusted_r: UntrustedReceipt = UntrustedReceipt::from_json_str(&rjson).expect("deserialize receipt");
    let revalidated = untrusted_r
        .revalidate_against(
            &ReleasePolicy::pinned_435_legacy_compat(),
            artifact_blake3,
            decode_hex32(receipt.claim_id()),
        )
        .expect("revalidate AArch64 T1_NATIVE_BYTES ReleaseReceipt against pinned_435");
    assert_eq!(revalidated.receipt_blake3(), receipt.receipt_blake3());

    println!(
        "[W23-AARCH64-T1 PASS] bytes={} artifact_blake3={} elab_ms={elab_ms} replay_ms={replay_ms} \
         dag_decls={} con_ron_decls={} receipt_blake3={} depth={} neg_controls=weak/no-ct/stack-digest",
        AARCH64_BLAKE3_BYTES.len(),
        EXPECTED_AARCH64_BLAKE3_HEX,
        verified.dag_decl_count(),
        receipt.con_ron_declarations_checked(),
        receipt.receipt_blake3(),
        receipt.verification_depth().as_str(),
    );
}
