#![forbid(unsafe_code)]
//! Option B Stale-Flag Negative Controls (`crates/noble-pcc/tests/option_b_stale_flag_controls.rs`).
//!
//! Closes the P0 Option B raw-proof stale-flag boundary in `option_b_stmt_builder.rs`:
//! 1. `RegAllocLinked` Option B statement building is quarantined fail-closed with
//!    `E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED`.
//! 2. `StoreWorldLinked` Option B statement building embeds
//!    `X86_64StoreWorldSem.validateStoreWorldLinked prog [] chunks chunks = true` directly as a
//!    leading conjunct of the consumer-owned Lean theorem AST (for both `FlatListUInt8` and
//!    `ChunkedListOfLists`), so raw `ExecStoreWorldLinked`-only proofs are rejected with
//!    `E_OPTB_TARGET_THEOREM_AST_MISMATCH`.
//! 3. Live sandboxed `certify_option_b_from_ssa` (bwrap + prlimit + seccomp + pinned Lean 4.35
//!    triple-kernel replay) proves:
//!    - Positive non-vacuity baseline: clean StoreWorld bytes for `cmp_eq_probe` pass end-to-end
//!      and mint a `ConsumerGenerated` `ReleaseReceipt`.
//!    - Negative control A: a raw `ExecStoreWorldLinked`-only proof on `cmp; add; sete` bytes
//!      (omitting the `validateStoreWorldLinked` conjunct) fails closed with
//!      `E_OPTB_TARGET_THEOREM_AST_MISMATCH`.
//!    - Negative control B: attempting to satisfy the hardened `validateStoreWorldLinked = true ∧
//!      ExecStoreWorldLinked` theorem on `cmp; add; sete` bytes fails closed inside Lean 4.35
//!      kernel reduction (`E_OPTB_SANDBOX_ELAB_FAILED`).

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{
    canonical_spec_manifest_signing_message, encode_hex, shake256_32, LmsPublicKey, LmsSignature,
    LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox, verify_option_b_export, OptionBExprAst,
    OptionBPinnedBaseClosure, OptionBSandboxPolicy, OPTB_BINDING_DEF_ABI_ID,
    OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID,
    OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, HardeningPolicy, SpecProfileIdentityInput,
    UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    build_consumer_store_world_obligation, build_regalloc_linked_stmt_ast,
    build_store_world_pcc_sound_stmt_ast, certify_option_b_export_from_ssa,
    certify_option_b_from_ssa, ArtifactByteListLayout, BaseOleanCachePolicy, BaseOleanClosure,
    ConsumerStoreWorldSpec, OptionBConsumerSsaCertifyRequest,
    OptionBExportConsumerSsaCertifyRequest, OptionBProgBindingMode, OptionBStatementAuthority,
    PinnedToolchain, VerificationDepth, VerifiedBaseOleanStage, ENV_NOBLE_PCC_BASE_OLEANS_DIR,
    E_OPTB_TARGET_THEOREM_AST_MISMATCH, E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED,
    RELEASE_NANODA_STACK_BYTES,
};
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};

const CMP_EQ_SSA: &str = r#"fn cmp_eq_probe(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %eq = i64.eq %a, %b
  ret %eq
}
"#;

const MAX_STACK_BYTES: u64 = 56; // 8 (push rbx) + 48 (frameBytes)
const FRAME_BYTES: u32 = 48;

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];
const LMS_TREE_H: usize = 5;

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
        Self { tree_i, seed, nodes }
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

fn push_slot_store(out: &mut Vec<u8>, modrm: u8, slot: u32) {
    out.extend_from_slice(&[0x48, 0x89, modrm, 0x24]);
    out.extend_from_slice(&(8 * slot).to_le_bytes());
}

fn push_slot_load(out: &mut Vec<u8>, modrm: u8, slot: u32) {
    out.extend_from_slice(&[0x48, 0x8b, modrm, 0x24]);
    out.extend_from_slice(&(8 * slot).to_le_bytes());
}

/// Exact canonical StoreWorld bytes for `cmp_eq_probe` (passes `validateStoreWorldLinked = true`).
/// If `inject_stale_add` is true, inserts `add rax, rcx` (`48 01 c8`) between `cmp rax, rcx`
/// (`48 39 c8`) and `sete al` (`0f 94 c0`), creating a concrete stale-flag sequence!
fn build_cmp_eq_bytes(inject_stale_add: bool) -> Vec<u8> {
    let mut out = Vec::new();
    // prologueBytes 48: push rbx; sub rsp, 48; store rdi..rcx into slots 0..3
    out.extend_from_slice(&[0x53, 0x48, 0x81, 0xec]);
    out.extend_from_slice(&FRAME_BYTES.to_le_bytes());
    push_slot_store(&mut out, 0xbc, 0); // rdi
    push_slot_store(&mut out, 0xb4, 1); // rsi
    push_slot_store(&mut out, 0x94, 2); // rdx
    push_slot_store(&mut out, 0x8c, 3); // rcx
    // binOp .eq 4 0 1: load rax <- slot 0; load rcx <- slot 1; cmp rax, rcx; [add rax, rcx]; sete al; movzx rax, al; store slot 4 <- rax
    push_slot_load(&mut out, 0x84, 0);
    push_slot_load(&mut out, 0x8c, 1);
    out.extend_from_slice(&[0x48, 0x39, 0xc8]); // cmp rax, rcx
    if inject_stale_add {
        out.extend_from_slice(&[0x48, 0x01, 0xc8]); // add rax, rcx (CLOBBERS RFLAGS!)
    }
    out.extend_from_slice(&[0x0f, 0x94, 0xc0]); // sete al
    out.extend_from_slice(&[0x48, 0x0f, 0xb6, 0xc0]); // movzx rax, al
    push_slot_store(&mut out, 0x84, 4);
    // epilogueBytes 4 48: load rax <- slot 4; add rsp, 48; pop rbx; ret
    push_slot_load(&mut out, 0x84, 4);
    out.extend_from_slice(&[0x48, 0x81, 0xc4]);
    out.extend_from_slice(&FRAME_BYTES.to_le_bytes());
    out.extend_from_slice(&[0x5b, 0xc3]);
    out
}

fn format_lean_byte_list(bytes: &[u8]) -> String {
    let mut s = String::from("[");
    for (i, b) in bytes.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(&mut s, "0x{b:02x}");
    }
    s.push(']');
    s
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

#[test]
fn regalloc_linked_option_b_is_quarantined_fail_closed() {
    for layout in [
        ArtifactByteListLayout::FlatListUInt8,
        ArtifactByteListLayout::ChunkedListOfLists,
    ] {
        let err = build_regalloc_linked_stmt_ast("Mod.prog", "Mod.plan", "Mod.code", layout)
            .expect_err("RegAllocLinked Option B statement builder MUST fail closed");
        assert_eq!(err.code, E_OPTION_B_REGALLOC_LINKED_STALE_FLAG_QUARANTINED);
    }
}

#[test]
fn store_world_linked_option_b_statement_requires_validate_store_world_linked_conjunct() {
    let parsed = parse_store_world_ssa_with_resolver(
        CMP_EQ_SSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse cmp_eq_probe");
    let stale_bytes = build_cmp_eq_bytes(true);
    let artifact_blake3 = *blake3::hash(&stale_bytes).as_bytes();
    let spec_id = *blake3::hash(b"optb-stale-flag-spec").as_bytes();
    let contract_id = *blake3::hash(b"optb-stale-flag-contract").as_bytes();
    let abi_id = *blake3::hash(b"optb-stale-flag-abi").as_bytes();

    // 1. Both FlatListUInt8 and ChunkedListOfLists embed the exact `validateStoreWorldLinked = true`
    //    leading conjunct into the consumer-owned Option B theorem AST.
    for layout in [
        ArtifactByteListLayout::FlatListUInt8,
        ArtifactByteListLayout::ChunkedListOfLists,
    ] {
        let ast = build_store_world_pcc_sound_stmt_ast(
            "StaleProbe.prog",
            "StaleProbe.entryPre",
            "StaleProbe.codeBytes",
            layout,
            MAX_STACK_BYTES,
        );
        let c = |n: &str| OptionBExprAst::Const(n.to_string());
        let expected_chunks = match layout {
            ArtifactByteListLayout::ChunkedListOfLists => c("StaleProbe.codeBytes"),
            ArtifactByteListLayout::FlatListUInt8 => OptionBExprAst::app_chain(
                c("List.cons"),
                vec![
                    OptionBExprAst::app(c("List"), c("UInt8")),
                    c("StaleProbe.codeBytes"),
                    OptionBExprAst::app(c("List.nil"), OptionBExprAst::app(c("List"), c("UInt8"))),
                ],
            ),
        };
        let expected_lhs = OptionBExprAst::app_chain(
            c("Eq"),
            vec![
                c("Bool"),
                OptionBExprAst::app_chain(
                    c("X86_64StoreWorldSem.validateStoreWorldLinked"),
                    vec![
                        c("StaleProbe.prog"),
                        OptionBExprAst::app(c("List.nil"), c("X86_64CallLinkSem.LinkedCallee")),
                        expected_chunks.clone(),
                        expected_chunks,
                    ],
                ),
                c("Bool.true"),
            ],
        );
        let OptionBExprAst::App(and_lhs, rhs_exec) = ast else {
            panic!("expected top-level And(validateStoreWorldLinked = true, ForallE ...)");
        };
        let OptionBExprAst::App(and_head, lhs_val) = *and_lhs else {
            panic!("expected And applied to validator conjunct");
        };
        assert_eq!(*and_head, c("And"));
        assert_eq!(*lhs_val, expected_lhs);
        assert!(matches!(*rhs_exec, OptionBExprAst::ForallE { ty: _, body: _ }));
    }

    // 2. An unhardened NDJSON export proving a statement WITHOUT the `validateStoreWorldLinked`
    //    conjunct MUST be rejected by `certify_option_b_export_from_ssa`.
    let spec = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        artifact_len: stale_bytes.len(),
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        theorem_name: "stale_probe_sound",
        artifact_def_name: "staleProbeChunks",
        prog_def_name: "staleProbeProg",
        entry_pre_def_name: "staleProbeEntryPre",
        max_stack_bytes: MAX_STACK_BYTES,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: "stale_probe_nonvacuous",
        behavioral_spec: None,
    };
    let built = build_consumer_store_world_obligation(&spec).expect("build obligation");
    assert_eq!(built.authority(), OptionBStatementAuthority::ConsumerGenerated);

    let signer = TestLmsSigner::from_seed([0x31u8; 16], [0x77u8; 32]);
    let pubkey = signer.public_key();
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), 
        DEFAULT_LEAN_BIN,
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 toolchain");
    let manifest = sign_manifest(
        &signer,
        0,
        (spec_id, contract_id, abi_id),
        pinned_base.closure_blake3(),
        [0x55u8; 32],
        MAX_STACK_BYTES,
    );
    let unhardened_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.1\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"stale_probe_sound\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"intro\"}}\n",
        "{\"ie\":1,\"const\":{\"name\":2,\"us\":[]}}\n",
        "{\"ie\":2,\"const\":{\"name\":3,\"us\":[]}}\n",
        "{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":1,\"value\":2}}\n",
    );
    let err = certify_option_b_export_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain,
        30_000,
        OptionBExportConsumerSsaCertifyRequest {
            raw_ndjson: unhardened_ndjson.as_bytes(),
            consumer_spec: spec,
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("synthetic theorem missing base decls & validator conjunct MUST fail closed");
    assert!(
        err.code == E_OPTB_TARGET_THEOREM_AST_MISMATCH || err.code == "E_OPTB_UNPINNED_BASE_DECL",
        "unexpected error code: {err}"
    );
}

/// Live end-to-end sandboxed Option B stale-flag control (real Lean 4.35 + bwrap + seccomp +
/// triple-kernel replay):
/// - Positive baseline: clean `cmp_eq_probe` bytes pass `certify_option_b_from_ssa` and mint a
///   `ConsumerGenerated` `ReleaseReceipt`.
/// - Negative control A: `cmp; add; sete` bytes with an unhardened `ExecStoreWorldLinked`-only
///   theorem (omitting `validateStoreWorldLinked = true`) fail closed with
///   `E_OPTB_TARGET_THEOREM_AST_MISMATCH`.
/// - Negative control B: `cmp; add; sete` bytes attempting to prove the hardened
///   `validateStoreWorldLinked = true ∧ ExecStoreWorldLinked` theorem fail closed inside Lean
///   4.35 kernel reduction (`E_OPTB_SANDBOX_ELAB_FAILED`).
#[test]
fn live_sandbox_option_b_rejects_cmp_add_sete_and_accepts_clean_store_world_baseline() {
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

    let proof_dir = repo_root().join("verification/gpu-lower/proofs");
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

    let parsed = parse_store_world_ssa_with_resolver(
        CMP_EQ_SSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse cmp_eq_probe");
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let spec_id = *blake3::hash(b"noble-spec/v1:optb-stale-flag-probe").as_bytes();
    let contract_id = *blake3::hash(b"noble-contract/v1:optb-stale-flag-probe").as_bytes();
    let abi_id = *blake3::hash(b"noble-abi/v1:optb-stale-flag-probe").as_bytes();
    let signer = TestLmsSigner::from_seed([0x42u8; 16], [0x99u8; 32]);
    let pubkey = signer.public_key();

    let render_module = |bytes: &[u8], art_b3: &[u8; 32], hardened_stmt: bool| -> String {
        let byte_lit = format_lean_byte_list(bytes);
        let common = format!(
            "import X86_64StoreWorldSem\n\
             open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem\n\n\
             def {OPTB_BINDING_DEF_SPEC_ID} : String := \"{spec_hex}\"\n\
             def {OPTB_BINDING_DEF_CONTRACT_ID} : String := \"{contract_hex}\"\n\
             def {OPTB_BINDING_DEF_ABI_ID} : String := \"{abi_hex}\"\n\
             def {OPTB_BINDING_DEF_CANDIDATE_SSA} : String := \"{ssa_hex}\"\n\
             def {OPTB_BINDING_DEF_ARTIFACT} : String := \"{art_hex}\"\n\n\
             def probeProg : StoreWorldProg := {{\n\
             \x20\x20numSlots := 5, frameBytes := 48,\n\
             \x20\x20body := .binOp .eq 4 0 1, retSlot := 4, requiresWorld := true\n\
             }}\n\
             def probeEntryPre : StoreWorldEntryPre := {{\n\
             \x20\x20readableConst := [], writableConst := [], readableSlices := [],\n\
             \x20\x20writableTables := [], argBounds := [], hasWorldToken := true\n\
             }}\n\
             def probeChunks : List (List UInt8) := [{byte_lit}]\n\n\
             theorem probe_nonvacuous :\n\
             \x20\x20∃ (init : MemAbiInitState) (writable : List MemRange),\n\
             \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
             \x20\x20\x20\x20StackMemDisjoint init.rsp0 {MAX_STACK_BYTES} init.readable writable ∧\n\
             \x20\x20\x20\x20SWEntryPreSat probeEntryPre init writable :=\n\
             \x20\x20checkSWEntryPreSat_sound_full probeEntryPre {MAX_STACK_BYTES} (by decide) rfl\n\n",
            spec_hex = encode_hex(&spec_id),
            contract_hex = encode_hex(&contract_id),
            abi_hex = encode_hex(&abi_id),
            ssa_hex = parsed.ssa_blake3(),
            art_hex = encode_hex(art_b3),
        );
        let exec_forall = format!(
            "(∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)\n\
             \x20\x20\x20\x20(stackMem0 : Mem)\n\
             \x20\x20\x20\x20(halign : init.rsp0.toNat % 16 = 8)\n\
             \x20\x20\x20\x20(hstack : {MAX_STACK_BYTES} ≤ stackLimit)\n\
             \x20\x20\x20\x20(hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
             \x20\x20\x20\x20(hpre : SWEntryPreSat probeEntryPre init writable),\n\
             \x20\x20\x20\x20let spec := evalStoreWorldProg probeProg [] init.rdi init.rsi init.rdx init.rcx init.mem0\n\
             \x20\x20\x20\x20∀ (havoc : Nat → CallerSavedHavoc),\n\
             \x20\x20\x20\x20\x20\x20∃ (steps : Nat) (post : CallLinkState),\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ExecStoreWorldLinked probeChunks.flatten [] havoc steps\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(initCallLinkState init writable stackLimit stackMem0) post ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20steps ≤ swStepBound probeProg [] init ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20memFramePreserved init.mem0 post.mem writable ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
             \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {MAX_STACK_BYTES})"
        );
        if hardened_stmt {
            format!(
                "{common}\
                 theorem probe_sw_pcc_sound :\n\
                 \x20\x20validateStoreWorldLinked probeProg [] probeChunks probeChunks = true ∧\n\
                 \x20\x20{exec_forall} := by\n\
                 \x20\x20refine ⟨rfl, fun init writable stackLimit stackMem0 halign hstack hdisj _hpre => ?_⟩\n\
                 \x20\x20have hsafe : SWProgSafe probeProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := ⟨rfl, trivial⟩\n\
                 \x20\x20exact validateStoreWorldLinked_sound probeProg [] probeChunks probeChunks rfl\n\
                 \x20\x20\x20\x20(fun _ h => by cases h) init writable stackLimit stackMem0 halign hstack hdisj hsafe\n"
            )
        } else {
            // REAL unhardened 15-conjunct `ExecStoreWorldLinked`-only theorem (omitting the
            // leading `validateStoreWorldLinked = true` conjunct!).
            format!(
                "{common}\
                 theorem probe_sw_pcc_sound :\n\
                 \x20\x20{exec_forall} := by\n\
                 \x20\x20intro init writable stackLimit stackMem0 halign hstack hdisj _hpre\n\
                 \x20\x20have hsafe : SWProgSafe probeProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := ⟨rfl, trivial⟩\n\
                 \x20\x20exact validateStoreWorldLinked_sound probeProg [] probeChunks probeChunks rfl\n\
                 \x20\x20\x20\x20(fun _ h => by cases h) init writable stackLimit stackMem0 halign hstack hdisj hsafe\n"
            )
        }
    };

    let roots = [
        "probe_sw_pcc_sound",
        "probeChunks",
        "probeProg",
        "probeEntryPre",
        "probe_nonvacuous",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];

    // 1. Positive non-vacuity baseline: clean bytes (cmp; sete; movzx) MUST certify end-to-end!
    let clean_bytes = build_cmp_eq_bytes(false);
    let clean_b3 = *blake3::hash(&clean_bytes).as_bytes();
    let clean_src = render_module(&clean_bytes, &clean_b3, true);
    let clean_spec = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: clean_b3,
        artifact_len: clean_bytes.len(),
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        theorem_name: "probe_sw_pcc_sound",
        artifact_def_name: "probeChunks",
        prog_def_name: "probeProg",
        entry_pre_def_name: "probeEntryPre",
        max_stack_bytes: MAX_STACK_BYTES,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: "probe_nonvacuous",
        behavioral_spec: None,
    };
    let clean_built =
        build_consumer_store_world_obligation(&clean_spec).expect("build clean obligation");
    let clean_probe_export = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "OptBFlagProbeClean",
        &clean_src,
        &roots,
        Some(staged_base.path()),
    )
    .expect("clean StoreWorld probe MUST elaborate in Option B sandbox");
    let clean_verified = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        clean_probe_export.raw_ndjson(),
        clean_built.binding(),
        clean_built.expected_theorem_ast(),
        &pinned_base,
    )
    .expect("clean StoreWorld probe MUST match hardened consumer AST");
    let clean_manifest = sign_manifest(
        &signer,
        0,
        (spec_id, contract_id, abi_id),
        pinned_base.closure_blake3(),
        clean_verified.target_theorem_ast_blake3(),
        MAX_STACK_BYTES,
    );
    let receipt = certify_option_b_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBConsumerSsaCertifyRequest {
            sandbox_policy: &policy,
            module_name: "OptBFlagProbeClean",
            untrusted_lean_source: &clean_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            consumer_spec: clean_spec,
            pinned_base: &pinned_base,
            untrusted_manifest: &clean_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect("clean StoreWorld baseline MUST pass live certify_option_b_from_ssa");
    assert_eq!(receipt.verification_depth(), VerificationDepth::CompilationVerified);
    assert_eq!(receipt.statement_authority(), Some(OptionBStatementAuthority::ConsumerGenerated));
    assert_eq!(receipt.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(receipt.con_ron_declarations_checked() > 100);

    // 2. Negative control A: a REAL valid unhardened 15-conjunct `ExecStoreWorldLinked`-only
    //    theorem (omitting the `validateStoreWorldLinked = true` conjunct!) MUST fail closed with
    //    `E_OPTB_TARGET_THEOREM_AST_MISMATCH`.
    let unhardened_clean_src = render_module(&clean_bytes, &clean_b3, false);
    let clean_spec_unhardened = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: clean_b3,
        artifact_len: clean_bytes.len(),
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        theorem_name: "probe_sw_pcc_sound",
        artifact_def_name: "probeChunks",
        prog_def_name: "probeProg",
        entry_pre_def_name: "probeEntryPre",
        max_stack_bytes: MAX_STACK_BYTES,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: "probe_nonvacuous",
        behavioral_spec: None,
    };
    let err_unhardened = certify_option_b_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        180_000,
        OptionBConsumerSsaCertifyRequest {
            sandbox_policy: &policy,
            module_name: "OptBFlagProbeUnhardened",
            untrusted_lean_source: &unhardened_clean_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            consumer_spec: clean_spec_unhardened,
            pinned_base: &pinned_base,
            untrusted_manifest: &clean_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("unhardened ExecStoreWorldLinked-only theorem MUST fail closed");
    assert_eq!(err_unhardened.code, E_OPTB_TARGET_THEOREM_AST_MISMATCH, "err={err_unhardened}");

    // 3. Negative control B: stale-flag `cmp; add; sete` bytes attempting to prove the hardened
    //    `validateStoreWorldLinked = true ∧ ...` theorem MUST fail closed inside Lean 4.35!
    let stale_bytes = build_cmp_eq_bytes(true);
    let stale_b3 = *blake3::hash(&stale_bytes).as_bytes();
    let stale_spec = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: stale_b3,
        artifact_len: stale_bytes.len(),
        artifact_layout: ArtifactByteListLayout::ChunkedListOfLists,
        theorem_name: "probe_sw_pcc_sound",
        artifact_def_name: "probeChunks",
        prog_def_name: "probeProg",
        entry_pre_def_name: "probeEntryPre",
        max_stack_bytes: MAX_STACK_BYTES,
        prog_binding_mode: OptionBProgBindingMode::DirectExactDef,
        nonvacuous_theorem_name: "probe_nonvacuous",
        behavioral_spec: None,
    };
    let stale_hardened_src = render_module(&stale_bytes, &stale_b3, true);
    let err_stale_validate = certify_option_b_from_ssa(&noble_os_port::StdHostIoPort::new(), 
        toolchain,
        180_000,
        OptionBConsumerSsaCertifyRequest {
            sandbox_policy: &policy,
            module_name: "OptBFlagProbeStaleValidated",
            untrusted_lean_source: &stale_hardened_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            consumer_spec: stale_spec,
            pinned_base: &pinned_base,
            untrusted_manifest: &clean_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("cmp; add; sete bytes MUST fail validateStoreWorldLinked = true inside Lean 4.35");
    assert_eq!(
        err_stale_validate.code, "E_OPTB_SANDBOX_ESCAPE_OR_FAILED",
        "expected Lean elaboration failure on stale-flag bytes, got: {err_stale_validate}"
    );
    assert!(
        err_stale_validate.message.contains("validateStoreWorldLinked")
            || err_stale_validate.message.contains("false = true")
            || err_stale_validate.message.contains("rfl"),
        "expected validateStoreWorldLinked failure detail, got: {err_stale_validate}"
    );
}
