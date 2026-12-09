#![forbid(unsafe_code)]
//! Live Option B Triple-Kernel Certification & Consumer-Owned AST Binding Tests for
//! CNSA 2.0 Post-Quantum Cryptography — NIST FIPS 203 ML-KEM-1024
//! (`kernels/crypto/mlkem1024_ntt.nssa`, 7,171 B StoreWorld x86-64 binary, 1,864 B static stack).
//!
//! Exercises:
//! 1. Fast unit verification of the exact alpha-normalized `ssa_blake3` and raw file BLAKE3
//!    for `kernels/crypto/mlkem1024_ntt.nssa`, compiled-in
//!    `OptionBPinnedBaseClosure::compiled_in_store_world()`, consumer-owned 15-conjunct
//!    `mlkem1024Ntt_sw_pcc_sound` AST, and mandatory P0-1 `ByteListMatchingBlake3` target
//!    binding (7,171 B).
//! 2. `#[ignore]` live Option B triple-kernel end-to-end certification:
//!    - Compiles read-only base semantics `.olean`s into a private `0o700` temp dir (zero `.olean`s
//!      written into `verification/`).
//!    - Elaborates & exports `verification/gpu-lower/proofs/NobleMlKem1024FullByteProof.lean` +
//!      4-layer hash-addressed binding defs LIVE inside `bwrap` + `prlimit` + `seccomp`.
//!    - Verifies the `ExportDag` against `OptionBPinnedBaseClosure::compiled_in_store_world()`,
//!      exact consumer-owned `mlkem1024Ntt_sw_pcc_sound` AST, and mandatory P0-1 decoding of ALL
//!      7,171 machine bytes (`mlkem1024NttChunks`).
//!    - Replays the `ExportDag` through ALL THREE independent kernels (`nanoda_bin` strict 8 MiB,
//!      `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh --from-export --verbose`).
//!    - Signs a genuine NIST SP 800-208 `LMS_SHAKE_M32_H5` `VerifiedSpecProfileManifest`
//!      (`max_stack_bytes: 1864`), validates it through `verify_spec_profile_manifest`, binds
//!      `BoundObligation::for_option_b_export(&verified_export, &verdict, &manifest)`, and
//!      verifies fail-closed tampered-manifest rejection (`E_RELEASE_OPTB_MANIFEST_MISMATCH`)
//!      plus live sandbox base-namespace injection rejection (`E_OPTB_UNPINNED_BASE_DECL`).

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::LeanTrustOptions;
use noble_pcc::pqc_lms::{
    canonical_spec_manifest_signing_message, encode_hex, shake256_32, LmsPublicKey, LmsSignature,
    LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox, replay_option_b_export_triple_kernel, verify_option_b_export,
    OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure,
    OptionBSandboxPolicy, OptionBTargetBinding, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
    OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, verify_spec_profile_manifest, HardeningPolicy,
    SpecProfileIdentityInput, UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    BoundObligation, PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;

const PINNED_LEAN_435_PATH: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin/lean";

const MLKEM1024_NTT_ALPHA_SSA_BLAKE3_HEX: &str =
    "1fd016f76070bdba11de70dc3f31cfc77112f02f6e70b9fa54ea8b5c3d4c9654";
const MLKEM1024_NTT_RAW_SSA_BLAKE3_HEX: &str =
    "0cb380f114aebf91f3d49e4cbe34848481022b7af0b0dec8bd02c7327f48b194";
const MLKEM1024_NTT_ARTIFACT_BLAKE3_HEX: &str =
    "8070db9a57b9657c12e001a9cffa0ca95d04b07e6aaa0b097832ba97b8f5262b";
const MLKEM1024_NTT_ARTIFACT_LEN: usize = 7171;
const MLKEM1024_NTT_MAX_STACK_BYTES: u64 = 1864;

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];
const LMS_TREE_H: usize = 5;

fn decode_hex32_exact(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64, "expected 64 hex chars for 32-byte digest");
    let mut out = [0u8; 32];
    let bytes = hex.as_bytes();
    for i in 0..32 {
        let hi = char::from(bytes[2 * i])
            .to_digit(16)
            .expect("valid upper hex nibble");
        let lo = char::from(bytes[2 * i + 1])
            .to_digit(16)
            .expect("valid lower hex nibble");
        out[i] = u8::try_from((hi << 4) | lo).expect("two hex nibbles fit in u8");
    }
    out
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn create(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_nanos();
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-pcc-{prefix}-{pid}-{nanos}"));
        fs::create_dir_all(&path).expect("create private temp dir");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
            .expect("chmod 0o700 private temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Deterministic test-only NIST SP 800-208 `LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8` signer
/// (built strictly on `noble_pcc::pqc_lms::shake256_32` and validated by `LmsPublicKey::from_bytes`
/// / `LmsSignature::from_bytes` / `verify_spec_profile_manifest`).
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
            let leaf_idx = usize::try_from(LMS_MAX_LEAVES + q).expect("leaf index fits in usize");
            nodes[leaf_idx] = Self::leaf_hash(&tree_i, q, &kc);
        }
        let max_leaves_usize = usize::try_from(LMS_MAX_LEAVES).expect("LMS_MAX_LEAVES fits");
        for r in (1..max_leaves_usize).rev() {
            let r_u32 = u32::try_from(r).expect("tree node index fits in u32");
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
        let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("node_num fits in usize");
        for _ in 0..LMS_TREE_H {
            sig_bytes.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig_bytes).expect("valid LMS signature")
    }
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

fn mlkem1024_target_binding(candidate_ssa_blake3: [u8; 32]) -> OptionBTargetBinding {
    let artifact_blake3 = decode_hex32_exact(MLKEM1024_NTT_ARTIFACT_BLAKE3_HEX);
    let spec_id = *blake3::hash(b"noble-spec/v1:fips203-mlkem1024-ntt").as_bytes();
    let contract_id =
        *blake3::hash(b"noble-contract/v1:fips203-mlkem1024-ntt:ctx1024-io2048").as_bytes();
    let abi_id =
        *blake3::hash(b"noble-abi/v1:x86_64-sysv-store-world:stack1864").as_bytes();
    OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: "NobleMlKem1024FullByteProof.mlkem1024Ntt_sw_pcc_sound".to_string(),
        expected_defs: vec![OptionBExpectedDef {
            name: "NobleMlKem1024FullByteProof.mlkem1024NttChunks".to_string(),
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: true,
                expected_blake3: artifact_blake3,
                expected_len: MLKEM1024_NTT_ARTIFACT_LEN,
            },
        }],
    }
}

/// Consumer-owned exact Lean 4.35 theorem AST for
/// `NobleMlKem1024FullByteProof.mlkem1024Ntt_sw_pcc_sound` (the 15-conjunct StoreWorld
/// hardware-byte certification theorem for the 9-loop 7,171 B ML-KEM-1024 kernel,
/// `max_stack_bytes = 1864`, 0 callees).
fn expected_mlkem1024_sw_pcc_sound_ast() -> OptionBExprAst {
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
    let init_field = |field: &str, idx: u64| {
        app(
            c(&format!("X86_64MemSem.MemAbiInitState.{field}")),
            vec![OptionBExprAst::BVar(idx)],
        )
    };
    let post_field = |field: &str, idx: u64| {
        app(
            c(&format!("X86_64CallLinkSem.CallLinkState.{field}")),
            vec![OptionBExprAst::BVar(idx)],
        )
    };

    let exec_conj = app(
        c("X86_64StoreWorldSem.ExecStoreWorldLinked"),
        vec![
            app(
                c("List.flatten"),
                vec![
                    c("UInt8"),
                    c("NobleMlKem1024FullByteProof.mlkem1024NttChunks"),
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
                c("NobleMlKem1024FullByteProof.mlkem1024NttProg"),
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
        le_nat(post_field("maxStackUsed", 0), nat_lit("1864")),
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
                c("NobleMlKem1024FullByteProof.mlkem1024NttProg"),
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
    let hstack_ty = le_nat(nat_lit("1864"), OptionBExprAst::BVar(2));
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
            c("NobleMlKem1024FullByteProof.mlkem1024NttEntryPre"),
            OptionBExprAst::BVar(6),
            OptionBExprAst::BVar(5),
        ],
    );

    forall_e(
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
    )
}

#[test]
fn mlkem1024_ntt_ssa_digest_and_option_b_binding_structure() {
    let root = repo_root();
    let ssa_path = root.join("kernels/crypto/mlkem1024_ntt.nssa");
    let ssa_bytes = fs::read(&ssa_path).expect("read kernels/crypto/mlkem1024_ntt.nssa");
    let raw_ssa_blake3 = *blake3::hash(&ssa_bytes).as_bytes();
    assert_eq!(
        encode_hex(&raw_ssa_blake3),
        MLKEM1024_NTT_RAW_SSA_BLAKE3_HEX,
        "raw mlkem1024_ntt.nssa BLAKE3 must match pinned digest"
    );

    let ssa_src = String::from_utf8(ssa_bytes).expect("mlkem1024_ntt.nssa is valid UTF-8");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(&ssa_src, &reg).expect("parse mlkem1024_ntt.nssa");
    assert_eq!(parsed.fn_name(), "mlkem1024_ntt_exec");
    assert_eq!(
        parsed.ssa_blake3(),
        MLKEM1024_NTT_ALPHA_SSA_BLAKE3_HEX,
        "alpha-normalized StoreWorld ssa_blake3 must match pinned digest"
    );

    let binding = mlkem1024_target_binding(decode_hex32_exact(parsed.ssa_blake3()));
    assert_eq!(
        binding.theorem_name,
        "NobleMlKem1024FullByteProof.mlkem1024Ntt_sw_pcc_sound"
    );
    assert_eq!(binding.expected_defs.len(), 1);
    match &binding.expected_defs[0].expected {
        OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list,
            expected_blake3,
            expected_len,
        } => {
            assert!(*is_chunked_list);
            assert_eq!(*expected_len, MLKEM1024_NTT_ARTIFACT_LEN);
            assert_eq!(
                encode_hex(expected_blake3),
                MLKEM1024_NTT_ARTIFACT_BLAKE3_HEX
            );
        }
        other => panic!("unexpected OptionBExpectedDefValue variant: {other:?}"),
    }

    // Verify compiled-in StoreWorld Merkle pin closure is non-empty and proof file exists.
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    assert!(
        pinned_base.required_decl_count() > 0 && pinned_base.allowed_base_decl_count() > 0,
        "compiled-in StoreWorld base closure must pin base declarations"
    );
    let ast = expected_mlkem1024_sw_pcc_sound_ast();
    assert!(
        matches!(ast, OptionBExprAst::ForallE { ty: _, body: _ }),
        "expected top-level universal quantification in mlkem1024Ntt_sw_pcc_sound AST"
    );
    let proof_path = root.join("verification/gpu-lower/proofs/NobleMlKem1024FullByteProof.lean");
    assert!(
        proof_path.is_file(),
        "proof module {} must exist",
        proof_path.display()
    );
}

#[test]
#[ignore = "requires live Linux bubblewrap + prlimit + seccomp + pinned Lean 4.35 triple-kernel toolchain"]
fn live_option_b_mlkem1024_7171b_triple_kernel_and_lms_manifest_binding() {
    let base_policy =
        OptionBSandboxPolicy::default_hardened().expect("default hardened Option B sandbox policy");
    let policy = base_policy
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("hardened Option B quotas for 7,171 B ML-KEM-1024 proof");
    let toolchain = PinnedToolchain::verify(
        Path::new(PINNED_LEAN_435_PATH),
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 triple-kernel toolchain");

    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");

    // 1. Compile the read-only base modules into a private 0o700 temporary staging dir
    //    (zero .olean files ever written into verification/gpu-lower/proofs/).
    let staged_base = PrivateTempDir::create("mlkem1024-sw-base");
    let base_modules = [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64LoopInv",
        "X86_64Avx2Sem",
        "X86_64Fnv1aSem",
        "X86_64MemEqSem",
        "X86_64CksumSem",
        "X86_64RespIndexSem",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
        "NobleMlKem1024Sem",
        "NobleOptionBTactics",
    ];
    for module in base_modules {
        let src = proof_dir.join(format!("{module}.lean"));
        let out_olean = staged_base.path().join(format!("{module}.olean"));
        let status = Command::new(toolchain.lean_bin())
            .env("LEAN_PATH", staged_base.path())
            .arg("-R")
            .arg(&proof_dir)
            .arg("-o")
            .arg(&out_olean)
            .arg(&src)
            .status()
            .expect("spawn pinned lean for read-only base module");
        assert!(
            status.success(),
            "pinned base module `{module}` failed to compile (exit {:?})",
            status.code()
        );
    }

    // 2. Bind exact 4-layer hash-addressed identity for kernels/crypto/mlkem1024_ntt.nssa.
    let ssa_src = fs::read_to_string(root.join("kernels/crypto/mlkem1024_ntt.nssa"))
        .expect("read kernels/crypto/mlkem1024_ntt.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(&ssa_src, &reg).expect("parse mlkem1024_ntt.nssa");
    assert_eq!(parsed.ssa_blake3(), MLKEM1024_NTT_ALPHA_SSA_BLAKE3_HEX);
    let candidate_ssa_blake3 = decode_hex32_exact(parsed.ssa_blake3());
    let binding = mlkem1024_target_binding(candidate_ssa_blake3);

    // 3. Elaborate & export NobleMlKem1024FullByteProof.lean + 4-layer binding defs LIVE
    //    inside bwrap + prlimit + seccomp (strictly read-only base oleans, zero host writes).
    let mut proof_src = fs::read_to_string(proof_dir.join("NobleMlKem1024FullByteProof.lean"))
        .expect("read NobleMlKem1024FullByteProof.lean");
    proof_src.push('\n');
    proof_src.push_str(&render_binding_defs_lean(&binding));

    let roots = [
        binding.theorem_name.as_str(),
        "NobleMlKem1024FullByteProof.mlkem1024NttChunks",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let exported = elaborate_and_export_in_sandbox(
        &policy,
        &toolchain,
        "NobleMlKem1024FullByteProof",
        &proof_src,
        &roots,
        Some(staged_base.path()),
    )
    .expect("live bwrap+prlimit+seccomp ML-KEM-1024 7,171 B StoreWorld export must succeed");

    // 4. Verify ExportDag against compiled-in StoreWorld Merkle pins, exact consumer-owned
    //    15-conjunct theorem AST, 4-layer identity, and mandatory P0-1 ByteListMatchingBlake3
    //    decoding of ALL 7,171 x86-64 machine bytes.
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let expected_prop = expected_mlkem1024_sw_pcc_sound_ast();
    let verified_export = verify_option_b_export(
        exported.raw_ndjson(),
        &binding,
        &expected_prop,
        &pinned_base,
    )
    .expect("ML-KEM-1024 7,171 B StoreWorld export must pass compiled-in Option B gate");

    // 5. Replay ExportDag through ALL THREE independent kernels (nanoda_bin strict 8 MiB +
    //    con-ron --verified --jobs=1 + leanchecker-paranoid --fresh --from-export --verbose).
    let verdict = replay_option_b_export_triple_kernel(&verified_export, &toolchain, 180_000)
        .expect("ML-KEM-1024 7,171 B ExportDag must pass ALL THREE independent kernels");
    assert_eq!(verdict.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(
        verdict.nanoda_declarations_checked() > 4500,
        "expected > 4500 nanoda_bin declarations, got {}",
        verdict.nanoda_declarations_checked()
    );
    assert!(
        verdict.con_ron_declarations_checked() > 4000,
        "expected > 4000 con-ron declarations, got {}",
        verdict.con_ron_declarations_checked()
    );
    println!(
        "LIVE OPTION B ML-KEM-1024 TRIPLE-KERNEL PASS: nanoda_bin={} decls (8 MiB), con-ron={} decls, leanchecker-paranoid=PASS",
        verdict.nanoda_declarations_checked(),
        verdict.con_ron_declarations_checked(),
    );
    assert!(verdict.leanchecker_paranoid_passed());
    assert_eq!(verdict.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(verdict.binding(), &binding);

    // 6. Sign a NIST SP 800-208 LMS VerifiedSpecProfileManifest (max_stack_bytes = 1864) and
    //    validate + bind via BoundObligation::for_option_b_export (enforcing all cutover
    //    invariants, zero untrusted .olean custody, and exact manifest/AST/closure hashes).
    let signer = TestLmsSigner::from_seed([0xA5u8; 16], [0x5Au8; 32]);
    let pubkey = signer.public_key();
    let make_manifest = |m_spec: [u8; 32], m_closure: [u8; 32], m_ast: [u8; 32], q: u32| {
        let id_in = SpecProfileIdentityInput {
            spec_id: m_spec,
            contract_id: binding.contract_id,
            abi_id: binding.abi_id,
            semantics_closure_blake3: m_closure,
            target_theorem_ast_blake3: m_ast,
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: MLKEM1024_NTT_MAX_STACK_BYTES,
            max_unverified_rx_bytes: 0,
            hardening_policy: HardeningPolicy::strict_all(),
        };
        let mb3 = compute_spec_profile_manifest_blake3(&id_in);
        let msg = canonical_spec_manifest_signing_message(
            &mb3,
            &m_spec,
            &binding.contract_id,
            &binding.abi_id,
        );
        let sig = signer.sign(q, [u8::try_from(q).expect("small q"); 32], &msg);
        let untrusted = UntrustedSpecProfileManifest {
            schema: SPEC_PROFILE_MANIFEST_SCHEMA.to_string(),
            spec_id: encode_hex(&m_spec),
            contract_id: encode_hex(&binding.contract_id),
            abi_id: encode_hex(&binding.abi_id),
            semantics_closure_blake3: encode_hex(&m_closure),
            target_theorem_ast_blake3: encode_hex(&m_ast),
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: MLKEM1024_NTT_MAX_STACK_BYTES,
            max_unverified_rx_bytes: 0,
            hardening_policy: HardeningPolicy::strict_all(),
            manifest_blake3: encode_hex(&mb3),
            signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
            lms_signature_hex: sig.to_hex(),
            display_metadata: None,
        };
        verify_spec_profile_manifest(&untrusted, &pubkey, &[]).expect("verify LMS manifest")
    };

    let good_manifest = make_manifest(
        binding.spec_id,
        verified_export.base_closure_blake3(),
        verified_export.target_theorem_ast_blake3(),
        0,
    );
    let bound_ob =
        BoundObligation::for_option_b_export(&verified_export, &verdict, &good_manifest)
            .expect("bind verified ML-KEM-1024 Option B export + LMS manifest");
    assert_eq!(bound_ob.subject().kind_tag(), "option_b_verified_export");
    assert_eq!(bound_ob.subject().artifact_blake3(), binding.artifact_blake3);

    // 7. Negative controls: tampered manifest spec_id & theorem AST MUST fail closed with
    //    E_RELEASE_OPTB_MANIFEST_MISMATCH!
    let bad_spec = make_manifest(
        [0x99u8; 32],
        verified_export.base_closure_blake3(),
        verified_export.target_theorem_ast_blake3(),
        1,
    );
    let err_spec = BoundObligation::for_option_b_export(&verified_export, &verdict, &bad_spec)
        .expect_err("tampered spec_id manifest MUST be denied");
    assert_eq!(err_spec.code, "E_RELEASE_OPTB_MANIFEST_MISMATCH");

    let bad_ast = make_manifest(
        binding.spec_id,
        verified_export.base_closure_blake3(),
        [0x88u8; 32],
        2,
    );
    let err_ast = BoundObligation::for_option_b_export(&verified_export, &verdict, &bad_ast)
        .expect_err("tampered target_theorem_ast_blake3 manifest MUST be denied");
    assert_eq!(err_ast.code, "E_RELEASE_OPTB_MANIFEST_MISMATCH");

    // 8. Negative control: injecting an unpinned declaration into X86_64StoreWorldSem inside
    //    a live sandbox MUST fail closed with E_OPTB_UNPINNED_BASE_DECL!
    let injected_src = format!(
        "import X86_64StoreWorldSem\n\
         {defs}\n\
         def X86_64StoreWorldSem.evilMlKemInjected : Nat := 0\n\
         theorem optb_mlkem_injected_probe : X86_64StoreWorldSem.evilMlKemInjected = 0 := rfl\n",
        defs = render_binding_defs_lean(&binding),
    );
    let injected_roots = [
        "optb_mlkem_injected_probe",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let injected_exported = elaborate_and_export_in_sandbox(
        &policy,
        &toolchain,
        "OptBMlKemInjectedProbe",
        &injected_src,
        &injected_roots,
        Some(staged_base.path()),
    )
    .expect("injected StoreWorld probe elaborates inside sandbox");
    let injected_binding = OptionBTargetBinding {
        spec_id: binding.spec_id,
        contract_id: binding.contract_id,
        abi_id: binding.abi_id,
        candidate_ssa_blake3: binding.candidate_ssa_blake3,
        artifact_blake3: binding.artifact_blake3,
        theorem_name: "optb_mlkem_injected_probe".to_string(),
        expected_defs: binding.expected_defs.clone(),
    };
    let injected_err = verify_option_b_export(
        injected_exported.raw_ndjson(),
        &injected_binding,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("injected X86_64StoreWorldSem declaration MUST be rejected");
    assert_eq!(injected_err.code, "E_OPTB_UNPINNED_BASE_DECL");
}
