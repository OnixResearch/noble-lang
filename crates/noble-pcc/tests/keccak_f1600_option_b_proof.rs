#![forbid(unsafe_code)]
//! Live Option B Public-Façade (`certify_option_b`) Triple-Kernel Certification &
//! Consumer-Owned AST Binding Tests for CNSA 2.0 NIST FIPS 202 Keccak-f[1600] +
//! SHA3-384 + SHA3-512 + SHAKE256
//! (`kernels/crypto/keccak_f1600.nssa`, 14,509 B StoreWorld x86-64 binary, 2,456 B static stack).
//!
//! Exercises:
//! 1. Fast unit verification of:
//!    - exact raw SSA BLAKE3 and alpha-normalized `ssa_blake3` for
//!      `kernels/crypto/keccak_f1600.nssa`,
//!    - verbatim x86-64 `artifact_blake3` (`14,509 B`), `num_slots = 305`, `frame_bytes = 2448`,
//!      `ret_slot = 48`, `max_stack_bytes = 2456`,
//!    - compiled-in `OptionBPinnedBaseClosure::compiled_in_store_world()`,
//!    - consumer-owned 15-conjunct `keccakF1600_sw_pcc_sound` AST and full 4-declaration
//!      P1-3 + P2-2-closed `expected_defs` binding:
//!      1) `NobleKeccakF1600FullByteProof.keccakF1600Chunks` (`ByteListMatchingBlake3`, 14,509 B),
//!      2) `NobleKeccakF1600FullByteProof.keccakF1600EntryPre` (`ExactDefValueAst`, consumer-derived
//!         from `parse_store_world_ssa`),
//!      3) `optb_keccakF1600Prog_eq` (`CompanionTheoremAst`, conjoining universal
//!         `evalStoreWorldProg` equivalence AND universal `swStepBound` equality against the
//!         exact consumer-parsed `StoreWorldProg` — closing P2-2 step-bound inflation), and
//!      4) `NobleKeccakF1600FullByteProof.keccakF1600_sw_pcc_sound_nonvacuous`
//!         (`CompanionTheoremAst`, constructive `NobleNonVacuous` witness),
//!    - fast fail-closed negative controls through the public `certify_option_b_export` façade.
//! 2. `#[ignore]` live end-to-end public **`certify_option_b`** façade certification:
//!    - Compiles read-only base semantics `.olean`s (incl. `NoblePqcLmsSem`, `NobleOptionBTactics`)
//!      into a private `0o700` temp dir (zero `.olean` files inside `verification/`).
//!    - Calls the public `certify_option_b` façade on
//!      `verification/gpu-lower/proofs/NobleKeccakF1600FullByteProof.lean` + 4-layer binding defs +
//!      `optb_keccakF1600Prog_eq`, returning a genuine **`ReleaseReceipt`** backed by live
//!      `bwrap` + `prlimit` + `seccomp` elaboration, `ExportDag` verification, and triple-kernel
//!      replay (`nanoda_bin` strict 8 MiB + `con-ron --verified --jobs=1` +
//!      `leanchecker-paranoid --fresh`).
//!    - Round-trips `ReleaseReceipt` through JSON -> `UntrustedReceipt::revalidate_against`
//!      (positive pass + 1-byte tamper negative control `E_RELEASE_RECEIPT_TAMPERED`).
//!    - Exercises ALL 4 live fail-closed negative controls:
//!      - tampered LMS manifest (`E_RELEASE_OPTB_MANIFEST_MISMATCH`),
//!      - live sandbox unpinned base decl injection (`E_OPTB_UNPINNED_BASE_DECL`),
//!      - live sandbox vacuous `EntryPre` forgery (`E_OPTB_PROPOSITION_MISMATCH`), and
//!      - live sandbox swapped `.nop` `Prog` body forgery (`E_OPTB_PROPOSITION_MISMATCH` /
//!        `E_OPTB_THEOREM_MISSING` / sandbox elaboration denial).

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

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
    certify_option_b, certify_option_b_export, OptionBCertifyRequest, OptionBExportCertifyRequest,
    PinnedToolchain, ReleaseChecker, ReleasePolicy, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES,
    RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL,
};
use noble_ssa_ast::{BuiltinCalleeResolver, LoadWidth, ScalarBinOp};
use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, MemRegionClass, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, WritableTableExtent,
};

const KECCAK_F1600_RAW_SSA_BLAKE3_HEX: &str =
    "c8ba419b3dec581f058cac1482d4f24bf99b20b422a5cee9383c26b011ac5731";
const KECCAK_F1600_ALPHA_SSA_BLAKE3_HEX: &str =
    "6c0404f02969ef520ef3e4a46057e2b787b4e0c40b4604122f1ab2fbaaf32096";
const KECCAK_F1600_ARTIFACT_BLAKE3_HEX: &str =
    "23c1525c549b0e39b4d95afa3dabc95049796e0708b11396055ff2a0d112f3a7";
const KECCAK_F1600_ARTIFACT_LEN: usize = 14509;
const KECCAK_F1600_MAX_STACK_BYTES: u64 = 2456;
const OPTB_KECCAK_PROG_EQ_THM: &str = "optb_keccakF1600Prog_eq";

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
        let r = LMS_MAX_LEAVES + q;
        let mut buf = [0u8; 16 + 4 + 2 + 32];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&r.to_be_bytes());
        buf[20..22].copy_from_slice(&LMS_D_LEAF);
        buf[22..54].copy_from_slice(kc);
        shake256_32(&buf)
    }

    fn intr_hash(tree_i: &[u8; 16], r: u32, left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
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
            let mut ys = [[0u8; 32]; LMOTS_P];
            for (i, slot) in ys.iter_mut().enumerate() {
                let i_u16 = u16::try_from(i).expect("LMOTS_P fits in u16");
                let mut tmp = Self::derive_ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                *slot = tmp;
            }
            let kc = Self::derive_kc(&tree_i, &q_be, &ys);
            let idx = usize::try_from(LMS_MAX_LEAVES + q).expect("tree index fits in usize");
            nodes[idx] = Self::leaf_hash(&tree_i, q, &kc);
        }
        for r in (1..LMS_MAX_LEAVES).rev() {
            let ru = usize::try_from(r).expect("r fits in usize");
            nodes[ru] = Self::intr_hash(&tree_i, r, &nodes[2 * ru], &nodes[2 * ru + 1]);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut pk_bytes = [0u8; 56];
        pk_bytes[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        pk_bytes[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        pk_bytes[8..24].copy_from_slice(&self.tree_i);
        pk_bytes[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&pk_bytes).expect("valid LMS public key")
    }

    fn sign(&self, q: u32, c: [u8; 32], message: &[u8]) -> LmsSignature {
        assert!(q < LMS_MAX_LEAVES, "leaf index out of range");
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(16 + 4 + 2 + 32 + message.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(message);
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

// ============================================================================
// Consumer-Owned Lean Kernel AST Encoders (Zero Untrusted Input / Zero Wildcards)
// ============================================================================

fn c(name: &str) -> OptionBExprAst {
    OptionBExprAst::Const(name.to_string())
}

fn app(head: OptionBExprAst, args: Vec<OptionBExprAst>) -> OptionBExprAst {
    OptionBExprAst::app_chain(head, args)
}

fn nat_lit(n: &str) -> OptionBExprAst {
    app(
        c("OfNat.ofNat"),
        vec![
            c("Nat"),
            OptionBExprAst::NatVal(n.to_string()),
            app(
                c("instOfNatNat"),
                vec![OptionBExprAst::NatVal(n.to_string())],
            ),
        ],
    )
}

fn nat_usize(n: usize) -> OptionBExprAst {
    nat_lit(&n.to_string())
}

fn nat_u64(n: u64) -> OptionBExprAst {
    nat_lit(&n.to_string())
}

fn bool_ast(b: bool) -> OptionBExprAst {
    if b {
        c("Bool.true")
    } else {
        c("Bool.false")
    }
}

fn list_ast(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = app(c("List.nil"), vec![elem_ty.clone()]);
    for elem in elems.into_iter().rev() {
        acc = app(c("List.cons"), vec![elem_ty.clone(), elem, acc]);
    }
    acc
}

fn prod_ty(a: OptionBExprAst, b: OptionBExprAst) -> OptionBExprAst {
    app(c("Prod"), vec![a, b])
}

fn prod_mk(
    ta: OptionBExprAst,
    tb: OptionBExprAst,
    a: OptionBExprAst,
    b: OptionBExprAst,
) -> OptionBExprAst {
    app(c("Prod.mk"), vec![ta, tb, a, b])
}

fn mem_region_class_ast(rc: MemRegionClass) -> OptionBExprAst {
    match rc {
        MemRegionClass::Ram => c("X86_64StoreWorldSem.MemRegionClass.ram"),
        MemRegionClass::MmioVolatile => c("X86_64StoreWorldSem.MemRegionClass.mmioVolatile"),
    }
}

fn mem_region_class_lean(rc: MemRegionClass) -> &'static str {
    match rc {
        MemRegionClass::Ram => "X86_64StoreWorldSem.MemRegionClass.ram",
        MemRegionClass::MmioVolatile => "X86_64StoreWorldSem.MemRegionClass.mmioVolatile",
    }
}

fn load_width_ast(w: LoadWidth) -> OptionBExprAst {
    match w {
        LoadWidth::U8 => c("X86_64CallLinkSem.LoadWidth.u8"),
        LoadWidth::U16 => c("X86_64CallLinkSem.LoadWidth.u16"),
        LoadWidth::U32 => c("X86_64CallLinkSem.LoadWidth.u32"),
        LoadWidth::U64 => c("X86_64CallLinkSem.LoadWidth.u64"),
    }
}

fn load_width_lean(w: LoadWidth) -> &'static str {
    match w {
        LoadWidth::U8 => "X86_64CallLinkSem.LoadWidth.u8",
        LoadWidth::U16 => "X86_64CallLinkSem.LoadWidth.u16",
        LoadWidth::U32 => "X86_64CallLinkSem.LoadWidth.u32",
        LoadWidth::U64 => "X86_64CallLinkSem.LoadWidth.u64",
    }
}

fn store_width_ast(w: StoreWidth) -> OptionBExprAst {
    match w {
        StoreWidth::U8 => c("X86_64StoreWorldSem.StoreWidth.u8"),
        StoreWidth::U16 => c("X86_64StoreWorldSem.StoreWidth.u16"),
        StoreWidth::U32 => c("X86_64StoreWorldSem.StoreWidth.u32"),
        StoreWidth::U64 => c("X86_64StoreWorldSem.StoreWidth.u64"),
    }
}

fn store_width_lean(w: StoreWidth) -> &'static str {
    match w {
        StoreWidth::U8 => "X86_64StoreWorldSem.StoreWidth.u8",
        StoreWidth::U16 => "X86_64StoreWorldSem.StoreWidth.u16",
        StoreWidth::U32 => "X86_64StoreWorldSem.StoreWidth.u32",
        StoreWidth::U64 => "X86_64StoreWorldSem.StoreWidth.u64",
    }
}

fn scalar_binop_ast(op: ScalarBinOp) -> OptionBExprAst {
    match op {
        ScalarBinOp::Add => c("X86_64CallLinkSem.ScalarBinOp.add"),
        ScalarBinOp::Sub => c("X86_64CallLinkSem.ScalarBinOp.sub"),
        ScalarBinOp::Mul => c("X86_64CallLinkSem.ScalarBinOp.mul"),
        ScalarBinOp::Band => c("X86_64CallLinkSem.ScalarBinOp.band"),
        ScalarBinOp::Bor => c("X86_64CallLinkSem.ScalarBinOp.bor"),
        ScalarBinOp::Bxor => c("X86_64CallLinkSem.ScalarBinOp.bxor"),
        ScalarBinOp::Shl => c("X86_64CallLinkSem.ScalarBinOp.shl"),
        ScalarBinOp::Shr => c("X86_64CallLinkSem.ScalarBinOp.shr"),
        ScalarBinOp::Eq => c("X86_64CallLinkSem.ScalarBinOp.eq"),
        ScalarBinOp::Ne => c("X86_64CallLinkSem.ScalarBinOp.ne"),
        ScalarBinOp::Ult => c("X86_64CallLinkSem.ScalarBinOp.ult"),
        ScalarBinOp::Ule => c("X86_64CallLinkSem.ScalarBinOp.ule"),
        ScalarBinOp::Slt => c("X86_64CallLinkSem.ScalarBinOp.slt"),
        ScalarBinOp::Sle => c("X86_64CallLinkSem.ScalarBinOp.sle"),
    }
}

fn scalar_binop_lean(op: ScalarBinOp) -> &'static str {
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

fn store_world_stmt_to_optb_ast(stmt: &StoreWorldStmt) -> OptionBExprAst {
    match stmt {
        StoreWorldStmt::Nop => c("X86_64StoreWorldSem.StoreWorldStmt.nop"),
        StoreWorldStmt::SetConst { dst, imm } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.setConst"),
            vec![
                nat_usize(*dst),
                app(c("BitVec.ofNat"), vec![nat_lit("64"), nat_u64(*imm)]),
            ],
        ),
        StoreWorldStmt::Copy { dst, src } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.copy"),
            vec![nat_usize(*dst), nat_usize(*src)],
        ),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.binOp"),
            vec![
                scalar_binop_ast(*op),
                nat_usize(*dst),
                nat_usize(*lhs),
                nat_usize(*rhs),
            ],
        ),
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.load"),
            vec![
                mem_region_class_ast(*rc),
                load_width_ast(*width),
                nat_usize(*dst),
                nat_usize(*base),
                nat_usize(*idx),
            ],
        ),
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.loadBE"),
            vec![
                mem_region_class_ast(*rc),
                load_width_ast(*width),
                nat_usize(*dst),
                nat_usize(*base),
                nat_usize(*idx),
            ],
        ),
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.store"),
            vec![
                mem_region_class_ast(*rc),
                store_width_ast(*width),
                nat_usize(*base),
                nat_usize(*idx),
                nat_usize(*val),
            ],
        ),
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.storeBE"),
            vec![
                mem_region_class_ast(*rc),
                store_width_ast(*width),
                nat_usize(*base),
                nat_usize(*idx),
                nat_usize(*val),
            ],
        ),
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.call"),
            vec![
                nat_usize(*dst),
                nat_usize(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                list_ast(&c("Nat"), args.iter().copied().map(nat_usize).collect()),
            ],
        ),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.callSW"),
            vec![
                nat_usize(*dst),
                nat_usize(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                list_ast(&c("Nat"), args.iter().copied().map(nat_usize).collect()),
            ],
        ),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.ifNz"),
            vec![
                nat_usize(*cond),
                store_world_stmt_to_optb_ast(then_body),
                store_world_stmt_to_optb_ast(else_body),
            ],
        ),
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.forLoop"),
            vec![
                nat_usize(*count_slot),
                nat_usize(*iter_slot),
                store_world_stmt_to_optb_ast(body),
            ],
        ),
        StoreWorldStmt::BreakIf { cond_slot } => app(
            c("NobleBoundedBreakSem.SWBreakStmt.breakIf"),
            vec![nat_usize(*cond_slot)],
        ),
        StoreWorldStmt::Pair(s1, s2) => app(
            c("X86_64StoreWorldSem.StoreWorldStmt.pair"),
            vec![
                store_world_stmt_to_optb_ast(s1),
                store_world_stmt_to_optb_ast(s2),
            ],
        ),
    }
}

fn render_store_world_stmt_lean(stmt: &StoreWorldStmt, out: &mut String) {
    match stmt {
        StoreWorldStmt::Nop => out.push_str("X86_64StoreWorldSem.StoreWorldStmt.nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.setConst {dst} (BitVec.ofNat 64 {imm}))"
            ));
        }
        StoreWorldStmt::Copy { dst, src } => {
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.copy {dst} {src})"
            ));
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.binOp {} {dst} {lhs} {rhs})",
                scalar_binop_lean(*op)
            ));
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.load {} {} {dst} {base} {idx})",
                mem_region_class_lean(*rc),
                load_width_lean(*width)
            ));
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.loadBE {} {} {dst} {base} {idx})",
                mem_region_class_lean(*rc),
                load_width_lean(*width)
            ));
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.store {} {} {base} {idx} {val})",
                mem_region_class_lean(*rc),
                store_width_lean(*width)
            ));
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.storeBE {} {} {base} {idx} {val})",
                mem_region_class_lean(*rc),
                store_width_lean(*width)
            ));
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let arg_list: Vec<String> = args.iter().map(usize::to_string).collect();
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.call {dst} {callee_idx} \"{}\" [{}])",
                callee_hash.as_str(),
                arg_list.join(", ")
            ));
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let arg_list: Vec<String> = args.iter().map(usize::to_string).collect();
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.callSW {dst} {callee_idx} \"{}\" [{}])",
                callee_hash.as_str(),
                arg_list.join(", ")
            ));
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            out.push_str(&format!("(X86_64StoreWorldSem.StoreWorldStmt.ifNz {cond} "));
            render_store_world_stmt_lean(then_body, out);
            out.push(' ');
            render_store_world_stmt_lean(else_body, out);
            out.push(')');
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            out.push_str(&format!(
                "(X86_64StoreWorldSem.StoreWorldStmt.forLoop {count_slot} {iter_slot} "
            ));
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

fn store_world_prog_to_optb_ast(prog: &StoreWorldSsaProgram) -> OptionBExprAst {
    app(
        c("X86_64StoreWorldSem.StoreWorldProg.mk"),
        vec![
            nat_usize(prog.num_slots()),
            nat_usize(prog.frame_bytes()),
            store_world_stmt_to_optb_ast(prog.body()),
            nat_usize(prog.ret_slot()),
            bool_ast(prog.entry_pre().has_world_token),
        ],
    )
}

fn store_world_entry_pre_to_optb_ast(pre: &StoreWorldEntryPre) -> OptionBExprAst {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    let pair_nat_ty = prod_ty(c("Nat"), c("Nat"));
    let triple_nat_ty = prod_ty(c("Nat"), pair_nat_ty.clone());

    let rc_elems = readable_const
        .iter()
        .map(|&(a, b)| prod_mk(c("Nat"), c("Nat"), nat_usize(a), nat_u64(b)))
        .collect();
    let wc_elems = writable_const
        .iter()
        .map(|&(a, b)| prod_mk(c("Nat"), c("Nat"), nat_usize(a), nat_u64(b)))
        .collect();
    let rs_elems = readable_slices
        .iter()
        .map(|&(a, b, d)| {
            prod_mk(
                c("Nat"),
                pair_nat_ty.clone(),
                nat_usize(a),
                prod_mk(c("Nat"), c("Nat"), nat_usize(b), nat_u64(d)),
            )
        })
        .collect();
    let wt_elems = writable_tables
        .iter()
        .map(|t| {
            let WritableTableExtent {
                ptr_arg,
                cap_arg,
                elem_stride: _,
                max_cap,
            } = t;
            let stride_shift = t
                .stride_shift()
                .expect("validated writable table stride_shift");
            let opt_none_nat = app(c("Option.none"), vec![c("Nat")]);
            app(
                c("X86_64CallLinkSem.TableExtentSpec.mk"),
                vec![
                    nat_usize(*ptr_arg),
                    nat_usize(*cap_arg),
                    nat_usize(stride_shift),
                    nat_u64(*max_cap),
                    opt_none_nat.clone(),
                    opt_none_nat,
                ],
            )
        })
        .collect();
    let ab_elems = arg_bounds
        .iter()
        .map(|&(a, lo, hi)| {
            prod_mk(
                c("Nat"),
                pair_nat_ty.clone(),
                nat_usize(a),
                prod_mk(c("Nat"), c("Nat"), nat_u64(lo), nat_u64(hi)),
            )
        })
        .collect();

    app(
        c("X86_64StoreWorldSem.StoreWorldEntryPre.mk"),
        vec![
            list_ast(&pair_nat_ty, rc_elems),
            list_ast(&pair_nat_ty, wc_elems),
            list_ast(&triple_nat_ty, rs_elems),
            list_ast(&c("X86_64CallLinkSem.TableExtentSpec"), wt_elems),
            list_ast(&triple_nat_ty, ab_elems),
            bool_ast(*has_world_token),
        ],
    )
}

/// P1-3 + P2-2-closed companion theorem tying `NobleKeccakF1600FullByteProof.keccakF1600Prog`
/// to the exact consumer-derived `StoreWorldProg` parsed from `kernels/crypto/keccak_f1600.nssa`:
/// conjoins BOTH universal `evalStoreWorldProg` equality AND universal `swStepBound` equality
/// so neither functional semantics NOR bounded-step budgets can be inflated!
fn expected_keccak_prog_eq_ast_with_target(parsed_prog_ast: OptionBExprAst) -> OptionBExprAst {
    let bv64 = || app(c("BitVec"), vec![nat_lit("64")]);
    let nil_link = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]);
    let spec_ty = prod_ty(bv64(), c("NobleMemSem.Mem"));
    let forall_e = |ty: OptionBExprAst, body: OptionBExprAst| OptionBExprAst::ForallE {
        ty: Box::new(ty),
        body: Box::new(body),
    };
    let eval_lhs = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            c("NobleKeccakF1600FullByteProof.keccakF1600Prog"),
            nil_link.clone(),
            OptionBExprAst::BVar(4),
            OptionBExprAst::BVar(3),
            OptionBExprAst::BVar(2),
            OptionBExprAst::BVar(1),
            OptionBExprAst::BVar(0),
        ],
    );
    let eval_rhs = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            parsed_prog_ast.clone(),
            nil_link.clone(),
            OptionBExprAst::BVar(4),
            OptionBExprAst::BVar(3),
            OptionBExprAst::BVar(2),
            OptionBExprAst::BVar(1),
            OptionBExprAst::BVar(0),
        ],
    );
    let eval_eq = forall_e(
        bv64(),
        forall_e(
            bv64(),
            forall_e(
                bv64(),
                forall_e(
                    bv64(),
                    forall_e(
                        c("NobleMemSem.Mem"),
                        app(c("Eq"), vec![spec_ty, eval_lhs, eval_rhs]),
                    ),
                ),
            ),
        ),
    );
    let step_lhs = app(
        c("X86_64StoreWorldSem.swStepBound"),
        vec![
            c("NobleKeccakF1600FullByteProof.keccakF1600Prog"),
            nil_link.clone(),
            OptionBExprAst::BVar(0),
        ],
    );
    let step_rhs = app(
        c("X86_64StoreWorldSem.swStepBound"),
        vec![parsed_prog_ast, nil_link, OptionBExprAst::BVar(0)],
    );
    let step_eq = forall_e(
        c("X86_64MemSem.MemAbiInitState"),
        app(c("Eq"), vec![c("Nat"), step_lhs, step_rhs]),
    );
    app(c("And"), vec![eval_eq, step_eq])
}

fn expected_keccak_prog_eq_ast(prog: &StoreWorldSsaProgram) -> OptionBExprAst {
    expected_keccak_prog_eq_ast_with_target(store_world_prog_to_optb_ast(prog))
}

fn render_keccak_prog_eq_lean(prog: &StoreWorldSsaProgram) -> String {
    let mut body_lean = String::with_capacity(16384);
    render_store_world_stmt_lean(prog.body(), &mut body_lean);
    let req_world = if prog.entry_pre().has_world_token {
        "Bool.true"
    } else {
        "Bool.false"
    };
    let num_slots = prog.num_slots();
    let frame_bytes = prog.frame_bytes();
    let ret_slot = prog.ret_slot();
    format!(
        r#"private def optb_flat : X86_64StoreWorldSem.StoreWorldStmt → List X86_64StoreWorldSem.StoreWorldStmt
  | .nop => []
  | .setConst d i => [.setConst d i]
  | .copy d s => [.copy d s]
  | .binOp op d l r => [.binOp op d l r]
  | .load rc w d b i => [.load rc w d b i]
  | .loadBE rc w d b i => [.loadBE rc w d b i]
  | .store rc w b i v => [.store rc w b i v]
  | .storeBE rc w b i v => [.storeBE rc w b i v]
  | .call d c h a => [.call d c h a]
  | .callSW d c h a => [.callSW d c h a]
  | .pair a b => optb_flat a ++ optb_flat b
  | .ifNz c t e => [.ifNz c (optb_flatListToStmt (optb_flat t)) (optb_flatListToStmt (optb_flat e))]
  | .forLoop cnt it b => [.forLoop cnt it (optb_flatListToStmt (optb_flat b))]
where
  optb_flatListToStmt : List X86_64StoreWorldSem.StoreWorldStmt → X86_64StoreWorldSem.StoreWorldStmt
  | [] => .nop
  | [s] => s
  | s :: ss => .pair s (optb_flatListToStmt ss)

private def optb_evalList (lt : List X86_64CallLinkSem.LinkEntry) :
    List X86_64StoreWorldSem.StoreWorldStmt → X86_64CallLinkSem.SlotEnv → X86_64StoreWorldSem.World →
    X86_64CallLinkSem.SlotEnv × X86_64StoreWorldSem.World
  | [], e, w => (e, w)
  | s :: ss, e, w =>
    let r := X86_64StoreWorldSem.evalStoreWorldStmt lt s e w
    optb_evalList lt ss r.1 r.2

private theorem optb_evalList_append (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (l1 l2 : List X86_64StoreWorldSem.StoreWorldStmt) e w,
      optb_evalList lt (l1 ++ l2) e w =
        let r := optb_evalList lt l1 e w
        optb_evalList lt l2 r.1 r.2
  | [], _, _, _ => rfl
  | _ :: ss, l2, _, _ => optb_evalList_append lt ss l2 _ _

private theorem optb_evalListToStmt (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (l : List X86_64StoreWorldSem.StoreWorldStmt) e w,
      X86_64StoreWorldSem.evalStoreWorldStmt lt (optb_flat.optb_flatListToStmt l) e w =
        optb_evalList lt l e w
  | [], _, _ => rfl
  | [s], e, w => by simp [optb_flat.optb_flatListToStmt, optb_evalList]
  | _ :: s' :: ss, e, w => by
    simp only [optb_flat.optb_flatListToStmt, X86_64StoreWorldSem.evalStoreWorldStmt, optb_evalList]
    exact optb_evalListToStmt lt (s' :: ss) _ _

private theorem optb_evalForIter_congr
    (f g : BitVec 64 → X86_64CallLinkSem.SlotEnv → X86_64StoreWorldSem.World →
      X86_64CallLinkSem.SlotEnv × X86_64StoreWorldSem.World)
    (h : ∀ i e w, f i e w = g i e w) :
    ∀ (base k : Nat) e w,
      X86_64StoreWorldSem.evalSWForIter f base k e w =
      X86_64StoreWorldSem.evalSWForIter g base k e w
  | _, 0, _, _ => rfl
  | base, k + 1, e, w => by
    simp only [X86_64StoreWorldSem.evalSWForIter, h]
    exact optb_evalForIter_congr f g h (base + 1) k _ _

private theorem optb_evalList_flat (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (s : X86_64StoreWorldSem.StoreWorldStmt) e w,
      optb_evalList lt (optb_flat s) e w = X86_64StoreWorldSem.evalStoreWorldStmt lt s e w
  | .nop, _, _ => rfl
  | .setConst _ _, _, _ => rfl
  | .copy _ _, _, _ => rfl
  | .binOp _ _ _ _, _, _ => rfl
  | .load _ _ _ _ _, _, _ => rfl
  | .loadBE _ _ _ _ _, _, _ => rfl
  | .store _ _ _ _ _, _, _ => rfl
  | .storeBE _ _ _ _ _, _, _ => rfl
  | .call _ _ _ _, _, _ => rfl
  | .callSW _ _ _ _, _, _ => rfl
  | .pair a b, e, w => by
    simp only [optb_flat, optb_evalList_append, optb_evalList_flat lt a, optb_evalList_flat lt b,
      X86_64StoreWorldSem.evalStoreWorldStmt]
  | .ifNz c t e0, e, w => by
    simp only [optb_flat, optb_evalList, X86_64StoreWorldSem.evalStoreWorldStmt]
    split
    · rw [optb_evalListToStmt, optb_evalList_flat lt t]
    · rw [optb_evalListToStmt, optb_evalList_flat lt e0]
  | .forLoop cnt it b, e, w => by
    simp only [optb_flat, optb_evalList, X86_64StoreWorldSem.evalStoreWorldStmt]
    apply optb_evalForIter_congr
    intro i e1 w1
    rw [optb_evalListToStmt, optb_evalList_flat lt b]

private def optb_stepList (lt : List X86_64CallLinkSem.LinkEntry) :
    List X86_64StoreWorldSem.StoreWorldStmt → X86_64CallLinkSem.SlotEnv → X86_64StoreWorldSem.World → Nat
  | [], _, _ => 0
  | s :: ss, e, w =>
    let r := X86_64StoreWorldSem.evalStoreWorldStmt lt s e w
    X86_64StoreWorldSem.evalSWStmtStepBound lt s e w + optb_stepList lt ss r.1 r.2

private theorem optb_stepList_append (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (l1 l2 : List X86_64StoreWorldSem.StoreWorldStmt) e w,
      optb_stepList lt (l1 ++ l2) e w =
        optb_stepList lt l1 e w +
        let r := optb_evalList lt l1 e w
        optb_stepList lt l2 r.1 r.2
  | [], _, _, _ => by simp [optb_stepList, optb_evalList]
  | s :: ss, l2, e, w => by
    simp only [List.cons_append, optb_stepList, optb_evalList, optb_stepList_append lt ss l2, Nat.add_assoc]

private theorem optb_stepListToStmt (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (l : List X86_64StoreWorldSem.StoreWorldStmt) e w,
      X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt l) e w =
        optb_stepList lt l e w
  | [], _, _ => rfl
  | [s], e, w => (Nat.add_zero _).symm
  | s :: s' :: ss, e, w => by
    change X86_64StoreWorldSem.evalSWStmtStepBound lt s e w +
      X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt (s' :: ss))
        (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).1
        (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).2 =
      X86_64StoreWorldSem.evalSWStmtStepBound lt s e w +
      optb_stepList lt (s' :: ss)
        (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).1
        (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).2
    exact congrArg (Nat.add _) (optb_stepListToStmt lt (s' :: ss) _ _)

private theorem optb_evalForStepBound_congr (lt : List X86_64CallLinkSem.LinkEntry) (it : Nat)
    (b1 b2 : X86_64StoreWorldSem.StoreWorldStmt)
    (f1 f2 : X86_64CallLinkSem.SlotEnv → X86_64StoreWorldSem.World → Nat)
    (heval : ∀ e w, X86_64StoreWorldSem.evalStoreWorldStmt lt b1 e w = X86_64StoreWorldSem.evalStoreWorldStmt lt b2 e w)
    (hstep : ∀ e w, f1 e w = f2 e w) :
    ∀ (base k : Nat) e w,
      X86_64StoreWorldSem.evalSWForStepBound lt it b1 f1 base k e w =
      X86_64StoreWorldSem.evalSWForStepBound lt it b2 f2 base k e w
  | _, 0, _, _ => rfl
  | base, k + 1, e, w => by
    change 4 + f1 e w + 4 +
      X86_64StoreWorldSem.evalSWForStepBound lt it b1 f1 (base + 1) k
        (X86_64CallLinkSem.updateSlot (X86_64StoreWorldSem.evalStoreWorldStmt lt b1 e w).1 it (BitVec.ofNat 64 base + 1#64))
        (X86_64StoreWorldSem.evalStoreWorldStmt lt b1 e w).2 =
      4 + f2 e w + 4 +
      X86_64StoreWorldSem.evalSWForStepBound lt it b2 f2 (base + 1) k
        (X86_64CallLinkSem.updateSlot (X86_64StoreWorldSem.evalStoreWorldStmt lt b2 e w).1 it (BitVec.ofNat 64 base + 1#64))
        (X86_64StoreWorldSem.evalStoreWorldStmt lt b2 e w).2
    rw [hstep e w, heval e w]
    exact congrArg (Nat.add _) (optb_evalForStepBound_congr lt it b1 b2 f1 f2 heval hstep (base + 1) k _ _)

private theorem optb_stepList_flat (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (s : X86_64StoreWorldSem.StoreWorldStmt) e w,
      optb_stepList lt (optb_flat s) e w = X86_64StoreWorldSem.evalSWStmtStepBound lt s e w
  | .nop, _, _ => rfl
  | .setConst _ _, _, _ => Nat.add_zero _
  | .copy _ _, _, _ => Nat.add_zero _
  | .binOp _ _ _ _, _, _ => Nat.add_zero _
  | .load _ _ _ _ _, _, _ => Nat.add_zero _
  | .loadBE _ _ _ _ _, _, _ => Nat.add_zero _
  | .store _ _ _ _ _, _, _ => Nat.add_zero _
  | .storeBE _ _ _ _ _, _, _ => Nat.add_zero _
  | .call _ _ _ _, _, _ => Nat.add_zero _
  | .callSW _ _ _ _, _, _ => Nat.add_zero _
  | .pair a b, e, w => by
    change optb_stepList lt (optb_flat a ++ optb_flat b) e w =
      X86_64StoreWorldSem.evalSWStmtStepBound lt a e w +
      X86_64StoreWorldSem.evalSWStmtStepBound lt b
        (X86_64StoreWorldSem.evalStoreWorldStmt lt a e w).1
        (X86_64StoreWorldSem.evalStoreWorldStmt lt a e w).2
    rw [optb_stepList_append, optb_stepList_flat lt a, optb_evalList_flat lt a, optb_stepList_flat lt b]
  | .ifNz c t e0, e, w => by
    change (if e c != 0#64 then
        3 + (X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt (optb_flat t)) e w + 1)
      else
        3 + X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt (optb_flat e0)) e w) + 0 =
      if e c != 0#64 then
        3 + (X86_64StoreWorldSem.evalSWStmtStepBound lt t e w + 1)
      else
        3 + X86_64StoreWorldSem.evalSWStmtStepBound lt e0 e w
    rw [Nat.add_zero]
    split
    · rw [optb_stepListToStmt, optb_stepList_flat lt t]
    · rw [optb_stepListToStmt, optb_stepList_flat lt e0]
  | .forLoop cnt it b, e, w => by
    change 2 + X86_64StoreWorldSem.evalSWForStepBound lt it (optb_flat.optb_flatListToStmt (optb_flat b))
        (X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt (optb_flat b)))
        0 (e cnt).toNat (X86_64CallLinkSem.updateSlot e it 0#64) w + 0 =
      2 + X86_64StoreWorldSem.evalSWForStepBound lt it b
        (X86_64StoreWorldSem.evalSWStmtStepBound lt b)
        0 (e cnt).toNat (X86_64CallLinkSem.updateSlot e it 0#64) w
    rw [Nat.add_zero]
    exact congrArg (Nat.add 2)
      (optb_evalForStepBound_congr lt it _ b _ _
        (fun e1 w1 => by rw [optb_evalListToStmt, optb_evalList_flat lt b])
        (fun e1 w1 => by rw [optb_stepListToStmt, optb_stepList_flat lt b])
        0 (e cnt).toNat (X86_64CallLinkSem.updateSlot e it 0#64) w)

private theorem optb_evalProg_congr
    (p1 p2 : X86_64StoreWorldSem.StoreWorldProg)
    (hret : p1.retSlot = p2.retSlot)
    (hflat : optb_flat p1.body = optb_flat p2.body)
    (rdi rsi rdx rcx : BitVec 64) (mem : NobleMemSem.Mem) :
    X86_64StoreWorldSem.evalStoreWorldProg p1 [] rdi rsi rdx rcx mem =
    X86_64StoreWorldSem.evalStoreWorldProg p2 [] rdi rsi rdx rcx mem := by
  unfold X86_64StoreWorldSem.evalStoreWorldProg
  have hstmt :
      X86_64StoreWorldSem.evalStoreWorldStmt [] p1.body (X86_64CallLinkSem.initSlotEnv rdi rsi rdx rcx) {{ mem := mem }} =
      X86_64StoreWorldSem.evalStoreWorldStmt [] p2.body (X86_64CallLinkSem.initSlotEnv rdi rsi rdx rcx) {{ mem := mem }} := by
    rw [← optb_evalList_flat, ← optb_evalList_flat, hflat]
  rw [hstmt, hret]

private theorem optb_swStepBound_congr
    (p1 p2 : X86_64StoreWorldSem.StoreWorldProg)
    (hflat : optb_flat p1.body = optb_flat p2.body)
    (init : X86_64MemSem.MemAbiInitState) :
    X86_64StoreWorldSem.swStepBound p1 [] init =
    X86_64StoreWorldSem.swStepBound p2 [] init := by
  unfold X86_64StoreWorldSem.swStepBound
  rw [← optb_stepList_flat, ← optb_stepList_flat, hflat]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private theorem optb_keccakF1600Prog_flat_eq :
    optb_flat NobleKeccakF1600FullByteProof.keccakF1600Prog.body =
    optb_flat {body_lean} := rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem {OPTB_KECCAK_PROG_EQ_THM} :
    (∀ (rdi rsi rdx rcx : BitVec 64) (mem : NobleMemSem.Mem),
      X86_64StoreWorldSem.evalStoreWorldProg NobleKeccakF1600FullByteProof.keccakF1600Prog [] rdi rsi rdx rcx mem =
      X86_64StoreWorldSem.evalStoreWorldProg
        (X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes} {body_lean} {ret_slot} {req_world})
        [] rdi rsi rdx rcx mem) ∧
    (∀ (init : X86_64MemSem.MemAbiInitState),
      X86_64StoreWorldSem.swStepBound NobleKeccakF1600FullByteProof.keccakF1600Prog [] init =
      X86_64StoreWorldSem.swStepBound
        (X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes} {body_lean} {ret_slot} {req_world})
        [] init) :=
  ⟨fun rdi rsi rdx rcx mem =>
     optb_evalProg_congr
       NobleKeccakF1600FullByteProof.keccakF1600Prog
       (X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes} {body_lean} {ret_slot} {req_world})
       rfl optb_keccakF1600Prog_flat_eq rdi rsi rdx rcx mem,
   fun init =>
     optb_swStepBound_congr
       NobleKeccakF1600FullByteProof.keccakF1600Prog
       (X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes} {body_lean} {ret_slot} {req_world})
       optb_keccakF1600Prog_flat_eq init⟩
"#
    )
}

fn expected_keccak_sw_pcc_sound_nonvacuous_ast() -> OptionBExprAst {
    let eq = |ty: OptionBExprAst, lhs: OptionBExprAst, rhs: OptionBExprAst| {
        app(c("Eq"), vec![ty, lhs, rhs])
    };
    let le_nat = |lhs: OptionBExprAst, rhs: OptionBExprAst| {
        app(c("LE.le"), vec![c("Nat"), c("instLENat"), lhs, rhs])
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
    let init_field = |field: &str, expr: OptionBExprAst| {
        app(c(&format!("X86_64MemSem.MemAbiInitState.{field}")), vec![expr])
    };

    let list_mr = app(c("List"), vec![c("NobleMemSem.MemRange")]);
    let inner_prod = prod_ty(list_mr.clone(), c("Nat"));
    let outer_prod = prod_ty(c("X86_64MemSem.MemAbiInitState"), inner_prod.clone());
    let p_fst = || {
        app(
            c("Prod.fst"),
            vec![
                c("X86_64MemSem.MemAbiInitState"),
                inner_prod.clone(),
                OptionBExprAst::BVar(0),
            ],
        )
    };
    let p_snd = || {
        app(
            c("Prod.snd"),
            vec![
                c("X86_64MemSem.MemAbiInitState"),
                inner_prod.clone(),
                OptionBExprAst::BVar(0),
            ],
        )
    };
    let p_snd_fst = || app(c("Prod.fst"), vec![list_mr.clone(), c("Nat"), p_snd()]);
    let p_snd_snd = || app(c("Prod.snd"), vec![list_mr.clone(), c("Nat"), p_snd()]);

    let nv_body = and_chain(vec![
        eq(
            c("Nat"),
            app(
                c("HMod.hMod"),
                vec![
                    c("Nat"),
                    c("Nat"),
                    c("Nat"),
                    app(c("instHMod"), vec![c("Nat"), c("Nat.instMod")]),
                    app(
                        c("BitVec.toNat"),
                        vec![nat_lit("64"), init_field("rsp0", p_fst())],
                    ),
                    nat_lit("16"),
                ],
            ),
            nat_lit("8"),
        ),
        le_nat(nat_u64(KECCAK_F1600_MAX_STACK_BYTES), p_snd_snd()),
        app(
            c("X86_64CallLinkSem.StackMemDisjoint"),
            vec![
                init_field("rsp0", p_fst()),
                p_snd_snd(),
                init_field("readable", p_fst()),
                p_snd_fst(),
            ],
        ),
        app(
            c("X86_64StoreWorldSem.SWEntryPreSat"),
            vec![
                c("NobleKeccakF1600FullByteProof.keccakF1600EntryPre"),
                p_fst(),
                p_snd_fst(),
            ],
        ),
    ]);
    app(
        c("NobleOptionBTactics.NobleNonVacuous"),
        vec![outer_prod.clone(), lam(outer_prod, nv_body)],
    )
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

fn load_frozen_v2_dossier_spec_id(dossier_rel_path: &str) -> [u8; 32] {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(dossier_rel_path);
    let raw = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed reading frozen v2 dossier `{}`: {e}", path.display()));
    let v: serde_json::Value = serde_json::from_str(&raw)
        .unwrap_or_else(|e| panic!("failed parsing frozen v2 dossier `{}`: {e}", path.display()));
    assert_eq!(
        v.get("schema").and_then(|s| s.as_str()),
        Some("noble-frozen-spec-dossier-artifact/v2"),
        "frozen dossier artifact schema must be v2"
    );
    let dossier = v.get("dossier").expect("frozen artifact must contain dossier object");
    assert_eq!(
        dossier.get("schema").and_then(|s| s.as_str()),
        Some("noble-spec-dossier/v2"),
        "frozen dossier schema must be noble-spec-dossier/v2"
    );
    let lean_mod = dossier
        .get("behavioral_spec_binding")
        .and_then(|b| b.get("lean_module"))
        .and_then(|s| s.as_str())
        .expect("frozen v2 dossier must declare behavioral_spec_binding.lean_module");
    assert!(!lean_mod.is_empty(), "behavioral_spec_binding.lean_module must be non-empty");
    let spec_id_hex = dossier
        .get("identity")
        .and_then(|id| id.get("spec_id"))
        .and_then(|s| s.as_str())
        .expect("frozen v2 dossier must declare identity.spec_id");
    decode_hex32_exact(spec_id_hex)
}

fn keccak_target_binding(parsed: &StoreWorldSsaProgram) -> OptionBTargetBinding {
    let candidate_ssa_blake3 = decode_hex32_exact(parsed.ssa_blake3());
    let artifact_blake3 = decode_hex32_exact(KECCAK_F1600_ARTIFACT_BLAKE3_HEX);
    let spec_id = load_frozen_v2_dossier_spec_id(
        "tools/noble-spec-dossier/dossiers/keccak-sha3-fips202.v2.json",
    );
    let contract_id =
        *blake3::hash(b"noble-contract/v1:fips202-keccak-f1600:ctx1024-io2048").as_bytes();
    let abi_id =
        *blake3::hash(b"noble-abi/v1:x86_64-sysv-store-world:stack2456").as_bytes();
    OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: "NobleKeccakF1600FullByteProof.keccakF1600_sw_pcc_sound".to_string(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: "NobleKeccakF1600FullByteProof.keccakF1600Chunks".to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: true,
                    expected_blake3: artifact_blake3,
                    expected_len: KECCAK_F1600_ARTIFACT_LEN,
                },
            },
            OptionBExpectedDef {
                name: "NobleKeccakF1600FullByteProof.keccakF1600EntryPre".to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(
                    store_world_entry_pre_to_optb_ast(parsed.entry_pre()),
                ),
            },
            OptionBExpectedDef {
                name: OPTB_KECCAK_PROG_EQ_THM.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    expected_keccak_prog_eq_ast(parsed),
                ),
            },
            OptionBExpectedDef {
                name: "NobleKeccakF1600FullByteProof.keccakF1600_sw_pcc_sound_nonvacuous"
                    .to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    expected_keccak_sw_pcc_sound_nonvacuous_ast(),
                ),
            },
        ],
    }
}

/// Consumer-owned exact Lean 4.35 theorem AST for
/// `NobleKeccakF1600FullByteProof.keccakF1600_sw_pcc_sound` (15-conjunct StoreWorld
/// hardware-byte certification theorem for the 14,509 B Keccak-f[1600] kernel,
/// `max_stack_bytes = 2456`, 0 callees).
fn expected_keccak_sw_pcc_sound_ast() -> OptionBExprAst {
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

    let init_field = |field: &str, depth: u64| {
        app(
            c(&format!("X86_64MemSem.MemAbiInitState.{field}")),
            vec![OptionBExprAst::BVar(depth)],
        )
    };
    let post_field = |field: &str, depth: u64| {
        app(
            c(&format!("X86_64CallLinkSem.CallLinkState.{field}")),
            vec![OptionBExprAst::BVar(depth)],
        )
    };

    let nil_link = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]);
    let nil_callee = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkedCallee")]);
    let spec_ty = app(c("Prod"), vec![bv64(), c("NobleMemSem.Mem")]);

    let body_and = and_chain(vec![
        app(
            c("X86_64StoreWorldSem.ExecStoreWorldLinked"),
            vec![
                app(
                    c("List.flatten"),
                    vec![
                        c("UInt8"),
                        c("NobleKeccakF1600FullByteProof.keccakF1600Chunks"),
                    ],
                ),
                nil_callee,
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
        ),
        le_nat(
            OptionBExprAst::BVar(1),
            app(
                c("X86_64StoreWorldSem.swStepBound"),
                vec![
                    c("NobleKeccakF1600FullByteProof.keccakF1600Prog"),
                    nil_link.clone(),
                    OptionBExprAst::BVar(11),
                ],
            ),
        ),
        eq(c("Bool"), post_field("halted", 0), c("Bool.true")),
        eq(
            bv64(),
            post_field("rax", 0),
            app(
                c("Prod.fst"),
                vec![bv64(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(3)],
            ),
        ),
        forall_e(
            bv64(),
            eq(
                c("UInt8"),
                app(post_field("mem", 1), vec![OptionBExprAst::BVar(0)]),
                app(
                    app(
                        c("Prod.snd"),
                        vec![bv64(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(4)],
                    ),
                    vec![OptionBExprAst::BVar(0)],
                ),
            ),
        ),
        app(
            c("NobleMemSem.memFramePreserved"),
            vec![
                init_field("mem0", 11),
                post_field("mem", 0),
                OptionBExprAst::BVar(10),
            ],
        ),
        eq(bv64(), post_field("rbx", 0), init_field("rbx0", 11)),
        eq(bv64(), post_field("rbp", 0), init_field("rbp0", 11)),
        eq(bv64(), post_field("r12", 0), init_field("r12_0", 11)),
        eq(bv64(), post_field("r13", 0), init_field("r13_0", 11)),
        eq(bv64(), post_field("r14", 0), init_field("r14_0", 11)),
        eq(bv64(), post_field("r15", 0), init_field("r15_0", 11)),
        eq(
            bv64(),
            post_field("rsp", 0),
            app(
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
            ),
        ),
        eq(bv64(), post_field("retPc", 0), init_field("retAddr", 11)),
        le_nat(
            post_field("maxStackUsed", 0),
            nat_u64(KECCAK_F1600_MAX_STACK_BYTES),
        ),
    ]);

    let exists_post = app(
        c("Exists"),
        vec![
            c("X86_64CallLinkSem.CallLinkState"),
            lam(c("X86_64CallLinkSem.CallLinkState"), body_and),
        ],
    );
    let exists_steps = app(c("Exists"), vec![c("Nat"), lam(c("Nat"), exists_post)]);
    let forall_havoc = forall_e(
        forall_e(c("Nat"), c("X86_64CallLinkSem.CallerSavedHavoc")),
        exists_steps,
    );

    let eval_spec_val = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            c("NobleKeccakF1600FullByteProof.keccakF1600Prog"),
            nil_link,
            init_field("rdi", 7),
            init_field("rsi", 7),
            init_field("rdx", 7),
            init_field("rcx", 7),
            init_field("mem0", 7),
        ],
    );
    let let_spec = OptionBExprAst::LetE {
        ty: Box::new(spec_ty),
        val: Box::new(eval_spec_val),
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
    let hstack_ty = le_nat(nat_u64(KECCAK_F1600_MAX_STACK_BYTES), OptionBExprAst::BVar(2));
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
            c("NobleKeccakF1600FullByteProof.keccakF1600EntryPre"),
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
fn keccak_f1600_ssa_identity_and_consumer_binding() {
    let root = repo_root();
    let ssa_path = root.join("kernels/crypto/keccak_f1600.nssa");
    let ssa_src = fs::read_to_string(&ssa_path).expect("read kernels/crypto/keccak_f1600.nssa");
    let raw_ssa_blake3 = encode_hex(blake3::hash(ssa_src.as_bytes()).as_bytes());
    assert_eq!(
        raw_ssa_blake3, KECCAK_F1600_RAW_SSA_BLAKE3_HEX,
        "raw SSA digest of kernels/crypto/keccak_f1600.nssa drifted"
    );

    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
        .expect("parse kernels/crypto/keccak_f1600.nssa as StoreWorldSsaProgram");
    assert_eq!(
        parsed.ssa_blake3(),
        KECCAK_F1600_ALPHA_SSA_BLAKE3_HEX,
        "alpha-normalized ssa_blake3 of kernels/crypto/keccak_f1600.nssa drifted"
    );
    assert_eq!(parsed.fn_name(), "keccak_f1600_exec");
    assert_eq!(parsed.num_slots(), 305);
    assert_eq!(parsed.frame_bytes(), 2448);
    assert_eq!(parsed.ret_slot(), 48);
    assert_eq!(parsed.entry_pre().writable_const, vec![(0, 1024), (1, 2048)]);
    assert!(parsed.entry_pre().has_world_token);

    let binding = keccak_target_binding(&parsed);
    assert_eq!(
        encode_hex(&binding.candidate_ssa_blake3),
        KECCAK_F1600_ALPHA_SSA_BLAKE3_HEX
    );
    assert_eq!(
        encode_hex(&binding.artifact_blake3),
        KECCAK_F1600_ARTIFACT_BLAKE3_HEX
    );
    assert_eq!(
        binding.expected_defs.len(),
        4,
        "Keccak-f[1600] Option B binding MUST pin Chunks + EntryPre + Prog_eq (eval+stepBound) + NonVacuous"
    );

    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    assert_ne!(pinned_base.closure_blake3(), [0u8; 32]);

    let expected_ast = expected_keccak_sw_pcc_sound_ast();
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
        .expect("verify pinned Lean 4.35 triple-kernel toolchain");

    // Fast fail-closed negative controls via public `certify_option_b_export` façade.
    let signer_good = TestLmsSigner::from_seed([0x21u8; 16], [0x32u8; 32]);
    let signer_other = TestLmsSigner::from_seed([0x43u8; 16], [0x54u8; 32]);
    let pubkey_good = signer_good.public_key();
    let pubkey_other = signer_other.public_key();
    let manifest = sign_manifest(
        &signer_good,
        0,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_base.closure_blake3(),
        [0x66u8; 32],
        KECCAK_F1600_MAX_STACK_BYTES,
    );

    let err_wrong_pk = certify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        60_000,
        OptionBExportCertifyRequest {
            raw_ndjson: b"not-parsed",
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey_other,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("wrong caller-pinned LMS pubkey MUST fail closed");
    assert_eq!(err_wrong_pk.code, "E_MANIFEST_SIGNATURE_INVALID");

    let mut tampered_manifest = manifest.clone();
    tampered_manifest.max_stack_bytes = 4096;
    let err_tampered = certify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        60_000,
        OptionBExportCertifyRequest {
            raw_ndjson: b"not-parsed",
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &tampered_manifest,
            pinned_lms_pubkey: &pubkey_good,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("tampered manifest MUST fail closed");
    assert_eq!(err_tampered.code, "E_MANIFEST_DIGEST_MISMATCH");

    let injected_ndjson = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.1\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"X86_64StoreWorldSem\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"evilKeccakBaseDecl\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"def\":{\"name\":2,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"opaque\",\"safety\":\"safe\",\"all\":[2]}}\n"
    );
    let err_injected = certify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        toolchain,
        60_000,
        OptionBExportCertifyRequest {
            raw_ndjson: injected_ndjson.as_bytes(),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey_good,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("unpinned declaration in protected base namespace MUST fail closed");
    assert_eq!(err_injected.code, "E_OPTB_UNPINNED_BASE_DECL");
}

#[test]
#[ignore = "requires live Linux bubblewrap + prlimit + seccomp + pinned Lean 4.35 triple-kernel toolchain"]
fn live_keccak_f1600_certify_option_b_facade_and_negative_controls() {
    let base_policy =
        OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new()).expect("default hardened Option B sandbox policy");
    let policy = base_policy
        .with_quotas(600, 16 * 1024 * 1024 * 1024, 600_000, 128 * 1024 * 1024)
        .expect("hardened Option B quotas for 14,509 B Keccak-f[1600] proof");
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
        .expect("verify pinned Lean 4.35 triple-kernel toolchain");

    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");

    // 1. Compile read-only base semantics closure into a private 0o700 temp dir
    //    (zero .olean files ever written into verification/gpu-lower/proofs/).
    let staged_base = PrivateTempDir::create("optb-keccak-f1600-base");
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
        "NoblePqcLmsSem",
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

    let ssa_src = fs::read_to_string(root.join("kernels/crypto/keccak_f1600.nssa"))
        .expect("read kernels/crypto/keccak_f1600.nssa");
    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
        .expect("parse kernels/crypto/keccak_f1600.nssa");
    let binding = keccak_target_binding(&parsed);
    let expected_ast = expected_keccak_sw_pcc_sound_ast();
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let mut proof_src = fs::read_to_string(proof_dir.join("NobleKeccakF1600FullByteProof.lean"))
        .expect("read NobleKeccakF1600FullByteProof.lean");
    proof_src.push('\n');
    proof_src.push_str(&render_binding_defs_lean(&binding));
    proof_src.push('\n');
    proof_src.push_str(&render_keccak_prog_eq_lean(&parsed));

    let roots = [
        binding.theorem_name.as_str(),
        "NobleKeccakF1600FullByteProof.keccakF1600Chunks",
        "NobleKeccakF1600FullByteProof.keccakF1600EntryPre",
        OPTB_KECCAK_PROG_EQ_THM,
        "NobleKeccakF1600FullByteProof.keccakF1600_sw_pcc_sound_nonvacuous",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];

    // Probe sandbox export once to compute the exact consumer-pinned target_theorem_ast_blake3
    // that the frozen LMS SpecProfileManifest signs over.
    let probe_export = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleKeccakF1600FullByteProof",
        &proof_src,
        &roots,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("probe sandbox elaboration & export for NobleKeccakF1600FullByteProof");
    let probe_verified =
        verify_option_b_export(&noble_os_port::StdHostIoPort::new(), probe_export.raw_ndjson(), &binding, &expected_ast, &pinned_base)
            .expect("verify probe ExportDag + 4-decl P1-3/P2-2 binding");
    let exact_ast_blake3 = probe_verified.target_theorem_ast_blake3();

    // Sign a real NIST SP 800-208 LMS SpecProfileManifest (max_stack_bytes = 2456).
    let signer = TestLmsSigner::from_seed([0x6Bu8; 16], [0xC5u8; 32]);
    let pubkey = signer.public_key();
    let good_manifest = sign_manifest(
        &signer,
        0,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_base.closure_blake3(),
        exact_ast_blake3,
        KECCAK_F1600_MAX_STACK_BYTES,
    );

    // 2. Live end-to-end admission through top-level public `certify_option_b` façade!
    let receipt = certify_option_b(&noble_os_port::StdHostIoPort::new(), 
        toolchain.clone(),
        300_000,
        OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: "NobleKeccakF1600FullByteProof",
            untrusted_lean_source: &proof_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path().to_str().unwrap()),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &good_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect("live public certify_option_b façade MUST mint a genuine ReleaseReceipt for Keccak-f[1600]");

    assert_eq!(receipt.schema(), RELEASE_RECEIPT_SCHEMA);
    assert_eq!(receipt.subject_kind(), "option_b_verified_export");
    assert_eq!(receipt.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(receipt.artifact_blake3(), KECCAK_F1600_ARTIFACT_BLAKE3_HEX);
    assert_eq!(receipt.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(receipt.con_ron_declarations_checked() > 4000);

    // 3. Round-trip ReleaseReceipt -> JSON -> UntrustedReceipt::revalidate_against
    //    (positive pass + 1-byte tamper negative control).
    let receipt_json = receipt.to_json_string();
    let untrusted_receipt: UntrustedReceipt = UntrustedReceipt::from_json_str(&receipt_json).expect("decode UntrustedReceipt JSON");
    let expected_claim_id = decode_hex32_exact(receipt.claim_id());
    let validated = untrusted_receipt
        .revalidate_against(
            &ReleasePolicy::pinned_435_legacy_compat(),
            binding.artifact_blake3,
            expected_claim_id,
        )
        .expect("revalidating minted Keccak-f[1600] ReleaseReceipt MUST pass");
    assert_eq!(validated.subject_kind(), "option_b_verified_export");
    assert_eq!(validated.trust_model(), RELEASE_TRUST_MODEL);
    assert!(!validated.is_live_replayed());

    let mut tampered_receipt = untrusted_receipt;
    tampered_receipt.export_blake3 = encode_hex(&[0xEEu8; 32]);
    let tamper_err = tampered_receipt
        .revalidate_against(
            &ReleasePolicy::pinned_435_legacy_compat(),
            binding.artifact_blake3,
            expected_claim_id,
        )
        .expect_err("1-byte tampered ReleaseReceipt MUST fail revalidation");
    assert_eq!(tamper_err.code, "E_RELEASE_RECEIPT_TAMPERED");

    // 4. Negative Control A: tampered LMS manifest (mismatched target_theorem_ast_blake3).
    let bad_ast_manifest = sign_manifest(
        &signer,
        1,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_base.closure_blake3(),
        [0xAAu8; 32],
        KECCAK_F1600_MAX_STACK_BYTES,
    );
    let checker = ReleaseChecker::new(toolchain, 300_000, None);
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
        .expect_err("tampered LMS manifest target_theorem_ast_blake3 MUST fail closed");
    assert_eq!(err_bad_ast.code, "E_RELEASE_OPTB_MANIFEST_MISMATCH");

    // 5. Negative Control B: live sandbox unpinned base decl injection into protected namespace.
    let injected_src = format!(
        "import X86_64StoreWorldSem\n\
         {defs}\n\
         def X86_64StoreWorldSem.evilKeccakInjected : Nat := 0\n\
         theorem optb_keccak_injected_probe : X86_64StoreWorldSem.evilKeccakInjected = 0 := rfl\n",
        defs = render_binding_defs_lean(&binding),
    );
    let injected_roots = [
        "optb_keccak_injected_probe",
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
        theorem_name: "optb_keccak_injected_probe".to_string(),
        expected_defs: binding.expected_defs.clone(),
    };
    let err_injected = checker
        .certify_option_b(&noble_os_port::StdHostIoPort::new(), OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: "OptBKeccakInjectedMod",
            untrusted_lean_source: &injected_src,
            export_roots: &injected_roots,
            staged_base_olean_dir: Some(staged_base.path().to_str().unwrap()),
            binding: &injected_binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &good_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        })
        .expect_err("live sandbox unpinned X86_64StoreWorldSem.* decl MUST fail closed");
    assert_eq!(err_injected.code, "E_OPTB_UNPINNED_BASE_DECL");

    // 6. Negative Control C: live sandbox vacuous `EntryPre` forgery (`readableConst := [(0, 2^62)]`)
    //    proving the exact 15-conjunct `keccakF1600_sw_pcc_sound` vacuously even when `Chunks`
    //    matches `[[]]` MUST fail closed strictly via `ExactDefValueAst(keccakF1600EntryPre)`!
    let empty_bytes_blake3 = *blake3::hash(&[]).as_bytes();
    let vacuous_strict_pre_binding = OptionBTargetBinding {
        spec_id: binding.spec_id,
        contract_id: binding.contract_id,
        abi_id: binding.abi_id,
        candidate_ssa_blake3: binding.candidate_ssa_blake3,
        artifact_blake3: empty_bytes_blake3,
        theorem_name: binding.theorem_name.clone(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: "NobleKeccakF1600FullByteProof.keccakF1600Chunks".to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: true,
                    expected_blake3: empty_bytes_blake3,
                    expected_len: 0,
                },
            },
            binding.expected_defs[1].clone(),
            binding.expected_defs[2].clone(),
            binding.expected_defs[3].clone(),
        ],
    };
    let vacuous_entry_src = format!(
        r#"import X86_64StoreWorldSem
import NobleOptionBTactics
namespace NobleKeccakF1600FullByteProof
open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem
def keccakF1600Chunks : List (List UInt8) := [[]]
def keccakF1600Prog : StoreWorldProg := {{ numSlots := 305, frameBytes := 2448, body := .nop, retSlot := 48, requiresWorld := true }}
def keccakF1600EntryPre : StoreWorldEntryPre := {{ readableConst := [(0, 4611686018427387904)] }}
theorem keccakF1600_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 2456 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat keccakF1600EntryPre init writable) :
    let spec := evalStoreWorldProg keccakF1600Prog [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc), ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked keccakF1600Chunks.flatten [] havoc steps (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound keccakF1600Prog [] init ∧
      post.halted = true ∧ post.rax = spec.1 ∧ (∀ a, post.mem a = spec.2 a) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 2456 := by
  have hbad := hpre.1 (0, 4611686018427387904) (List.Mem.head _)
  exact absurd hbad.1 (by decide)
end NobleKeccakF1600FullByteProof
{defs}
"#,
        defs = render_binding_defs_lean(&vacuous_strict_pre_binding),
    );
    let vacuous_roots = [
        binding.theorem_name.as_str(),
        "NobleKeccakF1600FullByteProof.keccakF1600Chunks",
        "NobleKeccakF1600FullByteProof.keccakF1600EntryPre",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let err_vacuous = checker
        .certify_option_b(&noble_os_port::StdHostIoPort::new(), OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: "OptBKeccakVacuousPreMod",
            untrusted_lean_source: &vacuous_entry_src,
            export_roots: &vacuous_roots,
            staged_base_olean_dir: Some(staged_base.path().to_str().unwrap()),
            binding: &vacuous_strict_pre_binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &good_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        })
        .expect_err("vacuous EntryPre forgery MUST fail closed via ExactDefValueAst");
    assert_eq!(
        err_vacuous.code, "E_OPTB_PROPOSITION_MISMATCH",
        "unexpected denial code for vacuous EntryPre forgery: {} ({})",
        err_vacuous.code, err_vacuous.message
    );

    // 7. Negative Control D: swapped `.nop` `Prog` body mismatch MUST fail closed via
    //    `CompanionTheoremAst(optb_keccakF1600Prog_eq)` (`E_OPTB_PROPOSITION_MISMATCH`).
    let mut swapped_prog_binding = binding.clone();
    let nop_prog_ast = app(
        c("X86_64StoreWorldSem.StoreWorldProg.mk"),
        vec![
            nat_lit("305"),
            nat_lit("2448"),
            c("X86_64StoreWorldSem.StoreWorldStmt.nop"),
            nat_lit("48"),
            c("Bool.true"),
        ],
    );
    swapped_prog_binding.expected_defs[2] = OptionBExpectedDef {
        name: OPTB_KECCAK_PROG_EQ_THM.to_string(),
        expected: OptionBExpectedDefValue::CompanionTheoremAst(
            expected_keccak_prog_eq_ast_with_target(nop_prog_ast),
        ),
    };
    let err_swapped = checker
        .certify_option_b_export(&noble_os_port::StdHostIoPort::new(), OptionBExportCertifyRequest {
            raw_ndjson: probe_export.raw_ndjson(),
            binding: &swapped_prog_binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &good_manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        })
        .expect_err("swapped .nop Prog body mismatch MUST fail closed");
    assert_eq!(
        err_swapped.code, "E_OPTB_PROPOSITION_MISMATCH",
        "unexpected denial code for swapped .nop Prog mismatch: {} ({})",
        err_swapped.code, err_swapped.message
    );

    eprintln!(
        "[keccak-f1600-optb] PASS: receipt claim_id={} con_ron_decls={} nanoda_stack={} B artifact_blake3={}",
        receipt.claim_id(),
        receipt.con_ron_declarations_checked(),
        receipt.nanoda_stack_size_bytes(),
        receipt.artifact_blake3(),
    );
}
