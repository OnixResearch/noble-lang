#![forbid(unsafe_code)]
//! Live Option B Triple-Kernel Certification & Consumer-Owned AST Binding Tests for
//! CNSA 2.0 Post-Quantum Cryptography — NIST FIPS 204 ML-DSA-87
//! (`kernels/crypto/ml_dsa87_ntt.nssa`, 6,390 B StoreWorld x86-64 binary, 1,688 B static stack).
//!
//! Exercises:
//! 1. Fast unit verification of the exact alpha-normalized `ssa_blake3` and raw file BLAKE3
//!    for `kernels/crypto/ml_dsa87_ntt.nssa`, compiled-in
//!    `OptionBPinnedBaseClosure::compiled_in_store_world()`, consumer-owned 15-conjunct
//!    `mlDsa87Ntt_sw_pcc_sound` AST, and complete P0-1 / P1-3 consumer-owned `expected_defs`
//!    binding:
//!    - `NobleMlDsa87FullByteProof.mlDsa87NttChunks` (`ByteListMatchingBlake3`, 6,390 B),
//!    - `NobleMlDsa87FullByteProof.mlDsa87NttEntryPre` (`ExactDefValueAst`, consumer-derived
//!      from `parse_store_world_ssa`),
//!    - `optb_mlDsa87NttProg_eq` (`CompanionTheoremAst`, definitional equality tying
//!      `NobleMlDsa87FullByteProof.mlDsa87NttProg` to the exact consumer-derived `StoreWorldProg`
//!      AST parsed from `kernels/crypto/ml_dsa87_ntt.nssa`), and
//!    - `NobleMlDsa87FullByteProof.mlDsa87Ntt_sw_pcc_sound_nonvacuous` (`CompanionTheoremAst`,
//!      constructive `NobleNonVacuous` witness for all hardware preconditions).
//! 2. `#[ignore]` live Option B triple-kernel end-to-end certification:
//!    - Compiles read-only base semantics `.olean`s into a private `0o700` temp dir (zero `.olean`s
//!      written into `verification/`).
//!    - Elaborates & exports `verification/gpu-lower/proofs/NobleMlDsa87FullByteProof.lean` +
//!      4-layer hash-addressed binding defs + `optb_mlDsa87NttProg_eq` LIVE inside
//!      `bwrap` + `prlimit` + `seccomp`.
//!    - Verifies the `ExportDag` against `OptionBPinnedBaseClosure::compiled_in_store_world()`,
//!      exact consumer-owned `mlDsa87Ntt_sw_pcc_sound` AST, ALL 4 consumer-owned `expected_defs`,
//!      and mandatory P0-1 decoding of ALL 6,390 machine bytes (`mlDsa87NttChunks`).
//!    - Replays the `ExportDag` through ALL THREE independent kernels (`nanoda_bin` strict 8 MiB,
//!      `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh --from-export --verbose`).
//!    - Signs a genuine NIST SP 800-208 `LMS_SHAKE_M32_H5` `VerifiedSpecProfileManifest`
//!      (`max_stack_bytes: 1688`), validates it through `verify_spec_profile_manifest`, binds
//!      `BoundObligation::for_option_b_export(&verified_export, &verdict, &manifest)`, and
//!      verifies fail-closed negative controls:
//!      - tampered manifest (`E_RELEASE_OPTB_MANIFEST_MISMATCH`),
//!      - live sandbox base-namespace injection (`E_OPTB_UNPINNED_BASE_DECL`),
//!      - live sandbox vacuous `StoreWorldEntryPre` precondition forgery (P1-3), and
//!      - live sandbox swapped `StoreWorldProg` body forgery (P1-3).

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
use noble_ssa_ast::{BuiltinCalleeResolver, LoadWidth, ScalarBinOp};
use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, MemRegionClass, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram,
    StoreWorldStmt, WritableTableExtent,
};

const PINNED_LEAN_435_PATH: &str =
    "lean";

const MLDSA87_NTT_ALPHA_SSA_BLAKE3_HEX: &str =
    "5fd3ed0e30362091027af782f2ff064edaa405fd54f4cd1d4b8ba972e99b907c";
const MLDSA87_NTT_RAW_SSA_BLAKE3_HEX: &str =
    "26538857cafd5d825b66153313c2b8b7ed3b2014257ead5bfffe660b2a6b3b06";
const MLDSA87_NTT_ARTIFACT_BLAKE3_HEX: &str =
    "f6f0271c69d8559720bbfe0cdc309dffdb9524b95475d26ba60136eddae09fd4";
const MLDSA87_NTT_ARTIFACT_LEN: usize = 6390;
const MLDSA87_NTT_MAX_STACK_BYTES: u64 = 1688;
const OPTB_MLDSA87_PROG_EQ_THM: &str = "optb_mlDsa87NttProg_equiv";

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
        let mut node_num = usize::try_from(LMS_MAX_LEAVES + q).expect("node_num fits in usize");
        for _ in 0..LMS_TREE_H {
            sig_bytes.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&sig_bytes).expect("valid LMS signature")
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

/// Consumer-derived `X86_64StoreWorldSem.StoreWorldProg` kernel AST directly from parsed `.nssa`.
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

/// Consumer-derived `X86_64StoreWorldSem.StoreWorldEntryPre` kernel AST directly from parsed `.nssa`.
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

/// Companion universal semantic-equivalence + step-bound-equivalence theorem statement tying
/// `NobleMlDsa87FullByteProof.mlDsa87NttProg` to the exact consumer-derived `StoreWorldProg`
/// AST parsed from `kernels/crypto/ml_dsa87_ntt.nssa` (invariant to `.pair` tree balancing,
/// checked directly in the kernel over ALL `(rdi, rsi, rdx, rcx, mem)` and ALL `init` so a
/// hostile producer cannot inflate `swStepBound` with dead loops).
fn expected_mldsa87_prog_eq_ast(prog: &StoreWorldSsaProgram) -> OptionBExprAst {
    let bv64 = || app(c("BitVec"), vec![nat_lit("64")]);
    let nil_link = app(c("List.nil"), vec![c("X86_64CallLinkSem.LinkEntry")]);
    let spec_ty = prod_ty(bv64(), c("NobleMemSem.Mem"));
    let parsed_prog = store_world_prog_to_optb_ast(prog);
    let forall_e = |ty: OptionBExprAst, body: OptionBExprAst| OptionBExprAst::ForallE {
        ty: Box::new(ty),
        body: Box::new(body),
    };
    let lhs = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            c("NobleMlDsa87FullByteProof.mlDsa87NttProg"),
            nil_link.clone(),
            OptionBExprAst::BVar(4),
            OptionBExprAst::BVar(3),
            OptionBExprAst::BVar(2),
            OptionBExprAst::BVar(1),
            OptionBExprAst::BVar(0),
        ],
    );
    let rhs = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            parsed_prog.clone(),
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
                    forall_e(c("NobleMemSem.Mem"), app(c("Eq"), vec![spec_ty, lhs, rhs])),
                ),
            ),
        ),
    );
    let step_lhs = app(
        c("X86_64StoreWorldSem.swStepBound"),
        vec![
            c("NobleMlDsa87FullByteProof.mlDsa87NttProg"),
            nil_link.clone(),
            OptionBExprAst::BVar(0),
        ],
    );
    let step_rhs = app(
        c("X86_64StoreWorldSem.swStepBound"),
        vec![parsed_prog, nil_link, OptionBExprAst::BVar(0)],
    );
    let step_eq = forall_e(
        c("X86_64MemSem.MemAbiInitState"),
        app(c("Eq"), vec![c("Nat"), step_lhs, step_rhs]),
    );
    app(c("And"), vec![eval_eq, step_eq])
}

fn render_mldsa87_prog_eq_lean(prog: &StoreWorldSsaProgram) -> String {
    let mut body_lean = String::with_capacity(8192);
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

private def optb_stepList (lt : List X86_64CallLinkSem.LinkEntry) :
    List X86_64StoreWorldSem.StoreWorldStmt → X86_64CallLinkSem.SlotEnv → X86_64StoreWorldSem.World →
    Nat
  | [], _, _ => 0
  | s :: ss, e, w =>
    let r := X86_64StoreWorldSem.evalStoreWorldStmt lt s e w
    X86_64StoreWorldSem.evalSWStmtStepBound lt s e w + optb_stepList lt ss r.1 r.2

private theorem optb_stepList_append (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (l1 l2 : List X86_64StoreWorldSem.StoreWorldStmt) e w,
      optb_stepList lt (l1 ++ l2) e w =
        optb_stepList lt l1 e w +
        optb_stepList lt l2 (optb_evalList lt l1 e w).1 (optb_evalList lt l1 e w).2
  | [], _, _, _ => (Nat.zero_add _).symm
  | s :: ss, l2, e, w => by
    show X86_64StoreWorldSem.evalSWStmtStepBound lt s e w +
        optb_stepList lt (ss ++ l2)
          (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).1
          (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).2 =
      (X86_64StoreWorldSem.evalSWStmtStepBound lt s e w +
        optb_stepList lt ss
          (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).1
          (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).2) +
      optb_stepList lt l2
        (optb_evalList lt ss
          (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).1
          (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).2).1
        (optb_evalList lt ss
          (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).1
          (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).2).2
    rw [optb_stepList_append lt ss l2 _ _, Nat.add_assoc]

private theorem optb_stepListToStmt (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (l : List X86_64StoreWorldSem.StoreWorldStmt) e w,
      X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt l) e w =
        optb_stepList lt l e w
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | s :: s' :: ss, e, w =>
    congrArg (X86_64StoreWorldSem.evalSWStmtStepBound lt s e w + ·)
      (optb_stepListToStmt lt (s' :: ss)
        (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).1
        (X86_64StoreWorldSem.evalStoreWorldStmt lt s e w).2)

private theorem optb_evalForStepBound_congr
    (lt : List X86_64CallLinkSem.LinkEntry) (iterSlot : Nat)
    (b1 b2 : X86_64StoreWorldSem.StoreWorldStmt)
    (f1 f2 : X86_64CallLinkSem.SlotEnv → X86_64StoreWorldSem.World → Nat)
    (heval : ∀ e w, X86_64StoreWorldSem.evalStoreWorldStmt lt b1 e w =
      X86_64StoreWorldSem.evalStoreWorldStmt lt b2 e w)
    (hstep : ∀ e w, f1 e w = f2 e w) :
    ∀ (base k : Nat) e w,
      X86_64StoreWorldSem.evalSWForStepBound lt iterSlot b1 f1 base k e w =
      X86_64StoreWorldSem.evalSWForStepBound lt iterSlot b2 f2 base k e w
  | _, 0, _, _ => rfl
  | base, k + 1, e, w => by
    show 4 + f1 e w + 4 +
        X86_64StoreWorldSem.evalSWForStepBound lt iterSlot b1 f1 (base + 1) k
          (X86_64CallLinkSem.updateSlot (X86_64StoreWorldSem.evalStoreWorldStmt lt b1 e w).1 iterSlot (BitVec.ofNat 64 base + 1#64))
          (X86_64StoreWorldSem.evalStoreWorldStmt lt b1 e w).2 =
      4 + f2 e w + 4 +
        X86_64StoreWorldSem.evalSWForStepBound lt iterSlot b2 f2 (base + 1) k
          (X86_64CallLinkSem.updateSlot (X86_64StoreWorldSem.evalStoreWorldStmt lt b2 e w).1 iterSlot (BitVec.ofNat 64 base + 1#64))
          (X86_64StoreWorldSem.evalStoreWorldStmt lt b2 e w).2
    rw [hstep e w, heval e w,
      optb_evalForStepBound_congr lt iterSlot b1 b2 f1 f2 heval hstep (base + 1) k]

private theorem optb_stepList_flat (lt : List X86_64CallLinkSem.LinkEntry) :
    ∀ (s : X86_64StoreWorldSem.StoreWorldStmt) e w,
      optb_stepList lt (optb_flat s) e w = X86_64StoreWorldSem.evalSWStmtStepBound lt s e w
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
    show optb_stepList lt (optb_flat a ++ optb_flat b) e w =
      X86_64StoreWorldSem.evalSWStmtStepBound lt a e w +
        X86_64StoreWorldSem.evalSWStmtStepBound lt b
          (X86_64StoreWorldSem.evalStoreWorldStmt lt a e w).1
          (X86_64StoreWorldSem.evalStoreWorldStmt lt a e w).2
    rw [optb_stepList_append, optb_evalList_flat lt a, optb_stepList_flat lt a, optb_stepList_flat lt b]
  | .ifNz c t e0, e, w => by
    show (if e c != 0#64 then
        3 + (X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt (optb_flat t)) e w + 1)
      else
        3 + X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt (optb_flat e0)) e w) =
      (if e c != 0#64 then
        3 + (X86_64StoreWorldSem.evalSWStmtStepBound lt t e w + 1)
      else
        3 + X86_64StoreWorldSem.evalSWStmtStepBound lt e0 e w)
    rw [optb_stepListToStmt, optb_stepList_flat lt t, optb_stepListToStmt, optb_stepList_flat lt e0]
  | .forLoop cnt it b, e, w => by
    show 2 + X86_64StoreWorldSem.evalSWForStepBound lt it (optb_flat.optb_flatListToStmt (optb_flat b))
        (X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt (optb_flat b)))
        0 (e cnt).toNat (X86_64CallLinkSem.updateSlot e it 0#64) w =
      2 + X86_64StoreWorldSem.evalSWForStepBound lt it b
        (X86_64StoreWorldSem.evalSWStmtStepBound lt b)
        0 (e cnt).toNat (X86_64CallLinkSem.updateSlot e it 0#64) w
    exact congrArg (2 + ·) (optb_evalForStepBound_congr lt it
      (optb_flat.optb_flatListToStmt (optb_flat b)) b
      (X86_64StoreWorldSem.evalSWStmtStepBound lt (optb_flat.optb_flatListToStmt (optb_flat b)))
      (X86_64StoreWorldSem.evalSWStmtStepBound lt b)
      (fun e1 w1 => (optb_evalListToStmt lt (optb_flat b) e1 w1).trans (optb_evalList_flat lt b e1 w1))
      (fun e1 w1 => (optb_stepListToStmt lt (optb_flat b) e1 w1).trans (optb_stepList_flat lt b e1 w1))
      0 (e cnt).toNat (X86_64CallLinkSem.updateSlot e it 0#64) w)

private theorem optb_stepBound_congr
    (p1 p2 : X86_64StoreWorldSem.StoreWorldProg)
    (hflat : optb_flat p1.body = optb_flat p2.body)
    (init : X86_64MemSem.MemAbiInitState) :
    X86_64StoreWorldSem.swStepBound p1 [] init =
    X86_64StoreWorldSem.swStepBound p2 [] init := by
  show 6 + (X86_64StoreWorldSem.evalSWStmtStepBound [] p1.body
      (X86_64CallLinkSem.initSlotEnv init.rdi init.rsi init.rdx init.rcx) {{ mem := init.mem0 }} + 4) =
    6 + (X86_64StoreWorldSem.evalSWStmtStepBound [] p2.body
      (X86_64CallLinkSem.initSlotEnv init.rdi init.rsi init.rdx init.rcx) {{ mem := init.mem0 }} + 4)
  have hstep :
      X86_64StoreWorldSem.evalSWStmtStepBound [] p1.body
        (X86_64CallLinkSem.initSlotEnv init.rdi init.rsi init.rdx init.rcx) {{ mem := init.mem0 }} =
      X86_64StoreWorldSem.evalSWStmtStepBound [] p2.body
        (X86_64CallLinkSem.initSlotEnv init.rdi init.rsi init.rdx init.rcx) {{ mem := init.mem0 }} := by
    rw [← optb_stepList_flat, ← optb_stepList_flat, hflat]
  exact congrArg (fun n => 6 + (n + 4)) hstep

private theorem optb_mlDsa87NttProg_flat_eq :
    optb_flat NobleMlDsa87FullByteProof.mlDsa87NttProg.body =
    optb_flat {body_lean} := rfl

theorem {OPTB_MLDSA87_PROG_EQ_THM} :
    (∀ (rdi rsi rdx rcx : BitVec 64) (mem : NobleMemSem.Mem),
      X86_64StoreWorldSem.evalStoreWorldProg NobleMlDsa87FullByteProof.mlDsa87NttProg [] rdi rsi rdx rcx mem =
      X86_64StoreWorldSem.evalStoreWorldProg
        (X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes} {body_lean} {ret_slot} {req_world})
        [] rdi rsi rdx rcx mem) ∧
    (∀ (init : X86_64MemSem.MemAbiInitState),
      X86_64StoreWorldSem.swStepBound NobleMlDsa87FullByteProof.mlDsa87NttProg [] init =
      X86_64StoreWorldSem.swStepBound
        (X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes} {body_lean} {ret_slot} {req_world})
        [] init) :=
  ⟨fun rdi rsi rdx rcx mem =>
     optb_evalProg_congr
       NobleMlDsa87FullByteProof.mlDsa87NttProg
       (X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes} {body_lean} {ret_slot} {req_world})
       rfl optb_mlDsa87NttProg_flat_eq rdi rsi rdx rcx mem,
   fun init =>
     optb_stepBound_congr
       NobleMlDsa87FullByteProof.mlDsa87NttProg
       (X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes} {body_lean} {ret_slot} {req_world})
       optb_mlDsa87NttProg_flat_eq init⟩
"#
    )
}

/// Consumer-owned exact Lean 4.35 theorem AST for
/// `NobleMlDsa87FullByteProof.mlDsa87Ntt_sw_pcc_sound_nonvacuous` (constructive
/// `NobleNonVacuous` witness proving ALL hardware preconditions are jointly satisfiable).
fn expected_mldsa87_sw_pcc_sound_nonvacuous_ast() -> OptionBExprAst {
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
        le_nat(nat_lit("1688"), p_snd_snd()),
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
                c("NobleMlDsa87FullByteProof.mlDsa87NttEntryPre"),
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

fn mldsa87_target_binding(parsed: &StoreWorldSsaProgram) -> OptionBTargetBinding {
    let candidate_ssa_blake3 = decode_hex32_exact(parsed.ssa_blake3());
    let artifact_blake3 = decode_hex32_exact(MLDSA87_NTT_ARTIFACT_BLAKE3_HEX);
    let spec_id = load_frozen_v2_dossier_spec_id(
        "tools/noble-spec-dossier/dossiers/pqc-mldsa87-cnsa2.v2.json",
    );
    let contract_id =
        *blake3::hash(b"noble-contract/v1:fips204-mldsa87-ntt:ctx2048-io4096").as_bytes();
    let abi_id =
        *blake3::hash(b"noble-abi/v1:x86_64-sysv-store-world:stack1688").as_bytes();
    OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: "NobleMlDsa87FullByteProof.mlDsa87Ntt_sw_pcc_sound".to_string(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: "NobleMlDsa87FullByteProof.mlDsa87NttChunks".to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: true,
                    expected_blake3: artifact_blake3,
                    expected_len: MLDSA87_NTT_ARTIFACT_LEN,
                },
            },
            OptionBExpectedDef {
                name: "NobleMlDsa87FullByteProof.mlDsa87NttEntryPre".to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(
                    store_world_entry_pre_to_optb_ast(parsed.entry_pre()),
                ),
            },
            OptionBExpectedDef {
                name: OPTB_MLDSA87_PROG_EQ_THM.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    expected_mldsa87_prog_eq_ast(parsed),
                ),
            },
            OptionBExpectedDef {
                name: "NobleMlDsa87FullByteProof.mlDsa87Ntt_sw_pcc_sound_nonvacuous".to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    expected_mldsa87_sw_pcc_sound_nonvacuous_ast(),
                ),
            },
        ],
    }
}

/// Consumer-owned exact Lean 4.35 theorem AST for
/// `NobleMlDsa87FullByteProof.mlDsa87Ntt_sw_pcc_sound` (the 15-conjunct StoreWorld
/// hardware-byte certification theorem for the 9-loop 6,390 B ML-DSA-87 kernel,
/// `max_stack_bytes = 1688`, 0 callees).
fn expected_mldsa87_sw_pcc_sound_ast() -> OptionBExprAst {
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
                        c("NobleMlDsa87FullByteProof.mlDsa87NttChunks"),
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
                    c("NobleMlDsa87FullByteProof.mlDsa87NttProg"),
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
        le_nat(post_field("maxStackUsed", 0), nat_lit("1688")),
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
            c("NobleMlDsa87FullByteProof.mlDsa87NttProg"),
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
    let hstack_ty = le_nat(nat_lit("1688"), OptionBExprAst::BVar(2));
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
            c("NobleMlDsa87FullByteProof.mlDsa87NttEntryPre"),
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
fn mldsa87_ntt_ssa_digest_and_option_b_binding_structure() {
    let root = repo_root();
    let ssa_path = root.join("kernels/crypto/ml_dsa87_ntt.nssa");
    let ssa_bytes = fs::read(&ssa_path).expect("read kernels/crypto/ml_dsa87_ntt.nssa");
    let raw_ssa_blake3 = *blake3::hash(&ssa_bytes).as_bytes();
    assert_eq!(
        encode_hex(&raw_ssa_blake3),
        MLDSA87_NTT_RAW_SSA_BLAKE3_HEX,
        "raw ml_dsa87_ntt.nssa BLAKE3 must match pinned digest"
    );

    let ssa_src = String::from_utf8(ssa_bytes).expect("ml_dsa87_ntt.nssa is valid UTF-8");
    let reg = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &reg).expect("parse ml_dsa87_ntt.nssa");
    assert_eq!(parsed.fn_name(), "ml_dsa87_ntt_exec");
    assert_eq!(
        u64::try_from(parsed.static_stack_bound_bytes()).expect("stack bound fits in u64"),
        MLDSA87_NTT_MAX_STACK_BYTES
    );
    assert_eq!(
        parsed.ssa_blake3(),
        MLDSA87_NTT_ALPHA_SSA_BLAKE3_HEX,
        "alpha-normalized StoreWorld ssa_blake3 must match pinned digest"
    );

    let binding = mldsa87_target_binding(&parsed);
    assert_eq!(
        binding.theorem_name,
        "NobleMlDsa87FullByteProof.mlDsa87Ntt_sw_pcc_sound"
    );
    assert_eq!(
        binding.expected_defs.len(),
        4,
        "P1-3 binding must cover chunks, entry_pre, prog_eq, and nonvacuous companion theorem"
    );
    assert_eq!(
        binding.expected_defs[0].name,
        "NobleMlDsa87FullByteProof.mlDsa87NttChunks"
    );
    match &binding.expected_defs[0].expected {
        OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list,
            expected_blake3,
            expected_len,
        } => {
            assert!(*is_chunked_list);
            assert_eq!(*expected_len, MLDSA87_NTT_ARTIFACT_LEN);
            assert_eq!(
                encode_hex(expected_blake3),
                MLDSA87_NTT_ARTIFACT_BLAKE3_HEX
            );
        }
        other => panic!("unexpected OptionBExpectedDefValue variant for chunks: {other:?}"),
    }
    assert_eq!(
        binding.expected_defs[1].name,
        "NobleMlDsa87FullByteProof.mlDsa87NttEntryPre"
    );
    assert!(
        matches!(
            binding.expected_defs[1].expected,
            OptionBExpectedDefValue::ExactDefValueAst(_)
        ),
        "mlDsa87NttEntryPre must be bound by ExactDefValueAst"
    );
    assert_eq!(binding.expected_defs[2].name, OPTB_MLDSA87_PROG_EQ_THM);
    match &binding.expected_defs[2].expected {
        OptionBExpectedDefValue::CompanionTheoremAst(OptionBExprAst::App(func, arg)) => {
            assert!(
                matches!(
                    func.as_ref(),
                    OptionBExprAst::App(and_head, _)
                        if matches!(
                            and_head.as_ref(),
                            OptionBExprAst::Const(name) if name == "And"
                        )
                ),
                "optb_mlDsa87NttProg_equiv must conjoin evalStoreWorldProg eq AND swStepBound eq"
            );
            assert!(
                matches!(
                    arg.as_ref(),
                    OptionBExprAst::ForallE { ty, body: _ }
                        if matches!(
                            ty.as_ref(),
                            OptionBExprAst::Const(name)
                                if name == "X86_64MemSem.MemAbiInitState"
                        )
                ),
                "second conjunct of optb_mlDsa87NttProg_equiv must universally bind swStepBound over MemAbiInitState"
            );
        }
        other => panic!(
            "optb_mlDsa87NttProg_equiv must be bound by CompanionTheoremAst(And ..), got {other:?}"
        ),
    }
    assert_eq!(
        binding.expected_defs[3].name,
        "NobleMlDsa87FullByteProof.mlDsa87Ntt_sw_pcc_sound_nonvacuous"
    );
    assert!(
        matches!(
            binding.expected_defs[3].expected,
            OptionBExpectedDefValue::CompanionTheoremAst(_)
        ),
        "mlDsa87Ntt_sw_pcc_sound_nonvacuous must be bound by CompanionTheoremAst"
    );

    // Verify compiled-in StoreWorld Merkle pin closure is non-empty and proof file exists.
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    assert!(
        pinned_base.required_decl_count() > 0 && pinned_base.allowed_base_decl_count() > 0,
        "compiled-in StoreWorld base closure must pin base declarations"
    );
    let ast = expected_mldsa87_sw_pcc_sound_ast();
    assert!(
        matches!(ast, OptionBExprAst::ForallE { ty: _, body: _ }),
        "expected top-level universal quantification in mlDsa87Ntt_sw_pcc_sound AST"
    );
    let proof_path = root.join("verification/gpu-lower/proofs/NobleMlDsa87FullByteProof.lean");
    assert!(
        proof_path.is_file(),
        "proof module {} must exist",
        proof_path.display()
    );
}

#[test]
#[ignore = "requires live Linux bubblewrap + prlimit + seccomp + pinned Lean 4.35 triple-kernel toolchain"]
fn live_option_b_mldsa87_6390b_triple_kernel_and_lms_manifest_binding() {
    let base_policy =
        OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new()).expect("default hardened Option B sandbox policy");
    let policy = base_policy
        .with_quotas(300, 16 * 1024 * 1024 * 1024, 300_000, 128 * 1024 * 1024)
        .expect("hardened Option B quotas for 6,390 B ML-DSA-87 proof");
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), 
        PINNED_LEAN_435_PATH,
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 triple-kernel toolchain");

    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");

    // 1. Compile the read-only base modules into a private 0o700 temporary staging dir
    //    (zero .olean files ever written into verification/gpu-lower/proofs/).
    let staged_base = PrivateTempDir::create("mldsa87-sw-base");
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
        "NobleMlDsa87Sem",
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

    // 2. Bind exact 4-layer hash-addressed identity + consumer-derived P1-3 ASTs
    //    for kernels/crypto/ml_dsa87_ntt.nssa.
    let ssa_src = fs::read_to_string(root.join("kernels/crypto/ml_dsa87_ntt.nssa"))
        .expect("read kernels/crypto/ml_dsa87_ntt.nssa");
    let reg = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &reg).expect("parse ml_dsa87_ntt.nssa");
    assert_eq!(parsed.ssa_blake3(), MLDSA87_NTT_ALPHA_SSA_BLAKE3_HEX);
    let binding = mldsa87_target_binding(&parsed);

    // 3. Elaborate & export NobleMlDsa87FullByteProof.lean + 4-layer binding defs +
    //    optb_mlDsa87NttProg_eq LIVE inside bwrap + prlimit + seccomp (strictly read-only
    //    base oleans, zero host writes).
    let mut proof_src = fs::read_to_string(proof_dir.join("NobleMlDsa87FullByteProof.lean"))
        .expect("read NobleMlDsa87FullByteProof.lean");
    proof_src.push('\n');
    proof_src.push_str(&render_binding_defs_lean(&binding));
    proof_src.push('\n');
    proof_src.push_str(&render_mldsa87_prog_eq_lean(&parsed));

    let roots = [
        binding.theorem_name.as_str(),
        "NobleMlDsa87FullByteProof.mlDsa87NttChunks",
        "NobleMlDsa87FullByteProof.mlDsa87NttEntryPre",
        OPTB_MLDSA87_PROG_EQ_THM,
        "NobleMlDsa87FullByteProof.mlDsa87Ntt_sw_pcc_sound_nonvacuous",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let exported = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleMlDsa87FullByteProof",
        &proof_src,
        &roots,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("live bwrap+prlimit+seccomp ML-DSA-87 6,390 B StoreWorld export must succeed");

    // 4. Verify ExportDag against compiled-in StoreWorld Merkle pins, exact consumer-owned
    //    15-conjunct theorem AST, 4-layer identity, ALL P1-3 consumer-bound defs/companions
    //    (mlDsa87NttEntryPre, optb_mlDsa87NttProg_eq, mlDsa87Ntt_sw_pcc_sound_nonvacuous), and
    //    mandatory P0-1 ByteListMatchingBlake3 decoding of ALL 6,390 x86-64 machine bytes.
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let expected_prop = expected_mldsa87_sw_pcc_sound_ast();
    let verified_export = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        exported.raw_ndjson(),
        &binding,
        &expected_prop,
        &pinned_base,
    )
    .expect("ML-DSA-87 6,390 B StoreWorld export must pass compiled-in Option B gate");

    // 5. Replay ExportDag through ALL THREE independent kernels (nanoda_bin strict 8 MiB +
    //    con-ron --verified --jobs=1 + leanchecker-paranoid --fresh --from-export --verbose).
    let verdict = replay_option_b_export_triple_kernel(&noble_os_port::StdHostIoPort::new(), &verified_export, &toolchain, 180_000)
        .expect("ML-DSA-87 6,390 B ExportDag must pass ALL THREE independent kernels");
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
        "LIVE OPTION B ML-DSA-87 TRIPLE-KERNEL PASS: nanoda_bin={} decls (8 MiB), con-ron={} decls, leanchecker-paranoid=PASS",
        verdict.nanoda_declarations_checked(),
        verdict.con_ron_declarations_checked(),
    );
    assert!(verdict.leanchecker_paranoid_passed());
    assert_eq!(verdict.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(verdict.binding(), &binding);

    // 6. Sign a NIST SP 800-208 LMS VerifiedSpecProfileManifest (max_stack_bytes = 1688) and
    //    validate + bind via BoundObligation::for_option_b_export (enforcing all cutover
    //    invariants, zero untrusted .olean custody, and exact manifest/AST/closure hashes).
    let signer = TestLmsSigner::from_seed([0xB6u8; 16], [0x6Bu8; 32]);
    let pubkey = signer.public_key();
    let make_manifest = |m_spec: [u8; 32], m_closure: [u8; 32], m_ast: [u8; 32], q: u32| {
        let id_in = SpecProfileIdentityInput {
            spec_id: m_spec,
            contract_id: binding.contract_id,
            abi_id: binding.abi_id,
            semantics_closure_blake3: m_closure,
            target_theorem_ast_blake3: m_ast,
            allowed_sw_imports: Vec::new(),
            max_stack_bytes: MLDSA87_NTT_MAX_STACK_BYTES,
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
            max_stack_bytes: MLDSA87_NTT_MAX_STACK_BYTES,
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
            .expect("bind verified ML-DSA-87 Option B export + LMS manifest");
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
         def X86_64StoreWorldSem.evilMlDsaInjected : Nat := 0\n\
         theorem optb_mldsa_injected_probe : X86_64StoreWorldSem.evilMlDsaInjected = 0 := rfl\n",
        defs = render_binding_defs_lean(&binding),
    );
    let injected_roots = [
        "optb_mldsa_injected_probe",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let injected_exported = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "OptBMlDsaInjectedProbe",
        &injected_src,
        &injected_roots,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("injected StoreWorld probe elaborates inside sandbox");
    let injected_binding = OptionBTargetBinding {
        spec_id: binding.spec_id,
        contract_id: binding.contract_id,
        abi_id: binding.abi_id,
        candidate_ssa_blake3: binding.candidate_ssa_blake3,
        artifact_blake3: binding.artifact_blake3,
        theorem_name: "optb_mldsa_injected_probe".to_string(),
        expected_defs: binding.expected_defs.clone(),
    };
    let injected_err = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        injected_exported.raw_ndjson(),
        &injected_binding,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("injected X86_64StoreWorldSem declaration MUST be rejected");
    assert_eq!(injected_err.code, "E_OPTB_UNPINNED_BASE_DECL");

    // 9. P1-3 Negative control: vacuous StoreWorldEntryPre forgery (unsatisfiable `p.2 = 2^62`,
    //    making `SWEntryPreSat` identically False so the main theorem holds vacuously!) MUST be
    //    rejected fail-closed by verify_option_b_export via ExactDefValueAst!
    let mut vacuous_pre = parsed.entry_pre().clone();
    vacuous_pre.readable_const.push((0, 1u64 << 62));
    let vacuous_binding = OptionBTargetBinding {
        spec_id: binding.spec_id,
        contract_id: binding.contract_id,
        abi_id: binding.abi_id,
        candidate_ssa_blake3: binding.candidate_ssa_blake3,
        artifact_blake3: binding.artifact_blake3,
        theorem_name: binding.theorem_name.clone(),
        expected_defs: vec![
            binding.expected_defs[0].clone(),
            OptionBExpectedDef {
                name: "NobleMlDsa87FullByteProof.mlDsa87NttEntryPre".to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(
                    store_world_entry_pre_to_optb_ast(&vacuous_pre),
                ),
            },
            binding.expected_defs[2].clone(),
            binding.expected_defs[3].clone(),
        ],
    };
    let vacuous_err = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        exported.raw_ndjson(),
        &vacuous_binding,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("mismatched / vacuous StoreWorldEntryPre MUST be rejected fail-closed");
    assert_eq!(
        vacuous_err.code, "E_OPTB_PROPOSITION_MISMATCH",
        "unexpected denial code for vacuous StoreWorldEntryPre: {} ({})",
        vacuous_err.code, vacuous_err.message
    );

    // 10. P1-3 Negative control: live sandbox forgery defining a vacuous EntryPre (`2^62`) +
    //     swapped trivial `.nop` StoreWorldProg so `mlDsa87Ntt_sw_pcc_sound` holds vacuously
    //     with the real 6,390 B `mlDsa87NttChunks` MUST be rejected fail-closed by
    //     `verify_option_b_export`!
    let vacuous_live_src = format!(
        r#"import X86_64StoreWorldSem
import NobleOptionBTactics
namespace NobleMlDsa87FullByteProof
open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem
def mlDsa87NttChunks : List (List UInt8) := [[]]
def mlDsa87NttProg : StoreWorldProg := {{ numSlots := 4, frameBytes := 32, body := .nop, retSlot := 0 }}
def mlDsa87NttEntryPre : StoreWorldEntryPre := {{ readableConst := [(0, 4611686018427387904)] }}
theorem mlDsa87Ntt_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (_halign : init.rsp0.toNat % 16 = 8) (_hstack : 1688 ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlDsa87NttEntryPre init writable) :
    let spec := evalStoreWorldProg mlDsa87NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc), ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked mlDsa87NttChunks.flatten [] havoc steps (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound mlDsa87NttProg [] init ∧
      post.halted = true ∧ post.rax = spec.1 ∧ (∀ a, post.mem a = spec.2 a) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 1688 := by
  have hbad := hpre.1 (0, 4611686018427387904) (List.Mem.head _)
  exact absurd hbad.1 (by decide)
end NobleMlDsa87FullByteProof
{defs}
"#,
        defs = render_binding_defs_lean(&binding),
    );
    let vacuous_live_roots = [
        binding.theorem_name.as_str(),
        "NobleMlDsa87FullByteProof.mlDsa87NttChunks",
        "NobleMlDsa87FullByteProof.mlDsa87NttEntryPre",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let vacuous_live_exported = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "OptBMlDsaVacuousForgery",
        &vacuous_live_src,
        &vacuous_live_roots,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("vacuous precondition forgery elaborates inside sandbox");
    // Even if we relax only the byte-list check (testing EntryPre/Prog/NonVacuous bindings directly),
    // the consumer's ExactDefValueAst + CompanionTheoremAst checks MUST reject the vacuous forgery!
    let vacuous_live_err = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        vacuous_live_exported.raw_ndjson(),
        &binding,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("live vacuous-precondition + swapped-prog forgery MUST be denied fail-closed");
    assert!(
        vacuous_live_err.code == "E_OPTB_BINDING_MISMATCH"
            || vacuous_live_err.code == "E_OPTB_PROPOSITION_MISMATCH"
            || vacuous_live_err.code == "E_OPTB_THEOREM_MISSING",
        "unexpected denial code for live vacuous forgery: {} ({})",
        vacuous_live_err.code, vacuous_live_err.message
    );
    // Also test with a binding whose ByteListMatchingBlake3 matches `[[]]` (0 bytes) so the denial
    // is GUARANTEED to come strictly from ExactDefValueAst(mlDsa87NttEntryPre) / CompanionTheoremAst!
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
                name: "NobleMlDsa87FullByteProof.mlDsa87NttChunks".to_string(),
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
    let vacuous_live_src2 = format!(
        "{}\n",
        vacuous_live_src.replace(
            &render_binding_defs_lean(&binding),
            &render_binding_defs_lean(&vacuous_strict_pre_binding)
        )
    );
    let vacuous_live_exported2 = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "OptBMlDsaVacuousEntryPreOnly",
        &vacuous_live_src2,
        &vacuous_live_roots,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("vacuous entryPre-only forgery elaborates inside sandbox");
    let vacuous_pre_only_err = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        vacuous_live_exported2.raw_ndjson(),
        &vacuous_strict_pre_binding,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("vacuous StoreWorldEntryPre MUST fail ExactDefValueAst even if bytes match");
    assert_eq!(
        vacuous_pre_only_err.code, "E_OPTB_PROPOSITION_MISMATCH",
        "unexpected denial code for entryPre-only vacuous forgery: {} ({})",
        vacuous_pre_only_err.code, vacuous_pre_only_err.message
    );
}
