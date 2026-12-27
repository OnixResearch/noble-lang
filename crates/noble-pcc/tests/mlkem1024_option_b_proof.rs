#![forbid(unsafe_code)]
//! Live Option B Triple-Kernel Certification & Consumer-Owned AST Binding Tests for
//! CNSA 2.0 Post-Quantum Cryptography — NIST FIPS 203 ML-KEM-1024
//! (`kernels/crypto/mlkem1024_ntt.nssa`, 7,171 B StoreWorld x86-64 binary, 1,864 B static stack).
//!
//! Exercises:
//! 1. Fast unit verification of the exact alpha-normalized `ssa_blake3` and raw file BLAKE3
//!    for `kernels/crypto/mlkem1024_ntt.nssa`, compiled-in
//!    `OptionBPinnedBaseClosure::compiled_in_store_world()`, consumer-owned 15-conjunct
//!    `mlkem1024Ntt_sw_pcc_sound` AST, and complete P1-3 target bindings:
//!    - `mlkem1024NttChunks` (`ByteListMatchingBlake3`, 7,171 B),
//!    - `optb_mlkem1024NttProg_eq` (`CompanionTheoremAst` binding `mlkem1024NttProg` to the exact
//!      `StoreWorldProg` derived from `parse_store_world_ssa`),
//!    - `mlkem1024NttEntryPre` (`ExactDefValueAst` derived from `parse_store_world_ssa`),
//!    - `mlkem1024Ntt_sw_pcc_sound_nonvacuous` (`CompanionTheoremAst` constructive `NobleNonVacuous`).
//! 2. `#[ignore]` live Option B triple-kernel end-to-end certification:
//!    - Compiles read-only base semantics `.olean`s into a private `0o700` temp dir (zero `.olean`s
//!      written into `verification/`).
//!    - Elaborates & exports `verification/gpu-lower/proofs/NobleMlKem1024FullByteProof.lean` +
//!      4-layer hash-addressed binding defs + `optb_mlkem1024NttProg_eq` LIVE inside
//!      `bwrap` + `prlimit` + `seccomp`.
//!    - Verifies the `ExportDag` against `OptionBPinnedBaseClosure::compiled_in_store_world()`,
//!      exact consumer-owned `mlkem1024Ntt_sw_pcc_sound` AST, `optb_mlkem1024NttProg_eq`,
//!      `mlkem1024NttEntryPre`, `mlkem1024Ntt_sw_pcc_sound_nonvacuous`, and mandatory P0-1 decoding
//!      of ALL 7,171 machine bytes (`mlkem1024NttChunks`).
//!    - Replays the `ExportDag` through ALL THREE independent kernels (`nanoda_bin` strict 8 MiB,
//!      `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh --from-export --verbose`).
//!    - Signs a genuine NIST SP 800-208 `LMS_SHAKE_M32_H5` `VerifiedSpecProfileManifest`
//!      (`max_stack_bytes: 1864`), validates it through `verify_spec_profile_manifest`, binds
//!      `BoundObligation::for_option_b_export(&verified_export, &verdict, &manifest)`, and
//!      verifies fail-closed tampered-manifest rejection (`E_RELEASE_OPTB_MANIFEST_MISMATCH`),
//!      live sandbox base-namespace injection rejection (`E_OPTB_UNPINNED_BASE_DECL`),
//!      vacuous-precondition rejection, and swapped-`mlkem1024NttProg` rejection.

use std::fmt::Write as _;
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
const OPTB_BINDING_THM_PROG_EQ: &str = "optb_mlkem1024NttProg_eq";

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
    let n_u64 = u64::try_from(n).expect("usize fits in u64");
    ast_nat_lit(n_u64)
}

fn ast_bv64_lit(imm: u64) -> OptionBExprAst {
    OptionBExprAst::app_chain(
        ast_const("BitVec.ofNat"),
        vec![ast_nat_lit(64), ast_nat_lit(imm)],
    )
}

fn ast_bool(v: bool) -> OptionBExprAst {
    if v {
        ast_const("Bool.true")
    } else {
        ast_const("Bool.false")
    }
}

fn ast_list(elem_ty: OptionBExprAst, items: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = OptionBExprAst::app(ast_const("List.nil"), elem_ty.clone());
    for item in items.into_iter().rev() {
        acc = OptionBExprAst::app_chain(
            ast_const("List.cons"),
            vec![elem_ty.clone(), item, acc],
        );
    }
    acc
}

fn ast_prod_ty(ty_a: OptionBExprAst, ty_b: OptionBExprAst) -> OptionBExprAst {
    OptionBExprAst::app_chain(ast_const("Prod"), vec![ty_a, ty_b])
}

fn ast_prod_mk(
    ty_a: OptionBExprAst,
    ty_b: OptionBExprAst,
    a: OptionBExprAst,
    b: OptionBExprAst,
) -> OptionBExprAst {
    OptionBExprAst::app_chain(ast_const("Prod.mk"), vec![ty_a, ty_b, a, b])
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

fn load_width_lean_name(width: LoadWidth) -> &'static str {
    match width {
        LoadWidth::U8 => "X86_64CallLinkSem.LoadWidth.u8",
        LoadWidth::U16 => "X86_64CallLinkSem.LoadWidth.u16",
        LoadWidth::U32 => "X86_64CallLinkSem.LoadWidth.u32",
        LoadWidth::U64 => "X86_64CallLinkSem.LoadWidth.u64",
    }
}

fn store_width_lean_name(width: StoreWidth) -> &'static str {
    match width {
        StoreWidth::U8 => "X86_64StoreWorldSem.StoreWidth.u8",
        StoreWidth::U16 => "X86_64StoreWorldSem.StoreWidth.u16",
        StoreWidth::U32 => "X86_64StoreWorldSem.StoreWidth.u32",
        StoreWidth::U64 => "X86_64StoreWorldSem.StoreWidth.u64",
    }
}

/// Deterministically derive the exact Lean 4.35 kernel AST for a `StoreWorldStmt` directly from
/// the trusted `noble-ssa` parser output (`parse_store_world_ssa`).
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
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.load"),
            vec![
                ast_const(mem_region_class_lean_name(*rc)),
                ast_const(load_width_lean_name(*width)),
                ast_usize_lit(*dst),
                ast_usize_lit(*base),
                ast_usize_lit(*idx),
            ],
        ),
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.loadBE"),
            vec![
                ast_const(mem_region_class_lean_name(*rc)),
                ast_const(load_width_lean_name(*width)),
                ast_usize_lit(*dst),
                ast_usize_lit(*base),
                ast_usize_lit(*idx),
            ],
        ),
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.store"),
            vec![
                ast_const(mem_region_class_lean_name(*rc)),
                ast_const(store_width_lean_name(*width)),
                ast_usize_lit(*base),
                ast_usize_lit(*idx),
                ast_usize_lit(*val),
            ],
        ),
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.storeBE"),
            vec![
                ast_const(mem_region_class_lean_name(*rc)),
                ast_const(store_width_lean_name(*width)),
                ast_usize_lit(*base),
                ast_usize_lit(*idx),
                ast_usize_lit(*val),
            ],
        ),
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.call"),
            vec![
                ast_usize_lit(*dst),
                ast_usize_lit(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                ast_list(
                    ast_const("Nat"),
                    args.iter().map(|&a| ast_usize_lit(a)).collect(),
                ),
            ],
        ),
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.callSW"),
            vec![
                ast_usize_lit(*dst),
                ast_usize_lit(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                ast_list(
                    ast_const("Nat"),
                    args.iter().map(|&a| ast_usize_lit(a)).collect(),
                ),
            ],
        ),
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.ifNz"),
            vec![
                ast_usize_lit(*cond),
                store_world_stmt_to_option_b_ast(then_body),
                store_world_stmt_to_option_b_ast(else_body),
            ],
        ),
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => OptionBExprAst::app_chain(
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

/// Deterministically derive the exact Lean 4.35 kernel AST for `X86_64StoreWorldSem.StoreWorldProg`
/// directly from `parse_store_world_ssa`.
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

/// Deterministically derive the exact Lean 4.35 kernel AST for
/// `X86_64StoreWorldSem.StoreWorldEntryPre` directly from `parse_store_world_ssa`.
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

    let readable_const_ast = ast_list(
        nat_pair_ty.clone(),
        readable_const
            .iter()
            .map(|&(arg_idx, len)| {
                ast_prod_mk(nat.clone(), nat.clone(), ast_usize_lit(arg_idx), ast_nat_lit(len))
            })
            .collect(),
    );
    let writable_const_ast = ast_list(
        nat_pair_ty.clone(),
        writable_const
            .iter()
            .map(|&(arg_idx, len)| {
                ast_prod_mk(nat.clone(), nat.clone(), ast_usize_lit(arg_idx), ast_nat_lit(len))
            })
            .collect(),
    );
    let readable_slices_ast = ast_list(
        nat_triple_ty.clone(),
        readable_slices
            .iter()
            .map(|&(ptr_arg, len_arg, max_len)| {
                ast_prod_mk(
                    nat.clone(),
                    nat_pair_ty.clone(),
                    ast_usize_lit(ptr_arg),
                    ast_prod_mk(
                        nat.clone(),
                        nat.clone(),
                        ast_usize_lit(len_arg),
                        ast_nat_lit(max_len),
                    ),
                )
            })
            .collect(),
    );
    let writable_tables_ast = ast_list(
        ast_const("X86_64CallLinkSem.TableExtentSpec"),
        writable_tables
            .iter()
            .map(|tbl| {
                let WritableTableExtent {
                    ptr_arg,
                    cap_arg,
                    elem_stride: _,
                    max_cap,
                } = tbl;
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
            .map(|&(arg_idx, lo, hi)| {
                ast_prod_mk(
                    nat.clone(),
                    nat_pair_ty.clone(),
                    ast_usize_lit(arg_idx),
                    ast_prod_mk(nat.clone(), nat.clone(), ast_nat_lit(lo), ast_nat_lit(hi)),
                )
            })
            .collect(),
    );

    OptionBExprAst::app_chain(
        ast_const("X86_64StoreWorldSem.StoreWorldEntryPre.mk"),
        vec![
            readable_const_ast,
            writable_const_ast,
            readable_slices_ast,
            writable_tables_ast,
            arg_bounds_ast,
            ast_bool(*has_world_token),
        ],
    )
}

/// Consumer-owned companion theorem AST binding `NobleMlKem1024FullByteProof.mlkem1024NttProg`
/// to the exact `StoreWorldProg` parsed from `kernels/crypto/mlkem1024_ntt.nssa`.
fn expected_mlkem1024_prog_eq_ast(parsed: &StoreWorldSsaProgram) -> OptionBExprAst {
    OptionBExprAst::app_chain(
        ast_const("Eq"),
        vec![
            ast_const("X86_64StoreWorldSem.StoreWorldProg"),
            ast_const("NobleMlKem1024FullByteProof.mlkem1024NttProg"),
            store_world_prog_to_option_b_ast(parsed),
        ],
    )
}

/// Consumer-owned companion theorem AST for
/// `NobleMlKem1024FullByteProof.mlkem1024Ntt_sw_pcc_sound_nonvacuous`, proving all preconditions
/// of `mlkem1024Ntt_sw_pcc_sound` are jointly satisfiable.
fn expected_mlkem1024_sw_pcc_sound_nonvacuous_ast() -> OptionBExprAst {
    let app = OptionBExprAst::app_chain;
    let list_mr = app(ast_const("List"), vec![ast_const("NobleMemSem.MemRange")]);
    let inner_prod = ast_prod_ty(list_mr.clone(), ast_const("Nat"));
    let outer_prod = ast_prod_ty(ast_const("X86_64MemSem.MemAbiInitState"), inner_prod.clone());

    let p_fst = || {
        app(
            ast_const("Prod.fst"),
            vec![
                ast_const("X86_64MemSem.MemAbiInitState"),
                inner_prod.clone(),
                OptionBExprAst::BVar(0),
            ],
        )
    };
    let p_snd = || {
        app(
            ast_const("Prod.snd"),
            vec![
                ast_const("X86_64MemSem.MemAbiInitState"),
                inner_prod.clone(),
                OptionBExprAst::BVar(0),
            ],
        )
    };
    let p_snd_fst = || app(ast_const("Prod.fst"), vec![list_mr.clone(), ast_const("Nat"), p_snd()]);
    let p_snd_snd = || app(ast_const("Prod.snd"), vec![list_mr.clone(), ast_const("Nat"), p_snd()]);
    let init_field = |field: &str| {
        app(
            ast_const(&format!("X86_64MemSem.MemAbiInitState.{field}")),
            vec![p_fst()],
        )
    };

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
                    app(
                        ast_const("instHMod"),
                        vec![ast_const("Nat"), ast_const("Nat.instMod")],
                    ),
                    app(
                        ast_const("BitVec.toNat"),
                        vec![ast_nat_lit(64), init_field("rsp0")],
                    ),
                    ast_nat_lit(16),
                ],
            ),
            ast_nat_lit(8),
        ],
    );
    let hstack = app(
        ast_const("LE.le"),
        vec![
            ast_const("Nat"),
            ast_const("instLENat"),
            ast_nat_lit(MLKEM1024_NTT_MAX_STACK_BYTES),
            p_snd_snd(),
        ],
    );
    let hdisj = app(
        ast_const("X86_64CallLinkSem.StackMemDisjoint"),
        vec![
            init_field("rsp0"),
            p_snd_snd(),
            init_field("readable"),
            p_snd_fst(),
        ],
    );
    let hpre = app(
        ast_const("X86_64StoreWorldSem.SWEntryPreSat"),
        vec![
            ast_const("NobleMlKem1024FullByteProof.mlkem1024NttEntryPre"),
            p_fst(),
            p_snd_fst(),
        ],
    );

    let nv_body = app(
        ast_const("And"),
        vec![
            halign,
            app(
                ast_const("And"),
                vec![hstack, app(ast_const("And"), vec![hdisj, hpre])],
            ),
        ],
    );

    app(
        ast_const("NobleOptionBTactics.NobleNonVacuous"),
        vec![
            outer_prod.clone(),
            OptionBExprAst::Lam {
                ty: Box::new(outer_prod),
                body: Box::new(nv_body),
            },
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
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.copy {dst} {src})"
            );
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.binOp {} {dst} {lhs} {rhs})",
                scalar_binop_lean_name(*op)
            );
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.load {} {} {dst} {base} {idx})",
                mem_region_class_lean_name(*rc),
                load_width_lean_name(*width)
            );
        }
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.loadBE {} {} {dst} {base} {idx})",
                mem_region_class_lean_name(*rc),
                load_width_lean_name(*width)
            );
        }
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.store {} {} {base} {idx} {val})",
                mem_region_class_lean_name(*rc),
                store_width_lean_name(*width)
            );
        }
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.storeBE {} {} {base} {idx} {val})",
                mem_region_class_lean_name(*rc),
                store_width_lean_name(*width)
            );
        }
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let args_s = args
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.call {dst} {callee_idx} \"{}\" [{args_s}])",
                callee_hash.as_str()
            );
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            let args_s = args
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.callSW {dst} {callee_idx} \"{}\" [{args_s}])",
                callee_hash.as_str()
            );
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            let _ = write!(out, "(X86_64StoreWorldSem.StoreWorldStmt.ifNz {cond} ");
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

fn render_store_world_prog_lean(parsed: &StoreWorldSsaProgram) -> String {
    let mut out = String::with_capacity(8192);
    let _ = write!(
        out,
        "(X86_64StoreWorldSem.StoreWorldProg.mk {} {} ",
        parsed.num_slots(),
        parsed.frame_bytes()
    );
    render_store_world_stmt_lean(parsed.body(), &mut out);
    let _ = write!(out, " {} true)", parsed.ret_slot());
    out
}

fn render_prog_eq_theorem_lean(parsed: &StoreWorldSsaProgram) -> String {
    format!(
        "theorem {OPTB_BINDING_THM_PROG_EQ} :\n  \
         NobleMlKem1024FullByteProof.mlkem1024NttProg = {} := rfl\n",
        render_store_world_prog_lean(parsed),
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

fn mlkem1024_target_binding(parsed: &StoreWorldSsaProgram) -> OptionBTargetBinding {
    let candidate_ssa_blake3 = decode_hex32_exact(parsed.ssa_blake3());
    let artifact_blake3 = decode_hex32_exact(MLKEM1024_NTT_ARTIFACT_BLAKE3_HEX);
    let spec_id = load_frozen_v2_dossier_spec_id(
        "tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v2.json",
    );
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
        expected_defs: vec![
            OptionBExpectedDef {
                name: "NobleMlKem1024FullByteProof.mlkem1024NttChunks".to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: true,
                    expected_blake3: artifact_blake3,
                    expected_len: MLKEM1024_NTT_ARTIFACT_LEN,
                },
            },
            OptionBExpectedDef {
                name: OPTB_BINDING_THM_PROG_EQ.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    expected_mlkem1024_prog_eq_ast(parsed),
                ),
            },
            OptionBExpectedDef {
                name: "NobleMlKem1024FullByteProof.mlkem1024NttEntryPre".to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(
                    store_world_entry_pre_to_option_b_ast(parsed.entry_pre()),
                ),
            },
            OptionBExpectedDef {
                name: "NobleMlKem1024FullByteProof.mlkem1024Ntt_sw_pcc_sound_nonvacuous"
                    .to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(
                    expected_mlkem1024_sw_pcc_sound_nonvacuous_ast(),
                ),
            },
        ],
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
    let reg = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &reg).expect("parse mlkem1024_ntt.nssa");
    assert_eq!(parsed.fn_name(), "mlkem1024_ntt_exec");
    assert_eq!(
        parsed.ssa_blake3(),
        MLKEM1024_NTT_ALPHA_SSA_BLAKE3_HEX,
        "alpha-normalized StoreWorld ssa_blake3 must match pinned digest"
    );

    let binding = mlkem1024_target_binding(&parsed);
    assert_eq!(
        binding.theorem_name,
        "NobleMlKem1024FullByteProof.mlkem1024Ntt_sw_pcc_sound"
    );
    assert_eq!(
        binding.expected_defs.len(),
        4,
        "P1-3 binding must cover Chunks, Prog equality, EntryPre, and NonVacuous companion"
    );
    assert_eq!(
        binding.expected_defs[0].name,
        "NobleMlKem1024FullByteProof.mlkem1024NttChunks"
    );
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
        other => panic!("unexpected OptionBExpectedDefValue variant for Chunks: {other:?}"),
    }
    assert_eq!(binding.expected_defs[1].name, OPTB_BINDING_THM_PROG_EQ);
    assert!(
        matches!(
            binding.expected_defs[1].expected,
            OptionBExpectedDefValue::CompanionTheoremAst(OptionBExprAst::App(_, _))
        ),
        "expected CompanionTheoremAst binding mlkem1024NttProg to parsed StoreWorldProg"
    );
    assert_eq!(
        binding.expected_defs[2].name,
        "NobleMlKem1024FullByteProof.mlkem1024NttEntryPre"
    );
    assert!(
        matches!(
            binding.expected_defs[2].expected,
            OptionBExpectedDefValue::ExactDefValueAst(OptionBExprAst::App(_, _))
        ),
        "expected ExactDefValueAst binding mlkem1024NttEntryPre"
    );
    assert_eq!(
        binding.expected_defs[3].name,
        "NobleMlKem1024FullByteProof.mlkem1024Ntt_sw_pcc_sound_nonvacuous"
    );
    assert!(
        matches!(
            binding.expected_defs[3].expected,
            OptionBExpectedDefValue::CompanionTheoremAst(OptionBExprAst::App(_, _))
        ),
        "expected CompanionTheoremAst binding mlkem1024Ntt_sw_pcc_sound_nonvacuous"
    );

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
        OptionBSandboxPolicy::default_hardened(&noble_os_port::StdHostIoPort::new()).expect("default hardened Option B sandbox policy");
    let policy = base_policy
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("hardened Option B quotas for 7,171 B ML-KEM-1024 proof");
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), 
        PINNED_LEAN_435_PATH,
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

    // 2. Bind exact 4-layer hash-addressed identity + consumer-derived Prog/EntryPre/NonVacuous
    //    requirements for kernels/crypto/mlkem1024_ntt.nssa.
    let ssa_src = fs::read_to_string(root.join("kernels/crypto/mlkem1024_ntt.nssa"))
        .expect("read kernels/crypto/mlkem1024_ntt.nssa");
    let reg = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa_with_resolver(&ssa_src, &reg).expect("parse mlkem1024_ntt.nssa");
    assert_eq!(parsed.ssa_blake3(), MLKEM1024_NTT_ALPHA_SSA_BLAKE3_HEX);
    let binding = mlkem1024_target_binding(&parsed);

    // 3. Elaborate & export NobleMlKem1024FullByteProof.lean + 4-layer binding defs +
    //    consumer-derived `optb_mlkem1024NttProg_eq` LIVE inside bwrap + prlimit + seccomp
    //    (strictly read-only base oleans, zero host writes).
    let raw_proof_src = fs::read_to_string(proof_dir.join("NobleMlKem1024FullByteProof.lean"))
        .expect("read NobleMlKem1024FullByteProof.lean");
    let mut proof_src = raw_proof_src.clone();
    proof_src.push('\n');
    proof_src.push_str(&render_binding_defs_lean(&binding));
    proof_src.push_str(&render_prog_eq_theorem_lean(&parsed));

    let roots = [
        binding.theorem_name.as_str(),
        "NobleMlKem1024FullByteProof.mlkem1024NttChunks",
        "NobleMlKem1024FullByteProof.mlkem1024NttEntryPre",
        OPTB_BINDING_THM_PROG_EQ,
        "NobleMlKem1024FullByteProof.mlkem1024Ntt_sw_pcc_sound_nonvacuous",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let exported = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleMlKem1024FullByteProof",
        &proof_src,
        &roots,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("live bwrap+prlimit+seccomp ML-KEM-1024 7,171 B StoreWorld export must succeed");

    // 4. Verify ExportDag against compiled-in StoreWorld Merkle pins, exact consumer-owned
    //    15-conjunct theorem AST, 4-layer identity, and mandatory P0-1 ByteListMatchingBlake3
    //    decoding of ALL 7,171 x86-64 machine bytes.
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let expected_prop = expected_mlkem1024_sw_pcc_sound_ast();
    let verified_export = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        exported.raw_ndjson(),
        &binding,
        &expected_prop,
        &pinned_base,
    )
    .expect("ML-KEM-1024 7,171 B StoreWorld export must pass compiled-in Option B gate");

    // 5. Replay ExportDag through ALL THREE independent kernels (nanoda_bin strict 8 MiB +
    //    con-ron --verified --jobs=1 + leanchecker-paranoid --fresh --from-export --verbose).
    let verdict = replay_option_b_export_triple_kernel(&noble_os_port::StdHostIoPort::new(), &verified_export, &toolchain, 180_000)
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
    let injected_exported = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "OptBMlKemInjectedProbe",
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
        theorem_name: "optb_mlkem_injected_probe".to_string(),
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

    // 9. P1-3 Negative control A: vacuous `mlkem1024NttEntryPre` (`argBounds := [(2, 1, 0)]`,
    //    unsatisfiable `1 <= op <= 0`) proving the EXACT 15-conjunct target theorem with REAL
    //    7,171 B `mlkem1024NttChunks` and REAL `mlkem1024NttProg` MUST fail closed in
    //    `verify_option_b_export` (both on `ExactDefValueAst` for `mlkem1024NttEntryPre` AND
    //    on missing `CompanionTheoremAst` `mlkem1024Ntt_sw_pcc_sound_nonvacuous`)!
    let chunks_start = raw_proof_src
        .find("def mlkem1024NttChunks : List (List UInt8) :=")
        .expect("locate mlkem1024NttChunks in NobleMlKem1024FullByteProof.lean");
    let chunks_end = raw_proof_src[chunks_start..]
        .find("theorem mlkem1024Ntt_validate_linked :")
        .map(|off| chunks_start + off)
        .expect("locate end of mlkem1024NttChunks");
    let real_chunks_def = &raw_proof_src[chunks_start..chunks_end];

    let vacuous_src = format!(
        r#"import X86_64StoreWorldSem
import NobleOptionBTactics
set_option maxRecDepth 65536
namespace NobleMlKem1024FullByteProof
open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem
def mlkem1024NttProg : StoreWorldProg := {real_prog}
def mlkem1024NttEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 1024), (1, 2048)]
  readableSlices := []
  writableTables := []
  argBounds := [(2, 1, 0)]
  hasWorldToken := true
{real_chunks_def}
theorem mlkem1024Ntt_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    let spec := evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  have hcontra : False := by
    rcases hpre with ⟨_, _, _, _, hargs⟩
    have hb := hargs (2, 1, 0) (by simp [mlkem1024NttEntryPre])
    dsimp only at hb
    omega
  exact False.elim hcontra
end NobleMlKem1024FullByteProof
{defs}
{prog_eq}
"#,
        real_prog = render_store_world_prog_lean(&parsed),
        defs = render_binding_defs_lean(&binding),
        prog_eq = render_prog_eq_theorem_lean(&parsed),
    );
    let vacuous_roots = [
        binding.theorem_name.as_str(),
        "NobleMlKem1024FullByteProof.mlkem1024NttChunks",
        "NobleMlKem1024FullByteProof.mlkem1024NttEntryPre",
        OPTB_BINDING_THM_PROG_EQ,
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let vacuous_exported = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleMlKem1024FullByteProof",
        &vacuous_src,
        &vacuous_roots,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("vacuous-precondition negative control elaborates cleanly in sandbox");
    let vacuous_err = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        vacuous_exported.raw_ndjson(),
        &binding,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("vacuous mlkem1024NttEntryPre MUST be rejected fail-closed");
    assert_eq!(
        vacuous_err.code, "E_OPTB_PROPOSITION_MISMATCH",
        "tampered vacuous mlkem1024NttEntryPre must fail ExactDefValueAst check (got {vacuous_err:?})"
    );

    // Defense-in-depth: even if EntryPre check were omitted, missing non-vacuity companion
    // theorem MUST still reject the vacuous export with E_OPTB_THEOREM_MISSING.
    let mut binding_without_entry_pre = binding.clone();
    binding_without_entry_pre
        .expected_defs
        .retain(|d| d.name != "NobleMlKem1024FullByteProof.mlkem1024NttEntryPre");
    let nonvac_missing_err = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        vacuous_exported.raw_ndjson(),
        &binding_without_entry_pre,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("missing mlkem1024Ntt_sw_pcc_sound_nonvacuous MUST be rejected fail-closed");
    assert_eq!(
        nonvac_missing_err.code, "E_OPTB_THEOREM_MISSING",
        "missing nonvacuous companion theorem must fail with E_OPTB_THEOREM_MISSING (got {nonvac_missing_err:?})"
    );

    // 10. P1-3 Negative control B: swapping `mlkem1024NttProg` to a trivial `.nop` program inside
    //     a live sandbox export MUST fail closed on `optb_mlkem1024NttProg_eq`!
    let swapped_prog_src = format!(
        r#"import X86_64StoreWorldSem
import NobleOptionBTactics
namespace NobleMlKem1024FullByteProof
open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem
def mlkem1024NttProg : StoreWorldProg :=
  X86_64StoreWorldSem.StoreWorldProg.mk 4 32 X86_64StoreWorldSem.StoreWorldStmt.nop 0 true
def mlkem1024NttEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 1024), (1, 2048)]
  readableSlices := []
  writableTables := []
  argBounds := [(2, 1, 0)]
  hasWorldToken := true
{real_chunks_def}
theorem mlkem1024Ntt_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 1864 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat mlkem1024NttEntryPre init writable) :
    let spec := evalStoreWorldProg mlkem1024NttProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked mlkem1024NttChunks.flatten [] havoc steps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound mlkem1024NttProg [] init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ 1864 := by
  have hcontra : False := by
    rcases hpre with ⟨_, _, _, _, hargs⟩
    have hb := hargs (2, 1, 0) (by simp [mlkem1024NttEntryPre])
    dsimp only at hb
    omega
  exact False.elim hcontra
end NobleMlKem1024FullByteProof
{defs}
theorem {OPTB_BINDING_THM_PROG_EQ} :
  NobleMlKem1024FullByteProof.mlkem1024NttProg =
    X86_64StoreWorldSem.StoreWorldProg.mk 4 32 X86_64StoreWorldSem.StoreWorldStmt.nop 0 true := rfl
"#,
        defs = render_binding_defs_lean(&binding),
    );
    let swapped_exported = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleMlKem1024FullByteProof",
        &swapped_prog_src,
        &vacuous_roots,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("swapped-prog negative control elaborates cleanly in sandbox");
    let swapped_err = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        swapped_exported.raw_ndjson(),
        &binding,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("swapped mlkem1024NttProg MUST be rejected fail-closed");
    assert_eq!(
        swapped_err.code, "E_OPTB_PROPOSITION_MISMATCH",
        "swapped mlkem1024NttProg must fail optb_mlkem1024NttProg_eq AST check (got {swapped_err:?})"
    );
    // Also verify omitting `optb_mlkem1024NttProg_eq` on a swapped-prog export fails closed.
    let swapped_roots_no_prog_eq = [
        binding.theorem_name.as_str(),
        "NobleMlKem1024FullByteProof.mlkem1024NttChunks",
        "NobleMlKem1024FullByteProof.mlkem1024NttEntryPre",
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];
    let swapped_no_eq_exported = elaborate_and_export_in_sandbox(&noble_os_port::StdHostIoPort::new(), 
        &policy,
        &toolchain,
        "NobleMlKem1024FullByteProof",
        &swapped_prog_src,
        &swapped_roots_no_prog_eq,
        Some(staged_base.path().to_str().unwrap()),
    )
    .expect("swapped-prog without prog_eq elaborates cleanly in sandbox");
    let missing_prog_eq_err = verify_option_b_export(&noble_os_port::StdHostIoPort::new(), 
        swapped_no_eq_exported.raw_ndjson(),
        &binding,
        &expected_prop,
        &pinned_base,
    )
    .expect_err("omitting optb_mlkem1024NttProg_eq MUST fail closed");
    assert_eq!(
        missing_prog_eq_err.code, "E_OPTB_THEOREM_MISSING",
        "omitting optb_mlkem1024NttProg_eq must fail with E_OPTB_THEOREM_MISSING (got {missing_prog_eq_err:?})"
    );
}
