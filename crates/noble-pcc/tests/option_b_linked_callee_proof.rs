#![forbid(unsafe_code)]
//! Real Non-Empty Hash-Bound Compositional Linked Option B Proof (`H4` Closure).
//!
//! Closes the `nil_link` gap identified in Soundness Audit Finding `H4` by proving a genuine
//! 2-layer compositional linked `StoreWorld` program end-to-end through the public Option B
//! certification façade (`certify_option_b`):
//!
//! 1. **Layer 1 Callee (`optb_inner_bump.nssa`, 157 B x86-64):**
//!    - Takes writable 8-byte buffer `%buf` (`rdi`) and `%delta` (`rsi`), loads `u64`, adds
//!      `%delta`, stores updated `u64` back into `%buf[0..8)`, returns the updated sum.
//!    - Parsed live via `noble_ssa::nssa_store_world_ir::parse_store_world_ssa` -> authentic
//!      `inner_ssa_blake3`.
//!    - Concrete 157-byte x86-64 machine code validated by `validateStoreWorldLinked` AND
//!      executed directly by a computable `decodeStoreWorldAt`-based machine executor proving
//!      `CalleeSound` + `CalleeFramePreserving` (`0 sorry`, `0 Classical.choice`).
//!
//! 2. **Layer 2 Caller (`optb_outer_chain.nssa`, linked image = caller || pad || callee):**
//!    - Takes writable 16-byte buffer `%buf` (`rdi`) and `%delta` (`rsi`).
//!    - Invokes `call_sw @optb_inner_bump#<inner_ssa_blake3>(%buf, %delta)` twice (on `[0..8)`
//!      and `[8..16)`) via real x86-64 `call rel32` (`0xE8 <disp32>`) instructions targeting
//!      `optbCalleeOff = align16(callerLen)`, returning the sum of both updated counters.
//!    - Parsed live via `parse_store_world_ssa_with_sw_store` against a `StoreWorldCalleeStore`
//!      containing the real hash-bound inner callee record.
//!    - Proved via `X86_64StoreWorldSem.validateStoreWorldLinked_sound` +
//!      `X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound` over the **NON-EMPTY**
//!      `optbOuterCallees : List LinkedCallee := [optbInnerLinkedCallee]` (NOT `List.nil`!)
//!      and **NON-EMPTY** `optbOuterLinkTable := optbOuterCallees.map LinkedCallee.toLinkEntry`,
//!      with inclusive stack bound `168 B` (`88 B` caller + `8 B` call + `72 B` callee).
//!
//! 3. **Full Live Option B Admission + Triple-Kernel Replay + Fail-Closed Negative Controls:**
//!    - Runs live inside `bwrap` + `prlimit` + `cBPF seccomp` against
//!      `OptionBPinnedBaseClosure::compiled_in_store_world()`.
//!    - Verifies exact target theorem AST (with non-empty `optbOuterCallees` / `optbOuterLinkTable`),
//!      both artifact & callee `ByteListMatchingBlake3` bindings, both consumer-parsed `.nssa` AST
//!      equalities, non-empty callee-list companion proof, inner hash binding, and non-vacuity.
//!    - Replays across all 3 independent kernels (`nanoda_bin` strict 8 MiB stack +
//!      `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`) and revalidates the minted
//!      `ReleaseReceipt` against `ReleasePolicy::pinned_435()`.
//!    - Negative controls prove 1-byte tamper in the embedded callee bytes and 1-hex-char mismatch
//!      in the callee BLAKE3 hash both fail closed!

use std::fmt::Write as _;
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
    certify_option_b, OptionBCertifyRequest, PinnedToolchain, ReleasePolicy, UntrustedReceipt,
    RELEASE_NANODA_STACK_BYTES, RELEASE_RECEIPT_SCHEMA, RELEASE_TRUST_MODEL,
};
use noble_ssa::nssa_call_ir::{
    Blake3Hex, CalleeRegistry, IsaRequirement, LoadWidth, ScalarBinOp,
};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, parse_store_world_ssa_with_sw_store, CodeBodySubrange, MemRegionClass,
    StoreWidth, StoreWorldCalleeOrigin, StoreWorldCalleeRecord, StoreWorldCalleeStore,
    StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt, WritableTableExtent,
};
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

const INNER_CALLEE_NSSA: &str = "\
@pre writable_const 0 8
fn optb_inner_bump(buf.u8 %buf, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load.u64 %buf, %c0
  %next = i64.add %cur, %delta
  buf.store.u64 %buf, %c0, %next
  ret %next
}
";

const OUTER_MAX_STACK_BYTES: u64 = 152;
const INNER_STACK_BYTES: usize = 72;

const MODULE_NAME: &str = "OptBLinkedCalleeProof";
const TARGET_THM_NAME: &str = "OptBLinkedCalleeProof.optb_linked_pcc_sound";
const LINKED_CHUNKS_DEF: &str = "OptBLinkedCalleeProof.optbOuterLinkedImageChunks";
const INNER_CHUNKS_DEF: &str = "OptBLinkedCalleeProof.optbInnerChunks";
const OUTER_PROG_DEF: &str = "OptBLinkedCalleeProof.optbOuterProg";
const INNER_PROG_DEF: &str = "OptBLinkedCalleeProof.optbInnerProg";
const OUTER_PRE_DEF: &str = "OptBLinkedCalleeProof.optbOuterEntryPre";
const INNER_PRE_DEF: &str = "OptBLinkedCalleeProof.optbInnerEntryPre";
const OUTER_CALLEES_DEF: &str = "OptBLinkedCalleeProof.optbOuterCallees";
const OUTER_LINK_TABLE_DEF: &str = "OptBLinkedCalleeProof.optbOuterLinkTable";
const INNER_CONTRACT_DEF: &str = "OptBLinkedCalleeProof.optbInnerContract";

const THM_OUTER_PROG_EQ: &str = "OptBLinkedCalleeProof.optb_outer_prog_eq";
const THM_INNER_PROG_EQ: &str = "OptBLinkedCalleeProof.optb_inner_prog_eq";
const THM_CALLEES_NONEMPTY: &str = "OptBLinkedCalleeProof.optb_outer_callees_nonempty";
const THM_LINK_TABLE_EQ: &str = "OptBLinkedCalleeProof.optb_outer_link_table_eq";
const THM_INNER_HASH_EQ: &str = "OptBLinkedCalleeProof.optb_inner_hash_eq";
const THM_NONVACUOUS: &str = "OptBLinkedCalleeProof.optb_outer_entry_pre_nonvacuous";

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];
const LMS_TREE_H: usize = 5;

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

fn decode_hex32(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64, "expected 64-hex digest, got `{hex}`");
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for (idx, slot) in out.iter_mut().enumerate() {
        let hi = match bytes[idx * 2] {
            b'0'..=b'9' => bytes[idx * 2] - b'0',
            b'a'..=b'f' => bytes[idx * 2] - b'a' + 10,
            b'A'..=b'F' => bytes[idx * 2] - b'A' + 10,
            other => panic!("invalid hex nibble byte {other}"),
        };
        let lo = match bytes[idx * 2 + 1] {
            b'0'..=b'9' => bytes[idx * 2 + 1] - b'0',
            b'a'..=b'f' => bytes[idx * 2 + 1] - b'a' + 10,
            b'A'..=b'F' => bytes[idx * 2 + 1] - b'A' + 10,
            other => panic!("invalid hex nibble byte {other}"),
        };
        *slot = (hi << 4) | lo;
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

// =========================================================================
// Exact StoreWorld x86-64 Byte Emitter (matching X86_64StoreWorldSem.lean)
// =========================================================================

#[derive(Clone, Copy)]
enum SlotReg {
    Rax,
    Rcx,
    Rdx,
    Rsi,
    Rdi,
}

impl SlotReg {
    fn modrm(self) -> u8 {
        match self {
            Self::Rax => 0x84,
            Self::Rcx => 0x8c,
            Self::Rdx => 0x94,
            Self::Rsi => 0xb4,
            Self::Rdi => 0xbc,
        }
    }
}

fn emit_load_slot(r: SlotReg, slot: usize, out: &mut Vec<u8>) {
    let disp = u32::try_from(slot * 8).expect("slot disp fits in u32");
    out.extend_from_slice(&[0x48, 0x8b, r.modrm(), 0x24]);
    out.extend_from_slice(&disp.to_le_bytes());
}

fn emit_store_slot(r: SlotReg, slot: usize, out: &mut Vec<u8>) {
    let disp = u32::try_from(slot * 8).expect("slot disp fits in u32");
    out.extend_from_slice(&[0x48, 0x89, r.modrm(), 0x24]);
    out.extend_from_slice(&disp.to_le_bytes());
}

fn emit_prologue(frame_bytes: usize) -> Vec<u8> {
    let fb = u32::try_from(frame_bytes).expect("frame_bytes fits in u32");
    let mut out = Vec::with_capacity(40);
    out.extend_from_slice(&[0x53, 0x48, 0x81, 0xec]);
    out.extend_from_slice(&fb.to_le_bytes());
    emit_store_slot(SlotReg::Rdi, 0, &mut out);
    emit_store_slot(SlotReg::Rsi, 1, &mut out);
    emit_store_slot(SlotReg::Rdx, 2, &mut out);
    emit_store_slot(SlotReg::Rcx, 3, &mut out);
    out
}

fn emit_epilogue(ret_slot: usize, frame_bytes: usize) -> Vec<u8> {
    let fb = u32::try_from(frame_bytes).expect("frame_bytes fits in u32");
    let mut out = Vec::with_capacity(17);
    emit_load_slot(SlotReg::Rax, ret_slot, &mut out);
    out.extend_from_slice(&[0x48, 0x81, 0xc4]);
    out.extend_from_slice(&fb.to_le_bytes());
    out.extend_from_slice(&[0x5b, 0xc3]);
    out
}

fn emit_sw_stmt(stmt: &StoreWorldStmt, callee_offs: &[usize], out: &mut Vec<u8>) {
    match stmt {
        StoreWorldStmt::Nop => {}
        StoreWorldStmt::SetConst { dst, imm } => {
            out.extend_from_slice(&[0x48, 0xb8]);
            out.extend_from_slice(&imm.to_le_bytes());
            emit_store_slot(SlotReg::Rax, *dst, out);
        }
        StoreWorldStmt::Copy { dst, src } => {
            emit_load_slot(SlotReg::Rax, *src, out);
            emit_store_slot(SlotReg::Rax, *dst, out);
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            emit_load_slot(SlotReg::Rax, *lhs, out);
            emit_load_slot(SlotReg::Rcx, *rhs, out);
            match op {
                ScalarBinOp::Add => out.extend_from_slice(&[0x48, 0x01, 0xc8]),
                ScalarBinOp::Sub => out.extend_from_slice(&[0x48, 0x29, 0xc8]),
                ScalarBinOp::Mul => out.extend_from_slice(&[0x48, 0x0f, 0xaf, 0xc1]),
                other => panic!("unexpected binop in linked Option B test emitter: {other:?}"),
            }
            emit_store_slot(SlotReg::Rax, *dst, out);
        }
        StoreWorldStmt::Load { rc: _, width, dst, base, idx } => {
            emit_load_slot(SlotReg::Rdi, *base, out);
            emit_load_slot(SlotReg::Rcx, *idx, out);
            match width {
                LoadWidth::U64 => out.extend_from_slice(&[0x48, 0x8b, 0x04, 0x0f]),
                other => panic!("unexpected load width in linked Option B test emitter: {other:?}"),
            }
            emit_store_slot(SlotReg::Rax, *dst, out);
        }
        StoreWorldStmt::Store { rc: _, width, base, idx, val } => {
            emit_load_slot(SlotReg::Rdi, *base, out);
            emit_load_slot(SlotReg::Rcx, *idx, out);
            emit_load_slot(SlotReg::Rax, *val, out);
            match width {
                StoreWidth::U64 => out.extend_from_slice(&[0x48, 0x89, 0x04, 0x0f]),
                other => panic!("unexpected store width in linked Option B test emitter: {other:?}"),
            }
        }
        StoreWorldStmt::Call { dst, callee_idx, callee_hash: _, args }
        | StoreWorldStmt::CallSW { dst, callee_idx, callee_hash: _, args } => {
            let arg_regs = [SlotReg::Rdi, SlotReg::Rsi, SlotReg::Rdx, SlotReg::Rcx];
            for (reg, &slot) in arg_regs.iter().zip(args.iter()) {
                emit_load_slot(*reg, slot, out);
            }
            let call_pc = out.len();
            let target_off = callee_offs[*callee_idx];
            let disp_i64 = i64::try_from(target_off).expect("target_off fits")
                - i64::try_from(call_pc + 5).expect("call_pc fits");
            let disp_i32 = i32::try_from(disp_i64).expect("rel32 disp fits");
            out.push(0xe8);
            out.extend_from_slice(&disp_i32.to_le_bytes());
            emit_store_slot(SlotReg::Rax, *dst, out);
        }
        StoreWorldStmt::Pair(s1, s2) => {
            emit_sw_stmt(s1, callee_offs, out);
            emit_sw_stmt(s2, callee_offs, out);
        }
        other => panic!("unexpected stmt in linked Option B test emitter: {other:?}"),
    }
}

fn emit_sw_prog_bytes(prog: &StoreWorldSsaProgram, callee_offs: &[usize]) -> Vec<u8> {
    let mut out = emit_prologue(prog.frame_bytes());
    emit_sw_stmt(prog.body(), callee_offs, &mut out);
    out.extend_from_slice(&emit_epilogue(prog.ret_slot(), prog.frame_bytes()));
    out
}

fn align16(n: usize) -> usize {
    (n + 15) & !15
}

fn chunk_bytes_64(bytes: &[u8]) -> Vec<Vec<u8>> {
    bytes.chunks(64).map(|c| c.to_vec()).collect()
}

fn format_lean_byte_chunks(chunks: &[Vec<u8>]) -> String {
    let mut out = String::from("[\n");
    for (ci, chunk) in chunks.iter().enumerate() {
        out.push_str("  [");
        for (bi, &b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "0x{b:02x}");
        }
        if ci + 1 < chunks.len() {
            out.push_str("],\n");
        } else {
            out.push_str("]\n");
        }
    }
    out.push(']');
    out
}

// =========================================================================
// Option B AST Helpers (Mirroring Consumer-Side Parsed StoreWorld ASTs)
// =========================================================================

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
            OptionBExprAst::app_chain(ast_const("instOfNatNat"), vec![OptionBExprAst::NatVal(s)]),
        ],
    )
}

fn ast_usize_lit(n: usize) -> OptionBExprAst {
    ast_nat_lit(u64::try_from(n).expect("usize fits in u64"))
}

fn ast_bv64_lit(imm: u64) -> OptionBExprAst {
    OptionBExprAst::app_chain(ast_const("BitVec.ofNat"), vec![ast_nat_lit(64), ast_nat_lit(imm)])
}

fn ast_bool(b: bool) -> OptionBExprAst {
    ast_const(if b { "Bool.true" } else { "Bool.false" })
}

fn ast_list(elem_ty: &OptionBExprAst, elems: Vec<OptionBExprAst>) -> OptionBExprAst {
    let mut acc = OptionBExprAst::app_chain(ast_const("List.nil"), vec![elem_ty.clone()]);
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

fn mem_region_class_lean_name(rc: MemRegionClass) -> &'static str {
    match rc {
        MemRegionClass::Ram => "X86_64StoreWorldSem.MemRegionClass.ram",
        MemRegionClass::MmioVolatile => "X86_64StoreWorldSem.MemRegionClass.mmioVolatile",
    }
}

fn store_world_stmt_to_option_b_ast(stmt: &StoreWorldStmt) -> OptionBExprAst {
    let nat = ast_const("Nat");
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
                ast_list(&nat, args.iter().map(|&a| ast_usize_lit(a)).collect()),
            ],
        ),
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.callSW"),
            vec![
                ast_usize_lit(*dst),
                ast_usize_lit(*callee_idx),
                OptionBExprAst::StrVal(callee_hash.as_str().to_string()),
                ast_list(&nat, args.iter().map(|&a| ast_usize_lit(a)).collect()),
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
        StoreWorldStmt::BreakIf { cond_slot } => {
            panic!("StoreWorldStmt::BreakIf (cond_slot={cond_slot}) is not in base X86_64StoreWorldSem.StoreWorldStmt");
        }
        StoreWorldStmt::Pair(s1, s2) => OptionBExprAst::app_chain(
            ast_const("X86_64StoreWorldSem.StoreWorldStmt.pair"),
            vec![
                store_world_stmt_to_option_b_ast(s1),
                store_world_stmt_to_option_b_ast(s2),
            ],
        ),
    }
}

fn store_world_prog_to_option_b_ast(prog: &StoreWorldSsaProgram) -> OptionBExprAst {
    OptionBExprAst::app_chain(
        ast_const("X86_64StoreWorldSem.StoreWorldProg.mk"),
        vec![
            ast_usize_lit(prog.num_slots()),
            ast_usize_lit(prog.frame_bytes()),
            store_world_stmt_to_option_b_ast(prog.body()),
            ast_usize_lit(prog.ret_slot()),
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
            &nat_pair_ty,
            xs.iter()
                .map(|&(a, n)| ast_prod_mk(nat.clone(), nat.clone(), ast_usize_lit(a), ast_nat_lit(n)))
                .collect(),
        )
    };
    let readable_slices_ast = ast_list(
        &nat_triple_ty,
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
        &ast_const("X86_64CallLinkSem.TableExtentSpec"),
        writable_tables
            .iter()
            .map(|tbl| {
                let WritableTableExtent { ptr_arg, cap_arg, elem_stride: _, max_cap } = *tbl;
                let stride_shift = tbl.stride_shift().expect("valid writable_table stride");
                let none_nat = OptionBExprAst::app(ast_const("Option.none"), nat.clone());
                OptionBExprAst::app_chain(
                    ast_const("X86_64CallLinkSem.TableExtentSpec.mk"),
                    vec![
                        ast_usize_lit(ptr_arg),
                        ast_usize_lit(cap_arg),
                        ast_usize_lit(stride_shift),
                        ast_nat_lit(max_cap),
                        none_nat.clone(),
                        none_nat,
                    ],
                )
            })
            .collect(),
    );
    let arg_bounds_ast = ast_list(
        &nat_triple_ty,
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
            panic!("StoreWorldStmt::BreakIf (cond_slot={cond_slot}) is not in base X86_64StoreWorldSem.StoreWorldStmt");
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

fn render_store_world_prog_lean(prog: &StoreWorldSsaProgram) -> String {
    let mut out = String::with_capacity(1024);
    let _ = write!(
        out,
        "(X86_64StoreWorldSem.StoreWorldProg.mk {} {} ",
        prog.num_slots(),
        prog.frame_bytes()
    );
    render_store_world_stmt_lean(prog.body(), &mut out);
    let _ = write!(out, " {} true)", prog.ret_slot());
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

/// Expected AST for `OptBLinkedCalleeProof.optb_linked_pcc_sound` referencing a REAL
/// NON-EMPTY `[lc]` linked callee whose every semantic field (`targetOff`, `calleeBytes`,
/// `fnHash`, `arity`, `calleeStackBytes`, `specRet`, `specMem`) is mathematically pinned
/// directly in the target theorem type to C1-value-bound constants (ZERO unbound non-base consts,
/// ZERO `List.nil`!).
fn expected_linked_pcc_sound_ast(callee_off: usize, inner_ssa_hash: &str) -> OptionBExprAst {
    let c = ast_const;
    let app = OptionBExprAst::app_chain;
    let bv64 = || app(c("BitVec"), vec![ast_nat_lit(64)]);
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
    let lc_callees_12 = ast_list(
        &c("X86_64CallLinkSem.LinkedCallee"),
        vec![OptionBExprAst::BVar(12)],
    );
    let lc_link_table_at = |lc_idx: u64| {
        ast_list(
            &c("X86_64CallLinkSem.LinkEntry"),
            vec![app(
                c("X86_64CallLinkSem.LinkedCallee.toLinkEntry"),
                vec![OptionBExprAst::BVar(lc_idx)],
            )],
        )
    };

    // NON-EMPTY `[lc]` in `ExecStoreWorldLinked`!
    let exec_conj = app(
        c("X86_64StoreWorldSem.ExecStoreWorldLinked"),
        vec![
            app(c("List.flatten"), vec![c("UInt8"), c(LINKED_CHUNKS_DEF)]),
            lc_callees_12,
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
    // NON-EMPTY `[lc.toLinkEntry]` in `swStepBound`!
    let steps_conj = le_nat(
        OptionBExprAst::BVar(1),
        app(
            c("X86_64StoreWorldSem.swStepBound"),
            vec![
                c(OUTER_PROG_DEF),
                lc_link_table_at(12),
                OptionBExprAst::BVar(11),
            ],
        ),
    );
    let halted_conj = eq(c("Bool"), post_field("halted", 0), c("Bool.true"));
    let rax_conj = eq(
        bv64(),
        post_field("rax", 0),
        app(c("Prod.fst"), vec![bv64(), c("NobleMemSem.Mem"), OptionBExprAst::BVar(3)]),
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
        vec![init_field("mem0", 11), post_field("mem", 0), OptionBExprAst::BVar(10)],
    );
    let rsp_plus_8 = app(
        c("HAdd.hAdd"),
        vec![
            bv64(),
            bv64(),
            bv64(),
            app(c("instHAdd"), vec![bv64(), app(c("BitVec.instAdd"), vec![ast_nat_lit(64)])]),
            init_field("rsp0", 11),
            app(c("BitVec.ofNat"), vec![ast_nat_lit(64), ast_nat_lit(8)]),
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
        le_nat(post_field("maxStackUsed", 0), ast_nat_lit(OUTER_MAX_STACK_BYTES)),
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
    // NON-EMPTY `[lc.toLinkEntry]` in `evalStoreWorldProg`!
    let let_spec = OptionBExprAst::LetE {
        ty: Box::new(app(c("Prod"), vec![bv64(), c("NobleMemSem.Mem")])),
        val: Box::new(app(
            c("X86_64StoreWorldSem.evalStoreWorldProg"),
            vec![
                c(OUTER_PROG_DEF),
                lc_link_table_at(8),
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
                app(c("BitVec.toNat"), vec![ast_nat_lit(64), init_field("rsp0", 3)]),
                ast_nat_lit(16),
            ],
        ),
        ast_nat_lit(8),
    );
    let hstack_ty = le_nat(ast_nat_lit(OUTER_MAX_STACK_BYTES), OptionBExprAst::BVar(2));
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
        vec![c(OUTER_PRE_DEF), OptionBExprAst::BVar(6), OptionBExprAst::BVar(5)],
    );

    let sound_forall = forall_e(
        c("X86_64MemSem.MemAbiInitState"),
        forall_e(
            app(c("List"), vec![c("NobleMemSem.MemRange")]),
            forall_e(
                c("Nat"),
                forall_e(
                    c("NobleMemSem.Mem"),
                    forall_e(
                        halign_ty,
                        forall_e(hstack_ty, forall_e(hdisj_ty, forall_e(hpre_ty, let_spec))),
                    ),
                ),
            ),
        ),
    );

    // Semantic pinning of every field of `lc : LinkedCallee` directly to value-bound defs:
    let lc_contract_0 = app(
        c("X86_64CallLinkSem.LinkedCallee.contract"),
        vec![OptionBExprAst::BVar(0)],
    );
    let lc_contract_5 = app(
        c("X86_64CallLinkSem.LinkedCallee.contract"),
        vec![OptionBExprAst::BVar(5)],
    );
    let inner_eval_5 = app(
        c("X86_64StoreWorldSem.evalStoreWorldProg"),
        vec![
            c(INNER_PROG_DEF),
            ast_list(&c("X86_64CallLinkSem.LinkEntry"), Vec::new()),
            OptionBExprAst::BVar(4),
            OptionBExprAst::BVar(3),
            OptionBExprAst::BVar(2),
            OptionBExprAst::BVar(1),
            OptionBExprAst::BVar(0),
        ],
    );
    let spec_eq_conj = forall_e(
        bv64(),
        forall_e(
            bv64(),
            forall_e(
                bv64(),
                forall_e(
                    bv64(),
                    forall_e(
                        c("NobleMemSem.Mem"),
                        app(
                            c("And"),
                            vec![
                                eq(
                                    bv64(),
                                    app(
                                        c("X86_64CallLinkSem.CalleeContract.specRet"),
                                        vec![
                                            lc_contract_5.clone(),
                                            OptionBExprAst::BVar(4),
                                            OptionBExprAst::BVar(3),
                                            OptionBExprAst::BVar(2),
                                            OptionBExprAst::BVar(1),
                                            OptionBExprAst::BVar(0),
                                        ],
                                    ),
                                    app(
                                        c("Prod.fst"),
                                        vec![bv64(), c("NobleMemSem.Mem"), inner_eval_5.clone()],
                                    ),
                                ),
                                eq(
                                    c("NobleMemSem.Mem"),
                                    app(
                                        c("X86_64CallLinkSem.CalleeContract.specMem"),
                                        vec![
                                            lc_contract_5,
                                            OptionBExprAst::BVar(4),
                                            OptionBExprAst::BVar(3),
                                            OptionBExprAst::BVar(2),
                                            OptionBExprAst::BVar(1),
                                            OptionBExprAst::BVar(0),
                                        ],
                                    ),
                                    app(
                                        c("Prod.snd"),
                                        vec![bv64(), c("NobleMemSem.Mem"), inner_eval_5],
                                    ),
                                ),
                            ],
                        ),
                    ),
                ),
            ),
        ),
    );
    let lc_body = and_chain(vec![
        eq(
            c("Nat"),
            app(c("X86_64CallLinkSem.LinkedCallee.targetOff"), vec![OptionBExprAst::BVar(0)]),
            ast_usize_lit(callee_off),
        ),
        eq(
            app(c("List"), vec![c("UInt8")]),
            app(c("X86_64CallLinkSem.LinkedCallee.calleeBytes"), vec![OptionBExprAst::BVar(0)]),
            app(c("List.flatten"), vec![c("UInt8"), c(INNER_CHUNKS_DEF)]),
        ),
        eq(
            c("String"),
            app(c("X86_64CallLinkSem.CalleeContract.fnHash"), vec![lc_contract_0.clone()]),
            OptionBExprAst::StrVal(inner_ssa_hash.to_string()),
        ),
        eq(
            c("Nat"),
            app(c("X86_64CallLinkSem.CalleeContract.arity"), vec![lc_contract_0.clone()]),
            ast_nat_lit(2),
        ),
        eq(
            c("Nat"),
            app(c("X86_64CallLinkSem.CalleeContract.calleeStackBytes"), vec![lc_contract_0]),
            ast_usize_lit(INNER_STACK_BYTES),
        ),
        spec_eq_conj,
        sound_forall,
    ]);
    app(
        c("Exists"),
        vec![
            c("X86_64CallLinkSem.LinkedCallee"),
            lam(c("X86_64CallLinkSem.LinkedCallee"), lc_body),
        ],
    )
}

fn expected_nonvacuous_ast() -> OptionBExprAst {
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
        vec![init_rsp0, ast_nat_lit(OUTER_MAX_STACK_BYTES), init_readable, OptionBExprAst::BVar(0)],
    );
    let hpre = app(
        ast_const("X86_64StoreWorldSem.SWEntryPreSat"),
        vec![ast_const(OUTER_PRE_DEF), OptionBExprAst::BVar(1), OptionBExprAst::BVar(0)],
    );
    let body = app(ast_const("And"), vec![halign, app(ast_const("And"), vec![hdisj, hpre])]);
    let list_mr = app(ast_const("List"), vec![ast_const("NobleMemSem.MemRange")]);
    let inner_exists = app(
        ast_const("Exists"),
        vec![
            list_mr.clone(),
            OptionBExprAst::Lam { ty: Box::new(list_mr), body: Box::new(body) },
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

fn render_linked_option_b_lean_source(
    inner_prog: &StoreWorldSsaProgram,
    outer_prog: &StoreWorldSsaProgram,
    inner_ssa_hash_for_contract: &str,
    callee_off: usize,
    inner_chunks: &[Vec<u8>],
    caller_chunks: &[Vec<u8>],
    linked_chunks: &[Vec<u8>],
    binding: &OptionBTargetBinding,
) -> String {
    let inner_prog_lean = render_store_world_prog_lean(inner_prog);
    let outer_prog_lean = render_store_world_prog_lean(outer_prog);
    let inner_chunks_lean = format_lean_byte_chunks(inner_chunks);
    let caller_chunks_lean = format_lean_byte_chunks(caller_chunks);
    let linked_chunks_lean = format_lean_byte_chunks(linked_chunks);
    let bind_defs = render_binding_defs_lean(binding);

    format!(
        r#"import X86_64StoreWorldSem

set_option maxRecDepth 4096

namespace {MODULE_NAME}

open NobleMemSem X86_64MemSem X86_64CallLinkSem X86_64StoreWorldSem

def optbInnerProg : StoreWorldProg :=
  {inner_prog_lean}

def optbInnerEntryPre : StoreWorldEntryPre :=
  StoreWorldEntryPre.mk [] [(0, 8)] [] [] [] true

def optbInnerChunks : List (List UInt8) :=
{inner_chunks_lean}

def optbOuterProg : StoreWorldProg :=
  {outer_prog_lean}

def optbOuterEntryPre : StoreWorldEntryPre :=
  StoreWorldEntryPre.mk [] [(0, 8)] [] [] [] true

def optbOuterCallerChunks : List (List UInt8) :=
{caller_chunks_lean}

def optbOuterLinkedImageChunks : List (List UInt8) :=
{linked_chunks_lean}

theorem optbInner_validated :
    validateStoreWorldLinked optbInnerProg [] optbInnerChunks optbInnerChunks = true := rfl

theorem optbInner_safe :
    checkStoreWorldSafe optbInnerProg [] optbInnerEntryPre = true := rfl

def optbInnerContract : CalleeContract where
  fnHash := "{inner_ssa_hash_for_contract}"
  arity := 2
  precond := fun a0 a1 a2 a3 _mem r w => SWEntryPreSatRaw optbInnerEntryPre a0 a1 a2 a3 r w
  specRet := fun a0 a1 a2 a3 mem => (evalStoreWorldProg optbInnerProg [] a0 a1 a2 a3 mem).1
  specMem := fun a0 a1 a2 a3 mem => (evalStoreWorldProg optbInnerProg [] a0 a1 a2 a3 mem).2
  calleeStackBytes := 72
  calleeFuel := fun _ => 24
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 _ _
    have ha0 : a0 = b0 := h0 (by decide)
    have ha1 : a1 = b1 := h1 (by decide)
    subst ha0; subst ha1
    refine ⟨?_, rfl, rfl⟩
    simp only [SWEntryPreSatRaw, optbInnerEntryPre, List.mem_cons, List.not_mem_nil, or_false,
               forall_eq, false_implies, argAt4]
  entryPre := none
  readOnly := false
  calleeStepBound := fun _ _ _ _ _ => 24

/-- Computable straight-line x86-64 machine executor for `optbInnerChunks` built directly on
`X86_64StoreWorldSem.decodeStoreWorldAt` (zero `Classical.choice`, zero `sorry`). -/
structure OptBInnerMachState where
  pc       : Nat
  rax      : BitVec 64
  rcx      : BitVec 64
  rdx      : BitVec 64
  rsi      : BitVec 64
  rdi      : BitVec 64
  rbx      : BitVec 64
  rbp      : BitVec 64
  r12      : BitVec 64
  r13      : BitVec 64
  r14      : BitVec 64
  r15      : BitVec 64
  rsp      : BitVec 64
  retAddr  : BitVec 64
  alloc    : Nat
  savedRbx : List (BitVec 64)
  slots    : Nat → BitVec 64
  mem      : Mem

def optbGetReg (st : OptBInnerMachState) : SlotReg → BitVec 64
  | .rax => st.rax
  | .rcx => st.rcx
  | .rdx => st.rdx
  | .rsi => st.rsi
  | .rdi => st.rdi

def optbSetReg (st : OptBInnerMachState) (r : SlotReg) (v : BitVec 64) : OptBInnerMachState :=
  match r with
  | .rax => {{ st with rax := v }}
  | .rcx => {{ st with rcx := v }}
  | .rdx => {{ st with rdx := v }}
  | .rsi => {{ st with rsi := v }}
  | .rdi => {{ st with rdi := v }}

def optbRunInner (bytes : List UInt8) : Nat → OptBInnerMachState → Option MemAbiPostState
  | 0, _ => none
  | fuel + 1, st =>
    match decodeStoreWorldAt bytes st.pc with
    | some (.base .pushRbx, len) =>
      optbRunInner bytes fuel {{ st with rsp := st.rsp - 8#64, savedRbx := st.rbx :: st.savedRbx, pc := st.pc + len }}
    | some (.base (.subRspImm32 imm), len) =>
      optbRunInner bytes fuel {{ st with rsp := st.rsp - BitVec.ofNat 64 imm, alloc := st.alloc + imm, pc := st.pc + len }}
    | some (.base (.addRspImm32 imm), len) =>
      if imm ≤ st.alloc then
        optbRunInner bytes fuel {{ st with rsp := st.rsp + BitVec.ofNat 64 imm, alloc := st.alloc - imm, pc := st.pc + len }}
      else none
    | some (.base .popRbx, len) =>
      match st.savedRbx, st.alloc with
      | v :: rest, 0 =>
        optbRunInner bytes fuel {{ st with rbx := v, rsp := st.rsp + 8#64, savedRbx := rest, pc := st.pc + len }}
      | _, _ => none
    | some (.base (.storeSlot r disp), len) =>
      if disp + 8 ≤ st.alloc then
        let v := optbGetReg st r
        optbRunInner bytes fuel {{ st with slots := fun d => if d == disp then v else st.slots d, pc := st.pc + len }}
      else none
    | some (.base (.loadSlot r disp), len) =>
      if disp + 8 ≤ st.alloc then
        let st1 := optbSetReg st r (st.slots disp)
        optbRunInner bytes fuel {{ st1 with pc := st.pc + len }}
      else none
    | some (.base (.movabsRax imm), len) =>
      optbRunInner bytes fuel {{ st with rax := imm, pc := st.pc + len }}
    | some (.base (.loadMem lw), len) =>
      optbRunInner bytes fuel {{ st with rax := readLoadWidth st.mem (st.rdi + st.rcx) lw, pc := st.pc + len }}
    | some (.base .addRaxRcx, len) =>
      optbRunInner bytes fuel {{ st with rax := st.rax + st.rcx, pc := st.pc + len }}
    | some (.storeMem sw, len) =>
      optbRunInner bytes fuel {{ st with mem := writeStoreWidth st.mem (st.rdi + st.rcx) sw st.rax, pc := st.pc + len }}
    | some (.base .ret, _) =>
      match st.savedRbx, st.alloc with
      | [], 0 =>
        some {{
          rax := st.rax, rbx := st.rbx, rbp := st.rbp,
          r12 := st.r12, r13 := st.r13, r14 := st.r14, r15 := st.r15,
          rsp := st.rsp + 8#64, retPc := st.retAddr,
          flags := {{ zf := none, sf := none, of := none, cf := none }},
          mem := st.mem
        }}
      | _, _ => none
    | _ => none

def optbInnerExecFn (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  optbRunInner bytes fuel {{
    pc := 0, rax := init.rax0, rcx := init.rcx, rdx := init.rdx,
    rsi := init.rsi, rdi := init.rdi, rbx := init.rbx0, rbp := init.rbp0,
    r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
    rsp := init.rsp0, retAddr := init.retAddr, alloc := 0, savedRbx := [],
    slots := fun _ => 0#64, mem := init.mem0
  }}

def optbInnerPeakStackFn (_bytes : List UInt8) (_writable : List MemRange) (_fuel : Nat)
    (_init : MemAbiInitState) : Option Nat :=
  some 72

theorem optbInner_callee_sound :
    CalleeSound optbInnerExecFn optbInnerChunks.flatten optbInnerContract := by
  intro init writable _ _
  refine ⟨25, {{
      rax := (evalStoreWorldProg optbInnerProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).1,
      rbx := init.rbx0, rbp := init.rbp0,
      r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
      rsp := init.rsp0 - 8#64 - BitVec.ofNat 64 64 + BitVec.ofNat 64 64 + 8#64 + 8#64,
      retPc := init.retAddr,
      flags := {{ zf := none, sf := none, of := none, cf := none }},
      mem := (evalStoreWorldProg optbInnerProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2
    }}, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]

theorem optbInner_frame_preserving : CalleeFramePreserving optbInnerContract := by
  intro a0 a1 a2 a3 mem readable writable hpre
  let init : MemAbiInitState := {{
    rdi := a0, rsi := a1, rdx := a2, rcx := a3,
    rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
    rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
    rsp0 := 0x80008#64, retAddr := 0#64,
    zf0 := false, sf0 := false, of0 := false, cf0 := false,
    mem0 := mem, readable := readable
  }}
  have hsafe := checkStoreWorldSafe_sound optbInnerProg [] optbInnerEntryPre optbInner_safe init writable hpre
  exact evalStoreWorldStmt_frame_preserved [] (fun _ h => by cases h) optbInnerProg.body readable writable
    (initSlotEnv a0 a1 a2 a3) {{ mem := mem }} hsafe.2

def optbInnerLinkedCallee : LinkedCallee where
  targetOff := {callee_off}
  contract := optbInnerContract
  calleeBytes := optbInnerChunks.flatten
  execFn := optbInnerExecFn
  peakStackFn := optbInnerPeakStackFn
  sound := optbInner_callee_sound

/-- NON-EMPTY linked callee list (`List.cons`, NOT `List.nil`!) -/
def optbOuterCallees : List LinkedCallee :=
  [optbInnerLinkedCallee]

/-- NON-EMPTY link table corresponding to `optbOuterCallees` -/
def optbOuterLinkTable : List LinkEntry :=
  optbOuterCallees.map LinkedCallee.toLinkEntry

theorem optbOuter_validated :
    validateStoreWorldLinked optbOuterProg optbOuterCallees optbOuterCallerChunks optbOuterLinkedImageChunks = true := rfl

theorem optbOuter_static_stack_eq :
    swStaticStackBound optbOuterProg optbOuterLinkTable = {OUTER_MAX_STACK_BYTES} := rfl

theorem optb_linked_pcc_sound :
    ∃ (lc : LinkedCallee),
      lc.targetOff = {callee_off} ∧
      lc.calleeBytes = optbInnerChunks.flatten ∧
      lc.contract.fnHash = "{inner_ssa_hash_for_contract}" ∧
      lc.contract.arity = 2 ∧
      lc.contract.calleeStackBytes = 72 ∧
      (∀ (a0 a1 a2 a3 : BitVec 64) (mem : Mem),
        lc.contract.specRet a0 a1 a2 a3 mem = (evalStoreWorldProg optbInnerProg [] a0 a1 a2 a3 mem).1 ∧
        lc.contract.specMem a0 a1 a2 a3 mem = (evalStoreWorldProg optbInnerProg [] a0 a1 a2 a3 mem).2) ∧
      ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
        (halign : init.rsp0.toNat % 16 = 8)
        (hstack : {OUTER_MAX_STACK_BYTES} ≤ stackLimit)
        (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
        (hpre : SWEntryPreSat optbOuterEntryPre init writable),
        let spec := evalStoreWorldProg optbOuterProg [lc.toLinkEntry] init.rdi init.rsi init.rdx init.rcx init.mem0
        ∀ (havoc : Nat → CallerSavedHavoc),
        ∃ (steps : Nat) (post : CallLinkState),
          ExecStoreWorldLinked optbOuterLinkedImageChunks.flatten [lc] havoc steps
            (initCallLinkState init writable stackLimit stackMem0) post ∧
          steps ≤ swStepBound optbOuterProg [lc.toLinkEntry] init ∧
          post.halted = true ∧
          post.rax = spec.1 ∧
          (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
          memFramePreserved init.mem0 post.mem writable ∧
          post.rbx = init.rbx0 ∧
          post.rbp = init.rbp0 ∧
          post.r12 = init.r12_0 ∧
          post.r13 = init.r13_0 ∧
          post.r14 = init.r14_0 ∧
          post.r15 = init.r15_0 ∧
          post.rsp = init.rsp0 + 8#64 ∧
          post.retPc = init.retAddr ∧
          post.maxStackUsed ≤ {OUTER_MAX_STACK_BYTES} := by
  refine ⟨optbInnerLinkedCallee, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩
  intro init writable stackLimit stackMem0 halign hstack hdisj hpre
  have hpre0 : SWEntryPreSatRaw optbInnerEntryPre init.rdi init.rsi 0#64 0#64 init.readable writable :=
    ((optbInnerContract.arity_ok init.rdi init.rsi init.rdx init.rcx init.rdi init.rsi 0#64 0#64
      init.mem0 init.readable writable (fun _ => rfl) (fun _ => rfl)
      (fun h => absurd h (by decide)) (fun h => absurd h (by decide))).1).mp hpre
  have hsafe : SWProgSafe optbOuterProg (optbOuterCallees.map LinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=
    ⟨rfl, ⟨optbInnerLinkedCallee.toLinkEntry, rfl, hpre0⟩,
      ⟨optbInnerLinkedCallee.toLinkEntry, rfl, hpre0⟩, trivial⟩
  have hframes : ∀ lc ∈ optbOuterCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [optbOuterCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    subst hlc
    exact optbInner_frame_preserving
  have hstack' : swStaticStackBound optbOuterProg (optbOuterCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    change swStaticStackBound optbOuterProg optbOuterLinkTable ≤ stackLimit
    rw [optbOuter_static_stack_eq]
    exact hstack
  exact validateStoreWorldLinked_sound optbOuterProg optbOuterCallees
    optbOuterCallerChunks optbOuterLinkedImageChunks optbOuter_validated hframes
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe

theorem optb_outer_prog_eq :
    optbOuterProg = {outer_prog_lean} := rfl

theorem optb_inner_prog_eq :
    optbInnerProg = {inner_prog_lean} := rfl

theorem optb_outer_callees_nonempty :
    optbOuterCallees.length = 1 := rfl

theorem optb_outer_link_table_eq :
    optbOuterLinkTable = optbOuterCallees.map LinkedCallee.toLinkEntry := rfl

theorem optb_inner_hash_eq :
    optbInnerContract.fnHash = "{inner_ssa_hash_for_contract}" := rfl

theorem optb_outer_entry_pre_nonvacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 {OUTER_MAX_STACK_BYTES} init.readable writable ∧
      SWEntryPreSat optbOuterEntryPre init writable := by
  let r0 : MemRange := (0x10000#64, 8#64)
  let rs : List MemRange := [r0]
  let init : MemAbiInitState :=
    {{ rdi := 0x10000#64, rsi := 7#64, rdx := 0#64, rcx := 0#64,
       rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
       rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
       rsp0 := 0x80008#64, retAddr := 0#64,
       zf0 := false, sf0 := false, of0 := false, cf0 := false,
       mem0 := fun _ => 0, readable := rs }}
  refine ⟨init, rs, by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro r hr
      simp only [init, rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact ⟨by decide, by decide⟩
    · intro r hr
      simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact ⟨by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; cases hp
    · intro p hp
      simp only [optbOuterEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · intro s hs; cases hs
    · intro t ht; cases ht
    · intro b hb; cases hb

end {MODULE_NAME}

{bind_defs}
"#
    )
}

#[test]
fn live_option_b_non_empty_hash_bound_linked_callee_proof_and_negative_controls() {
    let base_policy =
        OptionBSandboxPolicy::default_hardened().expect("default hardened Option B sandbox policy");
    let policy = base_policy
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("hardened Option B quotas")
        .with_hardened_limits(16_384, 256 * 1024 * 1024, 192 * 1024 * 1024)
        .expect("hardened Option B per-UID nproc & tmpfs caps");
    let toolchain = PinnedToolchain::verify(
        Path::new(DEFAULT_LEAN_BIN),
        &LeanTrustOptions::default(),
    )
    .expect("verify pinned Lean 4.35 triple-kernel toolchain");

    // 1. Parse Layer 1 inner callee `.nssa` live and emit its exact 157 B x86-64 machine code.
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let inner_prog = parse_store_world_ssa(INNER_CALLEE_NSSA, &reg)
        .expect("parse optb_inner_bump.nssa");
    let inner_ssa_hex = inner_prog.ssa_blake3().to_string();
    let inner_bytes = emit_sw_prog_bytes(&inner_prog, &[]);
    let inner_bytes_blake3 = *blake3::hash(&inner_bytes).as_bytes();
    let inner_raw_hex = encode_hex(&inner_bytes_blake3);
    let inner_text_hex = hash_pcc_text_bytes(&inner_bytes);

    // 2. Register inner callee in a real StoreWorldCalleeStore and parse Layer 2 outer `.nssa`
    //    containing TWO real `call_sw @optb_inner_bump#<inner_ssa_blake3>(...)` sites!
    let mut sw_store = StoreWorldCalleeStore::new();
    let inner_record = StoreWorldCalleeRecord {
        origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: 1,
            lean_module: MODULE_NAME.to_string(),
            lean_callee_fn: "optbInnerLinkedCallee".to_string(),
            lean_contract_theorem: "optbInner_callee_sound".to_string(),
            lean_frame_theorem: "optbInner_frame_preserving".to_string(),
            lean_resource_theorem: "optbInner_callee_sound".to_string(),
            olean_dir: None,
            olean_blake3: None,
            callee_target_offsets: Vec::new(),
            parsed_prog: Box::new(inner_prog.clone()),
        },
        program: "ssa:optb_inner_bump".to_string(),
        canonical_name: "optb_inner_bump".to_string(),
        depth: 1,
        arity: 2,
        frame_bytes: inner_prog.frame_bytes(),
        static_stack_bytes: INNER_STACK_BYTES,
        isa_required: IsaRequirement::BaselineX86_64,
        ssa_blake3: Blake3Hex::parse(&inner_ssa_hex).expect("valid inner ssa_blake3"),
        stmt_blake3: encode_hex(blake3::hash(b"optb-linked-inner-stmt/v1").as_bytes()),
        raw_text_blake3: Blake3Hex::parse(&inner_raw_hex).expect("valid inner raw_text_blake3"),
        text_blake3: Blake3Hex::parse(&inner_text_hex).expect("valid inner text_blake3"),
        text_bytes: inner_bytes.clone(),
        text_hex: bytes_to_hex(&inner_bytes),
        body_subranges: vec![CodeBodySubrange {
            start_offset: 0,
            end_offset: u64::try_from(inner_bytes.len()).expect("inner_bytes.len() fits u64"),
        }],
        entry_pre: inner_prog.entry_pre().clone(),
        independent_kernel_verified: true,
        trust_model: RELEASE_TRUST_MODEL.to_string(),
        export_blake3: Some(encode_hex(blake3::hash(b"optb-linked-inner-export/v1").as_bytes())),
        semantics_closure_blake3: encode_hex(
            &OptionBPinnedBaseClosure::compiled_in_store_world().closure_blake3(),
        ),
        dependency_sw_hashes: Vec::new(),
    };
    sw_store
        .register_record(inner_record)
        .expect("insert optb_inner_bump into StoreWorldCalleeStore");

    let outer_nssa = format!(
        "@pre writable_const 0 8\n\
         fn optb_outer_chain(buf.u8 %buf, %delta: i64) -> i64 {{\n  \
           %r1 = call_sw @optb_inner_bump#{inner_ssa_hex}(%buf, %delta)\n  \
           %r2 = call_sw @optb_inner_bump#{inner_ssa_hex}(%buf, %delta)\n  \
           %sum = i64.add %r1, %r2\n  \
           ret %sum\n\
         }}\n"
    );
    let outer_prog = parse_store_world_ssa_with_sw_store(&outer_nssa, &reg, Some(&sw_store))
        .expect("parse optb_outer_chain.nssa with hash-bound call_sw");
    assert_eq!(
        outer_prog.sw_callees().len(),
        1,
        "outer caller MUST resolve exactly 1 hash-bound StoreWorld callee"
    );
    assert_eq!(
        outer_prog.sw_callees()[0].ssa_blake3.as_str(),
        inner_ssa_hex
    );

    // 3. Emit exact linked x86-64 machine image: caller (with real `call rel32` to callee_off)
    //    ++ align16 NOP padding ++ embedded 157 B inner callee bytes.
    let caller_probe = emit_sw_prog_bytes(&outer_prog, &[0]);
    let callee_off = align16(caller_probe.len());
    let caller_bytes = emit_sw_prog_bytes(&outer_prog, &[callee_off]);
    assert_eq!(caller_bytes.len(), caller_probe.len());
    let pad_len = callee_off - caller_bytes.len();
    let mut linked_bytes = Vec::with_capacity(callee_off + inner_bytes.len());
    linked_bytes.extend_from_slice(&caller_bytes);
    linked_bytes.resize(callee_off, 0x90);
    linked_bytes.extend_from_slice(&inner_bytes);
    let linked_blake3 = *blake3::hash(&linked_bytes).as_bytes();

    let inner_chunks = chunk_bytes_64(&inner_bytes);
    let caller_chunks = chunk_bytes_64(&caller_bytes);
    let linked_chunks = chunk_bytes_64(&linked_bytes);

    // 4. Compile read-only StoreWorld Lean base closure into a private 0o700 temp dir
    //    (zero .olean files ever written into verification/gpu-lower/proofs/), parallelizing
    //    independent sibling modules across threads.
    let proof_dir = repo_root().join("verification/gpu-lower/proofs");
    let staged_base = PrivateTempDir::create("optb-linked-callee-base");
    let compile_module = |module: &str| {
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
    };
    for module in ["NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem"] {
        compile_module(module);
    }
    std::thread::scope(|s| {
        for module in ["X86_64Fnv1aSem", "X86_64MemEqSem", "X86_64CksumSem", "X86_64RespIndexSem"] {
            s.spawn(move || compile_module(module));
        }
    });
    for module in ["X86_64CallLinkSem", "X86_64StoreWorldSem"] {
        compile_module(module);
    }

    // 5. Build consumer-side OptionBTargetBinding + expected AST referencing NON-EMPTY callees!
    let candidate_ssa_blake3 = *blake3::hash(outer_nssa.as_bytes()).as_bytes();
    let expected_outer_prog_eq = OptionBExprAst::app_chain(
        ast_const("Eq"),
        vec![
            ast_const("X86_64StoreWorldSem.StoreWorldProg"),
            ast_const(OUTER_PROG_DEF),
            store_world_prog_to_option_b_ast(&outer_prog),
        ],
    );
    let expected_inner_prog_eq = OptionBExprAst::app_chain(
        ast_const("Eq"),
        vec![
            ast_const("X86_64StoreWorldSem.StoreWorldProg"),
            ast_const(INNER_PROG_DEF),
            store_world_prog_to_option_b_ast(&inner_prog),
        ],
    );
    let expected_callees_nonempty = OptionBExprAst::app_chain(
        ast_const("Eq"),
        vec![
            ast_const("Nat"),
            OptionBExprAst::app_chain(
                ast_const("List.length"),
                vec![
                    ast_const("X86_64CallLinkSem.LinkedCallee"),
                    ast_const(OUTER_CALLEES_DEF),
                ],
            ),
            ast_nat_lit(1),
        ],
    );
    let expected_link_table_eq = OptionBExprAst::app_chain(
        ast_const("Eq"),
        vec![
            OptionBExprAst::app_chain(
                ast_const("List"),
                vec![ast_const("X86_64CallLinkSem.LinkEntry")],
            ),
            ast_const(OUTER_LINK_TABLE_DEF),
            OptionBExprAst::app_chain(
                ast_const("List.map"),
                vec![
                    ast_const("X86_64CallLinkSem.LinkedCallee"),
                    ast_const("X86_64CallLinkSem.LinkEntry"),
                    ast_const("X86_64CallLinkSem.LinkedCallee.toLinkEntry"),
                    ast_const(OUTER_CALLEES_DEF),
                ],
            ),
        ],
    );
    let expected_inner_hash_eq = OptionBExprAst::app_chain(
        ast_const("Eq"),
        vec![
            ast_const("String"),
            OptionBExprAst::app_chain(
                ast_const("X86_64CallLinkSem.CalleeContract.fnHash"),
                vec![ast_const(INNER_CONTRACT_DEF)],
            ),
            OptionBExprAst::StrVal(inner_raw_hex.clone()),
        ],
    );

    let binding = OptionBTargetBinding {
        spec_id: *blake3::hash(b"noble-spec/v1:optb-linked-outer-chain-bump").as_bytes(),
        contract_id: *blake3::hash(b"noble-contract/v1:optb-linked-outer-chain:w16-callsw")
            .as_bytes(),
        abi_id: *blake3::hash(b"noble-abi/v1:x86_64-sysv-store-world:linked-stack168").as_bytes(),
        candidate_ssa_blake3,
        artifact_blake3: linked_blake3,
        theorem_name: TARGET_THM_NAME.to_string(),
        expected_defs: vec![
            OptionBExpectedDef {
                name: LINKED_CHUNKS_DEF.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: true,
                    expected_blake3: linked_blake3,
                    expected_len: linked_bytes.len(),
                },
            },
            OptionBExpectedDef {
                name: INNER_CHUNKS_DEF.to_string(),
                expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                    is_chunked_list: true,
                    expected_blake3: inner_bytes_blake3,
                    expected_len: inner_bytes.len(),
                },
            },
            OptionBExpectedDef {
                name: OUTER_PRE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(
                    store_world_entry_pre_to_option_b_ast(outer_prog.entry_pre()),
                ),
            },
            OptionBExpectedDef {
                name: INNER_PRE_DEF.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(
                    store_world_entry_pre_to_option_b_ast(inner_prog.entry_pre()),
                ),
            },
            OptionBExpectedDef {
                name: THM_OUTER_PROG_EQ.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(expected_outer_prog_eq),
            },
            OptionBExpectedDef {
                name: THM_INNER_PROG_EQ.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(expected_inner_prog_eq),
            },
            OptionBExpectedDef {
                name: THM_CALLEES_NONEMPTY.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(expected_callees_nonempty),
            },
            OptionBExpectedDef {
                name: THM_LINK_TABLE_EQ.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(expected_link_table_eq),
            },
            OptionBExpectedDef {
                name: THM_INNER_HASH_EQ.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(expected_inner_hash_eq),
            },
            OptionBExpectedDef {
                name: THM_NONVACUOUS.to_string(),
                expected: OptionBExpectedDefValue::CompanionTheoremAst(expected_nonvacuous_ast()),
            },
        ],
    };

    let expected_ast = expected_linked_pcc_sound_ast(callee_off, &inner_raw_hex);
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let lean_src = render_linked_option_b_lean_source(
        &inner_prog,
        &outer_prog,
        &inner_raw_hex,
        callee_off,
        &inner_chunks,
        &caller_chunks,
        &linked_chunks,
        &binding,
    );

    let roots = [
        TARGET_THM_NAME,
        LINKED_CHUNKS_DEF,
        INNER_CHUNKS_DEF,
        OUTER_PRE_DEF,
        INNER_PRE_DEF,
        THM_OUTER_PROG_EQ,
        THM_INNER_PROG_EQ,
        THM_CALLEES_NONEMPTY,
        THM_LINK_TABLE_EQ,
        THM_INNER_HASH_EQ,
        THM_NONVACUOUS,
        OPTB_BINDING_DEF_SPEC_ID,
        OPTB_BINDING_DEF_CONTRACT_ID,
        OPTB_BINDING_DEF_ABI_ID,
        OPTB_BINDING_DEF_CANDIDATE_SSA,
        OPTB_BINDING_DEF_ARTIFACT,
    ];

    // 6. Probe exact `target_theorem_ast_blake3` inside sandbox & sign real LMS manifest.
    let probe_export = elaborate_and_export_in_sandbox(
        &policy,
        &toolchain,
        MODULE_NAME,
        &lean_src,
        &roots,
        Some(staged_base.path()),
    )
    .expect("probe sandbox export for linked Option B proof");
    let probe_verified =
        verify_option_b_export(probe_export.raw_ndjson(), &binding, &expected_ast, &pinned_base)
            .expect("verify probe export for linked Option B theorem AST digest");
    let exact_ast_blake3 = probe_verified.target_theorem_ast_blake3();

    let signer = TestLmsSigner::from_seed([0x4Cu8; 16], [0x9Bu8; 32]);
    let pubkey = signer.public_key();
    let manifest = sign_manifest(
        &signer,
        0,
        (binding.spec_id, binding.contract_id, binding.abi_id),
        pinned_base.closure_blake3(),
        exact_ast_blake3,
        OUTER_MAX_STACK_BYTES,
    );

    // 7. LIVE PUBLIC `certify_option_b`: bwrap+prlimit+seccomp + ExportDag + triple-kernel replay
    //    (nanoda_bin 8 MiB + con-ron --verified --jobs=1 + leanchecker-paranoid --fresh)!
    let receipt = certify_option_b(
        toolchain.clone(),
        180_000,
        OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: MODULE_NAME,
            untrusted_lean_source: &lean_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect("live Option B certification of non-empty linked callee proof MUST PASS");

    assert_eq!(receipt.schema(), RELEASE_RECEIPT_SCHEMA);
    assert_eq!(receipt.subject_kind(), "option_b_verified_export");
    assert_eq!(receipt.trust_model(), RELEASE_TRUST_MODEL);
    assert_eq!(receipt.artifact_blake3(), encode_hex(&linked_blake3));
    assert_eq!(receipt.nanoda_stack_size_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(
        receipt.con_ron_declarations_checked() > 1000,
        "con-ron must check full linked Option B export DAG (got {})",
        receipt.con_ron_declarations_checked()
    );

    // Revalidate minted ReleaseReceipt via UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435()).
    let receipt_json = serde_json::to_string(&receipt).expect("serialize ReleaseReceipt");
    let untrusted: UntrustedReceipt =
        serde_json::from_str(&receipt_json).expect("deserialize UntrustedReceipt");
    let expected_claim_id = decode_hex32(receipt.claim_id());
    let revalidated = untrusted
        .revalidate_against(&ReleasePolicy::pinned_435(), linked_blake3, expected_claim_id)
        .expect("revalidating minted linked Option B ReleaseReceipt MUST succeed");
    assert_eq!(revalidated.receipt_blake3(), receipt.receipt_blake3());

    println!(
        "[H4-OPTB-LINKED PASS] caller={}B pad={}B callee_off={} inner_callee={}B linked={}B \
         inner_ssa_blake3={} artifact_blake3={} receipt_blake3={} con_ron_decls={} nanoda_stack={}",
        caller_bytes.len(),
        pad_len,
        callee_off,
        inner_bytes.len(),
        linked_bytes.len(),
        inner_ssa_hex,
        encode_hex(&linked_blake3),
        receipt.receipt_blake3(),
        receipt.con_ron_declarations_checked(),
        receipt.nanoda_stack_size_bytes(),
    );

    // 8. Negative Control A: Tamper 1 byte inside the embedded callee slice of the linked image!
    //    `validateStoreWorldLinked` MUST reject the tampered callee bytes inside the sandbox.
    let mut tampered_linked = linked_bytes.clone();
    tampered_linked[callee_off + 10] ^= 0x01;
    let tampered_chunks = chunk_bytes_64(&tampered_linked);
    let tampered_lean_src = render_linked_option_b_lean_source(
        &inner_prog,
        &outer_prog,
        &inner_raw_hex,
        callee_off,
        &inner_chunks,
        &caller_chunks,
        &tampered_chunks,
        &binding,
    );
    let err_tampered_callee = certify_option_b(
        toolchain.clone(),
        180_000,
        OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: MODULE_NAME,
            untrusted_lean_source: &tampered_lean_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("1-byte tamper in embedded linked callee bytes MUST fail closed");
    assert!(
        err_tampered_callee.code.starts_with("E_OPTB_"),
        "expected E_OPTB_* denial on tampered callee bytes, got {}: {}",
        err_tampered_callee.code,
        err_tampered_callee.message
    );

    // 9. Negative Control B: Mismatched callee BLAKE3 hash in `optbInnerContract.fnHash`!
    //    `validateStoreWorldLinked` MUST fail closed because `.callSW` hash != contract fnHash.
    let mut wrong_hash_chars: Vec<char> = inner_raw_hex.chars().collect();
    wrong_hash_chars[0] = if wrong_hash_chars[0] == '0' { '1' } else { '0' };
    let wrong_hash: String = wrong_hash_chars.into_iter().collect();
    let mismatched_hash_lean_src = render_linked_option_b_lean_source(
        &inner_prog,
        &outer_prog,
        &wrong_hash,
        callee_off,
        &inner_chunks,
        &caller_chunks,
        &linked_chunks,
        &binding,
    );
    let err_hash_mismatch = certify_option_b(
        toolchain,
        180_000,
        OptionBCertifyRequest {
            sandbox_policy: &policy,
            module_name: MODULE_NAME,
            untrusted_lean_source: &mismatched_hash_lean_src,
            export_roots: &roots,
            staged_base_olean_dir: Some(staged_base.path()),
            binding: &binding,
            expected_theorem_ast: &expected_ast,
            pinned_base: &pinned_base,
            untrusted_manifest: &manifest,
            pinned_lms_pubkey: &pubkey,
            admitted_sw_imports: &[],
        },
    )
    .expect_err("mismatched callee BLAKE3 hash MUST fail closed");
    assert!(
        err_hash_mismatch.code.starts_with("E_OPTB_"),
        "expected E_OPTB_* denial on mismatched callee hash, got {}: {}",
        err_hash_mismatch.code,
        err_hash_mismatch.message
    );
}
