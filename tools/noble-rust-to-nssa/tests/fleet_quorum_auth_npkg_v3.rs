#![forbid(unsafe_code)]
//! End-to-End `.npkg` v3 Fleet Security TCB Test Suite for `aspen_quorum_auth`
//! (iPhone Secure Enclave + 2-of-4 Hardware-Rooted Threshold Quorum & Lease Non-Escalation Kernel).
//!
//! Pipeline verified end-to-end:
//!   `kernels/fleet/aspen_quorum_auth.nssa`
//!   -> `noble-lower` (`compile_store_world_ssa_regalloc` x86_64 + `lower_nssa_to_aarch64` aarch64)
//!   -> Fat multi-ISA (`x86_64` + `aarch64`) `.npkg` v3 (`NPKG\x03\x00\x00\x00`, `NFAT`, `NPTB`)
//!      with per-(ISA, symbol) embedded `NLD1` proof deltas and SP 800-208 production LMS signature
//!   -> `#![no_std]` `NoStdLeanKernel` CIC replay via `verify_npkg_v3_with_lms_bound`
//!   -> Container security negative controls (tampered x86_64/aarch64 code, tampered NLD1,
//!      dev CI LMS key firewall, missing NLD1, forged theorem root, unbound replay, `.unpkg`)
//!   -> Exhaustive 4-way differential parity across all policy vectors & randomized fuzz corpus:
//!      Reference Rust Oracle == `eval_store_world_ssa` == `eval_a64_insts` (verified AArch64 slice)
//!      == Live `x86_64` native execution (verified x86_64 slice on `PROT_NONE`-guarded RX/RW pages
//!      with callee-saved register & stack-pointer preservation + read-only `%req` immutability).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_lower::aarch64_lower::{eval_a64_insts, lower_nssa_to_aarch64, A64EvalState};
use noble_lower::aarch64_typed::decode_stream;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pack::elf::ElfKind;
use noble_pack::format::{
    hex_encode, FatPackInputs, FatSliceInput, NpkgMetadataSymbol, AUTHENTICATED_BYTES_TIER,
};
use noble_pack::isa::{IsaProfile, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64};
use noble_pack::unpkg::{pack_fat_unpkg, UNPKG_MAGIC};
use noble_pack::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, parse_store_world_ssa, StoreWorldSsaProgram,
};
use noble_verify_core::npkg_core::{
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1, E_NPKG_V3_PROOF_TAMPERED, E_NPKG_V3_REPLAY_FAILED,
    E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};
use noble_verify_core::{
    checkpoint_base_env,
    BaseCheckpointRoots,
    BaseEnvCheckpoint,
    KernelCheckLimits,
    NpkgCoreIsaProfile,
    OptionBNoStdExprAst,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_witness_check::npkg_v3::{
    verify_npkg_v3_with_lms, verify_npkg_v3_with_lms_bound, NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
    NPKG_REPLAYED_UNBOUND_STATUS,
};
use serde_json::json;

const NSSA_REL_PATH: &str = "kernels/fleet/aspen_quorum_auth.nssa";
const SYMBOL_NAME: &str = "aspen_quorum_auth";
const TARGET_ROOT_X86: &str = "FleetSecurityTcb.aspen_quorum_auth_x86_64_spec_verified";
const TARGET_ROOT_A64: &str = "FleetSecurityTcb.aspen_quorum_auth_aarch64_spec_verified";

const REQ_LEN_BYTES: usize = 128;
const AUDIT_LEN_BYTES: usize = 32;
const MAX_TTL_DAY_SECS: u64 = 86_400;

const SHARD_IPHONE_SE: u32 = 0;
const SHARD_MACPRO_SE: u32 = 1;
const SHARD_YUBIKEY_FIDO2: u32 = 2;
const SHARD_OFFLINE_METAL: u32 = 3;

const TIER_CONTINUITY: u64 = 0;
const TIER_LEASE_APPROVAL: u64 = 1;
const TIER_ROOT_CRITICAL: u64 = 2;

const DECISION_ALLOW: i64 = 0;
const E_BAD_LEN: i64 = -1;
const E_BAD_TIER: i64 = -2;
const E_EXPIRED_OR_TTL_OVERFLOW: i64 = -3;
const E_TTL_ESCALATION: i64 = -4;
const E_REPLAY_NONCE: i64 = -5;
const E_HOST_MISMATCH: i64 = -6;
const E_BAD_SIG_COUNT: i64 = -7;
const E_UNVERIFIED_SIG: i64 = -8;
const E_UNKNOWN_SHARD: i64 = -9;
const E_DUPLICATE_SHARD: i64 = -10;
const E_IPHONE_SE_REQUIRED: i64 = -11;
const E_APPROVER_NOT_AUTHORIZED: i64 = -12;
const E_QUORUM_NOT_MET: i64 = -13;
const E_NONZERO_RESERVED: i64 = -14;

const LMS_MAX_LEAVES: u32 = 32;
const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

const A64_RET_ADDR: u64 = 0xDEAD_BEEF_CAFE_2000;
const A64_INIT_SP: u64 = 0x0000_7FFF_F000_4000;
const SIM_REQ_ADDR: u64 = 0x0000_0000_0010_0000;
const SIM_AUDIT_ADDR: u64 = 0x0000_0000_0020_0000;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "noble-quorum-auth-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical repo root")
}

fn find_c_compiler() -> String {
    for env_key in ["NOBLE_CLANG", "CC"] {
        if let Ok(val) = std::env::var(env_key) {
            let trimmed = val.trim();
            if !trimmed.is_empty() && Path::new(trimmed).exists() {
                return trimmed.to_string();
            }
        }
    }
    for cand in ["clang", "cc", "gcc"] {
        if Command::new(cand).arg("--version").output().is_ok() {
            return cand.to_string();
        }
    }
    "cc".to_string()
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
}

// ============================================================================
// Self-contained SP 800-208 H5 (`LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8`) Signer
// ============================================================================

struct TestLmsH5 {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsH5 {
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
            let mut kc = [0u8; 22 + LMOTS_P * 32];
            kc[0..16].copy_from_slice(&tree_i);
            kc[16..20].copy_from_slice(&q_be);
            kc[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0u8..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let k_pub = shake256_32(&kc);
            let mut leaf_in = [0u8; 54];
            let r = 32 + q;
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&r.to_be_bytes());
            leaf_in[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_in[22..54].copy_from_slice(&k_pub);
            nodes[r as usize] = shake256_32(&leaf_in);
        }
        for r in (1..32).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            buf[20..22].copy_from_slice(&LMS_D_INTR);
            buf[22..54].copy_from_slice(&nodes[2 * r]);
            buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&buf);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn fleet_production_key() -> Self {
        Self::from_seed([0xA5; 16], [0x3C; 32])
    }

    fn dev_ci_default() -> Self {
        let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        Self::from_seed(tree_i, seed)
    }

    fn public_key_bytes(&self) -> [u8; 56] {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        raw
    }

    fn public_key(&self) -> LmsPublicKey {
        LmsPublicKey::from_bytes(&self.public_key_bytes()).expect("valid LMS public key")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum += 255 - u16::from(b);
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut r = (32 + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&self.nodes[r ^ 1]);
            r >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS sig")
    }
}

// ============================================================================
// NLD1 Proof Delta + Fat Multi-ISA (x86_64 + aarch64) `.npkg` v3 Builder
// ============================================================================

fn minimal_base_ndjson() -> &'static str {
    concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"FleetQuorumBaseId\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"bvar\":0}\n",
        "{\"ie\":2,\"bvar\":1}\n",
        "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":3,\"type\":1}}\n",
        "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":2,\"type\":0}}\n",
        "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":1}}\n",
        "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":2,\"type\":0}}\n",
        "{\"thm\":{\"levelParams\":[],\"name\":1,\"type\":4,\"value\":6}}\n"
    )
}

fn expected_quorum_cert_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::ForallE {
        ty: Box::new(OptionBNoStdExprAst::Sort(0)),
        body: Box::new(OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::BVar(0)),
            body: Box::new(OptionBNoStdExprAst::BVar(1)),
        }),
    }
}

fn build_base_and_nld1_deltas(
    theorem_names: &[&str],
) -> (BaseEnvCheckpoint, Vec<(String, Vec<u8>)>) {
    let base_ndjson = minimal_base_ndjson();
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint base env");
    let base_decls: BTreeSet<String> = ["FleetQuorumBaseId".to_string()].into_iter().collect();
    let mut out = Vec::with_capacity(theorem_names.len());
    for &thm in theorem_names {
        let mut full = String::from(base_ndjson);
        let mut prev_id = 0u32;
        let mut next_id = 10u32;
        for seg in thm.split('.') {
            full.push_str(&format!(
                "{{\"in\":{next_id},\"str\":{{\"pre\":{prev_id},\"str\":\"{seg}\"}}}}\n"
            ));
            prev_id = next_id;
            next_id += 1;
        }
        full.push_str("{\"ie\":7,\"const\":{\"name\":1,\"us\":[]}}\n");
        full.push_str(&format!(
            "{{\"thm\":{{\"levelParams\":[],\"name\":{prev_id},\"type\":4,\"value\":7}}}}\n"
        ));
        let nld1 = encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
            .expect("encode NLD1 delta");
        out.push((thm.to_owned(), nld1));
    }
    (checkpoint, out)
}

/// Constructs a W^X-clean ELF64 `ET_DYN` carrier for `e_machine` (`EM_X86_64` or `EM_AARCH64`).
fn build_wx_clean_elf64_dyn(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let text_off: usize = 0x1000;
    let total = align_up(text_off + code.len(), 0x1000);
    let mut elf = vec![0u8; total];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&0x1000u64.to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

    // PHDR 0: PT_LOAD (PF_R | PF_X = 5) covering [0x1000..0x1000+code.len())
    let p0 = 64usize;
    let code_len = u64::try_from(code.len()).expect("code len u64");
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p0 + 4..p0 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[p0 + 8..p0 + 16].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[p0 + 16..p0 + 24].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[p0 + 24..p0 + 32].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&code_len.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&code_len.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&0x1000u64.to_le_bytes());

    // PHDR 1: PT_GNU_STACK (PF_R | PF_W = 6, non-executable)
    let p1 = 64 + 56;
    elf[p1..p1 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes()); // PT_GNU_STACK
    elf[p1 + 4..p1 + 8].copy_from_slice(&6u32.to_le_bytes());

    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        let b3 = *blake3::hash(bytes).as_bytes();
        out[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    out
}

struct CompiledFatQuorumArtifact {
    parsed: StoreWorldSsaProgram,
    x86_bytes: Vec<u8>,
    x86_elf: Vec<u8>,
    x86_stack_bound: u32,
    a64_bytes: Vec<u8>,
    a64_stack_bound: u32,
    x86_exec_offset: u32,
    a64_exec_offset: u32,
    exec_text: Vec<u8>,
    nfat_payload: Vec<u8>,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    metadata_bytes: Vec<u8>,
    checkpoint: BaseEnvCheckpoint,
    nld1_x86: Vec<u8>,
    nld1_a64: Vec<u8>,
    npkg_v3_bytes: Vec<u8>,
    prod_signer: TestLmsH5,
    prod_sig: LmsSignature,
    expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
}

fn compile_and_pack_fat_quorum_npkg_v3() -> CompiledFatQuorumArtifact {
    let nssa_path = repo_root().join(NSSA_REL_PATH);
    let nssa_src = fs::read_to_string(&nssa_path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", nssa_path.display()));
    let registry = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(&nssa_src, &registry)
        .expect("parse kernels/fleet/aspen_quorum_auth.nssa");
    assert_eq!(parsed.fn_name(), SYMBOL_NAME);

    // 1. Compile to x86_64 via `noble-lower` (`store_world_regalloc`)
    let x86_art = compile_store_world_ssa_regalloc(&nssa_src, None)
        .expect("compile aspen_quorum_auth to x86_64");
    assert!(!x86_art.text_bytes.is_empty());
    let x86_stack_bound =
        u32::try_from(x86_art.static_stack_bound_bytes).expect("x86 stack bound u32");
    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, &x86_art.text_bytes);

    // 2. Compile to aarch64 via `noble-lower` (`aarch64_lower`)
    let a64_art = lower_nssa_to_aarch64(&parsed).expect("compile aspen_quorum_auth to aarch64");
    assert!(!a64_art.bytes.is_empty());
    assert_eq!(a64_art.byte_len % 4, 0);
    assert!(a64_art.lap_roundtrip_verified);
    assert!(a64_art.aapcs64_callee_saved_audit_passed);
    let a64_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_AARCH64, &a64_art.bytes);

    // 3. Build fat `exec_text` (zero-byte cross-ISA gap padding, 4-byte aligned aarch64 offset)
    let x86_exec_offset = 0u32;
    let a64_exec_offset_usize = align_up(x86_art.text_bytes.len(), 4);
    let a64_exec_offset = u32::try_from(a64_exec_offset_usize).expect("a64 offset u32");
    let mut exec_text = Vec::with_capacity(a64_exec_offset_usize + a64_art.bytes.len());
    exec_text.extend_from_slice(&x86_art.text_bytes);
    exec_text.resize(a64_exec_offset_usize, 0u8);
    exec_text.extend_from_slice(&a64_art.bytes);

    // 4. Build `NFAT` multi-ISA payload directory
    let nfat_payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Avx2, x86_elf.as_slice()),
        (NpkgCoreIsaProfile::Aarch64Neon, a64_elf.as_slice()),
    ]);

    // 5. Encode per-ISA `NLD1` proof deltas against clean-room `BaseEnvCheckpoint`
    let (checkpoint, deltas) = build_base_and_nld1_deltas(&[TARGET_ROOT_X86, TARGET_ROOT_A64]);
    let nld1_x86 = deltas[0].1.clone();
    let nld1_a64 = deltas[1].1.clone();

    let spec_id = *blake3::hash(format!("fleet-security-tcb/v1:{}", x86_art.ssa_blake3).as_bytes())
        .as_bytes();
    let contract_id =
        *blake3::hash(b"fleet-contract/v1:aspen_quorum_auth:req128:audit32:2of4").as_bytes();
    let abi_id = *blake3::hash(b"fleet-abi/v1:storeworld-4arg:sysv-amd64+aapcs64").as_bytes();

    let metadata_bytes = serde_json::to_vec(&json!({
        "schema": "fleet-security-tcb-npkg-v3/v1",
        "package": "aspen_quorum_auth.npkg",
        "symbol": SYMBOL_NAME,
        "nssa_source": NSSA_REL_PATH,
        "ssa_blake3": x86_art.ssa_blake3,
        "x86_64_code_bytes": x86_art.text_bytes.len(),
        "x86_64_stack_bound_bytes": x86_stack_bound,
        "aarch64_code_bytes": a64_art.byte_len,
        "aarch64_stack_bound_bytes": a64_art.static_stack_bound_bytes,
    }))
    .expect("serialize metadata json");

    let syms = [
        PackV3SymbolInput {
            name: SYMBOL_NAME,
            exec_offset: x86_exec_offset,
            size_bytes: u32::try_from(x86_art.text_bytes.len()).expect("x86 len u32"),
            stack_bound_bytes: x86_stack_bound,
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id,
            target_root: TARGET_ROOT_X86,
            nld1_bytes: &nld1_x86,
        },
        PackV3SymbolInput {
            name: SYMBOL_NAME,
            exec_offset: a64_exec_offset,
            size_bytes: u32::try_from(a64_art.bytes.len()).expect("a64 len u32"),
            stack_bound_bytes: a64_art.static_stack_bound_bytes,
            isa_profile: IsaProfile::Aarch64Neon,
            spec_id,
            target_root: TARGET_ROOT_A64,
            nld1_bytes: &nld1_a64,
        },
    ];

    let (npkg_v3_bytes, summary) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &exec_text,
        payload_bytes: &nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("pack fat x86_64 + aarch64 .npkg v3");
    assert_eq!(&npkg_v3_bytes[0..8], b"NPKG\x03\x00\x00\x00");
    assert_eq!(summary.symbol_count, 2);

    // 6. Sign canonical v3 message with SP 800-208 production LMS keypair
    let prod_signer = TestLmsH5::fleet_production_key();
    assert_ne!(
        *blake3::hash(&prod_signer.public_key_bytes()).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3
    );
    let structural = verify_npkg_v3_structural_bytes(&npkg_v3_bytes).expect("structural v3");
    assert!(structural.is_fat_multi_isa());
    let sign_msg = structural.canonical_lms_signing_message_v3();
    let rand_c = *blake3::hash(&sign_msg).as_bytes();
    let prod_sig = prod_signer.sign(0, rand_c, &sign_msg);

    let stmt = expected_quorum_cert_stmt();
    let mut expected_stmts = BTreeMap::new();
    expected_stmts.insert(
        (
            IsaProfile::X86_64Avx2.as_str().to_string(),
            SYMBOL_NAME.to_string(),
        ),
        stmt.clone(),
    );
    expected_stmts.insert(
        (
            IsaProfile::Aarch64Neon.as_str().to_string(),
            SYMBOL_NAME.to_string(),
        ),
        stmt,
    );

    CompiledFatQuorumArtifact {
        parsed,
        x86_bytes: x86_art.text_bytes,
        x86_elf,
        x86_stack_bound,
        a64_bytes: a64_art.bytes,
        a64_stack_bound: a64_art.static_stack_bound_bytes,
        x86_exec_offset,
        a64_exec_offset,
        exec_text,
        nfat_payload,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes,
        checkpoint,
        nld1_x86,
        nld1_a64,
        npkg_v3_bytes,
        prod_signer,
        prod_sig,
        expected_stmts,
    }
}

// ============================================================================
// Reference Rust Oracle & Test Vector Encoding
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SigSlot {
    shard_id: u32,
    verified_flag: u32,
}

#[derive(Clone, Debug)]
struct QuorumBundle {
    action_tier: u64,
    now_epoch_secs: u64,
    expires_at_secs: u64,
    requested_ttl_secs: u64,
    approved_ttl_secs: u64,
    max_ttl_secs: u64,
    nonce_seq: u64,
    last_seen_nonce: u64,
    expected_host_tag: u64,
    signed_host_tag: u64,
    sig_count: u64,
    slots: [SigSlot; 4],
    reserved_zero: u64,
}

impl QuorumBundle {
    fn valid_base(action_tier: u64, slots: &[SigSlot]) -> Self {
        let mut fixed = [SigSlot {
            shard_id: 0,
            verified_flag: 0,
        }; 4];
        for (i, &s) in slots.iter().take(4).enumerate() {
            fixed[i] = s;
        }
        Self {
            action_tier,
            now_epoch_secs: 1_760_000_000,
            expires_at_secs: 1_760_000_900,
            requested_ttl_secs: 900,
            approved_ttl_secs: 600,
            max_ttl_secs: 3600,
            nonce_seq: 42,
            last_seen_nonce: 41,
            expected_host_tag: 0x0A5E_B007_1337_CAFE,
            signed_host_tag: 0x0A5E_B007_1337_CAFE,
            sig_count: slots.len() as u64,
            slots: fixed,
            reserved_zero: 0,
        }
    }

    fn encode(&self) -> [u8; REQ_LEN_BYTES] {
        let mut buf = [0u8; REQ_LEN_BYTES];
        buf[0..8].copy_from_slice(&self.action_tier.to_le_bytes());
        buf[8..16].copy_from_slice(&self.now_epoch_secs.to_le_bytes());
        buf[16..24].copy_from_slice(&self.expires_at_secs.to_le_bytes());
        buf[24..32].copy_from_slice(&self.requested_ttl_secs.to_le_bytes());
        buf[32..40].copy_from_slice(&self.approved_ttl_secs.to_le_bytes());
        buf[40..48].copy_from_slice(&self.max_ttl_secs.to_le_bytes());
        buf[48..56].copy_from_slice(&self.nonce_seq.to_le_bytes());
        buf[56..64].copy_from_slice(&self.last_seen_nonce.to_le_bytes());
        buf[64..72].copy_from_slice(&self.expected_host_tag.to_le_bytes());
        buf[72..80].copy_from_slice(&self.signed_host_tag.to_le_bytes());
        buf[80..88].copy_from_slice(&self.sig_count.to_le_bytes());
        for i in 0..4 {
            let base = 88 + i * 8;
            buf[base..base + 4].copy_from_slice(&self.slots[i].shard_id.to_le_bytes());
            buf[base + 4..base + 8].copy_from_slice(&self.slots[i].verified_flag.to_le_bytes());
        }
        buf[120..128].copy_from_slice(&self.reserved_zero.to_le_bytes());
        buf
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct QuorumAudit {
    decision_code: i64,
    distinct_shard_mask: u64,
    distinct_count: u64,
    approved_ttl_secs: u64,
}

#[derive(Clone, Debug)]
struct TestVector {
    label: String,
    req_bytes: [u8; REQ_LEN_BYTES],
    req_len: i64,
    flags: i64,
    expected_decision: Option<i64>,
}

fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().expect("8-byte slice"))
}

fn read_u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(buf[off..off + 4].try_into().expect("4-byte slice"))
}

/// Independent Reference Rust Oracle implementing the exact Onix Fleet Quorum Policy.
fn oracle_aspen_quorum_auth(req: &[u8; REQ_LEN_BYTES], req_len: i64, _flags: i64) -> QuorumAudit {
    if req_len != REQ_LEN_BYTES as i64 {
        return QuorumAudit {
            decision_code: E_BAD_LEN,
            distinct_shard_mask: 0,
            distinct_count: 0,
            approved_ttl_secs: 0,
        };
    }

    let action_tier = read_u64_le(req, 0);
    let now_epoch = read_u64_le(req, 8);
    let expires_at = read_u64_le(req, 16);
    let requested_ttl = read_u64_le(req, 24);
    let approved_ttl = read_u64_le(req, 32);
    let max_ttl = read_u64_le(req, 40);
    let nonce_seq = read_u64_le(req, 48);
    let last_seen_nonce = read_u64_le(req, 56);
    let expected_host_tag = read_u64_le(req, 64);
    let signed_host_tag = read_u64_le(req, 72);
    let sig_count = read_u64_le(req, 80);
    let reserved_zero = read_u64_le(req, 120);

    let deny = |code: i64, mask: u64, count: u64| QuorumAudit {
        decision_code: code,
        distinct_shard_mask: mask,
        distinct_count: count,
        approved_ttl_secs: 0,
    };

    if action_tier > 2 {
        return deny(E_BAD_TIER, 0, 0);
    }
    if expires_at <= now_epoch || (expires_at - now_epoch) > max_ttl {
        return deny(E_EXPIRED_OR_TTL_OVERFLOW, 0, 0);
    }
    let rem_ttl = expires_at - now_epoch;
    if approved_ttl < 1
        || approved_ttl > requested_ttl
        || approved_ttl > rem_ttl
        || requested_ttl > max_ttl
        || max_ttl > MAX_TTL_DAY_SECS
    {
        return deny(E_TTL_ESCALATION, 0, 0);
    }
    if nonce_seq <= last_seen_nonce {
        return deny(E_REPLAY_NONCE, 0, 0);
    }
    if expected_host_tag == 0 || signed_host_tag != expected_host_tag {
        return deny(E_HOST_MISMATCH, 0, 0);
    }
    if !(1..=4).contains(&sig_count) {
        return deny(E_BAD_SIG_COUNT, 0, 0);
    }

    let mut mask = 0u64;
    let mut loop_err = 0i64;
    for i in 0..(sig_count as usize) {
        if loop_err != 0 {
            continue;
        }
        let off = 88 + i * 8;
        let shard_id = read_u32_le(req, off);
        let verified_flag = read_u32_le(req, off + 4);
        if verified_flag != 1 {
            loop_err = E_UNVERIFIED_SIG;
        } else if shard_id > 3 {
            loop_err = E_UNKNOWN_SHARD;
        } else {
            let bit = 1u64 << shard_id;
            if (mask & bit) != 0 {
                loop_err = E_DUPLICATE_SHARD;
            } else {
                mask |= bit;
            }
        }
    }
    let distinct_count = u64::from((mask as u8).count_ones());
    if loop_err != 0 {
        return deny(loop_err, mask, distinct_count);
    }

    match action_tier {
        0 => {
            if (mask & 0x1) == 0 {
                return deny(E_IPHONE_SE_REQUIRED, mask, distinct_count);
            }
        }
        1 => {
            if (mask & 0x5) == 0 {
                return deny(E_APPROVER_NOT_AUTHORIZED, mask, distinct_count);
            }
        }
        2 => {
            if distinct_count < 2 {
                return deny(E_QUORUM_NOT_MET, mask, distinct_count);
            }
        }
        _ => unreachable!(),
    }

    let mut trailing_or = 0u64;
    for i in (sig_count as usize)..4 {
        trailing_or |= read_u64_le(req, 88 + i * 8);
    }
    if (reserved_zero | trailing_or) != 0 {
        return deny(E_NONZERO_RESERVED, mask, distinct_count);
    }

    QuorumAudit {
        decision_code: DECISION_ALLOW,
        distinct_shard_mask: mask,
        distinct_count,
        approved_ttl_secs: approved_ttl,
    }
}

fn eval_sw_vector(prog: &StoreWorldSsaProgram, v: &TestVector) -> QuorumAudit {
    let mut mem = BTreeMap::new();
    // Only populate `%req` when `req_len == 128` so any stray read on bad length traps cleanly!
    if v.req_len == REQ_LEN_BYTES as i64 {
        for (i, &b) in v.req_bytes.iter().enumerate() {
            mem.insert(SIM_REQ_ADDR + i as u64, b);
        }
    }
    for i in 0..AUDIT_LEN_BYTES {
        mem.insert(SIM_AUDIT_ADDR + i as u64, 0xA5);
    }
    let ret = eval_store_world_ssa(
        prog,
        [
            SIM_REQ_ADDR,
            SIM_AUDIT_ADDR,
            v.req_len as u64,
            v.flags as u64,
        ],
        &mut mem,
    )
    .unwrap_or_else(|e| panic!("eval_store_world_ssa failed on `{}`: {e}", v.label));
    // Verify `%req` was never mutated when mapped
    if v.req_len == REQ_LEN_BYTES as i64 {
        for (i, &b) in v.req_bytes.iter().enumerate() {
            assert_eq!(
                mem.get(&(SIM_REQ_ADDR + i as u64)).copied(),
                Some(b),
                "eval_store_world_ssa mutated %req byte {i} on `{}`",
                v.label
            );
        }
    }
    let read_audit_u64 = |off: u64| -> u64 {
        let mut arr = [0u8; 8];
        for (k, slot) in arr.iter_mut().enumerate() {
            *slot = *mem
                .get(&(SIM_AUDIT_ADDR + off + k as u64))
                .expect("audit byte written");
        }
        u64::from_le_bytes(arr)
    };
    let decision_code = read_audit_u64(0) as i64;
    assert_eq!(
        ret as i64, decision_code,
        "ret vs audit.decision_code mismatch in eval_store_world_ssa on `{}`",
        v.label
    );
    QuorumAudit {
        decision_code,
        distinct_shard_mask: read_audit_u64(8),
        distinct_count: read_audit_u64(16),
        approved_ttl_secs: read_audit_u64(24),
    }
}

fn eval_a64_vector(a64_bytes: &[u8], v: &TestVector) -> QuorumAudit {
    let insts = decode_stream(a64_bytes).expect("decode verified AArch64 slice from .npkg v3");
    let mut st = A64EvalState::aapcs64_entry(
        &[
            SIM_REQ_ADDR,
            SIM_AUDIT_ADDR,
            v.req_len as u64,
            v.flags as u64,
        ],
        A64_INIT_SP,
        A64_RET_ADDR,
    );
    st.write_bytes(SIM_REQ_ADDR, &v.req_bytes);
    st.write_bytes(SIM_AUDIT_ADDR, &[0x5Au8; AUDIT_LEN_BYTES]);
    let end = eval_a64_insts(&insts, st, 200_000)
        .unwrap_or_else(|e| panic!("eval_a64_insts failed on `{}`: {e:?}", v.label));
    assert!(end.halted, "AArch64 eval did not halt on `{}`", v.label);
    assert_eq!(end.sp, A64_INIT_SP, "AArch64 SP imbalance on `{}`", v.label);
    for (i, &b) in v.req_bytes.iter().enumerate() {
        assert_eq!(
            end.mem.get(&(SIM_REQ_ADDR + i as u64)).copied(),
            Some(b),
            "AArch64 mutated %req byte {i} on `{}`",
            v.label
        );
    }
    let ret = end.regs[0] as i64;
    let decision_code = end.read_mem_u64_le(SIM_AUDIT_ADDR) as i64;
    assert_eq!(
        ret, decision_code,
        "AArch64 ret vs audit.decision_code mismatch on `{}`",
        v.label
    );
    QuorumAudit {
        decision_code,
        distinct_shard_mask: end.read_mem_u64_le(SIM_AUDIT_ADDR + 8),
        distinct_count: end.read_mem_u64_le(SIM_AUDIT_ADDR + 16),
        approved_ttl_secs: end.read_mem_u64_le(SIM_AUDIT_ADDR + 24),
    }
}

// ============================================================================
// Live x86_64 Native `PROT_NONE` + Callee-Saved ABI Execution Harness
// ============================================================================

const LIVE_X86_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

static int64_t call_sysv_checked(
    void *fn_ptr,
    const uint8_t *req,
    uint8_t *audit,
    int64_t req_len,
    int64_t flags,
    uint64_t *clobber_mask
) {
    int64_t ret = 0;
    uint64_t mask = 0;
    register const uint8_t *r_rdi __asm__("rdi") = req;
    register uint8_t *r_rsi __asm__("rsi") = audit;
    register int64_t r_rdx __asm__("rdx") = req_len;
    register int64_t r_rcx __asm__("rcx") = flags;
    register void *r_r11 __asm__("r11") = fn_ptr;
    __asm__ volatile(
        "push %%rbx\n\t"
        "push %%r12\n\t"
        "push %%r13\n\t"
        "push %%r14\n\t"
        "push %%r15\n\t"
        "movabs $0x1122334455667788, %%rbx\n\t"
        "movabs $0x2233445566778899, %%r12\n\t"
        "movabs $0x33445566778899AA, %%r13\n\t"
        "movabs $0x445566778899AABB, %%r14\n\t"
        "movabs $0x5566778899AABBCC, %%r15\n\t"
        "mov %%rsp, %%r10\n\t"
        "push %%r10\n\t"
        "call *%%r11\n\t"
        "pop %%r10\n\t"
        "xor %%r9, %%r9\n\t"
        "cmp %%rsp, %%r10\n\t"
        "je 1f\n\t"
        "or $1, %%r9\n\t"
        "1:\n\t"
        "movabs $0x1122334455667788, %%r10\n\t"
        "cmp %%rbx, %%r10\n\t"
        "je 2f\n\t"
        "or $2, %%r9\n\t"
        "2:\n\t"
        "movabs $0x2233445566778899, %%r10\n\t"
        "cmp %%r12, %%r10\n\t"
        "je 3f\n\t"
        "or $4, %%r9\n\t"
        "3:\n\t"
        "movabs $0x33445566778899AA, %%r10\n\t"
        "cmp %%r13, %%r10\n\t"
        "je 4f\n\t"
        "or $8, %%r9\n\t"
        "4:\n\t"
        "movabs $0x445566778899AABB, %%r10\n\t"
        "cmp %%r14, %%r10\n\t"
        "je 5f\n\t"
        "or $16, %%r9\n\t"
        "5:\n\t"
        "movabs $0x5566778899AABBCC, %%r10\n\t"
        "cmp %%r15, %%r10\n\t"
        "je 6f\n\t"
        "or $32, %%r9\n\t"
        "6:\n\t"
        "mov %%r9, %1\n\t"
        "pop %%r15\n\t"
        "pop %%r14\n\t"
        "pop %%r13\n\t"
        "pop %%r12\n\t"
        "pop %%rbx\n\t"
        : "=a"(ret), "=m"(mask), "+r"(r_rdi), "+r"(r_rsi), "+r"(r_rdx), "+r"(r_rcx), "+r"(r_r11)
        :
        : "r8", "r9", "r10", "cc", "memory"
    );
    *clobber_mask = mask;
    return ret;
}

static void *map_rx_guarded(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if (sz <= 0) { fclose(f); return NULL; }
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t code_pages = ((size_t)sz + pg - 1) / pg;
    size_t total = (code_pages + 2) * pg;
    uint8_t *base = mmap(NULL, total, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) { fclose(f); return NULL; }
    if (mprotect(base + pg, code_pages * pg, PROT_READ | PROT_WRITE) != 0) { fclose(f); return NULL; }
    memset(base + pg, 0xCC, code_pages * pg);
    if (fread(base + pg, 1, (size_t)sz, f) != (size_t)sz) { fclose(f); return NULL; }
    fclose(f);
    if (mprotect(base + pg, code_pages * pg, PROT_READ | PROT_EXEC) != 0) return NULL;
    *out_len = (size_t)sz;
    return base + pg;
}

#define REC_BYTES 176

static uint64_t rd_u64(const uint8_t *p) {
    uint64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    size_t code_sz = 0;
    void *fn = map_rx_guarded(argv[1], &code_sz);
    if (!fn) { fprintf(stderr, "map_rx_guarded failed\n"); return 3; }

    FILE *vf = fopen(argv[2], "rb");
    if (!vf) { fprintf(stderr, "open vectors failed\n"); return 4; }
    fseek(vf, 0, SEEK_END);
    long vsz = ftell(vf);
    fseek(vf, 0, SEEK_SET);
    if (vsz <= 0 || (vsz % REC_BYTES) != 0) {
        fprintf(stderr, "bad vectors file size: %ld\n", vsz);
        fclose(vf);
        return 5;
    }
    uint8_t *vbuf = malloc((size_t)vsz);
    if (!vbuf || fread(vbuf, 1, (size_t)vsz, vf) != (size_t)vsz) {
        fprintf(stderr, "read vectors failed\n");
        fclose(vf);
        return 6;
    }
    fclose(vf);

    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *req_arena = mmap(NULL, 3 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *audit_arena = mmap(NULL, 3 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *prot_none_req = mmap(NULL, pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (req_arena == MAP_FAILED || audit_arena == MAP_FAILED || prot_none_req == MAP_FAILED) return 7;
    if (mprotect(req_arena + pg, pg, PROT_READ | PROT_WRITE) != 0) return 8;
    if (mprotect(audit_arena + pg, pg, PROT_READ | PROT_WRITE) != 0) return 9;

    uint8_t *req_slot = (req_arena + 2 * pg) - 128;
    uint8_t *audit_slot = (audit_arena + 2 * pg) - 32;

    size_t count = (size_t)vsz / REC_BYTES;
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *rec = vbuf + i * REC_BYTES;
        int64_t req_len = (int64_t)rd_u64(rec + 128);
        int64_t flags = (int64_t)rd_u64(rec + 136);
        int64_t exp_dec = (int64_t)rd_u64(rec + 144);
        uint64_t exp_mask = rd_u64(rec + 152);
        uint64_t exp_cnt = rd_u64(rec + 160);
        uint64_t exp_ttl = rd_u64(rec + 168);

        const uint8_t *req_arg = prot_none_req;
        if (req_len == 128) {
            memcpy(req_slot, rec, 128);
            req_arg = req_slot;
        }
        memset(audit_slot, 0xCC, 32);

        uint64_t clobber = 0;
        int64_t got_ret = call_sysv_checked(fn, req_arg, audit_slot, req_len, flags, &clobber);
        int64_t got_dec = (int64_t)rd_u64(audit_slot + 0);
        uint64_t got_mask = rd_u64(audit_slot + 8);
        uint64_t got_cnt = rd_u64(audit_slot + 16);
        uint64_t got_ttl = rd_u64(audit_slot + 24);

        if (clobber != 0) {
            fprintf(stderr, "X86_ABI_CLOBBER idx=%zu mask=%" PRIu64 "\n", i, clobber);
            free(vbuf);
            return 12;
        }
        if (req_len == 128 && memcmp(req_slot, rec, 128) != 0) {
            fprintf(stderr, "X86_FAIL idx=%zu req buffer mutated!\n", i);
            free(vbuf);
            return 10;
        }
        if (got_ret != exp_dec || got_dec != exp_dec || got_mask != exp_mask ||
            got_cnt != exp_cnt || got_ttl != exp_ttl) {
            fprintf(stderr,
                "X86_FAIL idx=%zu req_len=%" PRId64 " got=(%" PRId64 ",%" PRId64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ") "
                "exp=(%" PRId64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ")\n",
                i, req_len, got_ret, got_dec, got_mask, got_cnt, got_ttl,
                exp_dec, exp_mask, exp_cnt, exp_ttl);
            free(vbuf);
            return 11;
        }
    }
    printf("LIVE_X86_64_PROT_NONE_PASS vectors=%zu code_bytes=%zu clobbers=0 mismatches=0\n", count, code_sz);
    free(vbuf);
    return 0;
}
"#;

fn run_live_x86_64_vectors(x86_code: &[u8], cases: &[(TestVector, QuorumAudit)]) {
    if !cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        return;
    }
    let tmp = TempDirGuard::new("live-x86");
    let c_path = tmp.path().join("harness.c");
    let bin_path = tmp.path().join("harness");
    let code_path = tmp.path().join("aspen_quorum_auth.x86_64.bin");
    let vec_path = tmp.path().join("vectors.bin");

    fs::write(&c_path, LIVE_X86_HARNESS_C).expect("write live x86 harness C");
    fs::write(&code_path, x86_code).expect("write verified x86_64 code");

    let mut serialized = Vec::with_capacity(cases.len() * 176);
    for (v, exp) in cases {
        serialized.extend_from_slice(&v.req_bytes);
        serialized.extend_from_slice(&(v.req_len as u64).to_le_bytes());
        serialized.extend_from_slice(&(v.flags as u64).to_le_bytes());
        serialized.extend_from_slice(&(exp.decision_code as u64).to_le_bytes());
        serialized.extend_from_slice(&exp.distinct_shard_mask.to_le_bytes());
        serialized.extend_from_slice(&exp.distinct_count.to_le_bytes());
        serialized.extend_from_slice(&exp.approved_ttl_secs.to_le_bytes());
    }
    fs::write(&vec_path, &serialized).expect("write serialized vectors");

    let cc = find_c_compiler();
    let compile = Command::new(&cc)
        .args(["-O2", "-Wall", "-Wextra", "-o"])
        .arg(&bin_path)
        .arg(&c_path)
        .output()
        .expect("compile live x86_64 harness");
    assert!(
        compile.status.success(),
        "failed to compile live x86_64 harness:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&compile.stdout),
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .arg(&code_path)
        .arg(&vec_path)
        .output()
        .expect("execute live x86_64 harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "live x86_64 execution failed (exit={:?}):\nstdout: {stdout}\nstderr: {stderr}",
        run.status.code()
    );
    print!("{stdout}");
}

fn verify_4way_batch(
    prog: &StoreWorldSsaProgram,
    verified_x86: &[u8],
    verified_a64: &[u8],
    vectors: &[TestVector],
) {
    let mut pairs = Vec::with_capacity(vectors.len());
    for v in vectors {
        let oracle = oracle_aspen_quorum_auth(&v.req_bytes, v.req_len, v.flags);
        if let Some(exp_code) = v.expected_decision {
            assert_eq!(
                oracle.decision_code, exp_code,
                "oracle expected {exp_code} on `{}`",
                v.label
            );
        }
        // Fail-closed audit invariants:
        assert_eq!(
            oracle.distinct_count,
            u64::from((oracle.distinct_shard_mask as u8).count_ones()),
            "popcount invariant on `{}`",
            v.label
        );
        if oracle.decision_code != DECISION_ALLOW {
            assert_eq!(
                oracle.approved_ttl_secs, 0,
                "denied request MUST zero audit.approved_ttl_secs on `{}`",
                v.label
            );
        }

        let sw = eval_sw_vector(prog, v);
        assert_eq!(
            sw, oracle,
            "eval_store_world_ssa diverged from Rust oracle on `{}`",
            v.label
        );

        let a64 = eval_a64_vector(verified_a64, v);
        assert_eq!(
            a64, oracle,
            "compiled AArch64 diverged from Rust oracle on `{}`",
            v.label
        );

        pairs.push((v.clone(), oracle));
    }

    run_live_x86_64_vectors(verified_x86, &pairs);
}

fn sig(shard_id: u32) -> SigSlot {
    SigSlot {
        shard_id,
        verified_flag: 1,
    }
}

fn build_exhaustive_policy_vectors() -> Vec<TestVector> {
    let mut vecs = Vec::new();
    let mut push = |label: &str, bundle: QuorumBundle, req_len: i64, exp: i64| {
        vecs.push(TestVector {
            label: label.to_string(),
            req_bytes: bundle.encode(),
            req_len,
            flags: 0,
            expected_decision: Some(exp),
        });
    };

    // 1. Request length errors (-1 = E_BAD_LEN)
    for bad_len in [0i64, 1, 64, 127, 129, 256, 4096, -1] {
        push(
            &format!("bad_len_{bad_len}"),
            QuorumBundle::valid_base(TIER_CONTINUITY, &[sig(SHARD_IPHONE_SE)]),
            bad_len,
            E_BAD_LEN,
        );
    }

    // 2. Action tier errors (-2 = E_BAD_TIER)
    for bad_tier in [3u64, 4, 255, u64::MAX] {
        let mut b = QuorumBundle::valid_base(TIER_CONTINUITY, &[sig(SHARD_IPHONE_SE)]);
        b.action_tier = bad_tier;
        push(&format!("bad_tier_{bad_tier}"), b, 128, E_BAD_TIER);
    }

    // 3. Tier 0 (CONTINUITY): requires >=1 verified shard AND iPhone SE (shard 0) present
    push(
        "tier0_iphone_se_allow",
        QuorumBundle::valid_base(TIER_CONTINUITY, &[sig(SHARD_IPHONE_SE)]),
        128,
        DECISION_ALLOW,
    );
    push(
        "tier0_iphone_plus_macpro_allow",
        QuorumBundle::valid_base(
            TIER_CONTINUITY,
            &[sig(SHARD_MACPRO_SE), sig(SHARD_IPHONE_SE)],
        ),
        128,
        DECISION_ALLOW,
    );
    push(
        "tier0_macpro_alone_denied",
        QuorumBundle::valid_base(TIER_CONTINUITY, &[sig(SHARD_MACPRO_SE)]),
        128,
        E_IPHONE_SE_REQUIRED,
    );
    push(
        "tier0_yubikey_alone_denied",
        QuorumBundle::valid_base(TIER_CONTINUITY, &[sig(SHARD_YUBIKEY_FIDO2)]),
        128,
        E_IPHONE_SE_REQUIRED,
    );
    push(
        "tier0_offline_metal_alone_denied",
        QuorumBundle::valid_base(TIER_CONTINUITY, &[sig(SHARD_OFFLINE_METAL)]),
        128,
        E_IPHONE_SE_REQUIRED,
    );
    push(
        "tier0_3shards_without_iphone_denied",
        QuorumBundle::valid_base(
            TIER_CONTINUITY,
            &[
                sig(SHARD_MACPRO_SE),
                sig(SHARD_YUBIKEY_FIDO2),
                sig(SHARD_OFFLINE_METAL),
            ],
        ),
        128,
        E_IPHONE_SE_REQUIRED,
    );

    // 4. Tier 1 (LEASE_APPROVAL): iPhone SE (0) OR YubiKey FIDO2 (2), plus strict TTL non-escalation
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.requested_ttl_secs = 1800;
        b.approved_ttl_secs = 300;
        b.max_ttl_secs = 3600;
        b.expires_at_secs = b.now_epoch_secs + 300;
        push("tier1_iphone_attenuated_ttl_allow", b, 128, DECISION_ALLOW);
    }
    push(
        "tier1_yubikey_breakglass_allow",
        QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_YUBIKEY_FIDO2)]),
        128,
        DECISION_ALLOW,
    );
    push(
        "tier1_iphone_plus_yubikey_allow",
        QuorumBundle::valid_base(
            TIER_LEASE_APPROVAL,
            &[sig(SHARD_IPHONE_SE), sig(SHARD_YUBIKEY_FIDO2)],
        ),
        128,
        DECISION_ALLOW,
    );
    push(
        "tier1_macpro_alone_denied",
        QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_MACPRO_SE)]),
        128,
        E_APPROVER_NOT_AUTHORIZED,
    );
    push(
        "tier1_offline_metal_alone_denied",
        QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_OFFLINE_METAL)]),
        128,
        E_APPROVER_NOT_AUTHORIZED,
    );
    push(
        "tier1_macpro_plus_offline_metal_denied",
        QuorumBundle::valid_base(
            TIER_LEASE_APPROVAL,
            &[sig(SHARD_MACPRO_SE), sig(SHARD_OFFLINE_METAL)],
        ),
        128,
        E_APPROVER_NOT_AUTHORIZED,
    );
    // Exact 24h TTL ceiling boundary allow
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.requested_ttl_secs = MAX_TTL_DAY_SECS;
        b.approved_ttl_secs = MAX_TTL_DAY_SECS;
        b.max_ttl_secs = MAX_TTL_DAY_SECS;
        b.expires_at_secs = b.now_epoch_secs + MAX_TTL_DAY_SECS;
        push("tier1_exact_24h_boundary_allow", b, 128, DECISION_ALLOW);
    }
    // TTL escalation negative controls (-4 = E_TTL_ESCALATION)
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.requested_ttl_secs = 900;
        b.approved_ttl_secs = 901;
        push(
            "tier1_ttl_approved_gt_requested_denied",
            b,
            128,
            E_TTL_ESCALATION,
        );
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.approved_ttl_secs = 0;
        push("tier1_ttl_approved_zero_denied", b, 128, E_TTL_ESCALATION);
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.requested_ttl_secs = 3601;
        b.max_ttl_secs = 3600;
        push(
            "tier1_ttl_requested_gt_max_denied",
            b,
            128,
            E_TTL_ESCALATION,
        );
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.max_ttl_secs = MAX_TTL_DAY_SECS + 1;
        push("tier1_ttl_max_gt_86400_denied", b, 128, E_TTL_ESCALATION);
    }
    // S3 hardening: approved_ttl > expires_at - now_epoch MUST fail closed (-4 = E_TTL_ESCALATION)
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.expires_at_secs = b.now_epoch_secs + 1;
        b.requested_ttl_secs = 3600;
        b.approved_ttl_secs = 3600;
        push(
            "tier1_ttl_approved_gt_remaining_window_denied",
            b,
            128,
            E_TTL_ESCALATION,
        );
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.expires_at_secs = b.now_epoch_secs + 600;
        b.requested_ttl_secs = 900;
        b.approved_ttl_secs = 601;
        push(
            "tier1_ttl_approved_exceeds_rem_by_1s_denied",
            b,
            128,
            E_TTL_ESCALATION,
        );
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.expires_at_secs = b.now_epoch_secs + 600;
        b.requested_ttl_secs = 900;
        b.approved_ttl_secs = 600;
        push(
            "tier1_ttl_approved_exact_rem_window_allow",
            b,
            128,
            DECISION_ALLOW,
        );
    }
    // Expiry & TTL window overflow negative controls (-3 = E_EXPIRED_OR_TTL_OVERFLOW)
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.expires_at_secs = b.now_epoch_secs;
        push(
            "tier1_expired_equal_now_denied",
            b,
            128,
            E_EXPIRED_OR_TTL_OVERFLOW,
        );
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.expires_at_secs = b.now_epoch_secs - 1;
        push(
            "tier1_expired_past_denied",
            b,
            128,
            E_EXPIRED_OR_TTL_OVERFLOW,
        );
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.expires_at_secs = b.now_epoch_secs + b.max_ttl_secs + 1;
        push(
            "tier1_expiry_exceeds_max_ttl_denied",
            b,
            128,
            E_EXPIRED_OR_TTL_OVERFLOW,
        );
    }
    // Anti-replay nonce negative controls (-5 = E_REPLAY_NONCE)
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.nonce_seq = b.last_seen_nonce;
        push("tier1_replay_nonce_equal_denied", b, 128, E_REPLAY_NONCE);
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.nonce_seq = b.last_seen_nonce - 1;
        push("tier1_replay_nonce_less_denied", b, 128, E_REPLAY_NONCE);
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.last_seen_nonce = u64::MAX;
        b.nonce_seq = u64::MAX;
        push("tier1_replay_nonce_u64max_denied", b, 128, E_REPLAY_NONCE);
    }
    // Host tag mismatch negative controls (-6 = E_HOST_MISMATCH)
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.signed_host_tag ^= 0x1;
        push("tier1_wrong_host_tag_denied", b, 128, E_HOST_MISMATCH);
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_LEASE_APPROVAL, &[sig(SHARD_IPHONE_SE)]);
        b.expected_host_tag = 0;
        b.signed_host_tag = 0;
        push("tier1_zero_host_tag_denied", b, 128, E_HOST_MISMATCH);
    }

    // 5. Tier 2 (ROOT_CRITICAL): 2-of-4 distinct verified hardware shards
    let all_6_pairs = [
        (SHARD_IPHONE_SE, SHARD_MACPRO_SE),
        (SHARD_IPHONE_SE, SHARD_YUBIKEY_FIDO2),
        (SHARD_IPHONE_SE, SHARD_OFFLINE_METAL),
        (SHARD_MACPRO_SE, SHARD_YUBIKEY_FIDO2),
        (SHARD_MACPRO_SE, SHARD_OFFLINE_METAL),
        (SHARD_YUBIKEY_FIDO2, SHARD_OFFLINE_METAL),
    ];
    for (a, b) in all_6_pairs {
        push(
            &format!("tier2_2of4_pair_{a}_{b}_allow"),
            QuorumBundle::valid_base(TIER_ROOT_CRITICAL, &[sig(a), sig(b)]),
            128,
            DECISION_ALLOW,
        );
    }
    push(
        "tier2_2of4_reversed_3_0_allow",
        QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[sig(SHARD_OFFLINE_METAL), sig(SHARD_IPHONE_SE)],
        ),
        128,
        DECISION_ALLOW,
    );
    push(
        "tier2_3of4_allow",
        QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[
                sig(SHARD_IPHONE_SE),
                sig(SHARD_MACPRO_SE),
                sig(SHARD_YUBIKEY_FIDO2),
            ],
        ),
        128,
        DECISION_ALLOW,
    );
    push(
        "tier2_4of4_allow",
        QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[
                sig(SHARD_IPHONE_SE),
                sig(SHARD_MACPRO_SE),
                sig(SHARD_YUBIKEY_FIDO2),
                sig(SHARD_OFFLINE_METAL),
            ],
        ),
        128,
        DECISION_ALLOW,
    );
    // Single shard denied (-13 = E_QUORUM_NOT_MET) for every shard 0..=3
    for s in 0..=3u32 {
        push(
            &format!("tier2_single_shard_{s}_denied"),
            QuorumBundle::valid_base(TIER_ROOT_CRITICAL, &[sig(s)]),
            128,
            E_QUORUM_NOT_MET,
        );
    }
    // Duplicate shard IDs denied (-10 = E_DUPLICATE_SHARD)
    push(
        "tier2_dup_iphone_iphone_denied",
        QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[sig(SHARD_IPHONE_SE), sig(SHARD_IPHONE_SE)],
        ),
        128,
        E_DUPLICATE_SHARD,
    );
    push(
        "tier2_dup_3slots_macpro_yubikey_macpro_denied",
        QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[
                sig(SHARD_MACPRO_SE),
                sig(SHARD_YUBIKEY_FIDO2),
                sig(SHARD_MACPRO_SE),
            ],
        ),
        128,
        E_DUPLICATE_SHARD,
    );
    // Unverified signature flag denied (-8 = E_UNVERIFIED_SIG)
    push(
        "tier2_unverified_flag_0_denied",
        QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[
                sig(SHARD_IPHONE_SE),
                SigSlot {
                    shard_id: SHARD_MACPRO_SE,
                    verified_flag: 0,
                },
            ],
        ),
        128,
        E_UNVERIFIED_SIG,
    );
    push(
        "tier2_unverified_flag_2_denied",
        QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[
                SigSlot {
                    shard_id: SHARD_IPHONE_SE,
                    verified_flag: 2,
                },
                sig(SHARD_MACPRO_SE),
            ],
        ),
        128,
        E_UNVERIFIED_SIG,
    );
    // Unknown shard ID denied (-9 = E_UNKNOWN_SHARD)
    for bad_shard in [4u32, 5, 64, u32::MAX] {
        push(
            &format!("tier2_unknown_shard_{bad_shard}_denied"),
            QuorumBundle::valid_base(
                TIER_ROOT_CRITICAL,
                &[
                    sig(SHARD_IPHONE_SE),
                    SigSlot {
                        shard_id: bad_shard,
                        verified_flag: 1,
                    },
                ],
            ),
            128,
            E_UNKNOWN_SHARD,
        );
    }
    // Bad sig_count denied (-7 = E_BAD_SIG_COUNT)
    for bad_sc in [0u64, 5, 16, u64::MAX] {
        let mut b = QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[sig(SHARD_IPHONE_SE), sig(SHARD_MACPRO_SE)],
        );
        b.sig_count = bad_sc;
        push(
            &format!("bad_sig_count_{bad_sc}_denied"),
            b,
            128,
            E_BAD_SIG_COUNT,
        );
    }
    // Non-zero trailing reserved word denied (-14 = E_NONZERO_RESERVED)
    for bad_res in [1u64, 0xDEAD_BEEF, u64::MAX] {
        let mut b = QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[sig(SHARD_IPHONE_SE), sig(SHARD_YUBIKEY_FIDO2)],
        );
        b.reserved_zero = bad_res;
        push(
            &format!("nonzero_reserved_{bad_res}_denied"),
            b,
            128,
            E_NONZERO_RESERVED,
        );
    }
    // S3 hardening: trailing unused signature slots [sig_count..4) MUST be zeroed (-14)
    {
        let mut b = QuorumBundle::valid_base(
            TIER_ROOT_CRITICAL,
            &[sig(SHARD_IPHONE_SE), sig(SHARD_YUBIKEY_FIDO2)],
        );
        b.slots[2] = SigSlot {
            shard_id: 1,
            verified_flag: 0,
        };
        push(
            "nonzero_unused_sig_slot_2_denied",
            b,
            128,
            E_NONZERO_RESERVED,
        );
    }
    {
        let mut b = QuorumBundle::valid_base(TIER_CONTINUITY, &[sig(SHARD_IPHONE_SE)]);
        b.slots[3] = SigSlot {
            shard_id: 0,
            verified_flag: 1,
        };
        push(
            "nonzero_unused_sig_slot_3_denied",
            b,
            128,
            E_NONZERO_RESERVED,
        );
    }

    vecs
}

// ============================================================================
// Tests
// ============================================================================

#[test]
fn aspen_quorum_auth_fat_x86_64_aarch64_npkg_v3_build_verify_and_negative_controls() {
    let art = compile_and_pack_fat_quorum_npkg_v3();
    let prod_pk = art.prod_signer.public_key();

    // 1. Live `#![no_std]` `NoStdLeanKernel` CIC replay via `verify_npkg_v3_with_lms_bound`
    let started = Instant::now();
    let witness = verify_npkg_v3_with_lms_bound(
        &art.npkg_v3_bytes,
        &prod_pk,
        &art.prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
        &art.expected_stmts,
    )
    .expect("fat x86_64 + aarch64 .npkg v3 must replay cleanly (statement-bound, not admitted)");
    let verify_ms = started.elapsed().as_secs_f64() * 1000.0;

    // Statement-bound replay only: these theorems are not bound to the shipped
    // bytes (audit C2/L1), so the witness is honestly not admitted.
    assert_eq!(witness.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    assert!(!witness.code_bound());
    assert!(!witness.admitted());
    assert!(!witness.verified());
    assert!(!witness.spec_verified());
    assert!(witness.statement_bound());
    assert!(witness.live_replayed());
    // Honest single-kernel disclosure: in-process NoStdLeanKernel never claims triple-kernel.
    assert!(!witness.independent_kernel_verified());
    assert_eq!(witness.exported_symbol_count(), 2);
    assert_eq!(witness.replayed_symbol_count(), 2);
    assert_eq!(witness.verified_symbol_count(), 0);

    println!(
        "ASPEN_QUORUM_AUTH_NPKG_V3_PASS x86_64_bytes={} x86_64_stack={} aarch64_bytes={} aarch64_stack={} fat_npkg_v3_bytes={} nld1_x86_bytes={} nld1_a64_bytes={} verify_ms={verify_ms:.3}",
        art.x86_bytes.len(),
        art.x86_stack_bound,
        art.a64_bytes.len(),
        art.a64_stack_bound,
        art.npkg_v3_bytes.len(),
        art.nld1_x86.len(),
        art.nld1_a64.len(),
    );

    // 2. Unbound replay (`verify_npkg_v3_with_lms`) MUST NEVER mint `admitted` or `spec_verified`
    let unbound = verify_npkg_v3_with_lms(
        &art.npkg_v3_bytes,
        &prod_pk,
        &art.prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
    )
    .expect("unbound replay finishes structurally");
    assert_eq!(unbound.status(), NPKG_REPLAYED_UNBOUND_STATUS);
    assert!(!unbound.admitted());
    assert!(!unbound.spec_verified());
    assert!(!unbound.statement_bound());
    assert_eq!(unbound.verified_symbol_count(), 0);
    assert_eq!(unbound.replayed_symbol_count(), 2);

    let structural = verify_npkg_v3_structural_bytes(&art.npkg_v3_bytes).expect("structural v3");

    // 3. Negative control: 1-bit tampered x86_64 executable code MUST fail closed
    let mut tampered_x86 = art.npkg_v3_bytes.clone();
    let x86_pos = (structural.exec_text_off() + u64::from(art.x86_exec_offset)) as usize;
    tampered_x86[x86_pos] ^= 0x01;
    let err_x86 = verify_npkg_v3_with_lms_bound(
        &tampered_x86,
        &prod_pk,
        &art.prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
        &art.expected_stmts,
    )
    .expect_err("1-bit tampered x86_64 code must fail closed");
    assert_eq!(err_x86.code, E_NPKG_V3_PROOF_TAMPERED);

    // 4. Negative control: 1-bit tampered aarch64 executable code MUST fail closed
    let mut tampered_a64 = art.npkg_v3_bytes.clone();
    let a64_pos = (structural.exec_text_off() + u64::from(art.a64_exec_offset)) as usize;
    tampered_a64[a64_pos] ^= 0x01;
    let err_a64 = verify_npkg_v3_with_lms_bound(
        &tampered_a64,
        &prod_pk,
        &art.prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
        &art.expected_stmts,
    )
    .expect_err("1-bit tampered aarch64 code must fail closed");
    assert_eq!(err_a64.code, E_NPKG_V3_PROOF_TAMPERED);

    // 5. Negative control: 1-bit tampered embedded NLD1 proof table MUST fail closed
    let mut tampered_nld1 = art.npkg_v3_bytes.clone();
    let pt_end = (structural.proof_table_off() + structural.proof_table_len()) as usize;
    tampered_nld1[pt_end - 1] ^= 0x01;
    let err_nld1 = verify_npkg_v3_with_lms_bound(
        &tampered_nld1,
        &prod_pk,
        &art.prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
        &art.expected_stmts,
    )
    .expect_err("1-bit tampered NLD1 proof table must fail closed");
    assert_eq!(err_nld1.code, E_NPKG_V3_PROOF_TAMPERED);

    // 6. Negative control: Dev CI LMS key (`DEV_CI_LMS_PUBKEY_BLAKE3`) refused fail-closed
    let dev_signer = TestLmsH5::dev_ci_default();
    assert_eq!(
        *blake3::hash(&dev_signer.public_key_bytes()).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3
    );
    let dev_sig = dev_signer.sign(
        0,
        [0x99; 32],
        &structural.canonical_lms_signing_message_v3(),
    );
    let err_dev = verify_npkg_v3_with_lms_bound(
        &art.npkg_v3_bytes,
        &dev_signer.public_key(),
        &dev_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
        &art.expected_stmts,
    )
    .expect_err("dev CI LMS key must be refused in ProductionRelease custody");
    assert_eq!(err_dev.code, E_RELEASE_DEV_KEY_FORBIDDEN);

    // 7. Negative control: Missing embedded NLD1 refused at producer (`E_NPKG_V3_MISSING_EMBEDDED_NLD1`)
    let missing_nld1_err = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id: art.spec_id,
        contract_id: art.contract_id,
        abi_id: art.abi_id,
        metadata_bytes: &art.metadata_bytes,
        exec_text_bytes: &art.exec_text,
        payload_bytes: &art.nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[
            PackV3SymbolInput {
                name: SYMBOL_NAME,
                exec_offset: art.x86_exec_offset,
                size_bytes: u32::try_from(art.x86_bytes.len()).expect("len"),
                stack_bound_bytes: art.x86_stack_bound,
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: art.spec_id,
                target_root: TARGET_ROOT_X86,
                nld1_bytes: &art.nld1_x86,
            },
            PackV3SymbolInput {
                name: SYMBOL_NAME,
                exec_offset: art.a64_exec_offset,
                size_bytes: u32::try_from(art.a64_bytes.len()).expect("len"),
                stack_bound_bytes: art.a64_stack_bound,
                isa_profile: IsaProfile::Aarch64Neon,
                spec_id: art.spec_id,
                target_root: TARGET_ROOT_A64,
                nld1_bytes: &[],
            },
        ],
    })
    .expect_err("missing NLD1 on aarch64 slice must fail closed");
    assert_eq!(missing_nld1_err.code, E_NPKG_V3_MISSING_EMBEDDED_NLD1);

    // 8. Negative control: Compromised production LMS key signs forged missing theorem root -> CIC replay fails!
    let (forged_npkg, _) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id: art.spec_id,
        contract_id: art.contract_id,
        abi_id: art.abi_id,
        metadata_bytes: &art.metadata_bytes,
        exec_text_bytes: &art.exec_text,
        payload_bytes: &art.nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[
            PackV3SymbolInput {
                name: SYMBOL_NAME,
                exec_offset: art.x86_exec_offset,
                size_bytes: u32::try_from(art.x86_bytes.len()).expect("len"),
                stack_bound_bytes: art.x86_stack_bound,
                isa_profile: IsaProfile::X86_64Avx2,
                spec_id: art.spec_id,
                target_root: "FleetSecurityTcb.forged_missing_theorem",
                nld1_bytes: &art.nld1_x86,
            },
            PackV3SymbolInput {
                name: SYMBOL_NAME,
                exec_offset: art.a64_exec_offset,
                size_bytes: u32::try_from(art.a64_bytes.len()).expect("len"),
                stack_bound_bytes: art.a64_stack_bound,
                isa_profile: IsaProfile::Aarch64Neon,
                spec_id: art.spec_id,
                target_root: TARGET_ROOT_A64,
                nld1_bytes: &art.nld1_a64,
            },
        ],
    })
    .expect("forged packs structurally");
    let forged_msg = verify_npkg_v3_structural_bytes(&forged_npkg)
        .expect("forged structural")
        .canonical_lms_signing_message_v3();
    let forged_sig = art.prod_signer.sign(1, [0x77; 32], &forged_msg);
    let err_forged = verify_npkg_v3_with_lms_bound(
        &forged_npkg,
        &prod_pk,
        &forged_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
        &art.expected_stmts,
    )
    .expect_err("compromised-key forged theorem root MUST fail CIC replay");
    assert_eq!(err_forged.code, E_NPKG_V3_REPLAY_FAILED);

    // 9. Negative control: Wrong consumer expected statement MUST fail closed
    let mut wrong_stmts = art.expected_stmts.clone();
    wrong_stmts.insert(
        (
            IsaProfile::X86_64Avx2.as_str().to_string(),
            SYMBOL_NAME.to_string(),
        ),
        OptionBNoStdExprAst::Sort(0),
    );
    assert!(
        verify_npkg_v3_with_lms_bound(
            &art.npkg_v3_bytes,
            &prod_pk,
            &art.prod_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &art.checkpoint,
            &wrong_stmts,
        )
        .is_err(),
        "mismatched consumer expected statement MUST fail closed"
    );

    // 10. Negative control: Unverified `.unpkg` container rejected by `.npkg` v3 verifier
    let spec_hex = hex_encode(&art.spec_id);
    let contract_hex = hex_encode(&art.contract_id);
    let abi_hex = hex_encode(&art.abi_id);
    let unpkg = pack_fat_unpkg(FatPackInputs {
        package_name: "aspen_quorum_auth_dev".to_string(),
        git_commit: None,
        evidence_scope: Some("unverified_unpkg_dev".to_string()),
        semantic_admission: Some(false),
        spec_id: spec_hex.clone(),
        contract_id: contract_hex.clone(),
        slices: vec![FatSliceInput {
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id: spec_hex,
            contract_id: contract_hex,
            abi_id: abi_hex,
            artifact_bytes: &art.x86_elf,
            stack_bound_bytes: art.x86_stack_bound,
            verification_tier: Some(AUTHENTICATED_BYTES_TIER.to_string()),
            symbols: vec![NpkgMetadataSymbol {
                name: SYMBOL_NAME.to_string(),
                vaddr: Some(0x1000),
                exec_offset: Some(0),
                size_bytes: u32::try_from(art.x86_bytes.len()).expect("len"),
                stack_bound_bytes: art.x86_stack_bound,
                isa_required: IsaProfile::X86_64Avx2.as_str().to_string(),
                artifact_blake3: Some(hex_encode(blake3::hash(&art.x86_bytes).as_bytes())),
                nssa_source: Some(NSSA_REL_PATH.to_string()),
                lean_proof: None,
                lean_def: Some(TARGET_ROOT_X86.to_string()),
                verification_tier: Some(AUTHENTICATED_BYTES_TIER.to_string()),
                evidence_scope: Some("unverified_unpkg_dev".to_string()),
                semantic_admission: Some(false),
            }],
        }],
        recipe_provenance: None,
        witness_bytes: None,
        approval_bytes: None,
    })
    .expect("pack_fat_unpkg");
    assert_eq!(&unpkg.as_bytes()[0..8], &UNPKG_MAGIC);
    assert!(
        verify_npkg_v3_with_lms_bound(
            unpkg.as_bytes(),
            &prod_pk,
            &art.prod_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &art.checkpoint,
            &art.expected_stmts,
        )
        .is_err(),
        ".unpkg MUST be refused by .npkg v3 verifier"
    );
}

#[test]
fn aspen_quorum_auth_exhaustive_tier_policy_and_4way_parity() {
    let art = compile_and_pack_fat_quorum_npkg_v3();
    let prod_pk = art.prod_signer.public_key();

    // Admit through `verify_npkg_v3_with_lms_bound` before extracting executable slices
    let witness = verify_npkg_v3_with_lms_bound(
        &art.npkg_v3_bytes,
        &prod_pk,
        &art.prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
        &art.expected_stmts,
    )
    .expect("admit fat .npkg v3 before execution");
    assert!(!witness.admitted());
    assert!(!witness.spec_verified());

    // Extract verified x86_64 and aarch64 code slices directly from the verified container
    let structural = verify_npkg_v3_structural_bytes(&art.npkg_v3_bytes).expect("structural v3");
    let exec_text = structural.exec_text_slice();
    let x86_start = art.x86_exec_offset as usize;
    let verified_x86 = &exec_text[x86_start..x86_start + art.x86_bytes.len()];
    let a64_start = art.a64_exec_offset as usize;
    let verified_a64 = &exec_text[a64_start..a64_start + art.a64_bytes.len()];
    assert_eq!(blake3::hash(verified_x86), blake3::hash(&art.x86_bytes));
    assert_eq!(blake3::hash(verified_a64), blake3::hash(&art.a64_bytes));

    let vectors = build_exhaustive_policy_vectors();
    assert!(
        vectors.len() >= 55,
        "expected exhaustive policy vector suite, got {}",
        vectors.len()
    );
    verify_4way_batch(&art.parsed, verified_x86, verified_a64, &vectors);
    println!(
        "ASPEN_QUORUM_AUTH_POLICY_VECTORS_PASS count={} engines=4 (oracle,eval_store_world_ssa,eval_a64_insts,live_x86_64)",
        vectors.len()
    );
}

#[test]
fn aspen_quorum_auth_deterministic_randomized_4way_differential_fuzz() {
    let art = compile_and_pack_fat_quorum_npkg_v3();
    let prod_pk = art.prod_signer.public_key();
    let witness = verify_npkg_v3_with_lms_bound(
        &art.npkg_v3_bytes,
        &prod_pk,
        &art.prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &art.checkpoint,
        &art.expected_stmts,
    )
    .expect("admit fat .npkg v3");
    assert!(!witness.admitted());

    let structural = verify_npkg_v3_structural_bytes(&art.npkg_v3_bytes).expect("structural v3");
    let exec_text = structural.exec_text_slice();
    let verified_x86 = &exec_text
        [art.x86_exec_offset as usize..art.x86_exec_offset as usize + art.x86_bytes.len()];
    let verified_a64 = &exec_text
        [art.a64_exec_offset as usize..art.a64_exec_offset as usize + art.a64_bytes.len()];

    let mut state: u64 = 0x5EED_F1EE_77CB_2026;
    let mut next_u64 = || -> u64 {
        let mut x = state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        state = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    };

    let mut fuzz_vectors = Vec::with_capacity(256);
    let mut allow_hits = 0usize;
    let mut deny_hits = 0usize;

    for idx in 0..256usize {
        let tier = if idx % 17 == 0 {
            3 + (next_u64() % 4)
        } else {
            next_u64() % 3
        };
        let now = 1_760_000_000u64 + (next_u64() % 10_000);
        let max_ttl = if idx % 23 == 0 {
            MAX_TTL_DAY_SECS + 1 + (next_u64() % 1000)
        } else {
            60 + (next_u64() % (MAX_TTL_DAY_SECS - 60))
        };
        let requested_ttl = if idx % 19 == 0 {
            max_ttl + 1
        } else {
            1 + (next_u64() % max_ttl.min(MAX_TTL_DAY_SECS))
        };
        let expires_at = if idx % 11 == 0 {
            now.saturating_sub(next_u64() % 5)
        } else if idx % 31 == 0 {
            now + max_ttl + 1
        } else {
            now + 1 + (next_u64() % max_ttl.max(1))
        };
        let rem_ttl = expires_at.saturating_sub(now);
        let approved_ttl = if idx % 13 == 0 {
            requested_ttl + 1
        } else if idx % 29 == 0 {
            0
        } else if idx % 35 == 0 {
            rem_ttl + 1
        } else {
            let cap = requested_ttl.min(rem_ttl).max(1);
            1 + (next_u64() % cap)
        };
        let last_seen = next_u64() % 10_000;
        let nonce_seq = if idx % 15 == 0 {
            last_seen.saturating_sub(next_u64() % 3)
        } else {
            last_seen + 1 + (next_u64() % 100)
        };
        let expected_host = if idx % 37 == 0 { 0 } else { next_u64() | 1 };
        let signed_host = if idx % 21 == 0 {
            expected_host ^ 0xFF
        } else {
            expected_host
        };
        let sig_count = if idx % 27 == 0 {
            if idx % 54 == 0 {
                0
            } else {
                5
            }
        } else {
            1 + (next_u64() % 4)
        };
        let mut slots = [SigSlot {
            shard_id: 0,
            verified_flag: 0,
        }; 4];
        let active_slots = (sig_count as usize).min(4);
        for s in 0..active_slots {
            let shard_id = if idx % 25 == 0 && s == 0 {
                4 + (next_u64() % 3) as u32
            } else {
                (next_u64() % 4) as u32
            };
            let verified_flag = if idx % 22 == 0 && s == 0 { 0 } else { 1 };
            slots[s] = SigSlot {
                shard_id,
                verified_flag,
            };
        }
        // Occasionally dirty a trailing unused signature slot to exercise S3 trailing-zero check
        if idx % 39 == 0 && active_slots < 4 {
            slots[active_slots] = SigSlot {
                shard_id: 1,
                verified_flag: 0,
            };
        }
        let reserved_zero = if idx % 33 == 0 { 1 } else { 0 };
        let req_len = if idx % 41 == 0 { 127 } else { 128 };

        let b = QuorumBundle {
            action_tier: tier,
            now_epoch_secs: now,
            expires_at_secs: expires_at,
            requested_ttl_secs: requested_ttl,
            approved_ttl_secs: approved_ttl,
            max_ttl_secs: max_ttl,
            nonce_seq,
            last_seen_nonce: last_seen,
            expected_host_tag: expected_host,
            signed_host_tag: signed_host,
            sig_count,
            slots,
            reserved_zero,
        };
        let req_bytes = b.encode();
        let oracle = oracle_aspen_quorum_auth(&req_bytes, req_len, (idx as i64) & 7);
        if oracle.decision_code == DECISION_ALLOW {
            allow_hits += 1;
        } else {
            deny_hits += 1;
        }
        fuzz_vectors.push(TestVector {
            label: format!("fuzz_{idx}"),
            req_bytes,
            req_len,
            flags: (idx as i64) & 7,
            expected_decision: None,
        });
    }

    assert!(allow_hits > 20, "fuzz corpus should exercise ALLOW paths");
    assert!(deny_hits > 50, "fuzz corpus should exercise DENY paths");
    verify_4way_batch(&art.parsed, verified_x86, verified_a64, &fuzz_vectors);
    println!(
        "ASPEN_QUORUM_AUTH_FUZZ_PASS vectors={} allow_hits={} deny_hits={} engines=4",
        fuzz_vectors.len(),
        allow_hits,
        deny_hits
    );
}
