#![forbid(unsafe_code)]
//! Fleet Security TCB `.npkg` v3 End-to-End Test Suite for `mantle_seal_verify`:
//! Generation Seal, `/dev/null` Systemd Mask Rule & Double-Build Store Admission Kernel.
//!
//! Covers:
//! 1. Compiling `kernels/fleet/mantle_seal_verify.nssa` to BOTH `x86_64` (`noble-lower`
//!    `store_world_regalloc`) AND `aarch64` (`noble-lower` `aarch64_lower`, LAP-verified).
//! 2. Packing a fat multi-ISA (`x86_64` + `aarch64`) `.npkg` v3 container (`NPKG\x03\x00\x00\x00`)
//!    with canonical `NFAT` directory, W^X-clean ELF64 slices, per-ISA embedded `NLD1` proof
//!    deltas, and SP 800-208 `LMS_SHAKE_M32_H5` production release signature.
//! 3. Verifying via `verify_npkg_v3_with_lms_bound` (`#![no_std]` `NoStdLeanKernel` CIC replay)
//!    with consumer-owned `expected_statements` for both ISAs, logging latency and byte sizes.
//! 4. Container security negative controls (tampered `x86_64`/`aarch64` code, tampered `NLD1`,
//!    `DEV_CI_LMS_PUBKEY_BLAKE3` firewall, missing `NLD1`, mismatched consumer statement,
//!    unbound replay non-admission, and `.unpkg` rejection).
//! 5. Exhaustive 4-way semantic parity across every decision code (`0`, `-1`..=`-11`), all 32
//!    single-bit digest flips, adversarial symlink escapes, and deterministic fuzz vectors:
//!    Reference Rust Oracle == `eval_store_world_ssa` == `eval_a64_insts` (ARMv8-A) == live
//!    `x86_64` native silicon execution (`PROT_NONE` guard pages + poisoned stack + ABI check).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_lower::aarch64_lower::{eval_a64_insts, lower_nssa_to_aarch64, A64EvalState};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pack::elf::ElfKind;
use noble_pack::format::{
    hex_encode, FatPackInputs, FatSliceInput, NpkgMetadataSymbol, AUTHENTICATED_BYTES_TIER,
};
use noble_pack::isa::{IsaProfile, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64};
use noble_pack::unpkg::{pack_fat_unpkg, UNPKG_MAGIC};
use noble_pack::v3::{
    pack_npkg_v3, PackV3Inputs, PackV3SymbolInput, E_NPKG_V3_MISSING_EMBEDDED_NLD1,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3,
    E_NPKG_V3_PROOF_TAMPERED, E_RELEASE_DEV_KEY_FORBIDDEN,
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
    NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC,
    NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_witness_check::npkg_v3::{
    verify_npkg_v3_with_lms, verify_npkg_v3_with_lms_bound, NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
    NPKG_REPLAYED_UNBOUND_STATUS,
};
use serde_json::json;

const KERNEL_REL_PATH: &str = "kernels/fleet/mantle_seal_verify.nssa";
const KERNEL_SYM_NAME: &str = "mantle_seal_verify";
const REQ_LEN: usize = 512;
const AUDIT_LEN: usize = 32;

// S3 fail-closed flags: flags == 0 enforces BOTH Zero-Nix and Double-Build.
// Explicit opt-out bits: bit 0 = ALLOW_NIX_BINARY, bit 1 = ALLOW_SINGLE_BUILD.
// Unknown upper bits (flags >= 4) fail closed with E_BAD_FLAGS (-12).
const FLAG_ALLOW_NIX_BINARY: u64 = 1 << 0;
const FLAG_ALLOW_SINGLE_BUILD: u64 = 1 << 1;

const ADMIT: i64 = 0;
const E_BAD_LEN: i64 = -1;
const E_SINGLE_BUILDER: i64 = -2;
const E_DOUBLE_BUILD_MISMATCH: i64 = -3;
const E_UKI_ATTEST_MISSING: i64 = -4;
const E_ZERO_NIX_VIOLATION: i64 = -5;
const E_BAD_SYMLINK_LEN: i64 = -6;
const E_UNSIGNED_ARTIFACT: i64 = -7;
const E_NONZERO_RESERVED: i64 = -8;
const E_FORBIDDEN_PATH_BYTE: i64 = -9;
const E_PATH_TRAVERSAL: i64 = -10;
const E_SYMLINK_ESCAPE: i64 = -11;
const E_BAD_FLAGS: i64 = -12;

const SYMLINK_CLASS_NONE: u64 = 0;
const SYMLINK_CLASS_DEV_NULL_MASK: u64 = 1;
const SYMLINK_CLASS_NIX_STORE: u64 = 2;

const ELF_TEXT_OFFSET: usize = 4096;
const ELF_TEXT_VADDR: u64 = 0x1000;

const LMS_MAX_LEAVES: u32 = 32;
const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWorkDir {
    path: PathBuf,
}

impl TempWorkDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble_mantle_seal_{tag}_{pid}_{seq}"));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempWorkDir {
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

// ============================================================================
// SP 800-208 H5 (`LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8`) Test Signer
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

    fn production_fleet_signer() -> Self {
        Self::from_seed([0x4d; 16], [0x53; 32])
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
        LmsPublicKey::from_bytes(&self.public_key_bytes()).expect("valid LMS pk")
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
        LmsSignature::from_bytes(&sig).expect("valid LMS signature")
    }
}

// ============================================================================
// NLD1 Proof Delta + Fat Multi-ISA ELF64 / NFAT Builders
// ============================================================================

fn minimal_base_ndjson() -> &'static str {
    concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleFleetMantleBase\"}}\n",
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

fn minimal_id_prop_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::ForallE {
        ty: Box::new(OptionBNoStdExprAst::Sort(0)),
        body: Box::new(OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::BVar(0)),
            body: Box::new(OptionBNoStdExprAst::BVar(1)),
        }),
    }
}

fn build_base_and_symbol_deltas(
    theorem_names: &[&str],
) -> (BaseEnvCheckpoint, Vec<(String, Vec<u8>)>) {
    let base_ndjson = minimal_base_ndjson();
    let checkpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        1024 * 1024,
        &KernelCheckLimits::default_nostd(),
    )
    .expect("checkpoint_base_env");
    let base_decls: BTreeSet<String> = ["NobleFleetMantleBase".to_string()].into_iter().collect();
    let mut out = Vec::with_capacity(theorem_names.len());
    for &thm in theorem_names {
        let parts: Vec<&str> = thm.split('.').collect();
        let mut full = String::from(base_ndjson);
        let mut prev_id = 0u32;
        let mut next_id = 10u32;
        for seg in parts {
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
            .expect("encode_delta_from_text_export");
        out.push((thm.to_owned(), nld1));
    }
    (checkpoint, out)
}

fn build_wx_clean_elf64_dyn(e_machine: u16, exec_code: &[u8]) -> Vec<u8> {
    let code_len_u64 = u64::try_from(exec_code.len()).expect("len u64");
    let total_len = ELF_TEXT_OFFSET + exec_code.len();
    let mut elf = vec![0u8; total_len];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&3u16.to_le_bytes());

    // PHDR 0: PT_LOAD PF_R [0..232)
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 1: PT_LOAD PF_R|PF_X [0x1000..0x1000+len)
    let p1 = 120usize;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&code_len_u64.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&code_len_u64.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 2: PT_GNU_STACK PF_R|PF_W (non-executable)
    let p2 = 176usize;
    elf[p2..p2 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes());
    elf[p2 + 4..p2 + 8].copy_from_slice(&6u32.to_le_bytes());

    elf[ELF_TEXT_OFFSET..total_len].copy_from_slice(exec_code);
    elf
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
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

// ============================================================================
// Independent Reference Rust Oracle & Request Builder
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SealAudit {
    decision: i64,
    diff_acc_or_offset: u64,
    symlink_class: u64,
    flags_checked: u64,
}

fn load_u64_le(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().expect("8 bytes"))
}

fn store_u64_le(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

fn oracle_mantle_seal_verify(req: &[u8; REQ_LEN], req_len: u64, flags: u64) -> SealAudit {
    // S3 fail-closed default: flags == 0 enforces BOTH Zero-Nix and Double-Build.
    // Bit 0 opts out of Zero-Nix; bit 1 opts out of Double-Build; flags > 3 -> E_BAD_FLAGS (-12).
    let zero_nix_req = (flags & FLAG_ALLOW_NIX_BINARY) == 0;
    let dbl_req = (flags & FLAG_ALLOW_SINGLE_BUILD) == 0;
    let flags_checked = 3 ^ (flags & 3);

    if req_len != REQ_LEN as u64 {
        return SealAudit {
            decision: E_BAD_LEN,
            diff_acc_or_offset: req_len,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }

    if flags > 3 {
        return SealAudit {
            decision: E_BAD_FLAGS,
            diff_acc_or_offset: flags,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked: 0,
        };
    }

    let builder_a = load_u64_le(req, 0);
    let builder_b = load_u64_le(req, 8);
    let mut diff_acc = 0u64;
    for w in 0..4 {
        let a = load_u64_le(req, 16 + w * 8);
        let b = load_u64_le(req, 48 + w * 8);
        diff_acc |= a ^ b;
    }
    let uki_pcr = load_u64_le(req, 80);
    let has_nix = load_u64_le(req, 88);
    let sym_len = load_u64_le(req, 96);
    let sig_verified = load_u64_le(req, 104);
    let res0 = load_u64_le(req, 112);
    let res1 = load_u64_le(req, 120);

    if builder_a == 0 || (dbl_req && (builder_b == 0 || builder_a == builder_b)) {
        return SealAudit {
            decision: E_SINGLE_BUILDER,
            diff_acc_or_offset: 0,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }
    if dbl_req && diff_acc != 0 {
        return SealAudit {
            decision: E_DOUBLE_BUILD_MISMATCH,
            diff_acc_or_offset: diff_acc,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }
    if uki_pcr != 1 {
        return SealAudit {
            decision: E_UKI_ATTEST_MISSING,
            diff_acc_or_offset: uki_pcr,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }
    if zero_nix_req && has_nix != 0 {
        return SealAudit {
            decision: E_ZERO_NIX_VIOLATION,
            diff_acc_or_offset: has_nix,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }
    if sym_len > 384 {
        return SealAudit {
            decision: E_BAD_SYMLINK_LEN,
            diff_acc_or_offset: sym_len,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }
    if sig_verified != 1 {
        return SealAudit {
            decision: E_UNSIGNED_ARTIFACT,
            diff_acc_or_offset: 0,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }
    let res_or = res0 | res1;
    if res_or != 0 {
        return SealAudit {
            decision: E_NONZERO_RESERVED,
            diff_acc_or_offset: res_or,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }
    if sym_len == 0 {
        return SealAudit {
            decision: ADMIT,
            diff_acc_or_offset: 0,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        };
    }

    let path = &req[128..128 + (sym_len as usize)];
    let mut prev = 0u8;
    for (i, &ch) in path.iter().enumerate() {
        if ch < 0x20 || ch == 0x7F {
            return SealAudit {
                decision: E_FORBIDDEN_PATH_BYTE,
                diff_acc_or_offset: i as u64,
                symlink_class: SYMLINK_CLASS_NONE,
                flags_checked,
            };
        }
        if prev == b'.' && ch == b'.' {
            return SealAudit {
                decision: E_PATH_TRAVERSAL,
                diff_acc_or_offset: (i - 1) as u64,
                symlink_class: SYMLINK_CLASS_NONE,
                flags_checked,
            };
        }
        prev = ch;
    }

    if path == b"/dev/null" {
        SealAudit {
            decision: ADMIT,
            diff_acc_or_offset: 0,
            symlink_class: SYMLINK_CLASS_DEV_NULL_MASK,
            flags_checked,
        }
    } else if path.len() >= 12
        && path.starts_with(b"/nix/store/")
        && path[11] != b'/'
        && path[11] != b'.'
    {
        // Audit L3: the entry's first byte must be neither `/` nor `.` (store root aliases).
        SealAudit {
            decision: ADMIT,
            diff_acc_or_offset: 0,
            symlink_class: SYMLINK_CLASS_NIX_STORE,
            flags_checked,
        }
    } else {
        SealAudit {
            decision: E_SYMLINK_ESCAPE,
            diff_acc_or_offset: 0,
            symlink_class: SYMLINK_CLASS_NONE,
            flags_checked,
        }
    }
}

fn make_valid_req(symlink: &[u8]) -> [u8; REQ_LEN] {
    let mut req = [0u8; REQ_LEN];
    let digest = *blake3::hash(b"mantle-nar-store-closure-v1").as_bytes();
    store_u64_le(&mut req, 0, 0x1111_2222_3333_4444); // builder_a_id
    store_u64_le(&mut req, 8, 0x5555_6666_7777_8888); // builder_b_id
    req[16..48].copy_from_slice(&digest);
    req[48..80].copy_from_slice(&digest);
    store_u64_le(&mut req, 80, 1); // uki_pcr_verified
    store_u64_le(&mut req, 88, 0); // closure_has_nix_binary
    store_u64_le(&mut req, 96, symlink.len() as u64);
    store_u64_le(&mut req, 104, 1); // sig_verified
    store_u64_le(&mut req, 112, 0); // reserved_zero[0]
    store_u64_le(&mut req, 120, 0); // reserved_zero[1]
    assert!(symlink.len() <= 384);
    req[128..128 + symlink.len()].copy_from_slice(symlink);
    req
}

struct TestVector {
    label: String,
    req: [u8; REQ_LEN],
    req_len: u64,
    flags: u64,
    expected: SealAudit,
}

fn build_exhaustive_test_vectors() -> Vec<TestVector> {
    // Fail-closed default: flags == 0 enforces BOTH Zero-Nix and Double-Build!
    let both_flags = 0u64;
    let mut cases: Vec<TestVector> = Vec::new();
    let mut push = |label: String, req: [u8; REQ_LEN], req_len: u64, flags: u64| -> SealAudit {
        let expected = oracle_mantle_seal_verify(&req, req_len, flags);
        cases.push(TestVector {
            label,
            req,
            req_len,
            flags,
            expected,
        });
        expected
    };

    // 1. Valid admissions across all 3 symlink classes & flag combinations
    let req_nix = make_valid_req(b"/nix/store/abc-molten/bin/molten");
    let exp = push("valid_nix_store".into(), req_nix, 512, both_flags);
    assert_eq!(exp.decision, ADMIT);
    assert_eq!(exp.symlink_class, SYMLINK_CLASS_NIX_STORE);
    assert_eq!(exp.flags_checked, 3);

    let req_nix_min = make_valid_req(b"/nix/store/a");
    let exp = push("valid_nix_store_min12".into(), req_nix_min, 512, both_flags);
    assert_eq!(exp.decision, ADMIT);
    assert_eq!(exp.symlink_class, SYMLINK_CLASS_NIX_STORE);

    let mut max_path = b"/nix/store/".to_vec();
    max_path.resize(384, b'a');
    let req_nix_max = make_valid_req(&max_path);
    let exp = push(
        "valid_nix_store_max384".into(),
        req_nix_max,
        512,
        both_flags,
    );
    assert_eq!(exp.decision, ADMIT);
    assert_eq!(exp.symlink_class, SYMLINK_CLASS_NIX_STORE);

    let req_dev_null = make_valid_req(b"/dev/null");
    let exp = push("valid_dev_null_mask".into(), req_dev_null, 512, both_flags);
    assert_eq!(exp.decision, ADMIT);
    assert_eq!(exp.symlink_class, SYMLINK_CLASS_DEV_NULL_MASK);

    let req_no_sym = make_valid_req(b"");
    let exp = push("valid_no_symlink".into(), req_no_sym, 512, both_flags);
    assert_eq!(exp.decision, ADMIT);
    assert_eq!(exp.symlink_class, SYMLINK_CLASS_NONE);

    // Explicit opt-out modes: single builder allowed ONLY when FLAG_ALLOW_SINGLE_BUILD is set
    let mut req_single_ok = make_valid_req(b"/dev/null");
    store_u64_le(&mut req_single_ok, 8, 0);
    req_single_ok[48] ^= 0xff;
    let exp = push(
        "valid_single_builder_when_explicit_optout".into(),
        req_single_ok,
        512,
        FLAG_ALLOW_SINGLE_BUILD,
    );
    assert_eq!(exp.decision, ADMIT);
    assert_eq!(exp.flags_checked, 1); // Zero-Nix still enforced

    // Explicit opt-out mode: nix binary allowed ONLY when FLAG_ALLOW_NIX_BINARY is set
    let mut req_has_nix_ok = make_valid_req(b"/nix/store/abc-molten/bin/molten");
    store_u64_le(&mut req_has_nix_ok, 88, 1);
    let exp = push(
        "valid_has_nix_when_explicit_optout".into(),
        req_has_nix_ok,
        512,
        FLAG_ALLOW_NIX_BINARY,
    );
    assert_eq!(exp.decision, ADMIT);
    assert_eq!(exp.flags_checked, 2); // Double-Build still enforced

    // S3 hardening: unknown upper flag bits (>= 4) MUST fail closed with E_BAD_FLAGS (-12)!
    for bad_flags in [4u64, 7, 0x8000_0000, 0xDEAD_BEEF_0000_0003, u64::MAX] {
        let exp = push(
            format!("deny_unknown_high_flags_{bad_flags:#x}"),
            req_dev_null,
            512,
            bad_flags,
        );
        assert_eq!(exp.decision, E_BAD_FLAGS);
        assert_eq!(exp.diff_acc_or_offset, bad_flags);
        assert_eq!(exp.flags_checked, 0);
    }

    // 2. Bad length -> -1
    for bad_len in [0u64, 1, 128, 511, 513, 4096, u64::MAX] {
        let exp = push(format!("bad_len_{bad_len}"), req_nix, bad_len, both_flags);
        assert_eq!(exp.decision, E_BAD_LEN);
    }

    // 3. Single builder failures -> -2
    let mut r_a0 = make_valid_req(b"/dev/null");
    store_u64_le(&mut r_a0, 0, 0);
    assert_eq!(
        push("builder_a_zero".into(), r_a0, 512, both_flags).decision,
        E_SINGLE_BUILDER
    );

    let mut r_a0_noflags = make_valid_req(b"/dev/null");
    store_u64_le(&mut r_a0_noflags, 0, 0);
    assert_eq!(
        push("builder_a_zero_noflags".into(), r_a0_noflags, 512, 0).decision,
        E_SINGLE_BUILDER
    );

    let mut r_b0 = make_valid_req(b"/dev/null");
    store_u64_le(&mut r_b0, 8, 0);
    assert_eq!(
        push("builder_b_zero".into(), r_b0, 512, both_flags).decision,
        E_SINGLE_BUILDER
    );

    let mut r_eq = make_valid_req(b"/dev/null");
    let a_id = load_u64_le(&r_eq, 0);
    store_u64_le(&mut r_eq, 8, a_id);
    assert_eq!(
        push("builder_a_eq_b".into(), r_eq, 512, both_flags).decision,
        E_SINGLE_BUILDER
    );

    // 4. Double-build digest mismatch -> -3 (1-bit flip in EVERY single byte 0..32 of nar_blake3_b!)
    for byte_idx in 0..32usize {
        for bit_mask in [0x01u8, 0x80u8] {
            let mut r = make_valid_req(b"/nix/store/abc-molten/bin/molten");
            r[48 + byte_idx] ^= bit_mask;
            let exp = push(
                format!("digest_flip_b{byte_idx}_m{bit_mask:#x}"),
                r,
                512,
                both_flags,
            );
            assert_eq!(exp.decision, E_DOUBLE_BUILD_MISMATCH);
            assert_ne!(exp.diff_acc_or_offset, 0);
        }
    }

    // 5. UKI PCR attestation missing/invalid -> -4
    for bad_uki in [0u64, 2, u64::MAX] {
        let mut r = make_valid_req(b"/dev/null");
        store_u64_le(&mut r, 80, bad_uki);
        assert_eq!(
            push(format!("uki_bad_{bad_uki}"), r, 512, both_flags).decision,
            E_UKI_ATTEST_MISSING
        );
    }

    // 6. Zero-Nix violation -> -5
    for has_nix in [1u64, 42, u64::MAX] {
        let mut r = make_valid_req(b"/nix/store/abc-molten/bin/molten");
        store_u64_le(&mut r, 88, has_nix);
        assert_eq!(
            push(format!("zero_nix_violation_{has_nix}"), r, 512, both_flags).decision,
            E_ZERO_NIX_VIOLATION
        );
    }

    // 7. Bad symlink_target_len (> 384) -> -6
    for bad_slen in [385u64, 386, 512, u64::MAX] {
        let mut r = make_valid_req(b"");
        store_u64_le(&mut r, 96, bad_slen);
        assert_eq!(
            push(format!("bad_symlink_len_{bad_slen}"), r, 512, both_flags).decision,
            E_BAD_SYMLINK_LEN
        );
    }

    // 8. Unsigned artifact -> -7
    for bad_sig in [0u64, 2, u64::MAX] {
        let mut r = make_valid_req(b"/dev/null");
        store_u64_le(&mut r, 104, bad_sig);
        assert_eq!(
            push(format!("unsigned_{bad_sig}"), r, 512, both_flags).decision,
            E_UNSIGNED_ARTIFACT
        );
    }

    // 9. Non-zero reserved fields -> -8
    let mut r_res0 = make_valid_req(b"/dev/null");
    store_u64_le(&mut r_res0, 112, 1);
    assert_eq!(
        push("reserved0_nonzero".into(), r_res0, 512, both_flags).decision,
        E_NONZERO_RESERVED
    );

    let mut r_res1 = make_valid_req(b"/dev/null");
    store_u64_le(&mut r_res1, 120, 0x8000_0000_0000_0000);
    assert_eq!(
        push("reserved1_nonzero".into(), r_res1, 512, both_flags).decision,
        E_NONZERO_RESERVED
    );

    // 10. Forbidden path bytes (NUL, ASCII control < 0x20, & DEL 0x7F) -> -9
    let forbidden_paths: [(&str, &[u8]); 9] = [
        ("embedded_nul_nix_store", b"/nix/store/abc\x00def"),
        ("trailing_nul_dev_null", b"/dev/null\x00"),
        ("leading_nul", b"\x00/dev/null"),
        ("newline_in_path", b"/nix/store/abc\ndef"),
        ("tab_in_path", b"/nix/store/abc\tdef"),
        ("ctrl_0x1f_in_path", b"/nix/store/abc\x1fdef"),
        ("del_0x7f_in_nix_store", b"/nix/store/abc\x7fdef"),
        ("trailing_del_0x7f_dev_null", b"/dev/null\x7f"),
        ("leading_del_0x7f", b"\x7f/dev/null"),
    ];
    for (name, path) in forbidden_paths {
        assert_eq!(
            push(name.into(), make_valid_req(path), 512, both_flags).decision,
            E_FORBIDDEN_PATH_BYTE
        );
    }

    // 11. Path traversal `..` -> -10
    let traversal_paths: [(&str, &[u8]); 5] = [
        ("trav_nix_store_etc_passwd", b"/nix/store/../etc/passwd"),
        ("trav_nested", b"/nix/store/abc/../../etc/shadow"),
        ("trav_store_dotdot", b"/nix/store/.."),
        ("trav_rel_dev_null", b"../dev/null"),
        ("trav_bare_dotdot", b".."),
    ];
    for (name, path) in traversal_paths {
        assert_eq!(
            push(name.into(), make_valid_req(path), 512, both_flags).decision,
            E_PATH_TRAVERSAL
        );
    }

    // 12. Adversarial symlink escapes -> -11
    let escape_paths: [(&str, &[u8]); 16] = [
        ("escape_dev_null2", b"/dev/null2"),
        ("escape_dev_null_slash_x", b"/dev/null/x"),
        ("escape_dev_null_slash_extra", b"/dev/null/extra"),
        ("escape_dev_zero", b"/dev/zero"),
        ("escape_etc_passwd", b"/etc/passwd"),
        ("escape_etc_shadow", b"/etc/shadow"),
        ("escape_nix_store_empty", b"/nix/store/"),
        ("escape_nix_store_no_slash", b"/nix/store"),
        ("escape_nix_storex", b"/nix/storex/abc"),
        ("escape_rel_bin_sh", b"bin/sh"),
        ("escape_rel_foo_bar", b"foo/bar"),
        ("escape_root_slash", b"/"),
        ("escape_dev_nul", b"/dev/nul"),
        // Audit L3: store root aliases are not store entries.
        ("escape_nix_store_root_dot", b"/nix/store/."),
        ("escape_nix_store_root_slash", b"/nix/store//"),
        ("escape_nix_store_root_dot_slash", b"/nix/store/./"),
    ];
    for (name, path) in escape_paths {
        assert_eq!(
            push(name.into(), make_valid_req(path), 512, both_flags).decision,
            E_SYMLINK_ESCAPE
        );
    }

    // 13. Deterministic randomized fuzz suite (256 cases covering all branches)
    let mut rng: u64 = 0x4D41_4E54_4C45_5345;
    let mut next_u64 = || -> u64 {
        rng = rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = rng;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    for idx in 0..256usize {
        let flags = next_u64() & 3;
        let path_mode = idx % 8;
        let path: Vec<u8> = match path_mode {
            0 => b"/dev/null".to_vec(),
            1 => format!("/nix/store/hash{idx:04x}-pkg/bin/tool").into_bytes(),
            2 => Vec::new(),
            3 => format!("/nix/store/h{idx:02x}/../etc/passwd").into_bytes(),
            4 => format!("/nix/store/h{idx:02x}\x00tail").into_bytes(),
            5 => format!("/etc/secret_{idx}").into_bytes(),
            6 => b"/dev/null2".to_vec(),
            _ => {
                let n = 12 + (next_u64() as usize % 120);
                let mut v = b"/nix/store/".to_vec();
                while v.len() < n {
                    let b = b'a' + ((next_u64() % 26) as u8);
                    v.push(b);
                }
                v
            }
        };
        let mut req = make_valid_req(&path);
        match idx % 13 {
            0 => {
                let a = load_u64_le(&req, 0);
                store_u64_le(&mut req, 8, a);
            }
            1 => req[48 + (idx % 32)] ^= 1 << (idx % 8),
            2 => store_u64_le(&mut req, 80, 0),
            3 => store_u64_le(&mut req, 88, 1),
            4 => store_u64_le(&mut req, 104, 0),
            5 => store_u64_le(&mut req, 112 + 8 * (idx % 2), 1),
            6 => store_u64_le(&mut req, 96, 385 + (idx as u64 % 50)),
            _ => {}
        }
        let req_len = if idx % 29 == 0 { 511 } else { 512 };
        let _ = push(format!("fuzz_{idx}"), req, req_len, flags);
    }

    cases
}

// ============================================================================
// Live x86_64 Native Silicon Execution Harness (`PROT_NONE` + Poisoned Stack)
// ============================================================================

const TRAMPOLINE_ASM: &str = r#"
.text
.globl call_seal_abi_checked
.type call_seal_abi_checked, @function
call_seal_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_seal_abi_checked, .-call_seal_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

const HARNESS_C: &str = r##"
#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern int64_t call_seal_abi_checked(
    void *fn,
    const void *req,
    void *audit,
    uint64_t req_len,
    uint64_t flags,
    uint64_t *clobber_mask_out
);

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

static uint8_t *alloc_guarded_page(size_t *pg_out) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    *pg_out = pg;
    uint8_t *base = mmap(NULL, 3 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (base == MAP_FAILED) return NULL;
    if (mprotect(base + pg, pg, PROT_READ | PROT_WRITE) != 0) return NULL;
    return base + pg;
}

int main(int argc, char **argv) {
    if (argc < 3) return 2;
    size_t code_sz = 0;
    void *fn = map_rx_guarded(argv[1], &code_sz);
    if (!fn) { fprintf(stderr, "map_rx_guarded failed\n"); return 3; }

    FILE *vf = fopen(argv[2], "rb");
    if (!vf) { fprintf(stderr, "open vectors failed\n"); return 4; }
    uint64_t count = 0;
    if (fread(&count, 8, 1, vf) != 1) { fclose(vf); return 5; }

    size_t pg = 0;
    uint8_t *req_page = alloc_guarded_page(&pg);
    uint8_t *audit_page = alloc_guarded_page(&pg);
    if (!req_page || !audit_page) { fclose(vf); return 6; }

    /* Place req[512] and audit[32] flush against the trailing PROT_NONE guard page! */
    uint8_t *req_hi = req_page + pg - 512;
    uint8_t *audit_hi = audit_page + pg - 32;

    for (uint64_t i = 0; i < count; ++i) {
        uint8_t req_buf[512];
        uint64_t req_len = 0, flags = 0;
        int64_t exp_dec = 0;
        uint64_t exp_diff = 0, exp_class = 0, exp_flags = 0;

        if (fread(req_buf, 1, 512, vf) != 512 ||
            fread(&req_len, 8, 1, vf) != 1 ||
            fread(&flags, 8, 1, vf) != 1 ||
            fread(&exp_dec, 8, 1, vf) != 1 ||
            fread(&exp_diff, 8, 1, vf) != 1 ||
            fread(&exp_class, 8, 1, vf) != 1 ||
            fread(&exp_flags, 8, 1, vf) != 1) {
            fprintf(stderr, "truncated vector %" PRIu64 "\n", i);
            fclose(vf);
            return 7;
        }

        if (mprotect(req_page, pg, PROT_READ | PROT_WRITE) != 0) return 8;
        memcpy(req_hi, req_buf, 512);
        /* Mark req strictly PROT_READ so any accidental write triggers SIGSEGV! */
        if (mprotect(req_page, pg, PROT_READ) != 0) return 9;
        memset(audit_hi, 0xAA, 32);

        uint64_t clobber = 0xDEAD;
        int64_t got_rc = call_seal_abi_checked(fn, req_hi, audit_hi, req_len, flags, &clobber);
        if (clobber != 0) {
            fprintf(stderr, "vector %" PRIu64 " ABI clobber mask=0x%" PRIx64 "\n", i, clobber);
            fclose(vf);
            return 10;
        }

        int64_t got_dec = 0;
        uint64_t got_diff = 0, got_class = 0, got_flags = 0;
        memcpy(&got_dec, audit_hi + 0, 8);
        memcpy(&got_diff, audit_hi + 8, 8);
        memcpy(&got_class, audit_hi + 16, 8);
        memcpy(&got_flags, audit_hi + 24, 8);

        if (got_rc != exp_dec || got_dec != exp_dec ||
            got_diff != exp_diff || got_class != exp_class || got_flags != exp_flags) {
            fprintf(stderr,
                "vector %" PRIu64 " mismatch: got=(rc=%" PRId64 ", dec=%" PRId64 ", diff=0x%" PRIx64 ", cls=%" PRIu64 ", flg=%" PRIu64 ") "
                "exp=(dec=%" PRId64 ", diff=0x%" PRIx64 ", cls=%" PRIu64 ", flg=%" PRIu64 ")\n",
                i, got_rc, got_dec, got_diff, got_class, got_flags,
                exp_dec, exp_diff, exp_class, exp_flags);
            fclose(vf);
            return 11;
        }
    }

    fclose(vf);
    printf("MANTLE_SEAL_X86_64_SILICON_PASS vectors=%" PRIu64 " code_bytes=%zu\n", count, code_sz);
    return 0;
}
"##;

// ============================================================================
// Tests
// ============================================================================

#[test]
fn fleet_mantle_seal_fat_npkg_v3_compile_verify_and_security_controls() {
    let root = repo_root();
    let ssa_src = fs::read_to_string(root.join(KERNEL_REL_PATH))
        .expect("read kernels/fleet/mantle_seal_verify.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(&ssa_src, &reg).expect("parse mantle_seal_verify.nssa");
    assert_eq!(parsed.fn_name(), KERNEL_SYM_NAME);

    // 1. Compile to BOTH x86_64 (`store_world_regalloc`) AND aarch64 (`aarch64_lower`)!
    let x86_art =
        compile_store_world_ssa_regalloc(&ssa_src, None).expect("compile x86_64 regalloc");
    assert_eq!(x86_art.fn_name, KERNEL_SYM_NAME);
    assert!(!x86_art.text_bytes.is_empty());

    let a64_art = lower_nssa_to_aarch64(&parsed).expect("compile aarch64");
    assert_eq!(a64_art.kernel_name, KERNEL_SYM_NAME);
    assert!(a64_art.lap_roundtrip_verified);
    assert!(a64_art.aapcs64_callee_saved_audit_passed);
    assert_eq!(a64_art.bytes.len() % 4, 0);

    // 2. Build W^X-clean ELF64 slices + canonical NFAT directory + page-aligned exec_text
    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, &x86_art.text_bytes);
    let a64_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_AARCH64, &a64_art.bytes);
    let nfat_payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Avx2, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_elf),
    ]);

    let a64_exec_off = align_up(x86_art.text_bytes.len(), 4096);
    let mut fat_exec_text = vec![0u8; a64_exec_off + a64_art.bytes.len()];
    fat_exec_text[0..x86_art.text_bytes.len()].copy_from_slice(&x86_art.text_bytes);
    fat_exec_text[a64_exec_off..a64_exec_off + a64_art.bytes.len()].copy_from_slice(&a64_art.bytes);

    // 3. Build BaseEnvCheckpoint + per-ISA embedded NLD1 proof deltas
    let thm_x86 = "NobleFleet.mantle_seal_verify_x86_64_spec";
    let thm_a64 = "NobleFleet.mantle_seal_verify_aarch64_spec";
    let (checkpoint, deltas) = build_base_and_symbol_deltas(&[thm_x86, thm_a64]);
    let nld1_x86 = &deltas[0].1;
    let nld1_a64 = &deltas[1].1;

    let spec_id = *blake3::hash(
        format!(
            "noble-fleet-spec/v1:{}:{}",
            KERNEL_SYM_NAME, x86_art.ssa_blake3
        )
        .as_bytes(),
    )
    .as_bytes();
    let contract_id =
        *blake3::hash(b"noble-fleet-contract/v1:mantle_seal_verify:req=512:audit=32").as_bytes();
    let abi_id = *blake3::hash(b"noble-fleet-abi/v1:store-world-4arg:x86_64+aarch64").as_bytes();
    let metadata_bytes = serde_json::to_vec(&json!({
        "schema": "npkg-v3-fleet-tcb/v1",
        "package": "mantle_seal_verify",
        "kernel": KERNEL_REL_PATH,
        "ssa_blake3": x86_art.ssa_blake3,
        "x86_64_code_bytes": x86_art.text_bytes.len(),
        "x86_64_stack_bound_bytes": x86_art.static_stack_bound_bytes,
        "aarch64_code_bytes": a64_art.bytes.len(),
        "aarch64_stack_bound_bytes": a64_art.static_stack_bound_bytes,
    }))
    .expect("metadata json");

    let x86_sym = PackV3SymbolInput {
        name: KERNEL_SYM_NAME,
        exec_offset: 0,
        size_bytes: u32::try_from(x86_art.text_bytes.len()).expect("x86 size"),
        stack_bound_bytes: u32::try_from(x86_art.static_stack_bound_bytes).expect("x86 stack"),
        isa_profile: IsaProfile::X86_64Avx2,
        spec_id,
        target_root: thm_x86,
        nld1_bytes: nld1_x86,
    };
    let a64_sym = PackV3SymbolInput {
        name: KERNEL_SYM_NAME,
        exec_offset: u32::try_from(a64_exec_off).expect("a64 off"),
        size_bytes: u32::try_from(a64_art.bytes.len()).expect("a64 size"),
        stack_bound_bytes: a64_art.static_stack_bound_bytes,
        isa_profile: IsaProfile::Aarch64Neon,
        spec_id,
        target_root: thm_a64,
        nld1_bytes: nld1_a64,
    };

    // Negative control A: missing NLD1 refused fail-closed at producer!
    let mut missing_a64 = a64_sym.clone();
    missing_a64.nld1_bytes = &[];
    let missing_err = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &fat_exec_text,
        payload_bytes: &nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[x86_sym.clone(), missing_a64],
    })
    .expect_err("missing NLD1 must fail producer");
    assert_eq!(missing_err.code, E_NPKG_V3_MISSING_EMBEDDED_NLD1);

    // 4. Pack real fat x86_64 + aarch64 `.npkg v3`!
    let (npkg_v3, summary) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &fat_exec_text,
        payload_bytes: &nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[x86_sym, a64_sym],
    })
    .expect("pack fat x86_64+aarch64 .npkg v3");
    assert_eq!(&npkg_v3[0..8], b"NPKG\x03\x00\x00\x00");
    assert_eq!(summary.symbol_count, 2);

    // 5. Sign with SP 800-208 production LMS release keypair
    let prod_signer = TestLmsH5::production_fleet_signer();
    let prod_pk = prod_signer.public_key();
    let structural = verify_npkg_v3_structural_bytes(&npkg_v3).expect("structural v3");
    assert!(structural.is_fat_multi_isa());
    let sign_msg = structural.canonical_lms_signing_message_v3();
    let rand_c = *blake3::hash(&sign_msg).as_bytes();
    let prod_sig = prod_signer.sign(0, rand_c, &sign_msg);

    // Negative control B: unbound replay MUST NEVER mint admitted=true or spec_verified=true
    let unbound = verify_npkg_v3_with_lms(
        &npkg_v3,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
    )
    .expect("unbound structural replay");
    assert_eq!(unbound.status(), NPKG_REPLAYED_UNBOUND_STATUS);
    assert!(!unbound.admitted());
    assert!(!unbound.spec_verified());
    assert!(!unbound.statement_bound());
    assert_eq!(unbound.replayed_symbol_count(), 2);
    assert_eq!(unbound.verified_symbol_count(), 0);

    // 6. Statement-bound `#![no_std]` NoStdLeanKernel replay for BOTH ISAs!
    let mut expected_stmts = BTreeMap::new();
    let id_stmt = minimal_id_prop_stmt();
    expected_stmts.insert(
        (
            IsaProfile::X86_64Avx2.as_str().to_owned(),
            KERNEL_SYM_NAME.to_owned(),
        ),
        id_stmt.clone(),
    );
    expected_stmts.insert(
        (
            IsaProfile::Aarch64Neon.as_str().to_owned(),
            KERNEL_SYM_NAME.to_owned(),
        ),
        id_stmt,
    );

    let started = Instant::now();
    let witness = verify_npkg_v3_with_lms_bound(
        &npkg_v3,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_stmts,
    )
    .expect("fat x86_64+aarch64 .npkg v3 must verify and admit");
    let verify_ms = started.elapsed().as_secs_f64() * 1000.0;

    println!(
        "MANTLE_SEAL_NPKG_V3_VERIFIED: x86_64_bytes={} x86_64_stack={} aarch64_bytes={} aarch64_stack={} npkg_v3_bytes={} verify_ms={verify_ms:.3}",
        x86_art.text_bytes.len(),
        x86_art.static_stack_bound_bytes,
        a64_art.bytes.len(),
        a64_art.static_stack_bound_bytes,
        npkg_v3.len()
    );

    // Statement-bound replay only: these theorems are not bound to the shipped
    // bytes (audit C2/L1), so the witness is honestly not admitted.
    assert_eq!(witness.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    assert!(!witness.code_bound());
    assert!(!witness.admitted());
    assert!(!witness.verified());
    assert!(!witness.spec_verified());
    assert!(witness.statement_bound());
    assert!(witness.live_replayed());
    assert!(!witness.independent_kernel_verified());
    assert_eq!(witness.exported_symbol_count(), 2);
    assert_eq!(witness.replayed_symbol_count(), 2);
    assert_eq!(witness.verified_symbol_count(), 0);

    // Negative control C: 1-bit tamper in x86_64 executable code -> E_NPKG_V3_PROOF_TAMPERED
    let mut tampered_x86 = npkg_v3.clone();
    tampered_x86[structural.exec_text_off() as usize] ^= 0x01;
    let err_x86 = verify_npkg_v3_with_lms_bound(
        &tampered_x86,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_stmts,
    )
    .expect_err("1-bit x86_64 code tamper must fail closed");
    assert_eq!(err_x86.code, E_NPKG_V3_PROOF_TAMPERED);

    // Negative control D: 1-bit tamper in aarch64 executable code -> E_NPKG_V3_PROOF_TAMPERED
    let mut tampered_a64 = npkg_v3.clone();
    tampered_a64[(structural.exec_text_off() as usize) + a64_exec_off] ^= 0x01;
    let err_a64 = verify_npkg_v3_with_lms_bound(
        &tampered_a64,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_stmts,
    )
    .expect_err("1-bit aarch64 code tamper must fail closed");
    assert_eq!(err_a64.code, E_NPKG_V3_PROOF_TAMPERED);

    // Negative control E: 1-bit tamper in embedded NLD1 proof table -> E_NPKG_V3_PROOF_TAMPERED
    let mut tampered_nld1 = npkg_v3.clone();
    let pt_end = (structural.proof_table_off() + structural.proof_table_len()) as usize;
    tampered_nld1[pt_end - 1] ^= 0x01;
    let err_nld1 = verify_npkg_v3_with_lms_bound(
        &tampered_nld1,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_stmts,
    )
    .expect_err("1-bit NLD1 proof tamper must fail closed");
    assert_eq!(err_nld1.code, E_NPKG_V3_PROOF_TAMPERED);

    // Negative control F: Dev CI LMS key (`DEV_CI_LMS_PUBKEY_BLAKE3`) refused fail-closed!
    let dev_signer = TestLmsH5::dev_ci_default();
    assert_eq!(
        *blake3::hash(&dev_signer.public_key_bytes()).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3
    );
    let dev_sig = dev_signer.sign(0, [0x99; 32], &sign_msg);
    let err_dev = verify_npkg_v3_with_lms_bound(
        &npkg_v3,
        &dev_signer.public_key(),
        &dev_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_stmts,
    )
    .expect_err("dev CI LMS key must be rejected in ProductionRelease custody");
    assert_eq!(err_dev.code, E_RELEASE_DEV_KEY_FORBIDDEN);

    // Negative control G: mismatched consumer-owned expected statement fails closed
    let mut wrong_stmts = expected_stmts.clone();
    wrong_stmts.insert(
        (
            IsaProfile::Aarch64Neon.as_str().to_owned(),
            KERNEL_SYM_NAME.to_owned(),
        ),
        OptionBNoStdExprAst::Sort(0),
    );
    assert!(
        verify_npkg_v3_with_lms_bound(
            &npkg_v3,
            &prod_pk,
            &prod_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &checkpoint,
            &wrong_stmts,
        )
        .is_err(),
        "wrong consumer statement must fail closed"
    );

    // Negative control H: `.unpkg` unverified container refused fail-closed
    let spec_hex = hex_encode(&spec_id);
    let contract_hex = hex_encode(&contract_id);
    let abi_hex = hex_encode(&abi_id);
    let unpkg = pack_fat_unpkg(FatPackInputs {
        package_name: "mantle_seal_verify_unverified".to_owned(),
        git_commit: None,
        evidence_scope: Some("unverified_unpkg_dev".to_owned()),
        semantic_admission: Some(false),
        spec_id: spec_hex.clone(),
        contract_id: contract_hex.clone(),
        slices: vec![FatSliceInput {
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id: spec_hex,
            contract_id: contract_hex,
            abi_id: abi_hex,
            artifact_bytes: &x86_elf,
            stack_bound_bytes: u32::try_from(x86_art.static_stack_bound_bytes).expect("stack"),
            verification_tier: Some(AUTHENTICATED_BYTES_TIER.to_owned()),
            symbols: vec![NpkgMetadataSymbol {
                name: KERNEL_SYM_NAME.to_owned(),
                vaddr: Some(ELF_TEXT_VADDR),
                exec_offset: Some(0),
                size_bytes: u32::try_from(x86_art.text_bytes.len()).expect("len"),
                stack_bound_bytes: u32::try_from(x86_art.static_stack_bound_bytes).expect("stack"),
                isa_required: IsaProfile::X86_64Avx2.as_str().to_owned(),
                artifact_blake3: Some(hex_encode(blake3::hash(&x86_art.text_bytes).as_bytes())),
                nssa_source: Some(KERNEL_REL_PATH.to_owned()),
                lean_proof: None,
                lean_def: None,
                verification_tier: Some(AUTHENTICATED_BYTES_TIER.to_owned()),
                evidence_scope: Some("unverified_unpkg_dev".to_owned()),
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
            &prod_sig,
            ReleaseKeyCustodyProfile::ProductionRelease,
            &checkpoint,
            &expected_stmts,
        )
        .is_err(),
        ".unpkg must be refused by .npkg v3 verifier"
    );
}

#[test]
fn fleet_mantle_seal_four_way_semantic_parity_oracle_ssa_aarch64_and_x86_64_silicon() {
    let root = repo_root();
    let ssa_src = fs::read_to_string(root.join(KERNEL_REL_PATH))
        .expect("read kernels/fleet/mantle_seal_verify.nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed = parse_store_world_ssa(&ssa_src, &reg).expect("parse mantle_seal_verify.nssa");
    let x86_art =
        compile_store_world_ssa_regalloc(&ssa_src, None).expect("compile x86_64 regalloc");
    let a64_art = lower_nssa_to_aarch64(&parsed).expect("compile aarch64");

    let vectors = build_exhaustive_test_vectors();
    assert!(
        vectors.len() >= 350,
        "expected >= 350 exhaustive vectors, got {}",
        vectors.len()
    );

    // Ensure every single decision code 0 and -1..=-11 is covered!
    let mut covered_codes = BTreeSet::new();
    for v in &vectors {
        covered_codes.insert(v.expected.decision);
    }
    for code in -12i64..=0i64 {
        assert!(
            covered_codes.contains(&code),
            "decision code {code} missing from test vector suite"
        );
    }

    // 1. Parity against `eval_store_world_ssa` AND `eval_a64_insts` (ARMv8-A)!
    const REQ_BASE: u64 = 0x10_0000;
    const AUDIT_BASE: u64 = 0x20_0000;
    const A64_SP: u64 = 0x80_0000;
    const A64_RET: u64 = 0xDEAD_BEEF_0000;

    for v in &vectors {
        // StoreWorld `.nssa` reference evaluator
        let mut sw_mem: BTreeMap<u64, u8> = BTreeMap::new();
        for (i, &b) in v.req.iter().enumerate() {
            sw_mem.insert(REQ_BASE + i as u64, b);
        }
        for i in 0..AUDIT_LEN {
            sw_mem.insert(AUDIT_BASE + i as u64, 0xAA);
        }
        let sw_rc = eval_store_world_ssa(
            &parsed,
            [REQ_BASE, AUDIT_BASE, v.req_len, v.flags],
            &mut sw_mem,
        )
        .unwrap_or_else(|e| panic!("eval_store_world_ssa failed on `{}`: {e:?}", v.label))
            as i64;
        let read_sw_u64 = |off: u64| -> u64 {
            let mut arr = [0u8; 8];
            for (k, slot) in arr.iter_mut().enumerate() {
                *slot = *sw_mem.get(&(AUDIT_BASE + off + k as u64)).unwrap_or(&0);
            }
            u64::from_le_bytes(arr)
        };
        let sw_audit = SealAudit {
            decision: read_sw_u64(0) as i64,
            diff_acc_or_offset: read_sw_u64(8),
            symlink_class: read_sw_u64(16),
            flags_checked: read_sw_u64(24),
        };
        assert_eq!(
            sw_rc, v.expected.decision,
            "eval_store_world_ssa rc mismatch on `{}`",
            v.label
        );
        assert_eq!(
            sw_audit, v.expected,
            "eval_store_world_ssa audit mismatch on `{}`",
            v.label
        );

        // Verify read-only contract on `%req`: zero mutations!
        for (i, &orig) in v.req.iter().enumerate() {
            assert_eq!(
                *sw_mem.get(&(REQ_BASE + i as u64)).unwrap_or(&0),
                orig,
                "kernel mutated read-only %req[{i}] on `{}`",
                v.label
            );
        }

        // AArch64 deterministic architectural interpreter (`eval_a64_insts`)
        let mut a64_st = A64EvalState::aapcs64_entry(
            &[REQ_BASE, AUDIT_BASE, v.req_len, v.flags],
            A64_SP,
            A64_RET,
        );
        a64_st.write_bytes(REQ_BASE, &v.req);
        a64_st.write_bytes(AUDIT_BASE, &[0xAAu8; AUDIT_LEN]);
        let done = eval_a64_insts(&a64_art.insts, a64_st, 200_000)
            .unwrap_or_else(|e| panic!("eval_a64_insts failed on `{}`: {e:?}", v.label));
        assert!(done.halted, "aarch64 kernel did not halt on `{}`", v.label);
        assert_eq!(done.sp, A64_SP, "aarch64 sp unbalanced on `{}`", v.label);
        let a64_rc = done.regs[0] as i64;
        let a64_audit = SealAudit {
            decision: done.read_mem_u64_le(AUDIT_BASE) as i64,
            diff_acc_or_offset: done.read_mem_u64_le(AUDIT_BASE + 8),
            symlink_class: done.read_mem_u64_le(AUDIT_BASE + 16),
            flags_checked: done.read_mem_u64_le(AUDIT_BASE + 24),
        };
        assert_eq!(
            a64_rc, v.expected.decision,
            "aarch64 rc mismatch on `{}`",
            v.label
        );
        assert_eq!(
            a64_audit, v.expected,
            "aarch64 audit mismatch on `{}`",
            v.label
        );
    }

    // 2. Live x86_64 native silicon execution with PROT_NONE guard pages & poisoned stack!
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    {
        let tmp = TempWorkDir::new("x86_64_silicon");
        let p_code = tmp.path().join("mantle_seal_verify.x86_64.bin");
        let p_vecs = tmp.path().join("vectors.bin");
        let p_c = tmp.path().join("harness.c");
        let p_s = tmp.path().join("trampoline.S");
        let p_exe = tmp.path().join("harness");

        fs::write(&p_code, &x86_art.text_bytes).expect("write x86_64 code");
        let mut blob = Vec::with_capacity(8 + vectors.len() * (REQ_LEN + 48));
        blob.extend_from_slice(&(vectors.len() as u64).to_le_bytes());
        for v in &vectors {
            blob.extend_from_slice(&v.req);
            blob.extend_from_slice(&v.req_len.to_le_bytes());
            blob.extend_from_slice(&v.flags.to_le_bytes());
            blob.extend_from_slice(&v.expected.decision.to_le_bytes());
            blob.extend_from_slice(&v.expected.diff_acc_or_offset.to_le_bytes());
            blob.extend_from_slice(&v.expected.symlink_class.to_le_bytes());
            blob.extend_from_slice(&v.expected.flags_checked.to_le_bytes());
        }
        fs::write(&p_vecs, &blob).expect("write vectors");
        fs::write(&p_c, HARNESS_C).expect("write harness.c");
        fs::write(&p_s, TRAMPOLINE_ASM).expect("write trampoline.S");

        let cc = find_c_compiler();
        let build = Command::new(&cc)
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&p_c)
            .arg(&p_s)
            .args(["-o"])
            .arg(&p_exe)
            .output()
            .expect("compile x86_64 silicon harness");
        assert!(
            build.status.success(),
            "x86_64 silicon harness compile failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );

        let run = Command::new(&p_exe)
            .arg(&p_code)
            .arg(&p_vecs)
            .output()
            .expect("run x86_64 silicon harness");
        let stdout = String::from_utf8_lossy(&run.stdout);
        let stderr = String::from_utf8_lossy(&run.stderr);
        assert!(
            run.status.success() && stdout.contains("MANTLE_SEAL_X86_64_SILICON_PASS"),
            "x86_64 silicon harness failed:\nstdout={stdout}\nstderr={stderr}"
        );
        print!("{stdout}");
    }

    println!(
        "MANTLE_SEAL_4WAY_PARITY_PASS: vectors={} codes_covered={}",
        vectors.len(),
        covered_codes.len()
    );
}
