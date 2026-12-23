#![forbid(unsafe_code)]
//! Fleet Security TCB E2E Suite: `onixos_rescue_guard.npkg` v3 (Fat `x86_64` + `aarch64`).
//!
//! Compiles `kernels/fleet/onixos_rescue_guard.nssa` to BOTH `x86_64` and `aarch64` via
//! `noble-lower`, packs a real fat multi-ISA `.npkg` v3 container with per-`(isa, symbol)`
//! embedded `NLD1` proof deltas and SP 800-208 production LMS signature, verifies it via
//! `#![no_std]` `NoStdLeanKernel` statement-bound CIC replay (`verify_npkg_v3_with_lms_bound`),
//! and proves 100% 4-way execution parity across:
//!   1. Reference Rust oracle
//!   2. `eval_store_world_ssa` (StoreWorld SSA reference interpreter)
//!   3. Live compiled `x86_64` native code under `PROT_NONE`-guarded `mmap(RX)` + stack poison
//!      + System V AMD64 callee-saved register canary audit
//!   4. Compiled `aarch64` native code via `eval_a64_insts` (ARMv8-A architectural interpreter)
//! plus exhaustive container security negative controls.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_lower::aarch64_lower::{eval_a64_insts, lower_nssa_to_aarch64, A64EvalState};
use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pack::elf::ElfKind;
use noble_pack::format::{
    hex_encode, FatPackInputs, FatSliceInput, NpkgMetadataSymbol, AUTHENTICATED_BYTES_TIER,
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_pack::isa::{IsaProfile, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64};
use noble_pack::unpkg::{pack_fat_unpkg, UNPKG_MAGIC};
use noble_pack::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes,
    ReleaseKeyCustodyProfile,
    DEV_CI_LMS_PUBKEY_BLAKE3,
    E_NPKG_V3_MISSING_EMBEDDED_NLD1,
    E_NPKG_V3_PROOF_TAMPERED,
    E_NPKG_V3_REPLAY_FAILED,
    E_NPKG_V3_STRUCTURAL_INVALID,
    E_RELEASE_DEV_KEY_FORBIDDEN,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};
use noble_verify_core::{
    checkpoint_base_env,
    BaseCheckpointRoots,
    BaseEnvCheckpoint,
    KernelCheckLimits,
    NpkgCoreIsaProfile,
    NpkgElfKind,
    NpkgFatLayoutMode,
    OptionBNoStdExprAst,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_witness_check::npkg_v3::{
    verify_npkg_v3_with_lms, verify_npkg_v3_with_lms_bound, NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
    NPKG_REPLAYED_UNBOUND_STATUS,
};
use serde_json::json;

const RESCUE_GUARD_NSSA_REL: &str = "kernels/fleet/onixos_rescue_guard.nssa";
const RESCUE_GUARD_SYM: &str = "onixos_rescue_guard";
const REQ_BYTES: usize = 64;
const AUDIT_BYTES: usize = 32;

// Mutation kinds
const KIND_DEPLOY_SWITCH: u64 = 1;
const KIND_CONTAINMENT_ACTION: u64 = 2;
const KIND_GC_PLAN: u64 = 3;
const KIND_FIREWALL_REWRITE: u64 = 4;

// Protected rescue allowlist bits
const BIT_SSHD: u64 = 1 << 0;
const BIT_RESCUE_IROH: u64 = 1 << 1;
const BIT_LOCAL_TTY: u64 = 1 << 2;
const BIT_FALLBACK_GRUB: u64 = 1 << 3;
const BIT_LAST_BLESSED_GEN: u64 = 1 << 4;
const BIT_OFFLINE_FIDO2_SLOT: u64 = 1 << 5;
const MANDATORY_ALLOWLIST_MASK: u64 = BIT_SSHD
    | BIT_RESCUE_IROH
    | BIT_LOCAL_TTY
    | BIT_FALLBACK_GRUB
    | BIT_LAST_BLESSED_GEN
    | BIT_OFFLINE_FIDO2_SLOT;
const FULL_ALLOWLIST_MASK: u64 = MANDATORY_ALLOWLIST_MASK;

// Decision / error codes
const ALLOW: i64 = 0;
const E_INVALID_MUTATION: i64 = -1;
const E_ALLOWLIST_WEAKENED: i64 = -2;
const E_PROTECTED_RESCUE_TARGETED: i64 = -3;
const E_INSUFFICIENT_RESCUE_CHANNELS: i64 = -4;
const E_GC_PROTECTED_GEN: i64 = -5;
const E_NO_ROLLBACK_WATCHDOG: i64 = -6;
const E_QUORUM_LOCKOUT: i64 = -7;
const E_NONZERO_RESERVED: i64 = -8;

// SP 800-208 H5 constants
const LMS_MAX_LEAVES: u32 = 32;
const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

// ELF64 layout constants
const ELF_TEXT_OFFSET: usize = 4096;
const ELF_TEXT_VADDR: u64 = 0x1000;
const PAGE_SIZE: usize = 4096;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWorkDir {
    path: PathBuf,
}

impl TempWorkDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "noble_rescue_guard_v3_{tag}_{}_{seq}",
            std::process::id()
        ));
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

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RescueMutationDesc {
    mutation_kind: u64,
    protected_allowlist_mask: u64,
    target_disable_mask: u64,
    remaining_rescue_channels: u64,
    gc_targets_blessed_or_current: u64,
    has_boot_bless_watchdog: u64,
    iphone_se_quorum_preserved: u64,
    reserved_zero: u64,
}

impl RescueMutationDesc {
    fn valid_deploy_switch() -> Self {
        Self {
            mutation_kind: KIND_DEPLOY_SWITCH,
            protected_allowlist_mask: FULL_ALLOWLIST_MASK,
            target_disable_mask: 0x0040, // non-protected app service
            remaining_rescue_channels: 3,
            gc_targets_blessed_or_current: 0,
            has_boot_bless_watchdog: 1,
            iphone_se_quorum_preserved: 1,
            reserved_zero: 0,
        }
    }

    fn to_bytes(self) -> [u8; REQ_BYTES] {
        let mut out = [0u8; REQ_BYTES];
        out[0..8].copy_from_slice(&self.mutation_kind.to_le_bytes());
        out[8..16].copy_from_slice(&self.protected_allowlist_mask.to_le_bytes());
        out[16..24].copy_from_slice(&self.target_disable_mask.to_le_bytes());
        out[24..32].copy_from_slice(&self.remaining_rescue_channels.to_le_bytes());
        out[32..40].copy_from_slice(&self.gc_targets_blessed_or_current.to_le_bytes());
        out[40..48].copy_from_slice(&self.has_boot_bless_watchdog.to_le_bytes());
        out[48..56].copy_from_slice(&self.iphone_se_quorum_preserved.to_le_bytes());
        out[56..64].copy_from_slice(&self.reserved_zero.to_le_bytes());
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct RescueAudit {
    decision_code: i64,
    violated_mask: u64,
    remaining_channels: u64,
    checked_kind: u64,
}

#[derive(Clone, Copy, Debug)]
struct TestCase {
    label: &'static str,
    req_bytes: [u8; REQ_BYTES],
    req_len: u64,
    flags: u64,
}

/// Reference Rust oracle matching `kernels/fleet/onixos_rescue_guard.nssa` 1-to-1.
fn oracle_onixos_rescue_guard(req: &[u8; REQ_BYTES], req_len: u64, flags: u64) -> RescueAudit {
    if req_len != REQ_BYTES as u64 {
        return RescueAudit {
            decision_code: E_INVALID_MUTATION,
            violated_mask: 0,
            remaining_channels: 0,
            checked_kind: 0,
        };
    }
    let kind = u64::from_le_bytes(req[0..8].try_into().expect("u64"));
    let allow_mask = u64::from_le_bytes(req[8..16].try_into().expect("u64"));
    let disable_mask = u64::from_le_bytes(req[16..24].try_into().expect("u64"));
    let rem_ch = u64::from_le_bytes(req[24..32].try_into().expect("u64"));
    let gc_prot = u64::from_le_bytes(req[32..40].try_into().expect("u64"));
    let watchdog = u64::from_le_bytes(req[40..48].try_into().expect("u64"));
    let quorum = u64::from_le_bytes(req[48..56].try_into().expect("u64"));
    let rsv = u64::from_le_bytes(req[56..64].try_into().expect("u64"));

    let (decision_code, violated_mask) = if !(1..=4).contains(&kind) {
        (E_INVALID_MUTATION, 0)
    } else if (allow_mask & MANDATORY_ALLOWLIST_MASK) != MANDATORY_ALLOWLIST_MASK {
        (
            E_ALLOWLIST_WEAKENED,
            (allow_mask & MANDATORY_ALLOWLIST_MASK) ^ MANDATORY_ALLOWLIST_MASK,
        )
    } else if (disable_mask & allow_mask) != 0 {
        (E_PROTECTED_RESCUE_TARGETED, disable_mask & allow_mask)
    } else if rem_ch < 2 {
        (E_INSUFFICIENT_RESCUE_CHANNELS, 0)
    } else if gc_prot != 0 {
        (E_GC_PROTECTED_GEN, 0)
    } else if kind != KIND_GC_PLAN && watchdog != 1 {
        (E_NO_ROLLBACK_WATCHDOG, 0)
    } else if quorum != 1 {
        (E_QUORUM_LOCKOUT, 0)
    } else if (rsv | flags) != 0 {
        (E_NONZERO_RESERVED, 0)
    } else {
        (ALLOW, 0)
    };

    RescueAudit {
        decision_code,
        violated_mask,
        remaining_channels: rem_ch,
        checked_kind: kind,
    }
}

/// SP 800-208 H5 (`LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8`) test signer.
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
        // Distinct non-dev production test key (never matches DEV_CI_LMS_PUBKEY_BLAKE3).
        Self::from_seed([0x61; 16], [0x73; 32])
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

    fn core_public_key(&self) -> LmsPublicKey {
        LmsPublicKey::from_bytes(&self.public_key_bytes()).expect("valid core LMS pk")
    }

    fn sign_core(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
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

fn minimal_base_ndjson() -> &'static str {
    concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"OnixRescueAntiLockoutBase\"}}\n",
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

fn expected_rescue_prop_stmt() -> OptionBNoStdExprAst {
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
    .expect("checkpoint base env");
    let base_decls: BTreeSet<String> = ["OnixRescueAntiLockoutBase".to_string()]
        .into_iter()
        .collect();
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
            .expect("encode NLD1");
        out.push((thm.to_owned(), nld1));
    }
    (checkpoint, out)
}

/// Builds a W^X-clean ELF64 `ET_DYN` carrier for `e_machine` (`EM_X86_64` or `EM_AARCH64`)
/// containing exact-sized compiled machine code in a page-aligned `PF_R | PF_X` `PT_LOAD` segment
/// (zero unverified trailing RX bytes) and a non-executable `PT_GNU_STACK`.
fn build_wx_clean_elf64_dyn(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let mut elf = vec![0u8; ELF_TEXT_OFFSET + code.len()];
    elf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

    // phdr[0]: PT_LOAD (PF_R | PF_X = 5) covering exact [0x1000..0x1000+code.len())
    let p0 = 64usize;
    let seg_sz = u64::try_from(code.len()).expect("seg_sz u64");
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    elf[p0 + 4..p0 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    elf[p0 + 8..p0 + 16].copy_from_slice(&(ELF_TEXT_OFFSET as u64).to_le_bytes());
    elf[p0 + 16..p0 + 24].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p0 + 24..p0 + 32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&seg_sz.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&seg_sz.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&(PAGE_SIZE as u64).to_le_bytes());

    // phdr[1]: PT_GNU_STACK (PF_R | PF_W = 6, non-executable W^X clean)
    let p1 = 64usize + 56usize;
    elf[p1..p1 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes()); // PT_GNU_STACK
    elf[p1 + 4..p1 + 8].copy_from_slice(&6u32.to_le_bytes()); // PF_R | PF_W

    elf[ELF_TEXT_OFFSET..ELF_TEXT_OFFSET + code.len()].copy_from_slice(code);
    elf
}

/// Encodes a canonical `NFAT\x01\x00\x00\x00` multi-ISA payload directory for fat `.npkg` v3.
fn build_nfat_payload(slices: &[(IsaProfile, &[u8])]) -> Vec<u8> {
    let dir_len = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut payload = vec![0u8; dir_len];
    payload[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    payload[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(isa, bytes)) in slices.iter().enumerate() {
        let off = align_up(payload.len(), 8);
        payload.resize(off, 0);
        let b3 = *blake3::hash(bytes).as_bytes();
        payload.extend_from_slice(bytes);

        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        payload[rec..rec + 4].copy_from_slice(&isa.wire_id().to_le_bytes());
        payload[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        payload[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        payload[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    payload
}

/// System V AMD64 trampoline with 8 KiB `0xA5A5A5A5DEADBEEF` stack poisoning and
/// 6-callee-saved register canary verification (`rbx`, `rbp`, `r12..r15`).
const RESCUE_TRAMPOLINE_ASM: &str = r#"
.text
.p2align 4
.globl call_rescue_guard_checked
.type call_rescue_guard_checked, @function
call_rescue_guard_checked:
    # rdi = fn_ptr
    # rsi = arg0 (%req)
    # rdx = arg1 (%audit)
    # rcx = arg2 (%req_len)
    # r8  = arg3 (%flags)
    # r9  = clobber_mask_out*
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    pushq %r9

    movq %rdi, %r12
    movq %rsi, %r13
    movq %rdx, %r14
    movq %rcx, %r15
    movq %r8,  %rbx

    subq $8192, %rsp
    movq %rsp, %rdi
    movabsq $0xA5A5A5A5DEADBEEF, %rax
    movl $1024, %ecx
    cld
    rep stosq
    addq $8192, %rsp

    movq %r12, %rax
    movq %r13, %rdi
    movq %r14, %rsi
    movq %r15, %rdx
    movq %rbx, %rcx

    movabsq $0x1111222233334444, %rbx
    movabsq $0x5555666677778888, %rbp
    movabsq $0x9999AAAABBBBCCCC, %r12
    movabsq $0xDDDDEEEEFFFF0123, %r13
    movabsq $0x456789ABCDEF0123, %r14
    movabsq $0xFEDCBA9876543210, %r15

    callq *%rax

    xorl %r11d, %r11d
    movabsq $0x1111222233334444, %r10
    cmpq %r10, %rbx
    je 1f
    orl $1, %r11d
1:
    movabsq $0x5555666677778888, %r10
    cmpq %r10, %rbp
    je 2f
    orl $2, %r11d
2:
    movabsq $0x9999AAAABBBBCCCC, %r10
    cmpq %r10, %r12
    je 3f
    orl $4, %r11d
3:
    movabsq $0xDDDDEEEEFFFF0123, %r10
    cmpq %r10, %r13
    je 4f
    orl $8, %r11d
4:
    movabsq $0x456789ABCDEF0123, %r10
    cmpq %r10, %r14
    je 5f
    orl $16, %r11d
5:
    movabsq $0xFEDCBA9876543210, %r10
    cmpq %r10, %r15
    je 6f
    orl $32, %r11d
6:
    popq %r9
    movq %r11, (%r9)
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_rescue_guard_checked, .-call_rescue_guard_checked
.section .note.GNU-stack,"",@progbits
"#;

/// C99 `PROT_NONE`-guarded `mmap(RX)` live runner executing compiled `x86_64` code over all
/// binary test cases (each 80 B in: `req[64]`, `req_len: u64`, `flags: u64`; each 48 B out:
/// `ret: i64`, `audit[4]: u64`, `clobber_mask: u64`).
const RESCUE_HARNESS_C: &str = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

extern int64_t call_rescue_guard_checked(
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

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    size_t code_sz = 0;
    void *fn = map_rx_guarded(argv[1], &code_sz);
    if (!fn) { fprintf(stderr, "map_rx_guarded failed\n"); return 3; }

    FILE *fin = fopen(argv[2], "rb");
    if (!fin) { fprintf(stderr, "open input vectors failed\n"); return 4; }
    FILE *fout = fopen(argv[3], "wb");
    if (!fout) { fclose(fin); fprintf(stderr, "open output results failed\n"); return 5; }

    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    uint8_t *req_arena = mmap(NULL, 3 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    uint8_t *aud_arena = mmap(NULL, 3 * pg, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (req_arena == MAP_FAILED || aud_arena == MAP_FAILED) return 6;
    if (mprotect(req_arena + pg, pg, PROT_READ | PROT_WRITE) != 0) return 7;
    if (mprotect(aud_arena + pg, pg, PROT_READ | PROT_WRITE) != 0) return 8;

    uint8_t in_rec[80];
    while (fread(in_rec, 1, sizeof(in_rec), fin) == sizeof(in_rec)) {
        uint64_t req_len = 0, flags = 0;
        memcpy(&req_len, in_rec + 64, 8);
        memcpy(&flags, in_rec + 72, 8);

        /* Place %req flush against right PROT_NONE guard page! When req_len != 64,
           even a 1-byte read at req[0] (when req_len==0) or req[63] (when req_len==63)
           will fault immediately on PROT_NONE! */
        size_t copy_n = (req_len <= 64) ? (size_t)req_len : 64;
        uint8_t *req_ptr = (req_arena + 2 * pg) - copy_n;
        if (copy_n > 0) {
            memcpy(req_ptr, in_rec, copy_n);
        }

        /* Place %audit (32 B) flush against right PROT_NONE guard page and pre-poison! */
        uint8_t *aud_ptr = (aud_arena + 2 * pg) - 32;
        memset(aud_ptr, 0xEE, 32);

        uint64_t clobber = 0;
        int64_t ret = call_rescue_guard_checked(fn, req_ptr, aud_ptr, req_len, flags, &clobber);

        uint8_t out_rec[48];
        memcpy(out_rec, &ret, 8);
        memcpy(out_rec + 8, aud_ptr, 32);
        memcpy(out_rec + 40, &clobber, 8);
        if (fwrite(out_rec, 1, sizeof(out_rec), fout) != sizeof(out_rec)) return 9;
    }

    fclose(fin);
    fclose(fout);
    return 0;
}
"#;

fn run_live_x86_64_batch(code_bytes: &[u8], cases: &[TestCase]) -> Vec<(i64, RescueAudit, u64)> {
    let tmp = TempWorkDir::new("x86_live");
    let bin_path = tmp.path().join("onixos_rescue_guard.x86_64.bin");
    let asm_path = tmp.path().join("trampoline.S");
    let c_path = tmp.path().join("harness.c");
    let exe_path = tmp.path().join("rescue_guard_runner");
    let in_path = tmp.path().join("cases.in.bin");
    let out_path = tmp.path().join("cases.out.bin");

    fs::write(&bin_path, code_bytes).expect("write x86_64 bin");
    fs::write(&asm_path, RESCUE_TRAMPOLINE_ASM).expect("write trampoline.S");
    fs::write(&c_path, RESCUE_HARNESS_C).expect("write harness.c");

    let mut in_buf = Vec::with_capacity(cases.len() * 80);
    for c in cases {
        in_buf.extend_from_slice(&c.req_bytes);
        in_buf.extend_from_slice(&c.req_len.to_le_bytes());
        in_buf.extend_from_slice(&c.flags.to_le_bytes());
    }
    fs::write(&in_path, &in_buf).expect("write input cases");

    let cc = find_c_compiler();
    let comp = Command::new(&cc)
        .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(&c_path)
        .arg(&asm_path)
        .arg("-o")
        .arg(&exe_path)
        .output()
        .expect("compile x86_64 live harness");
    assert!(
        comp.status.success(),
        "C harness compile failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(&bin_path)
        .arg(&in_path)
        .arg(&out_path)
        .output()
        .expect("execute live x86_64 rescue guard harness");
    assert!(
        run.status.success(),
        "live x86_64 runner failed (exit={:?}):\nstdout:\n{}\nstderr:\n{}",
        run.status.code(),
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    let out_buf = fs::read(&out_path).expect("read harness outputs");
    assert_eq!(out_buf.len(), cases.len() * 48);

    let mut results = Vec::with_capacity(cases.len());
    for chunk in out_buf.chunks_exact(48) {
        let ret = i64::from_le_bytes(chunk[0..8].try_into().expect("ret"));
        let decision_code = i64::from_le_bytes(chunk[8..16].try_into().expect("dec"));
        let violated_mask = u64::from_le_bytes(chunk[16..24].try_into().expect("viol"));
        let remaining_channels = u64::from_le_bytes(chunk[24..32].try_into().expect("rem"));
        let checked_kind = u64::from_le_bytes(chunk[32..40].try_into().expect("kind"));
        let clobber = u64::from_le_bytes(chunk[40..48].try_into().expect("clobber"));
        results.push((
            ret,
            RescueAudit {
                decision_code,
                violated_mask,
                remaining_channels,
                checked_kind,
            },
            clobber,
        ));
    }
    results
}

fn build_exhaustive_test_cases() -> Vec<TestCase> {
    let mut cases = Vec::new();
    let base = RescueMutationDesc::valid_deploy_switch();

    // --- Positive ALLOW cases across all 4 mutation kinds ---
    cases.push(TestCase {
        label: "allow_deploy_switch_full_allowlist",
        req_bytes: base.to_bytes(),
        req_len: 64,
        flags: 0,
    });
    cases.push(TestCase {
        label: "allow_containment_action_with_watchdog",
        req_bytes: RescueMutationDesc {
            mutation_kind: KIND_CONTAINMENT_ACTION,
            has_boot_bless_watchdog: 1,
            target_disable_mask: 0xFF00,
            remaining_rescue_channels: 2,
            ..base
        }
        .to_bytes(),
        req_len: 64,
        flags: 0,
    });
    cases.push(TestCase {
        label: "allow_gc_plan_no_watchdog_needed",
        req_bytes: RescueMutationDesc {
            mutation_kind: KIND_GC_PLAN,
            has_boot_bless_watchdog: 0,
            target_disable_mask: 0,
            remaining_rescue_channels: 4,
            ..base
        }
        .to_bytes(),
        req_len: 64,
        flags: 0,
    });
    cases.push(TestCase {
        label: "allow_firewall_rewrite_with_watchdog",
        req_bytes: RescueMutationDesc {
            mutation_kind: KIND_FIREWALL_REWRITE,
            has_boot_bless_watchdog: 1,
            target_disable_mask: 0x0080,
            remaining_rescue_channels: 2,
            ..base
        }
        .to_bytes(),
        req_len: 64,
        flags: 0,
    });
    // S3 hardening: nonzero flags MUST fail closed (-8 = E_NONZERO_RESERVED)
    cases.push(TestCase {
        label: "deny_nonzero_flags_fail_closed",
        req_bytes: base.to_bytes(),
        req_len: 64,
        flags: 0xDEAD_BEEF,
    });
    // S3 hardening: missing bit 5 (offline-fido2-slot) in Law 1 MUST fail closed (-2)
    cases.push(TestCase {
        label: "deny_allowlist_missing_offline_fido2_slot",
        req_bytes: RescueMutationDesc {
            protected_allowlist_mask: FULL_ALLOWLIST_MASK ^ BIT_OFFLINE_FIDO2_SLOT,
            ..base
        }
        .to_bytes(),
        req_len: 64,
        flags: 0,
    });
    // S3 hardening: missing watchdog on CONTAINMENT_ACTION & FIREWALL_REWRITE MUST fail closed (-6)
    cases.push(TestCase {
        label: "deny_containment_no_watchdog",
        req_bytes: RescueMutationDesc {
            mutation_kind: KIND_CONTAINMENT_ACTION,
            has_boot_bless_watchdog: 0,
            ..base
        }
        .to_bytes(),
        req_len: 64,
        flags: 0,
    });
    cases.push(TestCase {
        label: "deny_firewall_rewrite_no_watchdog",
        req_bytes: RescueMutationDesc {
            mutation_kind: KIND_FIREWALL_REWRITE,
            has_boot_bless_watchdog: 0,
            ..base
        }
        .to_bytes(),
        req_len: 64,
        flags: 0,
    });

    // --- Negative -1: Bad length (req_len != 64) ---
    for &(label, bad_len) in &[
        ("deny_bad_len_0", 0u64),
        ("deny_bad_len_1", 1u64),
        ("deny_bad_len_63", 63u64),
        ("deny_bad_len_65", 65u64),
        ("deny_bad_len_128", 128u64),
        ("deny_bad_len_u64_max", u64::MAX),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: base.to_bytes(),
            req_len: bad_len,
            flags: 0,
        });
    }

    // --- Negative -1: Invalid mutation_kind ---
    for &(label, bad_kind) in &[
        ("deny_kind_0", 0u64),
        ("deny_kind_5", 5u64),
        ("deny_kind_99", 99u64),
        ("deny_kind_u64_max", u64::MAX),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: RescueMutationDesc {
                mutation_kind: bad_kind,
                ..base
            }
            .to_bytes(),
            req_len: 64,
            flags: 0,
        });
    }

    // --- Negative -2: Weakened protected_allowlist_mask ---
    for &(label, weak_mask) in &[
        (
            "deny_allowlist_missing_sshd",
            FULL_ALLOWLIST_MASK ^ BIT_SSHD,
        ),
        (
            "deny_allowlist_missing_rescue_iroh",
            FULL_ALLOWLIST_MASK ^ BIT_RESCUE_IROH,
        ),
        (
            "deny_allowlist_missing_local_tty",
            FULL_ALLOWLIST_MASK ^ BIT_LOCAL_TTY,
        ),
        (
            "deny_allowlist_missing_fallback_grub",
            FULL_ALLOWLIST_MASK ^ BIT_FALLBACK_GRUB,
        ),
        (
            "deny_allowlist_missing_last_blessed_gen",
            FULL_ALLOWLIST_MASK ^ BIT_LAST_BLESSED_GEN,
        ),
        ("deny_allowlist_zero", 0u64),
        ("deny_allowlist_only_fido2", BIT_OFFLINE_FIDO2_SLOT),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: RescueMutationDesc {
                protected_allowlist_mask: weak_mask,
                ..base
            }
            .to_bytes(),
            req_len: 64,
            flags: 0,
        });
    }

    // --- Negative -3: Targeting protected rescue units ---
    for &(label, disable_mask) in &[
        ("deny_target_sshd", BIT_SSHD),
        ("deny_target_onixos_rescue_iroh", BIT_RESCUE_IROH),
        ("deny_target_local_tty", BIT_LOCAL_TTY),
        ("deny_target_fallback_grub", BIT_FALLBACK_GRUB),
        ("deny_target_last_blessed_gen", BIT_LAST_BLESSED_GEN),
        ("deny_target_offline_fido2_slot", BIT_OFFLINE_FIDO2_SLOT),
        (
            "deny_target_multi_protected_plus_unprotected",
            BIT_SSHD | BIT_LOCAL_TTY | BIT_LAST_BLESSED_GEN | 0x0040,
        ),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: RescueMutationDesc {
                target_disable_mask: disable_mask,
                ..base
            }
            .to_bytes(),
            req_len: 64,
            flags: 0,
        });
    }

    // --- Negative -4: Insufficient rescue channels (< 2), including break-glass flag attempt ---
    for &(label, rem_ch, flags) in &[
        ("deny_channels_0", 0u64, 0u64),
        ("deny_channels_1", 1u64, 0u64),
        ("deny_channels_1_breakglass_flag_rejected", 1u64, 1u64),
        (
            "deny_channels_0_breakglass_all_bits_rejected",
            0u64,
            u64::MAX,
        ),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: RescueMutationDesc {
                remaining_rescue_channels: rem_ch,
                ..base
            }
            .to_bytes(),
            req_len: 64,
            flags,
        });
    }

    // --- Negative -5: GC targets blessed or current generation ---
    for &(label, kind, gc_val) in &[
        ("deny_gc_plan_targets_blessed", KIND_GC_PLAN, 1u64),
        ("deny_deploy_targets_blessed_gc", KIND_DEPLOY_SWITCH, 1u64),
        (
            "deny_containment_targets_blessed_gc",
            KIND_CONTAINMENT_ACTION,
            2u64,
        ),
        (
            "deny_firewall_targets_blessed_gc",
            KIND_FIREWALL_REWRITE,
            u64::MAX,
        ),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: RescueMutationDesc {
                mutation_kind: kind,
                gc_targets_blessed_or_current: gc_val,
                ..base
            }
            .to_bytes(),
            req_len: 64,
            flags: 0,
        });
    }

    // --- Negative -6: Missing boot-bless rollback watchdog on DEPLOY_SWITCH ---
    for &(label, wd) in &[
        ("deny_deploy_no_watchdog_0", 0u64),
        ("deny_deploy_invalid_watchdog_2", 2u64),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: RescueMutationDesc {
                mutation_kind: KIND_DEPLOY_SWITCH,
                has_boot_bless_watchdog: wd,
                ..base
            }
            .to_bytes(),
            req_len: 64,
            flags: 0,
        });
    }

    // --- Negative -7: iPhone SE quorum lockout ---
    for &(label, kind, q) in &[
        ("deny_quorum_lockout_deploy_0", KIND_DEPLOY_SWITCH, 0u64),
        (
            "deny_quorum_lockout_containment_0",
            KIND_CONTAINMENT_ACTION,
            0u64,
        ),
        ("deny_quorum_lockout_gc_0", KIND_GC_PLAN, 0u64),
        (
            "deny_quorum_lockout_firewall_2",
            KIND_FIREWALL_REWRITE,
            2u64,
        ),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: RescueMutationDesc {
                mutation_kind: kind,
                iphone_se_quorum_preserved: q,
                ..base
            }
            .to_bytes(),
            req_len: 64,
            flags: 0,
        });
    }

    // --- Negative -8: Non-zero reserved field ---
    for &(label, rsv) in &[
        ("deny_reserved_1", 1u64),
        ("deny_reserved_msb", 1u64 << 63),
        ("deny_reserved_u64_max", u64::MAX),
    ] {
        cases.push(TestCase {
            label,
            req_bytes: RescueMutationDesc {
                reserved_zero: rsv,
                ..base
            }
            .to_bytes(),
            req_len: 64,
            flags: 0,
        });
    }

    // --- Deterministic PRNG fuzz matrix (256 mixed valid/invalid descriptors) ---
    let mut rng_state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || -> u64 {
        rng_state = rng_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut x = rng_state;
        x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        x ^ (x >> 31)
    };
    for i in 0..256u64 {
        let kind = (next_u64() % 6) as u64; // 0..=5 (includes invalid 0 and 5)
        let allow_mask = if (i % 5) == 0 {
            next_u64() & 0x3F
        } else {
            MANDATORY_ALLOWLIST_MASK | (next_u64() & 0x20)
        };
        let disable_mask = if (i % 4) == 0 {
            next_u64() & 0xFF
        } else {
            (next_u64() & 0xFF) << 6
        };
        let rem_ch = next_u64() % 5;
        let gc_prot = if (i % 7) == 0 { 1 } else { 0 };
        let watchdog = next_u64() % 3;
        let quorum = if (i % 6) == 0 { 0 } else { 1 };
        let rsv = if (i % 11) == 0 { next_u64() | 1 } else { 0 };
        let req_len = if (i % 17) == 0 { next_u64() % 80 } else { 64 };
        let desc = RescueMutationDesc {
            mutation_kind: kind,
            protected_allowlist_mask: allow_mask,
            target_disable_mask: disable_mask,
            remaining_rescue_channels: rem_ch,
            gc_targets_blessed_or_current: gc_prot,
            has_boot_bless_watchdog: watchdog,
            iphone_se_quorum_preserved: quorum,
            reserved_zero: rsv,
        };
        cases.push(TestCase {
            label: "fuzz_case",
            req_bytes: desc.to_bytes(),
            req_len,
            flags: next_u64(),
        });
    }

    cases
}

#[test]
fn onixos_rescue_guard_fat_x86_64_aarch64_npkg_v3_and_security_controls() {
    let root = repo_root();
    let nssa_src =
        fs::read_to_string(root.join(RESCUE_GUARD_NSSA_REL)).expect("read rescue guard .nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // 1. Parse canonical StoreWorld .nssa IR
    let prog = parse_store_world_ssa(&nssa_src, &reg).expect("parse onixos_rescue_guard.nssa");
    assert_eq!(prog.fn_name(), RESCUE_GUARD_SYM);

    // 2. Compile to BOTH x86_64 AND aarch64 via `noble-lower`
    let x86_fast =
        compile_store_world_ssa_fast(&nssa_src, &reg).expect("compile x86_64 (fast_codegen)");
    let x86_regalloc = compile_store_world_ssa_regalloc(&nssa_src, Some(RESCUE_GUARD_SYM))
        .expect("compile x86_64 (regalloc)");
    assert!(!x86_fast.text_bytes.is_empty());
    assert!(!x86_regalloc.text_bytes.is_empty());

    let a64 = lower_nssa_to_aarch64(&prog).expect("lower onixos_rescue_guard to aarch64");
    assert!(!a64.bytes.is_empty());
    assert_eq!(
        a64.bytes.len() % 4,
        0,
        "aarch64 machine code must be 4-byte aligned"
    );
    assert!(
        a64.lap_roundtrip_verified,
        "aarch64 LAP decode roundtrip must pass"
    );
    assert!(
        a64.aapcs64_callee_saved_audit_passed,
        "aarch64 AAPCS64 callee-saved audit must pass"
    );

    let x86_code = &x86_fast.text_bytes;
    let a64_code = &a64.bytes;
    let x86_stack_bound = u32::try_from(x86_fast.static_stack_bound_bytes).expect("x86 stack u32");
    let a64_stack_bound = a64.static_stack_bound_bytes;

    // 3. Build real fat `x86_64` + `aarch64` `.npkg` v3 container with embedded `NLD1` proof deltas
    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, x86_code);
    let a64_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_AARCH64, a64_code);
    let fat_payload = build_nfat_payload(&[
        (IsaProfile::X86_64Baseline, &x86_elf),
        (IsaProfile::Aarch64Neon, &a64_elf),
    ]);

    // Page-align each ISA slice inside `exec_text` with zero-only cross-ISA gap padding.
    let mut fat_exec_text = Vec::new();
    let x86_exec_off = 0u32;
    fat_exec_text.extend_from_slice(x86_code);
    let a64_exec_off_usize = align_up(fat_exec_text.len(), PAGE_SIZE);
    fat_exec_text.resize(a64_exec_off_usize, 0);
    let a64_exec_off = u32::try_from(a64_exec_off_usize).expect("a64_exec_off u32");
    fat_exec_text.extend_from_slice(a64_code);

    let x86_root = "OnixOS.RescueGuard.x86_64_spec_verified";
    let a64_root = "OnixOS.RescueGuard.aarch64_spec_verified";
    let (base_checkpoint, deltas) = build_base_and_symbol_deltas(&[x86_root, a64_root]);
    let x86_nld1 = &deltas[0].1;
    let a64_nld1 = &deltas[1].1;

    let spec_id = *blake3::hash(
        format!("noble-spec/v1:onixos_rescue_guard:{}", x86_fast.ssa_blake3).as_bytes(),
    )
    .as_bytes();
    let contract_id =
        *blake3::hash(b"noble-contract/v1:onixos_rescue_guard:4-anti-lockout-laws").as_bytes();
    let abi_id =
        *blake3::hash(b"noble-abi/v1:store-world-4arg:req64-audit32:x86_64+aarch64").as_bytes();
    let metadata_bytes = serde_json::to_vec(&json!({
        "schema": "npkg-v3-metadata/v1",
        "package": "onixos_rescue_guard.npkg",
        "symbol": RESCUE_GUARD_SYM,
        "ssa_blake3": x86_fast.ssa_blake3,
        "isa_slices": ["x86_64-baseline", "aarch64-neon"],
        "x86_64_bytes": x86_code.len(),
        "aarch64_bytes": a64_code.len(),
        "spec_id": hex_encode(&spec_id),
        "contract_id": hex_encode(&contract_id),
        "abi_id": hex_encode(&abi_id),
    }))
    .expect("metadata json");

    let pack_syms = [
        PackV3SymbolInput {
            name: RESCUE_GUARD_SYM,
            exec_offset: x86_exec_off,
            size_bytes: u32::try_from(x86_code.len()).expect("x86 size u32"),
            stack_bound_bytes: x86_stack_bound,
            isa_profile: IsaProfile::X86_64Baseline,
            spec_id,
            target_root: x86_root,
            nld1_bytes: x86_nld1,
        },
        PackV3SymbolInput {
            name: RESCUE_GUARD_SYM,
            exec_offset: a64_exec_off,
            size_bytes: u32::try_from(a64_code.len()).expect("a64 size u32"),
            stack_bound_bytes: a64_stack_bound,
            isa_profile: IsaProfile::Aarch64Neon,
            spec_id,
            target_root: a64_root,
            nld1_bytes: a64_nld1,
        },
    ];

    let (npkg_v3, summary) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &fat_exec_text,
        payload_bytes: &fat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &pack_syms,
    })
    .expect("pack fat x86_64 + aarch64 .npkg v3");
    assert_eq!(&npkg_v3[0..8], b"NPKG\x03\x00\x00\x00");
    assert_eq!(summary.symbol_count, 2);

    // Cross-check byte-for-byte parity between `pack_npkg_v3` and `build_npkg_v3_bytes`.
    let core_syms = [
        NpkgV3BuildSymbol {
            name: RESCUE_GUARD_SYM,
            exec_offset: x86_exec_off,
            size_bytes: u32::try_from(x86_code.len()).expect("x86 size u32"),
            stack_bound_bytes: x86_stack_bound,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id,
            target_root: x86_root,
            nld1_bytes: x86_nld1,
        },
        NpkgV3BuildSymbol {
            name: RESCUE_GUARD_SYM,
            exec_offset: a64_exec_off,
            size_bytes: u32::try_from(a64_code.len()).expect("a64 size u32"),
            stack_bound_bytes: a64_stack_bound,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id,
            target_root: a64_root,
            nld1_bytes: a64_nld1,
        },
    ];
    let core_npkg_v3 = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &fat_exec_text,
        payload_bytes: &fat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &core_syms,
    })
    .expect("build_npkg_v3_bytes fat x86_64 + aarch64");
    assert_eq!(
        npkg_v3, core_npkg_v3,
        "pack_npkg_v3 and build_npkg_v3_bytes must emit bit-identical fat .npkg v3 bytes"
    );

    // 4. Sign with non-dev production SP 800-208 LMS key and run `verify_npkg_v3_with_lms_bound`
    let prod_signer = TestLmsH5::production_fleet_signer();
    assert_ne!(
        *blake3::hash(&prod_signer.public_key_bytes()).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3
    );
    let prod_pk = prod_signer.core_public_key();
    let structural = verify_npkg_v3_structural_bytes(&npkg_v3).expect("structural fat v3");
    assert!(structural.is_fat_multi_isa());
    assert_eq!(structural.fat_slices().len(), 2);
    let sig_msg = structural.canonical_lms_signing_message_v3();
    let prod_sig = prod_signer.sign_core(0, *blake3::hash(&sig_msg).as_bytes(), &sig_msg);

    // Unbound replay MUST NEVER mint admitted=true or spec_verified=true.
    let unbound = verify_npkg_v3_with_lms(
        &npkg_v3,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
    )
    .expect("unbound replay completes structurally");
    assert_eq!(unbound.status(), NPKG_REPLAYED_UNBOUND_STATUS);
    assert!(!unbound.admitted());
    assert!(!unbound.spec_verified());
    assert_eq!(unbound.replayed_symbol_count(), 2);
    assert_eq!(unbound.verified_symbol_count(), 0);

    // Consumer-owned expected statements covering BOTH x86_64-baseline and aarch64-neon slices.
    let mut expected_stmts = BTreeMap::new();
    expected_stmts.insert(
        (
            NpkgCoreIsaProfile::X86_64Baseline.as_str().to_owned(),
            RESCUE_GUARD_SYM.to_owned(),
        ),
        expected_rescue_prop_stmt(),
    );
    expected_stmts.insert(
        (
            NpkgCoreIsaProfile::Aarch64Neon.as_str().to_owned(),
            RESCUE_GUARD_SYM.to_owned(),
        ),
        expected_rescue_prop_stmt(),
    );

    let verify_started = Instant::now();
    let witness = verify_npkg_v3_with_lms_bound(
        &npkg_v3,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect("fat x86_64+aarch64 .npkg v3 must replay & admit cleanly");
    let verify_ms = verify_started.elapsed().as_secs_f64() * 1000.0;

    // Statement-bound replay only: these theorems are not bound to the shipped
    // bytes (audit C2/L1), so the witness is honestly not admitted.
    assert_eq!(witness.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    assert!(!witness.code_bound());
    assert!(witness.statement_bound());
    assert!(!witness.admitted());
    assert!(!witness.verified());
    assert!(!witness.spec_verified());
    assert!(witness.live_replayed());
    assert!(!witness.independent_kernel_verified());
    assert_eq!(witness.exported_symbol_count(), 2);
    assert_eq!(witness.replayed_symbol_count(), 2);
    assert_eq!(witness.verified_symbol_count(), 0);

    println!(
        "RESCUE_GUARD_NPKG_V3: x86_64_bytes={} (regalloc={}) aarch64_bytes={} npkg_v3_bytes={} x86_nld1_bytes={} a64_nld1_bytes={} cold_verify_ms={verify_ms:.3}",
        x86_code.len(),
        x86_regalloc.text_bytes.len(),
        a64_code.len(),
        npkg_v3.len(),
        x86_nld1.len(),
        a64_nld1.len(),
    );

    // 5. Container security negative controls
    // 6a. 1-byte code tamper in x86_64 slice -> rejected fail-closed (`E_NPKG_V3_PROOF_TAMPERED`)
    let mut tampered_x86 = npkg_v3.clone();
    tampered_x86[structural.exec_text_off() as usize] ^= 0x01;
    let err_x86 = verify_npkg_v3_with_lms_bound(
        &tampered_x86,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect_err("1-byte x86_64 code tamper MUST fail closed");
    assert_eq!(err_x86.code, E_NPKG_V3_PROOF_TAMPERED);

    // 6b. 1-byte code tamper in aarch64 slice -> rejected fail-closed (`E_NPKG_V3_PROOF_TAMPERED`)
    let mut tampered_a64 = npkg_v3.clone();
    let a64_abs_off = (structural.exec_text_off() as usize) + a64_exec_off_usize;
    tampered_a64[a64_abs_off] ^= 0x01;
    let err_a64 = verify_npkg_v3_with_lms_bound(
        &tampered_a64,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect_err("1-byte aarch64 code tamper MUST fail closed");
    assert_eq!(err_a64.code, E_NPKG_V3_PROOF_TAMPERED);

    // 6c. 1-byte NLD1 proof table tamper -> rejected fail-closed (`E_NPKG_V3_PROOF_TAMPERED`)
    let mut tampered_nld1 = npkg_v3.clone();
    let pt_end = (structural.proof_table_off() + structural.proof_table_len()) as usize;
    tampered_nld1[pt_end - 1] ^= 0x01;
    let err_nld1 = verify_npkg_v3_with_lms_bound(
        &tampered_nld1,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect_err("1-byte NLD1 proof tamper MUST fail closed");
    assert_eq!(err_nld1.code, E_NPKG_V3_PROOF_TAMPERED);

    // 6d. DEV_CI_LMS_PUBKEY_BLAKE3 rejected fail-closed (`E_RELEASE_DEV_KEY_FORBIDDEN`)
    let dev_signer = TestLmsH5::dev_ci_default();
    assert_eq!(
        *blake3::hash(&dev_signer.public_key_bytes()).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3
    );
    let dev_sig = dev_signer.sign_core(0, [0x99; 32], &sig_msg);
    let err_dev = verify_npkg_v3_with_lms_bound(
        &npkg_v3,
        &dev_signer.core_public_key(),
        &dev_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 MUST be rejected in ProductionRelease");
    assert_eq!(err_dev.code, E_RELEASE_DEV_KEY_FORBIDDEN);

    // 6e. Missing NLD1 refused at producer (`E_NPKG_V3_MISSING_EMBEDDED_NLD1`) for each ISA slice
    for missing_idx in [0usize, 1usize] {
        let mut missing_syms = pack_syms.clone();
        missing_syms[missing_idx].nld1_bytes = &[];
        let err_missing = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: true,
            elf_kind: ElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: &metadata_bytes,
            exec_text_bytes: &fat_exec_text,
            payload_bytes: &fat_payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &missing_syms,
        })
        .expect_err("missing NLD1 MUST fail producer");
        assert_eq!(err_missing.code, E_NPKG_V3_MISSING_EMBEDDED_NLD1);
    }

    // 6f. Compromised-key forgery: valid prod LMS key signs forged target_root -> fails CIC replay
    let mut forged_syms = pack_syms.clone();
    forged_syms[1].target_root = "OnixOS.RescueGuard.forged_missing_thm";
    let (forged_npkg, _) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &metadata_bytes,
        exec_text_bytes: &fat_exec_text,
        payload_bytes: &fat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &forged_syms,
    })
    .expect("forged packs structurally");
    let forged_msg = verify_npkg_v3_structural_bytes(&forged_npkg)
        .expect("forged structural")
        .canonical_lms_signing_message_v3();
    let forged_sig = prod_signer.sign_core(1, [0x55; 32], &forged_msg);
    let err_forged = verify_npkg_v3_with_lms_bound(
        &forged_npkg,
        &prod_pk,
        &forged_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect_err("compromised-key forgery MUST fail CIC replay");
    assert_eq!(err_forged.code, E_NPKG_V3_REPLAY_FAILED);

    // 6g. Unverified `.unpkg` container refused fail-closed by `.npkg` v3 verifier
    let spec_hex = hex_encode(&spec_id);
    let contract_hex = hex_encode(&contract_id);
    let abi_hex = hex_encode(&abi_id);
    let unpkg = pack_fat_unpkg(FatPackInputs {
        package_name: "onixos_rescue_guard".to_string(),
        git_commit: None,
        evidence_scope: Some("unverified_unpkg_dev".to_string()),
        semantic_admission: Some(false),
        spec_id: spec_hex.clone(),
        contract_id: contract_hex.clone(),
        slices: vec![FatSliceInput {
            isa_profile: IsaProfile::X86_64Baseline,
            spec_id: spec_hex,
            contract_id: contract_hex,
            abi_id: abi_hex,
            artifact_bytes: &x86_elf,
            stack_bound_bytes: x86_stack_bound,
            verification_tier: Some(AUTHENTICATED_BYTES_TIER.to_string()),
            symbols: vec![NpkgMetadataSymbol {
                name: RESCUE_GUARD_SYM.to_string(),
                vaddr: Some(ELF_TEXT_VADDR),
                exec_offset: Some(0),
                size_bytes: u32::try_from(x86_code.len()).expect("size u32"),
                stack_bound_bytes: x86_stack_bound,
                isa_required: IsaProfile::X86_64Baseline.as_str().to_string(),
                artifact_blake3: Some(blake3::hash(x86_code).to_hex().to_string()),
                nssa_source: Some(RESCUE_GUARD_NSSA_REL.to_string()),
                lean_proof: None,
                lean_def: Some(x86_root.to_string()),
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
    let err_unpkg = verify_npkg_v3_with_lms_bound(
        unpkg.as_bytes(),
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &expected_stmts,
    )
    .expect_err(".unpkg MUST be refused by .npkg v3 verifier");
    assert_eq!(err_unpkg.code, E_NPKG_V3_STRUCTURAL_INVALID);

    // 6h. Mismatched consumer-owned `expected_statements` MUST fail closed!
    let mut wrong_stmts = expected_stmts.clone();
    wrong_stmts.insert(
        (
            NpkgCoreIsaProfile::X86_64Baseline.as_str().to_owned(),
            RESCUE_GUARD_SYM.to_owned(),
        ),
        OptionBNoStdExprAst::Sort(0),
    );
    let err_stmt = verify_npkg_v3_with_lms_bound(
        &npkg_v3,
        &prod_pk,
        &prod_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &base_checkpoint,
        &wrong_stmts,
    )
    .expect_err("mismatched consumer statement MUST fail closed");
    assert_eq!(err_stmt.code, E_NPKG_V3_REPLAY_FAILED);
}

#[test]
fn onixos_rescue_guard_compiles_x86_64_and_aarch64_with_4way_parity() {
    let root = repo_root();
    let nssa_src =
        fs::read_to_string(root.join(RESCUE_GUARD_NSSA_REL)).expect("read rescue guard .nssa");
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let prog = parse_store_world_ssa(&nssa_src, &reg).expect("parse onixos_rescue_guard.nssa");
    assert_eq!(prog.fn_name(), RESCUE_GUARD_SYM);

    let x86_fast =
        compile_store_world_ssa_fast(&nssa_src, &reg).expect("compile x86_64 (fast_codegen)");
    let x86_regalloc = compile_store_world_ssa_regalloc(&nssa_src, Some(RESCUE_GUARD_SYM))
        .expect("compile x86_64 (regalloc)");
    let a64 = lower_nssa_to_aarch64(&prog).expect("lower onixos_rescue_guard to aarch64");

    assert!(a64.lap_roundtrip_verified);
    assert!(a64.aapcs64_callee_saved_audit_passed);
    assert_eq!(a64.bytes.len() % 4, 0);

    let cases = build_exhaustive_test_cases();
    let live_x86_fast = run_live_x86_64_batch(&x86_fast.text_bytes, &cases);
    let live_x86_regalloc = run_live_x86_64_batch(&x86_regalloc.text_bytes, &cases);

    const REQ_ADDR: u64 = 0x1000;
    const AUDIT_ADDR: u64 = 0x2000;
    const A64_SP: u64 = 0x10_0000;
    const A64_RET_ADDR: u64 = 0xDEAD_0000;

    let mut seen_codes: BTreeSet<i64> = BTreeSet::new();
    for (idx, tc) in cases.iter().enumerate() {
        let expected = oracle_onixos_rescue_guard(&tc.req_bytes, tc.req_len, tc.flags);
        seen_codes.insert(expected.decision_code);

        // StoreWorld IR reference interpreter
        let mut sw_mem: BTreeMap<u64, u8> = BTreeMap::new();
        let write_n = usize::try_from(tc.req_len.min(REQ_BYTES as u64)).expect("write_n");
        for (i, &b) in tc.req_bytes[..write_n].iter().enumerate() {
            sw_mem.insert(REQ_ADDR + i as u64, b);
        }
        for i in 0..AUDIT_BYTES {
            sw_mem.insert(AUDIT_ADDR + i as u64, 0xEE);
        }
        let sw_ret = eval_store_world_ssa(
            &prog,
            [REQ_ADDR, AUDIT_ADDR, tc.req_len, tc.flags],
            &mut sw_mem,
        )
        .expect("eval_store_world_ssa") as i64;
        let read_sw_u64 = |off: u64| -> u64 {
            let mut b = [0u8; 8];
            for i in 0..8 {
                b[i] = *sw_mem.get(&(AUDIT_ADDR + off + i as u64)).unwrap_or(&0);
            }
            u64::from_le_bytes(b)
        };
        let sw_audit = RescueAudit {
            decision_code: read_sw_u64(0) as i64,
            violated_mask: read_sw_u64(8),
            remaining_channels: read_sw_u64(16),
            checked_kind: read_sw_u64(24),
        };
        assert_eq!(sw_ret, expected.decision_code, "case[{idx}] `{}`", tc.label);
        assert_eq!(sw_audit, expected, "case[{idx}] `{}`", tc.label);

        // Live x86_64 (fast_codegen + regalloc)
        let (x86_ret, x86_audit, x86_clobber) = live_x86_fast[idx];
        assert_eq!(x86_clobber, 0);
        assert_eq!(x86_ret, expected.decision_code);
        assert_eq!(x86_audit, expected);

        let (ra_ret, ra_audit, ra_clobber) = live_x86_regalloc[idx];
        assert_eq!(ra_clobber, 0);
        assert_eq!(ra_ret, expected.decision_code);
        assert_eq!(ra_audit, expected);

        // AArch64 architectural interpreter
        let mut a64_st = A64EvalState::aapcs64_entry(
            &[REQ_ADDR, AUDIT_ADDR, tc.req_len, tc.flags],
            A64_SP,
            A64_RET_ADDR,
        );
        a64_st.write_bytes(REQ_ADDR, &tc.req_bytes[..write_n]);
        a64_st.write_bytes(AUDIT_ADDR, &[0xEEu8; AUDIT_BYTES]);
        let a64_done = eval_a64_insts(&a64.insts, a64_st, 10_000).expect("eval_a64_insts");
        assert!(a64_done.halted);
        assert_eq!(a64_done.sp, A64_SP);
        let a64_ret = a64_done.regs[0] as i64;
        let a64_audit = RescueAudit {
            decision_code: a64_done.read_mem_u64_le(AUDIT_ADDR) as i64,
            violated_mask: a64_done.read_mem_u64_le(AUDIT_ADDR + 8),
            remaining_channels: a64_done.read_mem_u64_le(AUDIT_ADDR + 16),
            checked_kind: a64_done.read_mem_u64_le(AUDIT_ADDR + 24),
        };
        assert_eq!(a64_ret, expected.decision_code);
        assert_eq!(a64_audit, expected);
    }
    for code in [
        ALLOW,
        E_INVALID_MUTATION,
        E_ALLOWLIST_WEAKENED,
        E_PROTECTED_RESCUE_TARGETED,
        E_INSUFFICIENT_RESCUE_CHANNELS,
        E_GC_PROTECTED_GEN,
        E_NO_ROLLBACK_WATCHDOG,
        E_QUORUM_LOCKOUT,
        E_NONZERO_RESERVED,
    ] {
        assert!(
            seen_codes.contains(&code),
            "test matrix failed to exercise decision code {code}"
        );
    }
    println!(
        "RESCUE_GUARD_PARITY_PASS cases={} decision_codes_covered={} engines=4 (rust_oracle,eval_store_world_ssa,live_x86_64_fast+regalloc,eval_a64_insts)",
        cases.len(),
        seen_codes.len()
    );
}
