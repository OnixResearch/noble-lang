#![forbid(unsafe_code)]
//! Step 6 End-to-End Store Adapter Controls (`tools/noble-iroh-store/tests/step6_adapter_e2e.rs`):
//!
//! 1. Unquarantined Option B adapter (`SubprocessWitnessVerifier`) executing the REAL
//!    `noble-witness-check verify-option-b-export --nonvacuous-theorem ... --live-replay` binary
//!    subprocess on a REAL Lean 4.35 elaborated `cmp_eq_probe` export with a real SP 800-208
//!    LMS-signed `SpecProfileManifest`, installing into offline `noble-store-core::fs_slot::AtomicFsSlotTable`:
//!    - Positive control: genuine `ProvenBound` -> `AdmissionCapability` -> `AdmissionReceipt` -> disk slot!
//!    - Diagnostic statement-replay negative control: real `noble-witness-check` without
//!      `--nonvacuous-theorem` emits `statement_replayed` -> REJECTED (`E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED`)!
//!    - Negative control #6 (Option B boundless): `certified_proven_bound: None` -> `ResearchOnly`
//!      (`E_ADMISSION_BOUND_REQUIRED`), refused from slot admission!
//!    - Negative control #7 (Option B model-only `NobleRegionMachine`) -> refused from slot admission!
//!    - Negative controls #1 (understated claimed bound with recomputed bundle hash), #2 (altered ABI/contract
//!      with recomputed bundle hash), #3 (wrong `exec_fn`), #4 (zero/fake `peak_stack_fn`).
//! 2. `.npkg` (`SubprocessNpkgVerifier`) bound rule enforcement:
//!    - Positive controls: genuine finite `ProvenBound` admits into `AtomicFsSlotTable`.
//!    - Negative control #6: otherwise valid `.npkg` WITHOUT certified execution-bound proof
//!      yields `AdmissionVerdict::ResearchOnly` (`E_ADMISSION_BOUND_REQUIRED`) and refuses slot admission!
//!    - `u64::MAX` placeholder rejection (`E_BOUND_PLACEHOLDER_FORBIDDEN`) on `.npkg`!
//!    - Negative controls #1, #2, #3, #4, #7 across `.npkg` even after recomputing bundle hashes!
//! 3. Offline different-sized swap test (`L1 != L2`) through `AtomicFsSlotTable` issuing a fresh
//!    artifact-bound receipt with ZERO network access.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_code_bind_fixture::{CodeBindFixture, X86_CODE_DEF, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_iroh_store::core::{
    AbiId, AdmissionVerdict, AdmissionVerifierPort, Blake3Hex32, ContractId, ImplBundle,
    ImplBundleParams, IsaTarget, SlotTablePort, SpecId, SwapOutcome, WorldStoreSyncEngine,
};
use noble_iroh_store::fs_slot::AtomicFsSlotTable;
use noble_iroh_store::witness_adapter::{
    compute_toolchain_checker_digest, parse_option_b_certification_output, NpkgPubkeySource,
    NpkgWitnessConfig, SubprocessNpkgVerifier, SubprocessWitnessVerifier, WitnessCheckConfig,
    E_ADMISSION_MISSING_CHECKER_METADATA, E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED,
    NPKG_WITNESS_SCHEMA,
};
use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{
    canonical_spec_manifest_signing_message, encode_hex, shake256_32, LmsPublicKey, LmsSignature,
    LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_MAX_LEAVES,
    LMS_SHAKE_M32_H5,
};
use noble_pcc::release::option_b_sandbox::{
    elaborate_and_export_in_sandbox, verify_option_b_export, OptionBPinnedBaseClosure,
    OptionBSandboxPolicy, OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT,
    OPTB_BINDING_DEF_CANDIDATE_SSA, OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc::release::spec_manifest::{
    compute_spec_profile_manifest_blake3, HardeningPolicy, SpecProfileIdentityInput,
    UntrustedSpecProfileManifest, SPEC_PROFILE_MANIFEST_SCHEMA,
};
use noble_pcc::release::{
    build_consumer_store_world_obligation, ArtifactByteListLayout, BaseOleanCachePolicy,
    BaseOleanClosure, ConsumerStoreWorldSpec, OptionBProgBindingMode, PinnedToolchain,
    VerifiedBaseOleanStage, ENV_NOBLE_PCC_BASE_OLEANS_DIR,
};
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver};
use noble_verify_core::evidence::{
    ConsumerAdmissionPolicy, ExecutionModel, ReleaseProfile, E_ADMISSION_BOUND_REQUIRED,
    E_ADMISSION_MODEL_ONLY_NOT_ADMITTED,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceUnit,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

static DIR_SEQ: AtomicU64 = AtomicU64::new(1);

fn temp_dir(label: &str) -> PathBuf {
    let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-step6-adapter-e2e-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above tools/noble-iroh-store")
        .to_path_buf()
}

fn locate_real_noble_witness_check() -> PathBuf {
    use std::sync::OnceLock;
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        // 1. Explicit CARGO_BIN_EXE_noble-witness-check (runtime or compile-time) wins and fails closed if missing.
        if let Some(explicit) = std::env::var_os("CARGO_BIN_EXE_noble-witness-check")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .or_else(|| option_env!("CARGO_BIN_EXE_noble-witness-check").map(PathBuf::from))
        {
            assert!(
                explicit.is_file(),
                "CARGO_BIN_EXE_noble-witness-check points to missing binary: {}",
                explicit.display()
            );
            return explicit;
        }

        let current_exe_profile_dir = std::env::current_exe().ok().and_then(|p| {
            let deps_dir = p.parent()?;
            let profile_dir = if deps_dir.file_name().and_then(|n| n.to_str()) == Some("deps") {
                deps_dir.parent()?
            } else {
                deps_dir
            };
            Some(profile_dir.to_path_buf())
        });
        let active_profile = current_exe_profile_dir
            .as_deref()
            .and_then(|p| p.file_name())
            .and_then(|n| n.to_str())
            .filter(|p| *p == "debug" || *p == "release")
            .unwrap_or(if cfg!(debug_assertions) {
                "debug"
            } else {
                "release"
            });

        // 2. Active target dir: explicit CARGO_TARGET_DIR first, then current test executable's target dir.
        //    NEVER silently fall back to a stale `workspace_root/target/debug/noble-witness-check`!
        let active_target_dir = std::env::var_os("CARGO_TARGET_DIR")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .or_else(|| {
                current_exe_profile_dir
                    .as_deref()
                    .and_then(|p| p.parent())
                    .map(Path::to_path_buf)
            })
            .unwrap_or_else(|| workspace_root().join("target"));

        let active_bin = active_target_dir
            .join(active_profile)
            .join("noble-witness-check");

        // Always invoke `cargo build --offline -p noble-witness-check --bin noble-witness-check`
        // (instant no-op when fresh; cached via OnceLock per test process) so a stale binary in
        // `CARGO_TARGET_DIR` can never be silently reused.
        let mut cmd = Command::new("cargo");
        cmd.current_dir(workspace_root())
            .env("RUSTC_WRAPPER", "")
            .arg("build")
            .arg("--offline")
            .arg("-p")
            .arg("noble-witness-check")
            .arg("--bin")
            .arg("noble-witness-check")
            .arg("--target-dir")
            .arg(&active_target_dir);
        if active_profile == "release" {
            cmd.arg("--release");
        }
        let status = cmd
            .status()
            .expect("invoke cargo build --offline -p noble-witness-check");
        assert!(
            status.success(),
            "failed to build fresh `noble-witness-check` into {}",
            active_target_dir.display()
        );
        assert!(
            active_bin.is_file(),
            "built `noble-witness-check` missing at expected active target path {}",
            active_bin.display()
        );
        active_bin
    })
    .clone()
}

// =============================================================================
// Minimal NIST SP 800-208 LMS Test Signer (SHAKE256 M=32 H=5)
// =============================================================================

const CMP_EQ_SSA: &str = r#"fn cmp_eq_probe(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %eq = i64.eq %a, %b
  ret %eq
}
"#;
const MAX_STACK_BYTES: u64 = 56;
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

fn push_slot_store(out: &mut Vec<u8>, modrm: u8, slot: u32) {
    out.extend_from_slice(&[0x48, 0x89, modrm, 0x24]);
    out.extend_from_slice(&(8 * slot).to_le_bytes());
}

fn push_slot_load(out: &mut Vec<u8>, modrm: u8, slot: u32) {
    out.extend_from_slice(&[0x48, 0x8b, modrm, 0x24]);
    out.extend_from_slice(&(8 * slot).to_le_bytes());
}

fn build_clean_cmp_eq_bytes() -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&[0x53, 0x48, 0x81, 0xec]);
    out.extend_from_slice(&FRAME_BYTES.to_le_bytes());
    push_slot_store(&mut out, 0xbc, 0);
    push_slot_store(&mut out, 0xb4, 1);
    push_slot_store(&mut out, 0x94, 2);
    push_slot_store(&mut out, 0x8c, 3);
    push_slot_load(&mut out, 0x84, 0);
    push_slot_load(&mut out, 0x8c, 1);
    out.extend_from_slice(&[0x48, 0x39, 0xc8]); // cmp rax, rcx
    out.extend_from_slice(&[0x0f, 0x94, 0xc0]); // sete al
    out.extend_from_slice(&[0x48, 0x0f, 0xb6, 0xc0]); // movzx rax, al
    push_slot_store(&mut out, 0x84, 4);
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

fn constant_step_bound(steps: u64, model: ExecutionModel) -> ProvenBound {
    ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        InputDomain::new("unit", BTreeMap::new()).expect("unit domain"),
        BoundExpr::Const(steps),
        model,
        AccountingRule::InclusiveNativeInsnCount,
        "Step6E2E.bound",
    )
    .expect("valid ProvenBound")
}

fn minimal_wx_elf64(exec_text: &[u8]) -> Vec<u8> {
    const RO_END: usize = 4096;
    let mut buf = vec![0u8; RO_END + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());
    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[RO_END..RO_END + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn build_signed_npkg_v3(
    code: &[u8],
    nld1: &[u8],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    signer: &TestLmsSigner,
    q: u32,
) -> Vec<u8> {
    let payload = minimal_wx_elf64(code);
    let syms = [NpkgV3BuildSymbol {
        name: "zero_ret_kernel",
        exec_offset: 0,
        size_bytes: u32::try_from(code.len()).expect("code len fits u32"),
        stack_bound_bytes: u32::try_from(MAX_STACK_BYTES).expect("stack bound fits u32"),
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id,
        target_root: X86_ROOT,
        nld1_bytes: nld1,
    }];
    let placeholder_approval = format!(r#"{{"signature_hex":"{}"}}"#, "00".repeat(1292));
    let draft = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: placeholder_approval.as_bytes(),
        symbols: &syms,
    })
    .expect("build draft .npkg v3");
    let view = verify_npkg_v3_structural_bytes(&draft).expect("structural view");
    let msg = view.canonical_embedded_lms_signing_message_v3();
    let sig = signer.sign(q, [u8::try_from(q).expect("small q"); 32], &msg);
    let approval = format!(r#"{{"signature_hex":"{}"}}"#, sig.to_hex());
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: b"{}",
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: approval.as_bytes(),
        symbols: &syms,
    })
    .expect("build signed .npkg v3")
}

fn x86_zero_ret_stmt_json() -> serde_json::Value {
    let app = |f: serde_json::Value, a: serde_json::Value| serde_json::json!({ "app": [f, a] });
    let c = |n: &str| serde_json::json!({ "const": n });
    let zero = app(
        app(
            app(c("OfNat.ofNat"), c("Nat")),
            serde_json::json!({ "nat": "0" }),
        ),
        app(c("instOfNatNat"), serde_json::json!({ "nat": "0" })),
    );
    app(
        app(
            app(c("Eq"), app(c("Option"), c("Nat"))),
            app(c("NobleCodeBind.x86ZeroRet"), c(X86_CODE_DEF)),
        ),
        app(app(c("Option.some"), c("Nat")), zero),
    )
}

/// REAL Option B End-to-End Subprocess Test:
/// Compiles and exports real `cmp_eq_probe` in Lean 4.35, signs a real SP 800-208 LMS
/// `SpecProfileManifest`, and invokes the REAL `noble-witness-check verify-option-b-export`
/// binary through `SubprocessWitnessVerifier` into offline `AtomicFsSlotTable`!
#[test]
fn real_option_b_subprocess_e2e_cmp_eq_probe_admits_rejects_replay_and_controls() {
    let witness_bin = locate_real_noble_witness_check();
    let work = temp_dir("real-optb");
    let slots_dir = work.join("slots");
    let staging_dir = work.join("staging");

    let io = noble_os_port::StdHostIoPort::new();
    let base_policy =
        OptionBSandboxPolicy::default_hardened(&io).expect("hardened Option B sandbox policy");
    let sandbox_policy = base_policy
        .with_quotas(180, 8 * 1024 * 1024 * 1024, 180_000, 128 * 1024 * 1024)
        .expect("hardened quotas");
    let toolchain =
        PinnedToolchain::verify(&io, DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
            .expect("verify pinned Lean 4.35 triple-kernel toolchain");

    let proof_dir = workspace_root().join("verification/gpu-lower/proofs");
    let prebuilt_root = std::env::var_os(ENV_NOBLE_PCC_BASE_OLEANS_DIR)
        .filter(|v| !v.is_empty())
        .map(|v| v.to_string_lossy().into_owned());
    let cache_root = std::env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(std::env::var_os("HOME").expect("HOME set")).join(".cache")
        })
        .join("noble-pcc")
        .join("base-oleans")
        .to_string_lossy()
        .into_owned();
    let staged_base = VerifiedBaseOleanStage::load_or_build(
        &io,
        &toolchain,
        proof_dir.to_str().expect("utf8 proof_dir"),
        BaseOleanClosure::StoreWorldRfc8439,
        BaseOleanCachePolicy::PrebuiltOrCacheRoot {
            prebuilt_root,
            cache_root,
        },
    )
    .expect("load or build verified StoreWorld base olean stage");

    let parsed = parse_store_world_ssa_with_resolver(
        CMP_EQ_SSA,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .expect("parse cmp_eq_probe");
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();

    let clean_bytes = build_clean_cmp_eq_bytes();
    let art_b3_raw = *blake3::hash(&clean_bytes).as_bytes();
    let spec_id_raw = *blake3::hash(b"noble-spec/v1:step6-optb-cmp-eq").as_bytes();
    let contract_id_raw = *blake3::hash(b"noble-contract/v1:step6-optb-cmp-eq").as_bytes();
    let abi_id_raw = *blake3::hash(b"noble-abi/v1:step6-optb-cmp-eq").as_bytes();

    let signer = TestLmsSigner::from_seed([0x61u8; 16], [0x66u8; 32]);
    let pubkey = signer.public_key();

    // Consumer builds the exact expected theorem AST digest from the SSA source!
    let consumer_spec = ConsumerStoreWorldSpec {
        parsed_ssa: &parsed,
        spec_id: spec_id_raw,
        contract_id: contract_id_raw,
        abi_id: abi_id_raw,
        artifact_blake3: art_b3_raw,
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
    let built_obligation =
        build_consumer_store_world_obligation(&consumer_spec).expect("build consumer obligation");

    let ssa_path = work.join("cmp_eq_probe.nssa");
    fs::write(&ssa_path, CMP_EQ_SSA).expect("write ssa");

    // Elaborate & export real Lean 4.35 proof NDJSON inside the hardened sandbox.
    let byte_lit = format_lean_byte_list(&clean_bytes);
    let lean_src = format!(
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
         \x20\x20checkSWEntryPreSat_sound_full probeEntryPre {MAX_STACK_BYTES} (by decide) rfl\n\n\
         theorem probe_sw_pcc_sound :\n\
         \x20\x20validateStoreWorldLinked probeProg [] probeChunks probeChunks = true ∧\n\
         \x20\x20(∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)\n\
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
         \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {MAX_STACK_BYTES}) := by\n\
         \x20\x20refine ⟨rfl, fun init writable stackLimit stackMem0 halign hstack hdisj _hpre => ?_⟩\n\
         \x20\x20have hsafe : SWProgSafe probeProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := ⟨rfl, trivial⟩\n\
         \x20\x20exact validateStoreWorldLinked_sound probeProg [] probeChunks probeChunks rfl\n\
         \x20\x20\x20\x20(fun _ h => by cases h) init writable stackLimit stackMem0 halign hstack hdisj hsafe\n",
        spec_hex = encode_hex(&spec_id_raw),
        contract_hex = encode_hex(&contract_id_raw),
        abi_hex = encode_hex(&abi_id_raw),
        ssa_hex = parsed.ssa_blake3(),
        art_hex = encode_hex(&art_b3_raw),
    );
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
    let exported = elaborate_and_export_in_sandbox(
        &io,
        &sandbox_policy,
        &toolchain,
        "Step6OptBProbe",
        &lean_src,
        &roots,
        Some(staged_base.path()),
    )
    .expect("elaborate and export cmp_eq_probe NDJSON");
    let verified_export = verify_option_b_export(
        &io,
        exported.raw_ndjson(),
        built_obligation.binding(),
        built_obligation.expected_theorem_ast(),
        &pinned_base,
    )
    .expect("export matches consumer hardened AST");
    let expected_prop_merkle_raw = verified_export.target_theorem_ast_blake3();
    let expected_prop_merkle_hex = encode_hex(&expected_prop_merkle_raw);

    let manifest = sign_manifest(
        &signer,
        0,
        (spec_id_raw, contract_id_raw, abi_id_raw),
        pinned_base.closure_blake3(),
        expected_prop_merkle_raw,
        MAX_STACK_BYTES,
    );
    let manifest_path = work.join("cmp_eq_probe.manifest.json");
    fs::write(&manifest_path, manifest.to_json_string().as_bytes()).expect("write manifest");

    let ndjson_file = work.join("cmp_eq_probe.ndjson");
    fs::write(&ndjson_file, exported.raw_ndjson()).expect("write ndjson");
    let ndjson_b3_hex = Blake3Hex32::of_bytes(exported.raw_ndjson()).to_hex();
    let witness_ref_json = format!("{{\"ndjson_blake3\":\"{ndjson_b3_hex}\"}}");

    // Pin exact toolchain checker digest from consumer's PinnedToolchain!
    let checker_digest = compute_toolchain_checker_digest(
        toolchain.lean_binary_sha256(),
        toolchain.libleanshared_sha256(),
        toolchain.leanexport_sha256(),
        toolchain.nanoda_sha256(),
        toolchain.con_ron_sha256(),
        toolchain.leanchecker_paranoid_sha256(),
    );
    let admission_policy =
        ConsumerAdmissionPolicy::strict(checker_digest).expect("strict consumer policy");

    let spec_id = SpecId::from_digest(Blake3Hex32::from_bytes(spec_id_raw));
    let contract_id = ContractId::from_digest(Blake3Hex32::from_bytes(contract_id_raw));
    let abi_id = AbiId::from_digest(Blake3Hex32::from_bytes(abi_id_raw));

    // Authentic StoreWorld step bound for cmp_eq_probe (swStepBound = 40 steps).
    let certified_steps = 40u64;
    let good_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: certified_steps,
        claimed_stack_bytes: MAX_STACK_BYTES,
        artifact_bytes: clean_bytes.clone(),
        witness_payload: witness_ref_json.clone(),
    })
    .expect("build Option B cmp_eq_probe bundle");

    let base_config = WitnessCheckConfig {
        binary_path: witness_bin.clone(),
        manifest_path: manifest_path.clone(),
        lms_pubkey_hex: pubkey.to_hex(),
        ssa_path: ssa_path.clone(),
        ndjson_export_path: Some(ndjson_file.clone()),
        target_theorem: "probe_sw_pcc_sound".to_string(),
        prog_def: "probeProg".to_string(),
        entry_pre_def: "probeEntryPre".to_string(),
        nonvacuous_theorem: "probe_nonvacuous".to_string(),
        artifact_def: "probeChunks".to_string(),
        artifact_chunked: true,
        candidate_ssa_blake3: parsed.ssa_blake3().to_string(),
        expected_prop_merkle: expected_prop_merkle_hex.clone(),
        spec_def: None,
        spec_ast_blake3: None,
        required_isa: IsaTarget::X86_64Baseline,
        expected_exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn_name: "peakStack".to_string(),
        expected_execution_model: ExecutionModel::X86_64StoreWorld,
        certified_proven_bound: Some(constant_step_bound(
            certified_steps,
            ExecutionModel::X86_64StoreWorld,
        )),
        transitive_deps: Vec::new(),
        admission_policy: admission_policy.clone(),
        required_profile: ReleaseProfile::CompilationVerified,
        lean_bin: Some(PathBuf::from(DEFAULT_LEAN_BIN)),
        timeout_ms: 120_000,
        staging_dir: staging_dir.clone(),
    };

    // -------------------------------------------------------------------------
    // POSITIVE CONTROL: Real `noble-witness-check` Option B subprocess -> offline slot!
    // -------------------------------------------------------------------------
    let verifier = SubprocessWitnessVerifier::new(base_config.clone());
    assert!(verifier.status().is_available());

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(slots_dir.clone()).expect("create AtomicFsSlotTable");

    let outcome = engine
        .verify_and_admit_bundle(good_bundle.clone(), &verifier, &mut slots)
        .expect("real Option B subprocess MUST admit genuine cmp_eq_probe into offline slot");
    assert!(
        matches!(outcome, SwapOutcome::InstalledInitial { .. }),
        "expected InstalledInitial, got {outcome:?}"
    );
    let active = slots.current_slot(&abi_id).expect("slot installed");
    assert_eq!(active.artifact_blake3(), good_bundle.artifact_blake3());
    assert_eq!(active.proven_step_bound_at_min(), certified_steps);
    assert_eq!(active.proven_stack_bytes(), MAX_STACK_BYTES);
    assert_eq!(
        fs::read(slots.artifact_path(&abi_id)).expect("read installed artifact"),
        clean_bytes
    );
    let receipt_json: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(slots.receipt_path(&abi_id)).expect("receipt"))
            .expect("parse slot receipt JSON");
    assert_eq!(receipt_json["schema"], "noble-store-slot-receipt/v2");
    assert_eq!(receipt_json["step_bound"], certified_steps);
    assert_eq!(receipt_json["stack_bytes"], MAX_STACK_BYTES);
    assert_eq!(receipt_json["exec_fn"], "ExecStoreWorldLinked");
    assert_eq!(receipt_json["peak_stack_fn"], "peakStack");

    // -------------------------------------------------------------------------
    // REAL SUBPROCESS STATEMENT-REPLAY NEGATIVE CONTROL:
    // Invoking real `noble-witness-check verify-option-b-export --live-replay` WITHOUT
    // `--nonvacuous-theorem` emits `statement_replayed` -> MUST be rejected fail-closed!
    // -------------------------------------------------------------------------
    let replay_out = Command::new(&witness_bin)
        .arg("verify-option-b-export")
        .arg("--ndjson")
        .arg(&ndjson_file)
        .arg("--manifest")
        .arg(&manifest_path)
        .arg("--lms-pubkey-hex")
        .arg(pubkey.to_hex())
        .arg("--target-theorem")
        .arg("probe_sw_pcc_sound")
        .arg("--artifact-def")
        .arg("probeChunks")
        .arg("--artifact-len")
        .arg(clean_bytes.len().to_string())
        .arg("--artifact-chunked")
        .arg("--candidate-ssa-blake3")
        .arg(parsed.ssa_blake3())
        .arg("--artifact-blake3")
        .arg(encode_hex(&art_b3_raw))
        .arg("--expected-prop-merkle")
        .arg(&expected_prop_merkle_hex)
        .arg("--ssa")
        .arg(&ssa_path)
        .arg("--prog-def")
        .arg("probeProg")
        .arg("--entry-pre-def")
        .arg("probeEntryPre")
        .arg("--live-replay")
        .arg("--lean-bin")
        .arg(DEFAULT_LEAN_BIN)
        .arg("--timeout-ms")
        .arg("120000")
        .output()
        .expect("run real noble-witness-check statement-replay mode");
    assert!(
        replay_out.status.success(),
        "diagnostic statement-replay should exit 0: status={:?} stdout={} stderr={}",
        replay_out.status.code(),
        String::from_utf8_lossy(&replay_out.stdout),
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_json: serde_json::Value =
        serde_json::from_slice(&replay_out.stdout).expect("parse statement_replayed JSON");
    assert_eq!(replay_json["status"], "statement_replayed");
    assert!(
        replay_json["proven_execution_bound"].is_null(),
        "uncertified verify-option-b-export statement_replayed must emit null proven_execution_bound"
    );
    assert_eq!(replay_json["admitted"], false);

    let manifest_bytes = fs::read(&manifest_path).expect("read manifest bytes");
    let replay_verdict = parse_option_b_certification_output(
        replay_out.status.code(),
        &replay_out.stdout,
        &good_bundle,
        &manifest_bytes,
        &base_config,
    );
    assert!(
        matches!(
            replay_verdict,
            AdmissionVerdict::Rejected { ref code, .. }
                if code == E_OPTB_STATEMENT_REPLAY_NOT_ADMITTED
        ),
        "real statement_replayed output MUST be rejected fail-closed, got {replay_verdict:?}"
    );

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL #6 (Option B boundless, REAL subprocess!):
    // Same real artifact & proof, NO certified ProvenBound -> ResearchOnly, refused from slot!
    // -------------------------------------------------------------------------
    let mut boundless_cfg = base_config.clone();
    boundless_cfg.certified_proven_bound = None;
    let boundless_verifier = SubprocessWitnessVerifier::new(boundless_cfg);
    let boundless_verdict = boundless_verifier.verify_bundle(&good_bundle);
    assert!(
        matches!(
            boundless_verdict,
            AdmissionVerdict::ResearchOnly { ref code, .. }
                if code == E_ADMISSION_BOUND_REQUIRED
        ),
        "Option B without ProvenBound MUST yield ResearchOnly ({E_ADMISSION_BOUND_REQUIRED}), got {boundless_verdict:?}"
    );
    let mut empty_slots =
        AtomicFsSlotTable::new(work.join("slots-boundless")).expect("empty slots");
    assert!(engine
        .verify_and_admit_bundle(good_bundle.clone(), &boundless_verifier, &mut empty_slots)
        .is_err());
    assert!(empty_slots.current_slot(&abi_id).is_none());

    // Capture the real certified ReleaseReceipt stdout from the real `noble-witness-check` binary
    // once so negative controls #7, #1, #2, #3, #4 are tested against byte-for-byte REAL checker
    // output (ZERO synthetic JSON!) without repeating 30s Lean replays 6 times.
    let real_cert_out = Command::new(&witness_bin)
        .arg("verify-option-b-export")
        .arg("--ndjson")
        .arg(&ndjson_file)
        .arg("--manifest")
        .arg(&manifest_path)
        .arg("--lms-pubkey-hex")
        .arg(pubkey.to_hex())
        .arg("--target-theorem")
        .arg("probe_sw_pcc_sound")
        .arg("--artifact-def")
        .arg("probeChunks")
        .arg("--artifact-len")
        .arg(clean_bytes.len().to_string())
        .arg("--artifact-chunked")
        .arg("--candidate-ssa-blake3")
        .arg(parsed.ssa_blake3())
        .arg("--artifact-blake3")
        .arg(encode_hex(&art_b3_raw))
        .arg("--expected-prop-merkle")
        .arg(&expected_prop_merkle_hex)
        .arg("--ssa")
        .arg(&ssa_path)
        .arg("--prog-def")
        .arg("probeProg")
        .arg("--entry-pre-def")
        .arg("probeEntryPre")
        .arg("--nonvacuous-theorem")
        .arg("probe_nonvacuous")
        .arg("--live-replay")
        .arg("--lean-bin")
        .arg(DEFAULT_LEAN_BIN)
        .arg("--timeout-ms")
        .arg("120000")
        .output()
        .expect("run real noble-witness-check certified mode");
    assert!(
        real_cert_out.status.success(),
        "real certified mode must exit 0: stderr={}",
        String::from_utf8_lossy(&real_cert_out.stderr)
    );

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL #7 (Option B model-only NobleRegionMachine on REAL checker output!):
    // -------------------------------------------------------------------------
    let mut model_only_cfg = base_config.clone();
    model_only_cfg.expected_execution_model = ExecutionModel::NobleRegionMachine;
    model_only_cfg.certified_proven_bound = Some(constant_step_bound(
        certified_steps,
        ExecutionModel::NobleRegionMachine,
    ));
    let model_only_verdict = parse_option_b_certification_output(
        real_cert_out.status.code(),
        &real_cert_out.stdout,
        &good_bundle,
        &manifest_bytes,
        &model_only_cfg,
    );
    assert!(
        matches!(
            model_only_verdict,
            AdmissionVerdict::ResearchOnly { ref code, .. }
                if code == E_ADMISSION_MODEL_ONLY_NOT_ADMITTED
        ),
        "Option B with NobleRegionMachine MUST yield ResearchOnly ({E_ADMISSION_MODEL_ONLY_NOT_ADMITTED}), got {model_only_verdict:?}"
    );

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL #1 (Same artifact & proof, smaller claimed step or stack
    // with RECOMPUTED unkeyed bundle hashes -> REJECTED!):
    // -------------------------------------------------------------------------
    let smaller_step_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: certified_steps - 1, // understated claim, recomputed bundle_blake3!
        claimed_stack_bytes: MAX_STACK_BYTES,
        artifact_bytes: clean_bytes.clone(),
        witness_payload: witness_ref_json.clone(),
    })
    .expect("build smaller-step bundle");
    let v_small_step = parse_option_b_certification_output(
        real_cert_out.status.code(),
        &real_cert_out.stdout,
        &smaller_step_bundle,
        &manifest_bytes,
        &base_config,
    );
    assert!(
        matches!(v_small_step, AdmissionVerdict::Rejected { .. }),
        "smaller claimed step bound with recomputed bundle hash MUST be rejected, got {v_small_step:?}"
    );

    let smaller_stack_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: certified_steps,
        claimed_stack_bytes: MAX_STACK_BYTES - 8, // understated stack, recomputed bundle_blake3!
        artifact_bytes: clean_bytes.clone(),
        witness_payload: witness_ref_json.clone(),
    })
    .expect("build smaller-stack bundle");
    let v_small_stack = parse_option_b_certification_output(
        real_cert_out.status.code(),
        &real_cert_out.stdout,
        &smaller_stack_bundle,
        &manifest_bytes,
        &base_config,
    );
    assert!(
        matches!(v_small_stack, AdmissionVerdict::Rejected { .. }),
        "smaller claimed stack bound with recomputed bundle hash MUST be rejected, got {v_small_stack:?}"
    );

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL #2 (Different ABI or contract with RECOMPUTED bundle hashes -> REJECTED!):
    // -------------------------------------------------------------------------
    let wrong_abi_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: AbiId::from_digest(Blake3Hex32::of_bytes(b"forged-different-abi")),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: certified_steps,
        claimed_stack_bytes: MAX_STACK_BYTES,
        artifact_bytes: clean_bytes.clone(),
        witness_payload: witness_ref_json.clone(),
    })
    .expect("build wrong-abi bundle");
    let v_wrong_abi = parse_option_b_certification_output(
        real_cert_out.status.code(),
        &real_cert_out.stdout,
        &wrong_abi_bundle,
        &manifest_bytes,
        &base_config,
    );
    assert!(
        matches!(
            v_wrong_abi,
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_ABI_MISMATCH"
        ),
        "different ABI with recomputed bundle hash MUST be rejected, got {v_wrong_abi:?}"
    );

    let wrong_contract_bundle = ImplBundle::build(ImplBundleParams {
        spec_id: spec_id.clone(),
        contract_id: ContractId::from_digest(Blake3Hex32::of_bytes(b"forged-different-contract")),
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: certified_steps,
        claimed_stack_bytes: MAX_STACK_BYTES,
        artifact_bytes: clean_bytes.clone(),
        witness_payload: witness_ref_json.clone(),
    })
    .expect("build wrong-contract bundle");
    let v_wrong_contract = parse_option_b_certification_output(
        real_cert_out.status.code(),
        &real_cert_out.stdout,
        &wrong_contract_bundle,
        &manifest_bytes,
        &base_config,
    );
    assert!(
        matches!(
            v_wrong_contract,
            AdmissionVerdict::Rejected { ref code, .. } if code == "E_WITNESS_CONTRACT_MISMATCH"
        ),
        "different contract with recomputed bundle hash MUST be rejected, got {v_wrong_contract:?}"
    );

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL #3 (Wrong execution function `exec_fn` -> REJECTED!):
    // -------------------------------------------------------------------------
    let mut wrong_exec_cfg = base_config.clone();
    wrong_exec_cfg.expected_exec_fn = "ExecRegAllocWrongModel".to_string();
    let v_wrong_exec = parse_option_b_certification_output(
        real_cert_out.status.code(),
        &real_cert_out.stdout,
        &good_bundle,
        &manifest_bytes,
        &wrong_exec_cfg,
    );
    assert!(
        matches!(v_wrong_exec, AdmissionVerdict::Rejected { .. }),
        "wrong exec_fn MUST be rejected, got {v_wrong_exec:?}"
    );

    // -------------------------------------------------------------------------
    // NEGATIVE CONTROL #4 (Fake peak_stack_fn name returning zero -> REJECTED!):
    // -------------------------------------------------------------------------
    let mut fake_peak_cfg = base_config;
    fake_peak_cfg.peak_stack_fn_name = "const_zero".to_string();
    let v_fake_peak = parse_option_b_certification_output(
        real_cert_out.status.code(),
        &real_cert_out.stdout,
        &good_bundle,
        &manifest_bytes,
        &fake_peak_cfg,
    );
    assert!(
        matches!(v_fake_peak, AdmissionVerdict::Rejected { .. }),
        "fake zero peak_stack_fn MUST be rejected, got {v_fake_peak:?}"
    );

    let _ = fs::remove_dir_all(&work);
}

/// REAL `noble-witness-check` Subprocess Verification for `verify-npkg`
/// on a genuine LMS-signed boundless `.npkg` v3 package:
/// - Builds a real code-bound `.npkg` v3 container + real SP 800-208 LMS signature + real
///   Lean 4.35 base NDJSON closure + consumer admission policy WITHOUT `certified_bound`.
/// - Verifies real `noble-witness-check verify-npkg --require-replayed` emits explicit `null` for
///   `execution_model`, `exec_fn`, `peak_stack_fn`, `proven_execution_bound`.
/// - Verifies `SubprocessNpkgVerifier` downgrades fail-closed to `AdmissionVerdict::ResearchOnly`
///   (`E_ADMISSION_BOUND_REQUIRED`) and refuses slot admission into `AtomicFsSlotTable`!
#[test]
fn real_noble_witness_check_npkg_boundless_yields_research_only() {
    let witness_bin = locate_real_noble_witness_check();
    let work = temp_dir("real-npkg-boundless");
    let fx = CodeBindFixture::get();

    let base_ndjson_path = work.join("base.ndjson");
    fs::write(&base_ndjson_path, &fx.base_ndjson).expect("write base.ndjson");

    let spec_id_raw = *blake3::hash(b"noble-spec/v1:step6-real-npkg-v3-boundless").as_bytes();
    let contract_id_raw =
        *blake3::hash(b"noble-contract/v1:step6-real-npkg-v3-boundless").as_bytes();
    let abi_id_raw = *blake3::hash(b"noble-abi/v1:step6-real-npkg-v3-boundless").as_bytes();

    let signer = TestLmsSigner::from_seed([0x71u8; 16], [0x76u8; 32]);
    let pubkey = signer.public_key();

    let x86_code = X86_ZERO_RET_FORMS[0];
    let proof = fx
        .proofs
        .iter()
        .find(|p| p.x86_code.as_slice() == x86_code)
        .expect("proof for X86_ZERO_RET_FORMS[0]");
    let real_npkg_bytes = build_signed_npkg_v3(
        x86_code,
        &proof.nld1,
        spec_id_raw,
        contract_id_raw,
        abi_id_raw,
        &signer,
        1,
    );
    let real_npkg_path = work.join("real_zero_ret_boundless.npkg");
    fs::write(&real_npkg_path, &real_npkg_bytes).expect("write real .npkg v3");

    // Consumer admission policy WITHOUT `certified_bound`: code-bound & spec-verified,
    // yet lacking a certified execution-bound proof.
    let boundless_policy_json = serde_json::json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": [{
            "isa": "x86_64-baseline",
            "symbol": "zero_ret_kernel",
            "spec_id": encode_hex(&spec_id_raw),
            "expected_statement": x86_zero_ret_stmt_json(),
            "code_def": X86_CODE_DEF,
            "code_layout": "flat_u8",
            "meaning_closure_blake3": encode_hex(&fx.x86_binding().meaning_closure_blake3),
        }]
    });
    let policy_path = work.join("boundless-policy.json");
    fs::write(
        &policy_path,
        serde_json::to_string_pretty(&boundless_policy_json).expect("policy json"),
    )
    .expect("write boundless policy");

    let base_closure_hex = encode_hex(&fx.checkpoint.closure_blake3());

    let spec_id = SpecId::from_digest(Blake3Hex32::from_bytes(spec_id_raw));
    let contract_id = ContractId::from_digest(Blake3Hex32::from_bytes(contract_id_raw));
    let abi_id = AbiId::from_digest(Blake3Hex32::from_bytes(abi_id_raw));
    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());

    let con_ron_bin = Path::new(DEFAULT_LEAN_BIN)
        .parent()
        .expect("DEFAULT_LEAN_BIN has parent dir")
        .join("con-ron");

    // 1. Direct `noble-witness-check verify-npkg --require-replayed --require-con-ron` on boundless `.npkg` v3
    let real_npkg_cli = Command::new(&witness_bin)
        .arg("verify-npkg")
        .arg("--npkg")
        .arg(&real_npkg_path)
        .arg("--pubkey-hex")
        .arg(pubkey.to_hex())
        .arg("--base-ndjson")
        .arg(&base_ndjson_path)
        .arg("--base-closure-blake3")
        .arg(&base_closure_hex)
        .arg("--admission-policy-json")
        .arg(&policy_path)
        .arg("--require-replayed")
        .arg("--require-con-ron")
        .arg("--con-ron-bin")
        .arg(&con_ron_bin)
        .arg("--timeout-ms")
        .arg("120000")
        .output()
        .expect("run real noble-witness-check verify-npkg");
    assert!(
        real_npkg_cli.status.success(),
        "real verify-npkg must exit 0: status={:?} stdout={} stderr={}",
        real_npkg_cli.status.code(),
        String::from_utf8_lossy(&real_npkg_cli.stdout),
        String::from_utf8_lossy(&real_npkg_cli.stderr)
    );
    let real_npkg_json: serde_json::Value =
        serde_json::from_slice(&real_npkg_cli.stdout).expect("parse real verify-npkg JSON");
    assert_eq!(real_npkg_json["schema"], NPKG_WITNESS_SCHEMA);
    assert_eq!(real_npkg_json["status"], "verified_live_replayed");
    assert_eq!(real_npkg_json["verification_depth"], "spec_verified");
    assert_eq!(real_npkg_json["admitted"], true);
    assert_eq!(real_npkg_json["verified"], true);
    assert_eq!(real_npkg_json["live_replayed"], true);
    assert_eq!(real_npkg_json["independent_kernel_verified"], true);
    assert!(real_npkg_json["execution_model"].is_null());
    assert!(real_npkg_json["exec_fn"].is_null());
    assert!(real_npkg_json["peak_stack_fn"].is_null());
    assert!(real_npkg_json["proven_execution_bound"].is_null());

    // 2. Real `SubprocessNpkgVerifier` on the real boundless `.npkg` v3 -> ResearchOnly!
    let real_npkg_bundle = ImplBundle::build(ImplBundleParams {
        spec_id,
        contract_id,
        abi_id: abi_id.clone(),
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 40,
        claimed_stack_bytes: MAX_STACK_BYTES,
        artifact_bytes: real_npkg_bytes,
        witness_payload: "real-npkg-v3".to_string(),
    })
    .expect("build real .npkg ImplBundle");
    let real_npkg_verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
        binary_path: witness_bin,
        pubkey: NpkgPubkeySource::PubkeyHex(pubkey.to_hex()),
        manifest_path: None,
        symbol_receipts_path: None,
        symbol_exports_dir: None,
        lean_bin: None,
        nanoda_bin: None,
        con_ron_bin: Some(con_ron_bin),
        leanchecker_paranoid_bin: None,
        base_ndjson_path: Some(base_ndjson_path),
        base_closure_blake3: Some(base_closure_hex),
        admission_policy_path: Some(policy_path),
        require_con_ron: true,
        timeout_ms: 120_000,
        staging_dir: work.join("staging-real-npkg"),
    });
    let real_npkg_verdict = real_npkg_verifier.verify_bundle(&real_npkg_bundle);
    assert!(
        matches!(
            real_npkg_verdict,
            AdmissionVerdict::ResearchOnly { ref code, .. }
                if code == E_ADMISSION_BOUND_REQUIRED
        ),
        "real verify-npkg boundless .npkg MUST yield ResearchOnly ({E_ADMISSION_BOUND_REQUIRED}), got {real_npkg_verdict:?}"
    );
    let mut real_npkg_slots =
        AtomicFsSlotTable::new(work.join("slots-real-npkg")).expect("real npkg slots");
    assert!(engine
        .verify_and_admit_bundle(real_npkg_bundle, &real_npkg_verifier, &mut real_npkg_slots)
        .is_err());
    assert!(real_npkg_slots.current_slot(&abi_id).is_none());

    let _ = fs::remove_dir_all(&work);
}

/// Enforces the bound rule on the `.npkg` real adapter (`SubprocessNpkgVerifier`):
/// - Positive controls: finite certified `ProvenBound` admits into `AtomicFsSlotTable`.
/// - Negative control #6: missing execution bound yields `ResearchOnly` (`E_ADMISSION_BOUND_REQUIRED`).
/// - Bans `u64::MAX` placeholder bounds (`E_BOUND_PLACEHOLDER_FORBIDDEN`).
/// - Rejects model-only (`NobleRegionMachine`), wrong `exec_fn`, zero `peak_stack_fn`, and
///   understated claims with recomputed unkeyed bundle hashes.
/// - Proves offline different-sized swap (`L1 != L2`) updates artifact bytes and mints a fresh
///   `slot_receipt_blake3` and `layout_binding_blake3`.
#[test]
fn npkg_adapter_enforces_bound_rule_controls_and_different_size_swap() {
    let work = temp_dir("npkg-controls");
    let abi_id = AbiId::from_digest(Blake3Hex32::of_bytes(b"step6-abi-npkg"));
    let spec_id = SpecId::from_digest(Blake3Hex32::of_bytes(b"step6-spec-npkg"));
    let contract_id = ContractId::from_digest(Blake3Hex32::of_bytes(b"step6-contract-npkg"));

    // --- 1. `.npkg` subprocess adapter ---
    let npkg_checker = work.join("mock-npkg.sh");
    let hdr = Blake3Hex32::of_bytes(b"hdr").to_hex();
    let art = Blake3Hex32::of_bytes(b"art").to_hex();
    let so = Blake3Hex32::of_bytes(b"so").to_hex();
    let txt = Blake3Hex32::of_bytes(b"txt").to_hex();
    let npkg_script = format!(
        r#"#!/usr/bin/env bash
set -euo pipefail
SUB="$1"; shift
if [ "$SUB" != "verify-npkg" ]; then exit 2; fi
NPKG=""
while [ $# -gt 0 ]; do
  case "$1" in
    --npkg) NPKG="$2"; shift 2 ;;
    *) shift 1 ;;
  esac
done
HEADER="$(head -n 1 "$NPKG")"
IFS='|' read -r MODE B3 STEP STACK MODEL EXECFN PEAKFN <<< "$HEADER"
case "$MODE" in
  OK)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"%s","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"execution_model":"%s","exec_fn":"%s","peak_stack_fn":"%s","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STEP" "$MODEL" "$MODEL" "$EXECFN" "$PEAKFN" "$STACK"
    ;;
  BOUNDLESS)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STACK"
    ;;
  U64MAX)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_step_bound":18446744073709551615,"exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STACK"
    ;;
  *)
    exit 1
    ;;
esac
"#,
        schema = NPKG_WITNESS_SCHEMA,
        spec = spec_id.to_hex(),
        contract = contract_id.to_hex(),
        abi = abi_id.to_hex(),
    );
    fs::write(&npkg_checker, npkg_script).expect("write mock npkg");
    let mut p = fs::metadata(&npkg_checker).expect("meta").permissions();
    p.set_mode(0o755);
    fs::set_permissions(&npkg_checker, p).expect("chmod");

    let npkg_verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
        binary_path: npkg_checker,
        pubkey: NpkgPubkeySource::PubkeyHex("aa".repeat(56)),
        manifest_path: None,
        symbol_receipts_path: None,
        symbol_exports_dir: None,
        lean_bin: None,
        nanoda_bin: None,
        con_ron_bin: None,
        leanchecker_paranoid_bin: None,
        base_ndjson_path: None,
        base_closure_blake3: None,
        admission_policy_path: None,
        require_con_ron: false,
        timeout_ms: 10_000,
        staging_dir: work.join("staging-npkg"),
    });

    let catalog = work.join("npkg.catalog");
    let npkg_checker2 = work.join("mock-npkg-cat.sh");
    let npkg_script2 = format!(
        r#"#!/usr/bin/env bash
set -euo pipefail
SUB="$1"; shift
if [ "$SUB" != "verify-npkg" ]; then exit 2; fi
NPKG=""
while [ $# -gt 0 ]; do
  case "$1" in
    --npkg) NPKG="$2"; shift 2 ;;
    *) shift 1 ;;
  esac
done
TAG="$(head -n 1 "$NPKG" | tr -cd 'A-Za-z0-9_:-')"
ROW="$(grep -E "^${{TAG}}\|" "{cat}" | head -n 1 || true)"
if [ -z "$ROW" ]; then exit 1; fi
IFS='|' read -r _T MODE B3 STEP STACK MODEL EXECFN PEAKFN <<< "$ROW"
case "$MODE" in
  OK)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"%s","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"execution_model":"%s","exec_fn":"%s","peak_stack_fn":"%s","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STEP" "$MODEL" "$MODEL" "$EXECFN" "$PEAKFN" "$STACK"
    ;;
  BOUNDLESS)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STACK"
    ;;
  U64MAX)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_step_bound":18446744073709551615,"exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STACK"
    ;;
  MISSING_MODEL)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"%s","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"exec_fn":"%s","peak_stack_fn":"%s","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STEP" "$MODEL" "$EXECFN" "$PEAKFN" "$STACK"
    ;;
  MISSING_EXEC_FN)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"%s","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"execution_model":"%s","peak_stack_fn":"%s","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STEP" "$MODEL" "$MODEL" "$PEAKFN" "$STACK"
    ;;
  MISSING_PEAK_FN)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"%s","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound","theorem_digest":"{art}"}},"execution_model":"%s","exec_fn":"%s","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STEP" "$MODEL" "$MODEL" "$EXECFN" "$STACK"
    ;;
  SCALAR_ONLY)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_step_bound":%s,"execution_model":"%s","exec_fn":"%s","peak_stack_fn":"%s","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STEP" "$MODEL" "$EXECFN" "$PEAKFN" "$STACK"
    ;;
  INCOMPLETE_BOUND)
    printf '{{"schema":"{schema}","status":"verified_live_replayed","verification_depth":"spec_verified","admitted":true,"verified":true,"live_replayed":true,"independent_kernel_verified":true,"unverified_text_bytes":0,"wx_clean":true,"npkg_blake3":"%s","header_blake3":"{hdr}","spec_id":"{spec}","contract_id":"{contract}","abi_id":"{abi}","artifact_blake3":"{art}","so_blake3":"{so}","exec_text_blake3":"{txt}","exec_text_off":4096,"exec_text_len":4096,"proven_execution_bound":{{"unit":"inclusive_native_instructions","expr_json":"{{\\"op\\":\\"const\\",\\"value\\":\\"%s\\"}}","execution_model":"%s","accounting_rule":"inclusive_native_insn_count","theorem_ref":"NobleCert.step_bound"}},"execution_model":"%s","exec_fn":"%s","peak_stack_fn":"%s","exported_symbol_count":2,"verified_symbol_count":2,"symbols":[{{"name":"k","stack_bound_bytes":%s}}],"symbol_receipts":{{"exported_symbol_count":2,"verified_symbol_count":2,"all_exported_symbols_bound":true,"live_replayed":true}}}}\n' "$B3" "$STEP" "$MODEL" "$MODEL" "$EXECFN" "$PEAKFN" "$STACK"
    ;;
  *)
    exit 1
    ;;
esac
"#,
        cat = catalog.display(),
        schema = NPKG_WITNESS_SCHEMA,
        spec = spec_id.to_hex(),
        contract = contract_id.to_hex(),
        abi = abi_id.to_hex(),
    );
    fs::write(&npkg_checker2, npkg_script2).expect("write npkg_checker2");
    let mut p2 = fs::metadata(&npkg_checker2).expect("meta").permissions();
    p2.set_mode(0o755);
    fs::set_permissions(&npkg_checker2, p2).expect("chmod");
    let _ = npkg_verifier;
    let npkg_verifier = SubprocessNpkgVerifier::new(NpkgWitnessConfig {
        binary_path: npkg_checker2,
        pubkey: NpkgPubkeySource::PubkeyHex("aa".repeat(56)),
        manifest_path: None,
        symbol_receipts_path: None,
        symbol_exports_dir: None,
        lean_bin: None,
        nanoda_bin: None,
        con_ron_bin: None,
        leanchecker_paranoid_bin: None,
        base_ndjson_path: None,
        base_closure_blake3: None,
        admission_policy_path: None,
        require_con_ron: false,
        timeout_ms: 10_000,
        staging_dir: work.join("staging-npkg2"),
    });

    let add_npkg_case = |tag: &str,
                         mode: &str,
                         checker_step: u64,
                         claimed_step: u64,
                         checker_stack: u64,
                         claimed_stack: u64,
                         model: &str,
                         exec_fn: &str,
                         peak_fn: &str,
                         pad_len: usize| {
        let mut art_bytes = format!("{tag}\n").into_bytes();
        art_bytes.extend(std::iter::repeat_n(0x90u8, pad_len));
        let b = ImplBundle::build(ImplBundleParams {
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            isa_required: IsaTarget::X86_64Avx512,
            claimed_step_bound: claimed_step,
            claimed_stack_bytes: claimed_stack,
            artifact_bytes: art_bytes,
            witness_payload: "embedded".to_string(),
        })
        .expect("build npkg bundle");
        let mut f = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&catalog)
            .expect("open catalog");
        use std::io::Write as _;
        writeln!(
            f,
            "{tag}|{mode}|{}|{checker_step}|{checker_stack}|{model}|{exec_fn}|{peak_fn}",
            b.artifact_blake3().to_hex(),
        )
        .expect("write row");
        b
    };

    // (a) Negative #6 (`.npkg` boundless -> ResearchOnly, refused from slot!)
    let npkg_boundless = add_npkg_case(
        "NPKG_BOUNDLESS",
        "BOUNDLESS",
        0,
        50,
        64,
        64,
        "x86_64_store_world",
        "ExecStoreWorldLinked",
        "peakStack",
        16,
    );
    let v_npkg_boundless = npkg_verifier.verify_bundle(&npkg_boundless);
    assert!(
        matches!(
            v_npkg_boundless,
            AdmissionVerdict::ResearchOnly { ref code, .. }
                if code == E_ADMISSION_BOUND_REQUIRED
        ),
        "boundless .npkg MUST yield ResearchOnly ({E_ADMISSION_BOUND_REQUIRED}), got {v_npkg_boundless:?}"
    );

    // (b) `u64::MAX` placeholder banned on `.npkg`!
    let npkg_u64max = add_npkg_case(
        "NPKG_U64MAX",
        "U64MAX",
        u64::MAX,
        50,
        64,
        64,
        "x86_64_store_world",
        "ExecStoreWorldLinked",
        "peakStack",
        16,
    );
    let v_npkg_u64max = npkg_verifier.verify_bundle(&npkg_u64max);
    assert!(
        matches!(
            v_npkg_u64max,
            AdmissionVerdict::Rejected { ref code, .. }
                if code == "E_BOUND_PLACEHOLDER_FORBIDDEN"
        ),
        "u64::MAX placeholder on .npkg MUST be rejected, got {v_npkg_u64max:?}"
    );

    // (c) Negative #7 (model-only `noble_region_machine` on `.npkg` -> ResearchOnly!)
    let npkg_model_only = add_npkg_case(
        "NPKG_MODEL_ONLY",
        "OK",
        50,
        50,
        64,
        64,
        "noble_region_machine",
        "ExecStoreWorldLinked",
        "peakStack",
        16,
    );
    let v_npkg_model = npkg_verifier.verify_bundle(&npkg_model_only);
    assert!(
        matches!(
            v_npkg_model,
            AdmissionVerdict::ResearchOnly { ref code, .. }
                if code == E_ADMISSION_MODEL_ONLY_NOT_ADMITTED
        ),
        "model-only .npkg MUST be refused, got {v_npkg_model:?}"
    );

    // (d) Negative #1 (understated claimed step with recomputed bundle hash -> Rejected!)
    let npkg_understated = add_npkg_case(
        "NPKG_UNDERSTATED",
        "OK",
        100,
        50,
        64,
        64,
        "x86_64_store_world",
        "ExecStoreWorldLinked",
        "peakStack",
        16,
    );
    assert!(matches!(
        npkg_verifier.verify_bundle(&npkg_understated),
        AdmissionVerdict::Rejected { .. }
    ));

    // (e) Negative #3 (wrong exec_fn on `.npkg` -> Rejected!)
    let npkg_wrong_exec = add_npkg_case(
        "NPKG_WRONG_EXEC",
        "OK",
        50,
        50,
        64,
        64,
        "x86_64_store_world",
        "ExecWrongCallee",
        "peakStack",
        16,
    );
    assert!(matches!(
        npkg_verifier.verify_bundle(&npkg_wrong_exec),
        AdmissionVerdict::Rejected { .. }
    ));

    // (f) Negative #4 (zero peak_stack_fn on `.npkg` -> Rejected!)
    let npkg_zero_peak = add_npkg_case(
        "NPKG_ZERO_PEAK",
        "OK",
        50,
        50,
        0,
        64,
        "x86_64_store_world",
        "ExecStoreWorldLinked",
        "peakStack",
        16,
    );
    assert!(matches!(
        npkg_verifier.verify_bundle(&npkg_zero_peak),
        AdmissionVerdict::Rejected { .. }
    ));

    // (f2) Missing-metadata fail-closed controls on `.npkg` (ZERO silent defaults!):
    // Omitting `execution_model`, `exec_fn`, OR `peak_stack_fn` MUST return ResearchOnly
    // (`E_ADMISSION_MISSING_CHECKER_METADATA`) and CANNOT be admitted into slots!
    let mut missing_meta_npkg_slots =
        AtomicFsSlotTable::new(work.join("slots-npkg-missing-meta")).expect("missing meta slots");
    let mut missing_meta_engine = WorldStoreSyncEngine::new();
    missing_meta_engine.subscribe(abi_id.clone());
    for (tag, mode) in [
        ("NPKG_MISSING_MODEL", "MISSING_MODEL"),
        ("NPKG_MISSING_EXEC_FN", "MISSING_EXEC_FN"),
        ("NPKG_MISSING_PEAK_FN", "MISSING_PEAK_FN"),
    ] {
        let missing_bundle = add_npkg_case(
            tag,
            mode,
            50,
            50,
            64,
            64,
            "x86_64_store_world",
            "ExecStoreWorldLinked",
            "peakStack",
            16,
        );
        let verdict = npkg_verifier.verify_bundle(&missing_bundle);
        assert!(
            matches!(
                verdict,
                AdmissionVerdict::ResearchOnly { ref code, .. }
                    if code == E_ADMISSION_MISSING_CHECKER_METADATA
            ),
            "npkg case `{mode}` MUST yield ResearchOnly ({E_ADMISSION_MISSING_CHECKER_METADATA}), got {verdict:?}"
        );
        assert!(missing_meta_engine
            .verify_and_admit_bundle(missing_bundle, &npkg_verifier, &mut missing_meta_npkg_slots)
            .is_err());
        assert!(missing_meta_npkg_slots.current_slot(&abi_id).is_none());
    }

    // (f3) P2 #3 fail-closed controls on `.npkg`: bare scalar `proven_step_bound` without
    // structured `proven_execution_bound` (and incomplete structured bound missing
    // `theorem_digest`) MUST fail closed to ResearchOnly (`E_ADMISSION_BOUND_REQUIRED`) and
    // refuse slot admission!
    for (tag, mode) in [
        ("NPKG_SCALAR_ONLY", "SCALAR_ONLY"),
        ("NPKG_INCOMPLETE_BOUND", "INCOMPLETE_BOUND"),
    ] {
        let bad_bound = add_npkg_case(
            tag,
            mode,
            50,
            50,
            64,
            64,
            "x86_64_store_world",
            "ExecStoreWorldLinked",
            "peakStack",
            16,
        );
        let verdict = npkg_verifier.verify_bundle(&bad_bound);
        assert!(
            matches!(
                verdict,
                AdmissionVerdict::ResearchOnly { ref code, .. }
                    if code == E_ADMISSION_BOUND_REQUIRED
            ),
            "npkg case `{mode}` MUST yield ResearchOnly ({E_ADMISSION_BOUND_REQUIRED}), got {verdict:?}"
        );
        assert!(missing_meta_engine
            .verify_and_admit_bundle(bad_bound, &npkg_verifier, &mut missing_meta_npkg_slots)
            .is_err());
        assert!(missing_meta_npkg_slots.current_slot(&abi_id).is_none());
    }

    // (g) POSITIVE CONTROL + OFFLINE DIFFERENT-SIZED SWAP (v1 size=38 B -> v2 size=150 B)!
    let npkg_v1 = add_npkg_case(
        "NPKG_V1_SMALL",
        "OK",
        120,
        120,
        64,
        64,
        "x86_64_store_world",
        "ExecStoreWorldLinked",
        "peakStack",
        24,
    );
    let npkg_v2 = add_npkg_case(
        "NPKG_V2_LARGER",
        "OK",
        48,
        48,
        64,
        64,
        "x86_64_store_world",
        "ExecStoreWorldLinked",
        "peakStack",
        135,
    );
    assert_ne!(
        npkg_v1.artifact_bytes().len(),
        npkg_v2.artifact_bytes().len(),
        "swap test MUST swap between different artifact byte sizes"
    );

    let mut engine = WorldStoreSyncEngine::new();
    engine.subscribe(abi_id.clone());
    let mut slots = AtomicFsSlotTable::new(work.join("slots-npkg")).expect("fs slots");

    let out1 = engine
        .verify_and_admit_bundle(npkg_v1.clone(), &npkg_verifier, &mut slots)
        .expect("install v1");
    let receipt1_b3 = match out1 {
        SwapOutcome::InstalledInitial {
            installed_receipt, ..
        } => installed_receipt.slot_receipt_blake3().clone(),
        other => panic!("expected InstalledInitial, got {other:?}"),
    };

    let out2 = engine
        .verify_and_admit_bundle(npkg_v2.clone(), &npkg_verifier, &mut slots)
        .expect("offline different-sized hot-swap v1 -> v2");
    let receipt2_b3 = match out2 {
        SwapOutcome::HotSwapped {
            previous_artifact,
            new_artifact,
            installed_receipt,
            ..
        } => {
            assert_eq!(previous_artifact, *npkg_v1.artifact_blake3());
            assert_eq!(new_artifact, *npkg_v2.artifact_blake3());
            installed_receipt.slot_receipt_blake3().clone()
        }
        other => panic!("expected HotSwapped, got {other:?}"),
    };
    assert_ne!(
        receipt1_b3, receipt2_b3,
        "different-sized swap MUST issue a fresh artifact-bound slot receipt"
    );
    assert_eq!(
        fs::read(slots.artifact_path(&abi_id)).expect("read swapped v2 artifact"),
        npkg_v2.artifact_bytes()
    );

    let _ = fs::remove_dir_all(&work);
}
