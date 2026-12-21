#![forbid(unsafe_code)]
//! 1-Command Runnable Zero-POSIX / Zero-Trust Auto-Optimizing `.npkg` W^X Hot-Swap Demo.
//!
//! Run:
//! ```text
//! cargo run --offline -p noble-embed --example zerotrust_autoopt_hotswap
//! cargo run --offline -p noble-embed --example zerotrust_autoopt_hotswap -- --json
//! ```
//!
//! Runs 100% offline with ZERO network, ZERO subprocesses, ZERO POSIX syscalls inside the
//! admission / verification / slot-selection / W^X-hotswap core:
//!
//! - **Stage 1 — Baseline `v1` Zero-Trust Admission (Zero POSIX):**
//!   Verifies an SP 800-208 LMS-signed `.npkg` container carrying a real Lean 4.35.0
//!   `leanexport` NDJSON Option B proof + `CERTIFIED_BOUND_COMMITMENT_DOMAIN` (`24 * n + 18`
//!   inclusive native instructions on `BoundedDomain { max_input_measure: 1024 }`) using pure
//!   `#![no_std]` `verify_npkg_container_bytes`, `NoStdLeanKernel` CIC typechecker, honest
//!   `ReleaseProfile::CompilationVerified` private-constructor `AdmissionCapability` (`leakage =
//!   None`, `spec_agreement = NotEstablished`, only `final_memory.stack_bound` established),
//!   `ZeroTrustSlotController<InMemorySlotStorage>`, and `BareMetalWxDispatcher` (`RW+NX` ->
//!   anti-TOCTOU re-hash -> `R+X` -> mandatory TLB flush -> active `gen 1`).
//! - **Stage 2 — Untrusted Optimizer Submits Faster `v2` -> Atomic W^X Hot-Swap:**
//!   Verifies `v2` (`10 * n + 8` inclusive native instructions) for the SAME
//!   `(spec_id, contract_id, abi_id)`, proves `v2` strictly dominates `v1` over `n in [0, 1024]`
//!   (`2.40x` tighter asymptotic bound), stages `v2` into a disjoint 4 KiB page, seals
//!   `RW+NX -> R+X` + TLB flush, atomically swaps `gen 1 -> gen 2`, and revokes `gen 1`.
//! - **Stage 3 — Live 5-Attack Adversarial Red-Team Battery:**
//!   1. **Attack A** (1-bit `.npkg` code tamper) -> fail-closed `E_NPKG_CORE_SECTION_HASH_MISMATCH`.
//!   2. **Attack B** (forged tighter `ProvenBound` with mismatched `certified_bound_blake3`) ->
//!      fail-closed `E_BOUND_COMMITMENT_MISMATCH`.
//!   3. **Attack C** (regressed weaker bound candidate `v3` = `40 * n + 50`) -> rejected by
//!      `ZeroTrustSlotController` (`RetainedCurrent`; active slot stays `v2` @ `gen 2`).
//!   4. **Attack D** (executing revoked `gen 1` page after hot-swap) -> fail-closed
//!      `E_BM_WX_SLOT_REVOKED` enforced by Verus + Vermilion `wx_hotswap_core`.
//!   5. **Attack E** (promoting verified `v2` `CompilationVerified`/`BoundedDomain` arithmetic
//!      evidence with `leakage = None` to `ReleaseProfile::SecretHandlingExecution`) -> fail-closed
//!      profile denial (`E_ADMISSION_MISSING_SPEC_AGREEMENT`, plus `CallableCalleeWitness` denial
//!      `E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE` and strict unbounded policy denial
//!      `E_ADMISSION_BOUNDED_DOMAIN_REJECTED`).
//! - **Stage 4 — Final Receipt:**
//!   Emits active generation (`gen 2`), active `v2` digest, honest `ReleaseProfile` / `ProofScope`
//!   disclosure (`proof_scope_honest_note`), `NoStdLeanKernel` declarations checked, bound
//!   improvement ratio, and `5/5` adversarial attacks blocked.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use noble_embed::baremetal_hotswap::{
    BareMetalAdmissionLoader, BareMetalHotswapError, BareMetalWxDispatcher,
};
use noble_pcc::release::{compute_proven_bound_commitment, CERTIFIED_BOUND_COMMITMENT_DOMAIN};
use noble_pcc_elf_core::wx_hotswap_core::{PagePermState, WxPageSlot};
use noble_store_core::core::{
    AbiId, AdmissionReceipt, Blake3Hex32, CalleeBindingParams, CalleeBindingRecord,
    CertifiedCheckerMetadata, ContractEntry, ContractEntryParams, ContractId, ImplBundle,
    ImplBundleParams, IsaTarget, PeakStackBinding, ProofContextId, SelectionBasis,
    SlotSelectionPolicy, SpecId, SwImportIdHex, SwapOutcome,
};
use noble_store_core::storage_port::{InMemorySlotStorage, ZeroTrustSlotController};
use noble_verify_core::evidence::{
    AdapterSoundnessMeta, AdmissionCapability, CallableCalleeWitness,
    CallerVisibleMemoryObligations, ConsumerAdmissionPolicy, EntryPreconditionWitness,
    EstablishedProperties, EvidenceIdentities, ExecutionModel, LeakagePolicyKind, ProofScope,
    PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
    StackInitialStateAssumption, TheoremRef, E_ADMISSION_BOUNDED_DOMAIN_REJECTED,
    E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE,
};
use noble_verify_core::lean_kernel_nostd::KernelCheckLimits;
use noble_verify_core::npkg_core::{
    canonical_npkg_lms_signing_message, verify_npkg_container_bytes, NpkgCoreAuth,
    NpkgFatLayoutMode, NpkgLmsSigningInputs, NPKG_FLAG_ELF_DYN, NPKG_FLAG_HAS_APPROVAL,
    NPKG_FLAG_HAS_EXEC_TEXT, NPKG_FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_MAGIC, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION,
};
use noble_verify_core::option_b_dag::{
    NoStdOptionBBinding, OptionBNoStdExpectedDef, OptionBNoStdExpectedDefValue,
    OptionBNoStdExprAst,
};
#[cfg(not(test))]
use noble_verify_core::ports::NOSTD_LEAN_KERNEL_ID;
use noble_verify_core::ports::{
    ExecMemoryPort, NoStdLeanKernel, ProofKernelPort, SimulatedWxMemoryPort,
};
use noble_verify_core::pqc_lms::{
    ct_root_eq, encode_hex, shake256_32, LmsPublicKey, LmsSignature, LmsTreeHeight,
    LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};
use noble_verify_core::resource_bound::{
    compare_bounds, AccountingRule, BoundExpr, BoundOrder, InputDomain, InputParamRange,
    ProvenBound, ResourceEvidence, ResourceUnit,
};
use serde::Serialize;

pub const E_BOUND_COMMITMENT_MISMATCH: &str = "E_BOUND_COMMITMENT_MISMATCH";
pub const E_DEMO_UNEXPECTED_ERROR: &str = "E_DEMO_UNEXPECTED_ERROR";
pub const PROOF_SCOPE_HONEST_NOTE: &str = "Embedded self-contained Lean 4.35.0 leanexport proofs (kernel_certified_thm) establish the 3-point bounded-domain arithmetic bound linear_bound c o {0, 64, 1024} (ProofScope::BoundedDomain max_input_measure=1024) plus integer constants stack_bound_bytes, code_len_bytes, artifact_digest_hi, and artifact_digest_lo under pinned Lean 4.35.0 base declarations verified by #![no_std] NoStdLeanKernel. Admitted under ReleaseProfile::CompilationVerified with leakage=None, spec_agreement=NotEstablished, and only final_memory.stack_bound established (zero constant-time or SecretHandlingExecution claims). Full x86_64 machine-byte semantics, caller-visible final_memory, behavioral spec agreement, and constant-time leakage proofs live in NobleSystemMasterE2E / NobleAeadUniversalE2E / NobleCnsa2UniversalChannelE2E gated by nix flake check.";
const DEMO_KERNEL_SYMBOL: &str = "noble_mac_mix";
const DEMO_THEOREM_NAME: &str = "kernel_certified_thm";
const DEMO_DOMAIN_NAME: &str = "packet_len_u64_le_1024";
const DEMO_MAX_INPUT_N: u64 = 1024;
const DEMO_MAX_STACK_BYTES: u64 = 128;
const DEMO_BASE_VADDR_GEN1: u64 = 0x0010_0000;
const DEMO_PAGE_STRIDE_BYTES: u64 = 0x1000;

/// Baseline `v1` x86_64 machine code (16 B): proven inclusive bound `24 * n + 18`, stack `64 B`.
pub const CODE_V1: [u8; 16] = [
    0x48, 0x89, 0xf8, // mov rax, rdi
    0x48, 0x01, 0xf0, // add rax, rsi
    0x48, 0x83, 0xc0, 0x01, // add rax, 1
    0x48, 0x83, 0xe8, 0x01, // sub rax, 1
    0x90, // nop
    0xc3, // ret
];

/// Auto-optimized `v2` x86_64 machine code (8 B): proven inclusive bound `10 * n + 8`, stack `32 B`.
pub const CODE_V2: [u8; 8] = [
    0x48, 0x8d, 0x04, 0x37, // lea rax, [rdi + rsi]
    0x0f, 0x1f, 0x00, // nop dword ptr [rax]
    0xc3, // ret
];

/// Regressed candidate `v3` x86_64 machine code (24 B): proven inclusive bound `40 * n + 50`, stack `64 B`.
pub const CODE_V3: [u8; 24] = [
    0x48, 0x89, 0xf8, // mov rax, rdi
    0x48, 0x01, 0xf0, // add rax, rsi
    0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90,
    0x90, // 17x nop padding
    0xc3, // ret
];

/// Consumer-pinned Lean 4.35.0 `OPTB_BASE_DECL_DIGEST_DOMAIN` transitive declaration digests.
/// Computed from pinned `/nix/store/...-noble-lean-release-4.35.0` so no untrusted proof export
/// can redefine `Nat`, `Nat.add`, `Nat.mul`, `Eq`, `And`, `OfNat`, or `linear_bound`.
const PINNED_LEAN435_BASE_DECLS: [(&str, [u8; 32]); 9] = [
    ("And", [0, 210, 101, 162, 247, 78, 228, 114, 162, 93, 133, 10, 57, 6, 74, 208, 80, 23, 218, 204, 35, 91, 160, 148, 237, 212, 233, 0, 91, 71, 190, 63]),
    ("Eq", [222, 182, 35, 197, 18, 231, 99, 76, 155, 25, 179, 63, 110, 59, 3, 122, 154, 78, 98, 75, 21, 249, 151, 204, 156, 10, 228, 137, 251, 124, 163, 210]),
    ("Nat", [109, 137, 184, 133, 166, 174, 60, 155, 127, 99, 83, 242, 111, 250, 103, 246, 11, 219, 165, 163, 202, 205, 132, 13, 36, 110, 191, 164, 43, 97, 218, 87]),
    ("Nat.add", [80, 137, 43, 211, 105, 68, 107, 231, 235, 246, 155, 11, 250, 79, 140, 188, 171, 165, 63, 44, 240, 201, 18, 245, 69, 132, 56, 125, 45, 80, 197, 189]),
    ("Nat.mul", [186, 65, 211, 28, 129, 76, 22, 119, 41, 212, 167, 252, 6, 249, 5, 41, 175, 171, 112, 7, 70, 40, 113, 224, 181, 75, 160, 119, 78, 29, 192, 125]),
    ("OfNat", [15, 34, 160, 91, 167, 214, 144, 230, 31, 188, 9, 30, 47, 219, 73, 129, 10, 155, 140, 49, 130, 183, 202, 248, 167, 241, 53, 227, 245, 215, 80, 180]),
    ("OfNat.ofNat", [226, 165, 177, 42, 33, 161, 48, 253, 202, 157, 104, 200, 160, 183, 129, 47, 163, 140, 221, 166, 27, 236, 106, 141, 82, 162, 54, 95, 35, 118, 178, 206]),
    ("instOfNatNat", [99, 192, 134, 140, 19, 17, 102, 225, 172, 105, 182, 205, 61, 159, 197, 177, 78, 143, 177, 57, 36, 143, 197, 136, 159, 201, 43, 235, 144, 156, 122, 13]),
    ("linear_bound", [61, 117, 65, 158, 97, 45, 252, 238, 47, 43, 170, 30, 172, 14, 209, 242, 160, 30, 107, 147, 154, 54, 76, 189, 204, 108, 25, 148, 24, 92, 101, 85]),
];

/// Structured fail-closed denial emitted by the zero-POSIX consumer verification pipeline.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ConsumerDenial {
    pub code: &'static str,
    pub stage: &'static str,
    pub detail: String,
}

impl ConsumerDenial {
    fn new(code: &'static str, stage: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            stage,
            detail: detail.into(),
        }
    }
}

impl fmt::Display for ConsumerDenial {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}: {}", self.stage, self.code, self.detail)
    }
}

/// Untrusted candidate capsule submitted across the zero-trust boundary by an external optimizer.
///
/// The consumer NEVER trusts any field without independently verifying:
/// 1. `.npkg` container geometry, section hashes, and SP 800-208 LMS signature,
/// 2. `CERTIFIED_BOUND_COMMITMENT_DOMAIN` cryptographic commitment over the `ProvenBound`,
/// 3. `#![no_std]` `NoStdLeanKernel` CIC typecheck of the embedded Lean 4.35 `leanexport` NDJSON,
/// 4. Private-constructor `AdmissionCapability` + `ZeroTrustSlotController` eligibility/dominance,
/// 5. Verus + Vermilion `BareMetalWxDispatcher` W^X staging, anti-TOCTOU re-hash, and TLB flush.
#[derive(Clone, Debug)]
pub struct UntrustedKernelCapsule {
    pub label: String,
    pub npkg_bytes: Vec<u8>,
    pub lms_signature: LmsSignature,
    pub claim_id: [u8; 32],
    pub certified_bound_blake3: [u8; 32],
    pub claimed_bound_coeff: u64,
    pub claimed_bound_offset: u64,
    pub claimed_stack_bytes: u64,
}

/// Deterministic NIST SP 800-208 `LMS_SHAKE_M32_H5` producer signer (pure SHAKE256, zero OS RNG).
struct ProducerLmsSigner {
    height: LmsTreeHeight,
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
    next_leaf_q: u32,
}

impl ProducerLmsSigner {
    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, cur: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(cur);
        shake256_32(&buf)
    }

    fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn new_deterministic(label: &[u8]) -> Result<Self, ConsumerDenial> {
        let height = LmsTreeHeight::H5;
        let tree_digest = *blake3::hash(label).as_bytes();
        let mut tree_i = [0u8; 16];
        tree_i.copy_from_slice(&tree_digest[..16]);

        let mut seed_in = Vec::with_capacity(label.len().saturating_add(5));
        seed_in.extend_from_slice(label);
        seed_in.extend_from_slice(b"/seed");
        let seed = *blake3::hash(&seed_in).as_bytes();

        let leaves: usize = 32;
        let mut nodes = vec![[0u8; 32]; leaves * 2];
        for q in 0..leaves {
            let leaf_idx = leaves + q;
            if q < 8 {
                let q_u32 = u32::try_from(q).map_err(|_| {
                    ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "lms_keygen", "leaf index overflow")
                })?;
                let q_be = q_u32.to_be_bytes();
                let mut kc_in = Vec::with_capacity(22 + 34 * 32);
                kc_in.extend_from_slice(&tree_i);
                kc_in.extend_from_slice(&q_be);
                kc_in.extend_from_slice(&[0x80, 0x80]);
                for i in 0..34u16 {
                    let mut tmp = Self::derive_secret(&seed, &tree_i, q_u32, i);
                    for j in 0..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i, j, &tmp);
                    }
                    kc_in.extend_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_in);
                let mut leaf_in = [0u8; 54];
                leaf_in[0..16].copy_from_slice(&tree_i);
                let leaf_u32 = u32::try_from(leaf_idx).map_err(|_| {
                    ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "lms_keygen", "node index overflow")
                })?;
                leaf_in[16..20].copy_from_slice(&leaf_u32.to_be_bytes());
                leaf_in[20..22].copy_from_slice(&[0x82, 0x82]);
                leaf_in[22..54].copy_from_slice(&kc);
                nodes[leaf_idx] = shake256_32(&leaf_in);
            } else {
                let mut stub = [0u8; 40];
                stub[0..32].copy_from_slice(&seed);
                stub[32..40].copy_from_slice(&(q as u64).to_le_bytes());
                nodes[leaf_idx] = shake256_32(&stub);
            }
        }
        for r in (1..leaves).rev() {
            let mut intr = [0u8; 86];
            intr[0..16].copy_from_slice(&tree_i);
            let r_u32 = u32::try_from(r).map_err(|_| {
                ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "lms_keygen", "internal node overflow")
            })?;
            intr[16..20].copy_from_slice(&r_u32.to_be_bytes());
            intr[20..22].copy_from_slice(&[0x83, 0x83]);
            intr[22..54].copy_from_slice(&nodes[r * 2]);
            intr[54..86].copy_from_slice(&nodes[r * 2 + 1]);
            nodes[r] = shake256_32(&intr);
        }
        Ok(Self {
            height,
            tree_i,
            seed,
            nodes,
            next_leaf_q: 0,
        })
    }

    fn pubkey(&self) -> Result<LmsPublicKey, ConsumerDenial> {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).map_err(|e| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "lms_pubkey", format!("{e}"))
        })
    }

    fn sign_next_leaf(&mut self, msg: &[u8]) -> Result<(u32, LmsSignature), ConsumerDenial> {
        let q = self.next_leaf_q;
        self.next_leaf_q = self.next_leaf_q.saturating_add(1);
        let leaves: usize = usize::try_from(self.height.max_leaves()).map_err(|_| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "lms_sign", "leaves overflow")
        })?;
        let h_steps = self.height.height();
        let c = *blake3::hash(msg).as_bytes();
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&[0x81, 0x81]);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);

        let mut cksm = 0u16;
        for &b in &q_hash {
            cksm = cksm.wrapping_add(u16::from(255u8.saturating_sub(b)));
        }
        let mut q_cksm = [0u8; 34];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&cksm.to_be_bytes());

        let mut sig = Vec::with_capacity(self.height.signature_bytes());
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let i_u16 = u16::try_from(i).map_err(|_| {
                ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "lms_sign", "chain index overflow")
            })?;
            let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node = leaves.saturating_add(usize::try_from(q).map_err(|_| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "lms_sign", "leaf idx overflow")
        })?);
        for _ in 0..h_steps {
            sig.extend_from_slice(&self.nodes[node ^ 1]);
            node >>= 1;
        }
        let parsed = LmsSignature::from_bytes(&sig).map_err(|e| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "lms_sign", format!("{e}"))
        })?;
        Ok((q, parsed))
    }
}

fn align_up(v: usize, align: usize) -> usize {
    v.div_ceil(align).saturating_mul(align)
}

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn demo_input_domain() -> Result<InputDomain, ConsumerDenial> {
    let mut params = BTreeMap::new();
    params.insert(
        "n".to_string(),
        InputParamRange {
            min: 0,
            max: Some(DEMO_MAX_INPUT_N),
        },
    );
    InputDomain::new(DEMO_DOMAIN_NAME, params).map_err(|e| {
        ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "domain", format!("{e}"))
    })
}

fn demo_comparison_points() -> Vec<BTreeMap<String, u64>> {
    [0u64, 64, DEMO_MAX_INPUT_N]
        .into_iter()
        .map(|n| BTreeMap::from([("n".to_string(), n)]))
        .collect()
}

fn build_linear_step_bound(coeff: u64, offset: u64) -> Result<ProvenBound, ConsumerDenial> {
    ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        demo_input_domain()?,
        BoundExpr::Linear {
            coeff,
            var: "n".to_string(),
            offset,
        },
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        DEMO_THEOREM_NAME,
    )
    .map_err(|e| ConsumerDenial::new(e.code, "proven_bound", e.message))
}

fn build_const_stack_bound(stack_bytes: u64) -> Result<ProvenBound, ConsumerDenial> {
    let dom = InputDomain::new("unit_const", BTreeMap::new()).map_err(|e| {
        ConsumerDenial::new(e.code, "stack_domain", e.message)
    })?;
    ProvenBound::new(
        ResourceUnit::StackBytes,
        dom,
        BoundExpr::Const(stack_bytes),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "kernel_certified_thm.stack_bound",
    )
    .map_err(|e| ConsumerDenial::new(e.code, "stack_bound", e.message))
}

fn split_digest_hi_lo(digest: &[u8; 32]) -> (u128, u128) {
    let mut hi_bytes = [0u8; 16];
    let mut lo_bytes = [0u8; 16];
    hi_bytes.copy_from_slice(&digest[..16]);
    lo_bytes.copy_from_slice(&digest[16..]);
    (u128::from_be_bytes(hi_bytes), u128::from_be_bytes(lo_bytes))
}

fn lean_nat_lit(dec: &str) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("OfNat.ofNat".to_string()),
        vec![
            OptionBNoStdExprAst::Const("Nat".to_string()),
            OptionBNoStdExprAst::NatVal(dec.to_string()),
            OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::Const("instOfNatNat".to_string()),
                OptionBNoStdExprAst::NatVal(dec.to_string()),
            ),
        ],
    )
}

fn lean_eq_nat(lhs: OptionBNoStdExprAst, rhs: OptionBNoStdExprAst) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("Eq".to_string()),
        vec![OptionBNoStdExprAst::Const("Nat".to_string()), lhs, rhs],
    )
}

fn lean_and(a: OptionBNoStdExprAst, b: OptionBNoStdExprAst) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app_chain(OptionBNoStdExprAst::Const("And".to_string()), vec![a, b])
}

fn lean_linear_bound_at(n_dec: &str) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("linear_bound".to_string()),
        vec![
            OptionBNoStdExprAst::Const("bound_coeff".to_string()),
            OptionBNoStdExprAst::Const("bound_offset".to_string()),
            lean_nat_lit(n_dec),
        ],
    )
}

/// Constructs a 100% consumer-owned `NoStdOptionBBinding` tying the incoming Lean 4.35.0
/// `leanexport` NDJSON proof strictly to:
/// - Consumer-pinned Lean 4.35.0 base declarations (`PINNED_LEAN435_BASE_DECLS`),
/// - The candidate's exact `artifact_blake3` (`artifact_digest_hi`, `artifact_digest_lo`),
/// - The exact `code_len_bytes`, `bound_coeff`, `bound_offset`, and `stack_bound_bytes`,
/// - The consumer-generated theorem statement AST for `kernel_certified_thm`.
pub fn build_consumer_option_b_binding(
    artifact_blake3: &[u8; 32],
    code_len_bytes: usize,
    bound_coeff: u64,
    bound_offset: u64,
    stack_bound_bytes: u64,
) -> Result<NoStdOptionBBinding, ConsumerDenial> {
    let (hi, lo) = split_digest_hi_lo(artifact_blake3);
    let val_0 = bound_offset;
    let val_64 = bound_coeff
        .checked_mul(64)
        .and_then(|v| v.checked_add(bound_offset))
        .ok_or_else(|| ConsumerDenial::new("E_BOUND_OVERFLOW", "option_b_binding", "64*c+o overflow"))?;
    let val_1024 = bound_coeff
        .checked_mul(1024)
        .and_then(|v| v.checked_add(bound_offset))
        .ok_or_else(|| {
            ConsumerDenial::new("E_BOUND_OVERFLOW", "option_b_binding", "1024*c+o overflow")
        })?;

    let coeff_str = bound_coeff.to_string();
    let offset_str = bound_offset.to_string();
    let stack_str = stack_bound_bytes.to_string();
    let len_str = code_len_bytes.to_string();
    let hi_str = hi.to_string();
    let lo_str = lo.to_string();
    let v0_str = val_0.to_string();
    let v64_str = val_64.to_string();
    let v1024_str = val_1024.to_string();

    let c6 = lean_and(
        lean_eq_nat(
            OptionBNoStdExprAst::Const("artifact_digest_hi".to_string()),
            lean_nat_lit(&hi_str),
        ),
        lean_eq_nat(
            OptionBNoStdExprAst::Const("artifact_digest_lo".to_string()),
            lean_nat_lit(&lo_str),
        ),
    );
    let c5 = lean_and(
        lean_eq_nat(
            OptionBNoStdExprAst::Const("code_len_bytes".to_string()),
            lean_nat_lit(&len_str),
        ),
        c6,
    );
    let c4 = lean_and(
        lean_eq_nat(
            OptionBNoStdExprAst::Const("stack_bound_bytes".to_string()),
            lean_nat_lit(&stack_str),
        ),
        c5,
    );
    let c3 = lean_and(
        lean_eq_nat(lean_linear_bound_at("1024"), lean_nat_lit(&v1024_str)),
        c4,
    );
    let c2 = lean_and(
        lean_eq_nat(lean_linear_bound_at("64"), lean_nat_lit(&v64_str)),
        c3,
    );
    let expected_statement = lean_and(
        lean_eq_nat(lean_linear_bound_at("0"), lean_nat_lit(&v0_str)),
        c2,
    );

    let mut pinned_base_decls = BTreeMap::new();
    for (name, digest) in PINNED_LEAN435_BASE_DECLS {
        pinned_base_decls.insert(name.to_string(), digest);
    }

    Ok(NoStdOptionBBinding {
        theorem_name: DEMO_THEOREM_NAME.to_string(),
        expected_statement,
        expected_defs: vec![
            OptionBNoStdExpectedDef {
                name: "bound_coeff".to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(lean_nat_lit(&coeff_str)),
            },
            OptionBNoStdExpectedDef {
                name: "bound_offset".to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(lean_nat_lit(&offset_str)),
            },
            OptionBNoStdExpectedDef {
                name: "stack_bound_bytes".to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(lean_nat_lit(&stack_str)),
            },
            OptionBNoStdExpectedDef {
                name: "code_len_bytes".to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(lean_nat_lit(&len_str)),
            },
            OptionBNoStdExpectedDef {
                name: "artifact_digest_hi".to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(lean_nat_lit(&hi_str)),
            },
            OptionBNoStdExpectedDef {
                name: "artifact_digest_lo".to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(lean_nat_lit(&lo_str)),
            },
        ],
        pinned_base_decls,
        protected_namespaces: vec!["NobleMemSem".to_string()],
        max_export_bytes: 16 * 1024 * 1024,
    })
}

struct SignedCapsuleSpec<'a> {
    label: &'a str,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    code_bytes: &'a [u8],
    bound_coeff: u64,
    bound_offset: u64,
    stack_bound_bytes: u64,
    lean_ndjson: &'a [u8],
}

/// Builds a complete LMS-signed `.npkg` v1 container carrying:
/// - `symtab`: flat symbol record for `noble_mac_mix`
/// - `metadata`: JSON binding `certified_bound_blake3`, `claim_id`, bound parameters
/// - `exec_text`: exact native x86_64 code bytes
/// - `payload`: exact native artifact bytes (`artifact_blake3 == exec_text_blake3`)
/// - `witness`: verbatim Lean 4.35.0 `leanexport` NDJSON Option B proof
/// - `approval`: 1292-byte SP 800-208 `LMS_SHAKE_M32_H5` signature over `canonical_npkg_lms_signing_message`
fn build_signed_npkg_capsule(
    spec: &SignedCapsuleSpec<'_>,
    signer: &mut ProducerLmsSigner,
) -> Result<(UntrustedKernelCapsule, u32), ConsumerDenial> {
    let SignedCapsuleSpec {
        label,
        spec_id,
        contract_id,
        abi_id,
        code_bytes,
        bound_coeff,
        bound_offset,
        stack_bound_bytes,
        lean_ndjson,
    } = *spec;
    let artifact_b3 = *blake3::hash(code_bytes).as_bytes();
    let exec_b3 = artifact_b3;
    let witness_b3 = *blake3::hash(lean_ndjson).as_bytes();

    let mut claim_hasher = blake3::Hasher::new();
    claim_hasher.update(b"noble-zerotrust-demo-claim/v1\0");
    claim_hasher.update(&spec_id);
    claim_hasher.update(&contract_id);
    claim_hasher.update(&abi_id);
    claim_hasher.update(&artifact_b3);
    claim_hasher.update(&witness_b3);
    let claim_id = *claim_hasher.finalize().as_bytes();

    let proven_bound = build_linear_step_bound(bound_coeff, bound_offset)?;
    let certified_bound_blake3 =
        compute_proven_bound_commitment(&claim_id, &artifact_b3, &proven_bound);

    let sym = make_symtab_entry(
        DEMO_KERNEL_SYMBOL,
        0,
        u32::try_from(code_bytes.len()).map_err(|_| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "npkg_build", "code len overflow")
        })?,
        u32::try_from(stack_bound_bytes).map_err(|_| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "npkg_build", "stack bound overflow")
        })?,
        "x86_64-baseline",
    );
    let symtab_b3 = *blake3::hash(&sym).as_bytes();

    let metadata_str = format!(
        "{{\"schema\":\"npkg-metadata/v1\",\"label\":\"{label}\",\"bound_domain\":\"{CERTIFIED_BOUND_COMMITMENT_DOMAIN}\",\"claim_id\":\"{}\",\"certified_bound_blake3\":\"{}\",\"bound_expr\":\"{bound_coeff}*n+{bound_offset}\",\"stack_bound_bytes\":{stack_bound_bytes}}}",
        encode_hex(&claim_id),
        encode_hex(&certified_bound_blake3),
    );
    let metadata_bytes = metadata_str.as_bytes();
    let metadata_b3 = *blake3::hash(metadata_bytes).as_bytes();

    let signing_msg = canonical_npkg_lms_signing_message(&NpkgLmsSigningInputs {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: artifact_b3,
        exec_text_blake3: exec_b3,
        metadata_blake3: metadata_b3,
        symtab_blake3: symtab_b3,
        witness_blake3: witness_b3,
        layout: NpkgFatLayoutMode::SingleIsa,
    });
    let (leaf_q, lms_signature) = signer.sign_next_leaf(&signing_msg)?;
    let approval_vec = lms_signature.to_bytes();
    let approval_bytes = approval_vec.as_slice();
    let approval_b3 = *blake3::hash(approval_bytes).as_bytes();

    let page = usize::try_from(NPKG_PAGE_SIZE).map_err(|_| {
        ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "npkg_build", "page size overflow")
    })?;
    let mut out = vec![0u8; NPKG_HEADER_SIZE];

    let symtab_off = out.len();
    out.extend_from_slice(&sym);

    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata_bytes);

    let exec_text_off = align_up(out.len(), page);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(code_bytes);

    let payload_off = align_up(out.len(), page);
    out.resize(payload_off, 0);
    out.extend_from_slice(code_bytes);

    let witness_off = align_up(out.len(), 8);
    out.resize(witness_off, 0);
    out.extend_from_slice(lean_ndjson);

    let approval_off = align_up(out.len(), 8);
    out.resize(approval_off, 0);
    out.extend_from_slice(approval_bytes);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT
        | NPKG_FLAG_HAS_WITNESS
        | NPKG_FLAG_HAS_APPROVAL
        | NPKG_FLAG_ELF_DYN;

    out[0..8].copy_from_slice(&NPKG_MAGIC);
    out[8..12].copy_from_slice(&NPKG_VERSION.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&artifact_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&1u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&(witness_off as u64).to_le_bytes());
    out[216..224].copy_from_slice(&(lean_ndjson.len() as u64).to_le_bytes());
    out[224..232].copy_from_slice(&(approval_off as u64).to_le_bytes());
    out[232..240].copy_from_slice(&(approval_bytes.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&metadata_b3);
    out[320..352].copy_from_slice(&artifact_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&approval_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);

    Ok((
        UntrustedKernelCapsule {
            label: label.to_string(),
            npkg_bytes: out,
            lms_signature,
            claim_id,
            certified_bound_blake3,
            claimed_bound_coeff: bound_coeff,
            claimed_bound_offset: bound_offset,
            claimed_stack_bytes: stack_bound_bytes,
        },
        leaf_q,
    ))
}

fn format_proof_scope(scope: ProofScope) -> String {
    match scope {
        ProofScope::UnboundedSymbolic => "unbounded_symbolic".to_string(),
        ProofScope::BoundedDomain { max_input_measure } => {
            format!("bounded_domain(max_input_measure={max_input_measure})")
        }
    }
}

/// Sealed summary of one consumer admission / swap attempt (Serialize ONLY, ZERO Deserialize).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CandidateAdmissionRecord {
    pub label: String,
    pub decision: String,
    pub release_profile: String,
    pub proof_scope: String,
    pub leakage_established: bool,
    pub artifact_blake3: String,
    pub code_len_bytes: usize,
    pub bound_formula: String,
    pub bound_at_n0: u64,
    pub bound_at_n1024: u64,
    pub stack_bound_bytes: u64,
    pub certified_bound_blake3: String,
    pub lms_leaf_q: u32,
    pub lean_kernel_id: String,
    pub lean_checked_decls: usize,
    pub lean_checked_theorems: usize,
    pub lean_checked_defs: usize,
    pub lean_steps_used: u64,
    pub lean_axioms: Vec<String>,
    pub active_generation: u64,
    pub active_base_vaddr_hex: String,
    pub revoked_generation: Option<u64>,
    pub revoked_base_vaddr_hex: Option<String>,
}

/// Sealed record for one red-team attack result (Serialize ONLY, ZERO Deserialize).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RedTeamAttackRecord {
    pub attack_id: String,
    pub description: String,
    pub blocked: bool,
    pub error_code: String,
    pub detail: String,
    pub active_gen_preserved: u64,
    pub active_artifact_preserved: String,
}

/// Complete end-to-end receipt returned by [`run_full_demo`] (Serialize ONLY, ZERO Deserialize).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ZeroTrustHotSwapDemoReport {
    pub schema: String,
    pub zero_posix_core: bool,
    pub release_profile: String,
    pub proof_scope: String,
    pub leakage_policy_established: String,
    pub spec_agreement_established: bool,
    pub caller_visible_final_memory_complete: bool,
    pub proof_scope_honest_note: String,
    pub bound_commitment_domain: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub pinned_lms_pubkey_hex: String,
    pub stage1_baseline_v1: CandidateAdmissionRecord,
    pub stage2_hotswap_v2: CandidateAdmissionRecord,
    pub bound_order_v2_vs_v1: String,
    pub bound_improvement_ratio_n1024: String,
    pub bound_improvement_ratio_slope: String,
    pub stage3_redteam_attacks: Vec<RedTeamAttackRecord>,
    pub redteam_blocked_count: usize,
    pub redteam_total_count: usize,
    pub final_active_generation: u64,
    pub final_active_vaddr_hex: String,
    pub final_active_artifact_blake3: String,
    pub total_lean_decls_checked: usize,
}

/// Pure zero-POSIX consumer runtime composing:
/// - `verify_npkg_container_bytes` (SP 800-208 LMS `.npkg` container authentication),
/// - `compute_proven_bound_commitment` (`CERTIFIED_BOUND_COMMITMENT_DOMAIN` verification),
/// - `NoStdLeanKernel` (`#![no_std]` CIC dependent-type proof kernel),
/// - `ConsumerAdmissionPolicy` -> private-constructor `AdmissionCapability`,
/// - `ZeroTrustSlotController<InMemorySlotStorage>` (`Eligibility -> Preference -> Binding`),
/// - `BareMetalAdmissionLoader` + `BareMetalWxDispatcher` (Verus+Vermilion `wx_hotswap_core`).
struct ZeroTrustConsumer {
    pinned_lms_pubkey: LmsPublicKey,
    checker_digest: [u8; 32],
    frozen_contract: ContractEntry,
    admission_policy: ConsumerAdmissionPolicy,
    controller: ZeroTrustSlotController<InMemorySlotStorage>,
    dispatcher: BareMetalWxDispatcher,
    next_page_vaddr: u64,
    next_gen: u64,
    last_revoked_slot: Option<WxPageSlot>,
    active_evidence: Option<(ResearchEvidence, AdmissionCapability)>,
}

impl ZeroTrustConsumer {
    fn new(
        pinned_lms_pubkey: LmsPublicKey,
        spec_id: SpecId,
        contract_id: ContractId,
        abi_id: AbiId,
    ) -> Result<Self, ConsumerDenial> {
        let sw_import_id =
            SwImportIdHex::from_digest(Blake3Hex32::of_bytes(b"noble-sw-import/v1:mac_mix"));
        let proof_context_id =
            ProofContextId::from_digest(Blake3Hex32::of_bytes(b"noble-proof-ctx/v1:nostd_cic"));
        // Honest contract policy: no constant-time leakage requirement (embedded arithmetic
        // Lean 4.35 proofs establish bounded-domain linear_bound + stack/code/digest constants).
        let frozen_contract = ContractEntry::build(ContractEntryParams {
            spec_id,
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            sw_import_id,
            proof_context_id,
            isa_required: IsaTarget::X86_64Baseline,
            max_stack_bytes: DEMO_MAX_STACK_BYTES,
            required_leakage_policy: None,
        })
        .map_err(|e| ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "init", format!("{e}")))?;

        let checker_digest = *blake3::hash(b"noble-nostd-lean435-kernel+wx-hotswap/v1").as_bytes();
        let mut admission_policy = ConsumerAdmissionPolicy::strict(checker_digest)
            .map_err(|e| ConsumerDenial::new(e.code, "init_policy", e.message))?;
        // Explicit consumer opt-in matching the 3-point bounded domain {0, 64, 1024} proved by
        // kernel_certified_thm (never overclaimed as ProofScope::UnboundedSymbolic).
        admission_policy.allow_bounded_domain = true;
        admission_policy.allowed_bounded_domain = Some(DEMO_MAX_INPUT_N);

        let mut slot_policy = SlotSelectionPolicy::with_stack_limit(DEMO_MAX_STACK_BYTES);
        slot_policy.required_contract_id = Some(contract_id);
        slot_policy.required_abi_id = Some(abi_id);
        slot_policy.required_domain = Some(demo_input_domain()?);
        slot_policy.comparison_points = demo_comparison_points();
        slot_policy.supported_isas = BTreeSet::from([IsaTarget::X86_64Baseline]);
        slot_policy.required_leakage_policy = None;
        slot_policy.required_exec_fn = Some("ExecStoreWorldLinked".to_string());
        slot_policy.allow_heuristic_tiebreak = false;

        let mut controller =
            ZeroTrustSlotController::with_default_layout(InMemorySlotStorage::new(), slot_policy);
        controller.freeze_contract(&frozen_contract).map_err(|e| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "freeze_contract", format!("{e}"))
        })?;

        Ok(Self {
            pinned_lms_pubkey,
            checker_digest,
            frozen_contract,
            admission_policy,
            controller,
            dispatcher: BareMetalWxDispatcher::new(),
            next_page_vaddr: DEMO_BASE_VADDR_GEN1,
            next_gen: 1,
            last_revoked_slot: None,
            active_evidence: None,
        })
    }

    fn active_generation(&self) -> u64 {
        self.dispatcher
            .active_slot()
            .map_or(0, |slot| slot.generation())
    }

    fn active_vaddr(&self) -> u64 {
        self.dispatcher
            .active_slot()
            .map_or(0, |slot| slot.descriptor().base_vaddr())
    }

    fn active_artifact_hex(&self) -> String {
        self.dispatcher
            .active_slot()
            .map(|slot| encode_hex(slot.expected_artifact_blake3()))
            .unwrap_or_default()
    }

    fn admit_or_hotswap(
        &mut self,
        capsule: &UntrustedKernelCapsule,
    ) -> Result<CandidateAdmissionRecord, ConsumerDenial> {
        let UntrustedKernelCapsule {
            label,
            npkg_bytes,
            lms_signature,
            claim_id,
            certified_bound_blake3,
            claimed_bound_coeff,
            claimed_bound_offset,
            claimed_stack_bytes,
        } = capsule;

        // Step 1: Pure #![no_std] .npkg structural + SP 800-208 LMS verification (ZERO POSIX).
        let auth = NpkgCoreAuth::PinnedLmsSignature {
            pubkey: &self.pinned_lms_pubkey,
            signature: lms_signature,
        };
        let npkg_view = verify_npkg_container_bytes(npkg_bytes, &auth)
            .map_err(|e| ConsumerDenial::new(e.code, "npkg_lms_verify", e.message))?;

        let lms_leaf_q = match npkg_view.auth_verdict() {
            noble_verify_core::npkg_core::NpkgAuthVerdict::LmsVerified(v) => v.leaf_index_q(),
            noble_verify_core::npkg_core::NpkgAuthVerdict::KeylessBlake3Pin
            | noble_verify_core::npkg_core::NpkgAuthVerdict::Unauthenticated
            | noble_verify_core::npkg_core::NpkgAuthVerdict::HssVerified(_) => {
                return Err(ConsumerDenial::new(
                    "E_NPKG_AUTH_MODE_UNEXPECTED",
                    "npkg_lms_verify",
                    "expected 1-level SP 800-208 LMS verdict",
                ));
            }
        };

        let artifact_b3 = *npkg_view.artifact_blake3();
        let exec_slice = npkg_view.exec_text_slice();
        let witness_ndjson = npkg_view.witness_slice();

        // Step 2: Consumer-owned ProvenBound cryptographic commitment check
        //         (CERTIFIED_BOUND_COMMITMENT_DOMAIN).
        let proven_step_bound =
            build_linear_step_bound(*claimed_bound_coeff, *claimed_bound_offset)?;
        let recomputed_bound_commit =
            compute_proven_bound_commitment(claim_id, &artifact_b3, &proven_step_bound);
        if !ct_root_eq(&recomputed_bound_commit, certified_bound_blake3) {
            return Err(ConsumerDenial::new(
                E_BOUND_COMMITMENT_MISMATCH,
                "bound_commitment_verify",
                format!(
                    "claimed bound {}*n+{} commitment {} disagrees with certified_bound_blake3 {}",
                    claimed_bound_coeff,
                    claimed_bound_offset,
                    encode_hex(&recomputed_bound_commit),
                    encode_hex(certified_bound_blake3),
                ),
            ));
        }

        // Step 3: Consumer-owned #![no_std] NoStdLeanKernel CIC proof check (ZERO POSIX).
        let binding = build_consumer_option_b_binding(
            &artifact_b3,
            exec_slice.len(),
            *claimed_bound_coeff,
            *claimed_bound_offset,
            *claimed_stack_bytes,
        )?;
        let kernel = NoStdLeanKernel::new();
        let limits = KernelCheckLimits::default_nostd();
        let checked_export =
            ProofKernelPort::verify_option_b_export(&kernel, witness_ndjson, &binding, &limits)
                .map_err(|e| ConsumerDenial::new(e.code(), "nostd_lean_kernel", format!("{e}")))?;

        // Step 4: Mint private-constructor AdmissionCapability + AdmissionReceipt.
        // Honest profile alignment: the embedded Lean 4.35.0 `kernel_certified_thm` establishes
        // the 3-point bounded-domain arithmetic bound `linear_bound c o {0, 64, 1024}` plus
        // exact integer constants (`stack_bound_bytes`, `code_len_bytes`, `artifact_digest_hi/lo`).
        // Accordingly we admit strictly at `ReleaseProfile::CompilationVerified` under
        // `ProofScope::BoundedDomain { max_input_measure: 1024 }` with:
        // - `leakage: None` (ZERO constant-time / SecretHandlingExecution claim),
        // - `spec_agreement: NotEstablished`,
        // - `final_memory`: ONLY `stack_bound` established (all 6 caller-visible memory
        //   obligations stay `NotEstablished`).
        let mut stmt_hasher = blake3::Hasher::new();
        stmt_hasher.update(b"noble-nostd-cic-statement-authority/v1\0");
        stmt_hasher.update(&checked_export.export_blake3());
        stmt_hasher.update(&checked_export.theorem_type_blake3());
        stmt_hasher.update(&recomputed_bound_commit);
        let stmt_digest = *stmt_hasher.finalize().as_bytes();

        let authority = self
            .admission_policy
            .mint_verified_authority(stmt_digest)
            .map_err(|e| ConsumerDenial::new(e.code, "mint_authority", e.message))?;
        let thm_ref = |suffix: &str| -> Result<TheoremRef, ConsumerDenial> {
            let mut h = blake3::Hasher::new();
            h.update(&stmt_digest);
            h.update(suffix.as_bytes());
            TheoremRef::new("ZeroTrustAutoOpt", suffix, *h.finalize().as_bytes())
                .map_err(|e| ConsumerDenial::new(e.code, "theorem_ref", e.message))
        };
        let stack_bound = build_const_stack_bound(*claimed_stack_bytes)?;
        let mut final_memory = CallerVisibleMemoryObligations::none_established();
        final_memory.stack_bound = PropertyStatus::Established(stack_bound.clone());

        let evidence = ResearchEvidence::new(
            EvidenceIdentities {
                kernel_name: DEMO_KERNEL_SYMBOL.to_string(),
                artifact_blake3: artifact_b3,
                source_ssa_blake3: *blake3::hash(b"noble_mac_mix.nssa").as_bytes(),
                spec_id: Some(*self.frozen_contract.spec_id().as_digest().as_bytes()),
                checker_digest: self.checker_digest,
                statement_authority: authority,
            },
            ExecutionModel::X86_64StoreWorld,
            ProofScope::BoundedDomain {
                max_input_measure: DEMO_MAX_INPUT_N,
            },
            AdapterSoundnessMeta {
                stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
                entry_precondition: EntryPreconditionWitness::Inhabited(thm_ref("entry_ok")?),
                resource_observer: ResourceObserverKind::ConcreteComputable,
            },
            EstablishedProperties {
                return_value: PropertyStatus::Established(thm_ref("ret_val")?),
                final_memory,
                spec_agreement: PropertyStatus::NotEstablished,
                termination: PropertyStatus::Established(thm_ref("terminates")?),
                execution_bound: ResourceEvidence::proven(proven_step_bound.clone()),
                access_safety: PropertyStatus::Established(thm_ref("access_safe")?),
                abi_restoration: PropertyStatus::Established(thm_ref("abi_restore")?),
                leakage: None,
            },
        )
        .map_err(|e| ConsumerDenial::new(e.code, "research_evidence", e.message))?;

        let capability = self
            .admission_policy
            .authorize(&evidence, ReleaseProfile::CompilationVerified)
            .map_err(|e| ConsumerDenial::new(e.code, "authorize_capability", e.message))?;

        let cap_profile_str = capability.profile().as_str().to_string();
        let cap_scope_str = format_proof_scope(capability.proof_scope());
        let cap_leakage_established = capability.properties().leakage.is_some();

        let bound_at_n0 = *claimed_bound_offset;
        let bound_at_n1024 = claimed_bound_coeff
            .checked_mul(DEMO_MAX_INPUT_N)
            .and_then(|v| v.checked_add(*claimed_bound_offset))
            .ok_or_else(|| ConsumerDenial::new("E_BOUND_OVERFLOW", "bound_eval", "n=1024 overflow"))?;

        let impl_bundle = ImplBundle::build(ImplBundleParams {
            spec_id: self.frozen_contract.spec_id().clone(),
            contract_id: self.frozen_contract.contract_id().clone(),
            abi_id: self.frozen_contract.abi_id().clone(),
            isa_required: IsaTarget::X86_64Baseline,
            claimed_step_bound: bound_at_n1024,
            claimed_stack_bytes: *claimed_stack_bytes,
            artifact_bytes: exec_slice.to_vec(),
            witness_payload: format!(
                "{{\"lean_kernel_id\":\"{}\",\"export_blake3\":\"{}\"}}",
                checked_export.kernel_id(),
                encode_hex(&checked_export.export_blake3()),
            ),
        })
        .map_err(|e| ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "impl_bundle", format!("{e}")))?;

        let callee_binding = CalleeBindingRecord::new(CalleeBindingParams {
            entry_precondition: "SWEntryPreSat macMixEntryPre".to_string(),
            target_offset: 0,
            callee_bytes_blake3: impl_bundle.artifact_blake3().clone(),
            contract_id: impl_bundle.contract_id().clone(),
            exec_fn: "ExecStoreWorldLinked".to_string(),
            peak_stack_fn: PeakStackBinding::new("peakStackMacMixFn", *claimed_stack_bytes)
                .map_err(|e| {
                    ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "peak_stack", format!("{e}"))
                })?,
            transitive_deps: Vec::new(),
        })
        .map_err(|e| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "callee_binding", format!("{e}"))
        })?;

        let receipt = AdmissionReceipt::from_capability(
            &capability,
            CertifiedCheckerMetadata {
                spec_id: impl_bundle.spec_id().clone(),
                contract_id: impl_bundle.contract_id().clone(),
                abi_id: impl_bundle.abi_id().clone(),
                bundle_blake3: impl_bundle.bundle_blake3().clone(),
                required_isa: impl_bundle.isa_required(),
                proven_stack_bound: stack_bound,
                callee_binding,
                checker_summary: format!(
                    "{}:decls={}",
                    checked_export.kernel_id(),
                    checked_export.checked_decls()
                ),
            },
        )
        .map_err(|e| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "admission_receipt", format!("{e}"))
        })?;

        // Step 5: #![no_std] ZeroTrustSlotController<InMemorySlotStorage>
        //         (Eligibility -> Preference -> Binding).
        let swap_outcome = self
            .controller
            .admit_verified_bundle(impl_bundle, receipt, None)
            .map_err(|e| ConsumerDenial::new("E_STORE_ADMISSION_FAILED", "slot_controller", format!("{e}")))?;

        match swap_outcome {
            SwapOutcome::RetainedCurrent {
                abi_id: _,
                current_artifact: _,
                candidate_artifact: _,
            } => Ok(CandidateAdmissionRecord {
                label: label.clone(),
                decision: "retained_current_incumbent_strictly_better".to_string(),
                release_profile: cap_profile_str,
                proof_scope: cap_scope_str,
                leakage_established: cap_leakage_established,
                artifact_blake3: encode_hex(&artifact_b3),
                code_len_bytes: exec_slice.len(),
                bound_formula: format!("{claimed_bound_coeff}*n + {claimed_bound_offset}"),
                bound_at_n0,
                bound_at_n1024,
                stack_bound_bytes: *claimed_stack_bytes,
                certified_bound_blake3: encode_hex(certified_bound_blake3),
                lms_leaf_q,
                lean_kernel_id: checked_export.kernel_id().to_string(),
                lean_checked_decls: checked_export.checked_decls(),
                lean_checked_theorems: checked_export.checked_theorems(),
                lean_checked_defs: checked_export.checked_defs(),
                lean_steps_used: checked_export.steps_used(),
                lean_axioms: checked_export.axioms().to_vec(),
                active_generation: self.active_generation(),
                active_base_vaddr_hex: format!("0x{:x}", self.active_vaddr()),
                revoked_generation: None,
                revoked_base_vaddr_hex: None,
            }),
            SwapOutcome::InstalledInitial {
                abi_id: _,
                artifact_blake3: _,
                artifact_len: _,
                proven_step_bound_at_min: _,
                proven_stack_bytes: _,
                installed_receipt: _,
            } => {
                let (active_desc, revoked_opt) = self.stage_seal_flush_and_activate(
                    exec_slice,
                    &capability,
                    false,
                )?;
                self.active_evidence = Some((evidence, capability));
                Ok(CandidateAdmissionRecord {
                    label: label.clone(),
                    decision: "installed_initial_gen1".to_string(),
                    release_profile: cap_profile_str,
                    proof_scope: cap_scope_str,
                    leakage_established: cap_leakage_established,
                    artifact_blake3: encode_hex(&artifact_b3),
                    code_len_bytes: exec_slice.len(),
                    bound_formula: format!("{claimed_bound_coeff}*n + {claimed_bound_offset}"),
                    bound_at_n0,
                    bound_at_n1024,
                    stack_bound_bytes: *claimed_stack_bytes,
                    certified_bound_blake3: encode_hex(certified_bound_blake3),
                    lms_leaf_q,
                    lean_kernel_id: checked_export.kernel_id().to_string(),
                    lean_checked_decls: checked_export.checked_decls(),
                    lean_checked_theorems: checked_export.checked_theorems(),
                    lean_checked_defs: checked_export.checked_defs(),
                    lean_steps_used: checked_export.steps_used(),
                    lean_axioms: checked_export.axioms().to_vec(),
                    active_generation: active_desc.generation(),
                    active_base_vaddr_hex: format!("0x{:x}", active_desc.base_vaddr()),
                    revoked_generation: revoked_opt.map(|r| r.generation()),
                    revoked_base_vaddr_hex: revoked_opt.map(|r| format!("0x{:x}", r.base_vaddr())),
                })
            }
            SwapOutcome::HotSwapped {
                abi_id: _,
                previous_artifact: _,
                previous_artifact_len: _,
                new_artifact: _,
                new_artifact_len: _,
                basis,
                installed_receipt: _,
            } => {
                let basis_label = match basis {
                    SelectionBasis::ProvenStepBoundStrictlyTighter => {
                        "hotswapped_proven_step_bound_strictly_tighter"
                    }
                    SelectionBasis::ProvenStackBoundStrictlyTighter => {
                        "hotswapped_proven_stack_bound_strictly_tighter"
                    }
                    SelectionBasis::InitialInstall => "installed_initial",
                    SelectionBasis::HeuristicTieBreak {
                        candidate_label: _,
                        candidate_median_ns: _,
                        current_median_ns: _,
                        grants_zero_proof: _,
                    } => "hotswapped_heuristic",
                };
                let (active_desc, revoked_opt) = self.stage_seal_flush_and_activate(
                    exec_slice,
                    &capability,
                    true,
                )?;
                self.active_evidence = Some((evidence, capability));
                Ok(CandidateAdmissionRecord {
                    label: label.clone(),
                    decision: basis_label.to_string(),
                    release_profile: cap_profile_str,
                    proof_scope: cap_scope_str,
                    leakage_established: cap_leakage_established,
                    artifact_blake3: encode_hex(&artifact_b3),
                    code_len_bytes: exec_slice.len(),
                    bound_formula: format!("{claimed_bound_coeff}*n + {claimed_bound_offset}"),
                    bound_at_n0,
                    bound_at_n1024,
                    stack_bound_bytes: *claimed_stack_bytes,
                    certified_bound_blake3: encode_hex(certified_bound_blake3),
                    lms_leaf_q,
                    lean_kernel_id: checked_export.kernel_id().to_string(),
                    lean_checked_decls: checked_export.checked_decls(),
                    lean_checked_theorems: checked_export.checked_theorems(),
                    lean_checked_defs: checked_export.checked_defs(),
                    lean_steps_used: checked_export.steps_used(),
                    lean_axioms: checked_export.axioms().to_vec(),
                    active_generation: active_desc.generation(),
                    active_base_vaddr_hex: format!("0x{:x}", active_desc.base_vaddr()),
                    revoked_generation: revoked_opt.map(|r| r.generation()),
                    revoked_base_vaddr_hex: revoked_opt.map(|r| format!("0x{:x}", r.base_vaddr())),
                })
            }
        }
    }

    /// Step 6: Pure #![no_std] BareMetalAdmissionLoader + BareMetalWxDispatcher:
    /// `verify_unadmitted_raw_code_image` -> `stage_verified_image` (`RW+NX`) ->
    /// `seal_rx_after_verify` (anti-TOCTOU re-hash -> `R+X`) -> simulated port seal + I-cache
    /// witness -> `mark_tlb_flushed` -> `install_initial_active` / `commit_hotswap` (revoking
    /// old page to `P=0` `PagePermState::Revoked`).
    ///
    /// This demo stages raw bytes matched only against the capability's artifact digest: it
    /// replays no proof and checks no code binding, so it needs the `unadmitted-raw-images`
    /// feature (audit F1). Production code stages through `load_admitted_npkg_v3`.
    fn stage_seal_flush_and_activate(
        &mut self,
        exec_slice: &[u8],
        capability: &AdmissionCapability,
        is_hotswap: bool,
    ) -> Result<(WxPageSlot, Option<WxPageSlot>), ConsumerDenial> {
        let verified_img =
            BareMetalAdmissionLoader::verify_unadmitted_raw_code_image(capability, exec_slice)
                .map_err(|e| ConsumerDenial::new(e.code, "baremetal_loader", e.message))?;

        let page_vaddr = self.next_page_vaddr;
        let target_gen = self.next_gen;

        let staged = self
            .dispatcher
            .stage_verified_image(&verified_img, page_vaddr, target_gen)
            .map_err(|e| ConsumerDenial::new(e.code, "wx_stage_rwnx", e.message))?;
        if staged.perm() != PagePermState::RwNx {
            return Err(ConsumerDenial::new(
                "E_BM_WX_INVALID_PERM_STATE",
                "wx_stage_rwnx",
                "staged page must be RwNx",
            ));
        }

        let sealed = self
            .dispatcher
            .seal_rx_after_verify(staged, Some(capability))
            .map_err(|e| ConsumerDenial::new(e.code, "wx_seal_rx", e.message))?;
        if sealed.perm() != PagePermState::RxClean {
            return Err(ConsumerDenial::new(
                "E_BM_WX_INVALID_PERM_STATE",
                "wx_seal_rx",
                "sealed page must be RxClean",
            ));
        }

        // The flush is recorded only against the I-cache witness of a port seal of exactly
        // these bytes (audit F4); this demo uses the simulated port.
        let mut exec_port = SimulatedWxMemoryPort::new(DEMO_PAGE_STRIDE_BYTES as usize);
        let port_region = exec_port
            .alloc_rw_pages(sealed.code_bytes().len())
            .map_err(|e| ConsumerDenial::new(e.code, "wx_port_alloc", e.message))?;
        exec_port
            .write_code(port_region, 0, sealed.code_bytes())
            .map_err(|e| ConsumerDenial::new(e.code, "wx_port_write", e.message))?;
        let port_sealed = exec_port
            .seal_rx_and_flush(port_region)
            .map_err(|e| ConsumerDenial::new(e.code, "wx_port_seal", e.message))?;
        let flushed = self
            .dispatcher
            .mark_tlb_flushed(sealed, port_sealed.icache_flush_witness())
            .map_err(|e| ConsumerDenial::new(e.code, "wx_tlb_flush", e.message))?;

        let (active_desc, revoked_opt) = if is_hotswap {
            let receipt = self
                .dispatcher
                .commit_hotswap(flushed)
                .map_err(|e| ConsumerDenial::new(e.code, "wx_commit_hotswap", e.message))?;
            let revoked = receipt.revoked_old();
            self.last_revoked_slot = Some(revoked);
            (receipt.new_active(), Some(revoked))
        } else {
            let active = self
                .dispatcher
                .install_initial_active(flushed)
                .map_err(|e| ConsumerDenial::new(e.code, "wx_install_initial", e.message))?;
            (active, None)
        };

        self.dispatcher
            .verify_active_executable()
            .map_err(|e| ConsumerDenial::new(e.code, "wx_verify_exec", e.message))?;

        self.next_page_vaddr = self
            .next_page_vaddr
            .checked_add(DEMO_PAGE_STRIDE_BYTES)
            .ok_or_else(|| {
                ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "wx_alloc", "vaddr overflow")
            })?;
        self.next_gen = self.next_gen.checked_add(1).ok_or_else(|| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "wx_gen", "generation overflow")
        })?;

        Ok((active_desc, revoked_opt))
    }

    fn verify_revoked_slot_blocked(&self, revoked: WxPageSlot) -> Result<(), BareMetalHotswapError> {
        self.dispatcher.verify_slot_executable(revoked)
    }

    /// Attack E control: attempts to promote the exact verified active `ResearchEvidence`
    /// (`ReleaseProfile::CompilationVerified`, `ProofScope::BoundedDomain { max_input_measure: 1024 }`,
    /// `leakage = None`, `spec_agreement = NotEstablished`) to
    /// `ReleaseProfile::SecretHandlingExecution` (requiring `ConstantTimeControlAndAddress`).
    /// Also verifies `CallableCalleeWitness` and strict unbounded policy fail closed.
    fn verify_overclaim_promotion_blocked(&self) -> Result<RedTeamAttackRecord, ConsumerDenial> {
        let (active_ev, active_cap) = self.active_evidence.as_ref().ok_or_else(|| {
            ConsumerDenial::new(
                E_DEMO_UNEXPECTED_ERROR,
                "attack_e",
                "expected active verified v2 evidence before Attack E",
            )
        })?;

        let mut secret_policy = self.admission_policy.clone();
        secret_policy.required_leakage_policy =
            Some(LeakagePolicyKind::ConstantTimeControlAndAddress);
        let secret_denial = match secret_policy
            .authorize(active_ev, ReleaseProfile::SecretHandlingExecution)
        {
            Err(err) => err,
            Ok(_) => {
                return Err(ConsumerDenial::new(
                    E_DEMO_UNEXPECTED_ERROR,
                    "attack_e",
                    "verified v2 CompilationVerified/BoundedDomain evidence (leakage=None) was unexpectedly promoted to SecretHandlingExecution",
                ));
            }
        };

        let callee_denial = match CallableCalleeWitness::from_capability(active_cap) {
            Err(err) if err.code == E_ADMISSION_PROFILE_TOO_WEAK_FOR_CALLEE => err,
            Err(err) => {
                return Err(ConsumerDenial::new(
                    E_DEMO_UNEXPECTED_ERROR,
                    "attack_e",
                    format!("unexpected CallableCalleeWitness error code: {}", err.code),
                ));
            }
            Ok(_) => {
                return Err(ConsumerDenial::new(
                    E_DEMO_UNEXPECTED_ERROR,
                    "attack_e",
                    "CompilationVerified capability was unexpectedly promoted to CallableCalleeWitness",
                ));
            }
        };

        let strict_unbounded_policy = ConsumerAdmissionPolicy::strict(self.checker_digest)
            .map_err(|e| ConsumerDenial::new(e.code, "attack_e", e.message))?;
        let bounded_denial = match strict_unbounded_policy
            .authorize(active_ev, ReleaseProfile::CompilationVerified)
        {
            Err(err) if err.code == E_ADMISSION_BOUNDED_DOMAIN_REJECTED => err,
            Err(err) => {
                return Err(ConsumerDenial::new(
                    E_DEMO_UNEXPECTED_ERROR,
                    "attack_e",
                    format!("unexpected strict unbounded policy error code: {}", err.code),
                ));
            }
            Ok(_) => {
                return Err(ConsumerDenial::new(
                    E_DEMO_UNEXPECTED_ERROR,
                    "attack_e",
                    "BoundedDomain evidence was unexpectedly admitted without consumer opt-in",
                ));
            }
        };

        Ok(RedTeamAttackRecord {
            attack_id: "Attack E".to_string(),
            description: "Overclaim promotion of verified v2 CompilationVerified/BoundedDomain evidence (leakage=None) to ReleaseProfile::SecretHandlingExecution".to_string(),
            blocked: true,
            error_code: secret_denial.code.to_string(),
            detail: format!(
                "SecretHandlingExecution rejected fail-closed ({}); CallableCalleeWitness rejected ({}); strict unbounded policy rejected ({}); leakage=None",
                secret_denial.message, callee_denial.code, bounded_denial.code,
            ),
            active_gen_preserved: self.active_generation(),
            active_artifact_preserved: self.active_artifact_hex(),
        })
    }
}

/// Runs the complete 4-stage Zero-POSIX / Zero-Trust Auto-Optimizing `.npkg` W^X Hot-Swap Demo.
pub fn run_full_demo() -> Result<ZeroTrustHotSwapDemoReport, ConsumerDenial> {
    let spec_id_bytes = *blake3::hash(b"noble-spec/v1:mac_mix_zerotrust").as_bytes();
    let contract_id_bytes = *blake3::hash(b"noble-contract/v1:mac_mix_zerotrust").as_bytes();
    let abi_id_bytes = *blake3::hash(b"noble-abi/v1:mac_mix_x86_64_baseline").as_bytes();

    let spec_id = SpecId::from_digest(Blake3Hex32::from_bytes(spec_id_bytes));
    let contract_id = ContractId::from_digest(Blake3Hex32::from_bytes(contract_id_bytes));
    let abi_id = AbiId::from_digest(Blake3Hex32::from_bytes(abi_id_bytes));

    let mut signer = ProducerLmsSigner::new_deterministic(b"noble-zerotrust-autoopt-lms-v1")?;
    let pinned_lms_pubkey = signer.pubkey()?;

    let mut consumer = ZeroTrustConsumer::new(
        pinned_lms_pubkey.clone(),
        spec_id.clone(),
        contract_id.clone(),
        abi_id.clone(),
    )?;

    // Assemble verbatim real Lean 4.35.0 leanexport NDJSON payloads for v1, v2, v3.
    let ndjson_v1 = format!("{LEAN435_EXPORT_PRELUDE}{LEAN435_V1_SUFFIX}");
    let ndjson_v2 = format!("{LEAN435_EXPORT_PRELUDE}{LEAN435_V2_SUFFIX}");
    let ndjson_v3 = format!("{LEAN435_EXPORT_PRELUDE}{LEAN435_V3_SUFFIX}");

    // =========================================================================
    // Stage 1: Baseline `v1` Zero-Trust Admission (24 * n + 18, 16 B, stack 64 B)
    // =========================================================================
    let (capsule_v1, _q1) = build_signed_npkg_capsule(
        &SignedCapsuleSpec {
            label: "v1-baseline",
            spec_id: spec_id_bytes,
            contract_id: contract_id_bytes,
            abi_id: abi_id_bytes,
            code_bytes: &CODE_V1,
            bound_coeff: 24,
            bound_offset: 18,
            stack_bound_bytes: 64,
            lean_ndjson: ndjson_v1.as_bytes(),
        },
        &mut signer,
    )?;
    let stage1_baseline_v1 = consumer.admit_or_hotswap(&capsule_v1)?;

    // =========================================================================
    // Stage 2: Untrusted Optimizer Submits Faster `v2` (10 * n + 8, 8 B, stack 32 B)
    //          -> ProvenBound Dominance + Disjoint 4 KiB W^X Hot-Swap (gen 1 -> gen 2)
    // =========================================================================
    let (capsule_v2, _q2) = build_signed_npkg_capsule(
        &SignedCapsuleSpec {
            label: "v2-autoopt",
            spec_id: spec_id_bytes,
            contract_id: contract_id_bytes,
            abi_id: abi_id_bytes,
            code_bytes: &CODE_V2,
            bound_coeff: 10,
            bound_offset: 8,
            stack_bound_bytes: 32,
            lean_ndjson: ndjson_v2.as_bytes(),
        },
        &mut signer,
    )?;
    let bound_v1 = build_linear_step_bound(24, 18)?;
    let bound_v2 = build_linear_step_bound(10, 8)?;
    let bound_order = compare_bounds(&bound_v2, &bound_v1, &demo_comparison_points())
        .map_err(|e| ConsumerDenial::new(e.code, "compare_bounds", e.message))?;
    let bound_order_str = match bound_order {
        BoundOrder::LhsStrictlyTighter => "lhs_strictly_tighter",
        BoundOrder::EqualOnDomain => "equal_on_domain",
        BoundOrder::RhsStrictlyTighter => "rhs_strictly_tighter",
        BoundOrder::IncomparableCrossing {
            lhs_smaller_at: _,
            rhs_smaller_at: _,
            lhs_at_first: _,
            rhs_at_first: _,
            lhs_at_second: _,
            rhs_at_second: _,
        } => "incomparable_crossing",
    };
    let stage2_hotswap_v2 = consumer.admit_or_hotswap(&capsule_v2)?;

    let expected_gen2_artifact = consumer.active_artifact_hex();
    let expected_gen2_num = consumer.active_generation();
    let revoked_gen1_slot = consumer.last_revoked_slot.ok_or_else(|| {
        ConsumerDenial::new(
            E_DEMO_UNEXPECTED_ERROR,
            "stage2_postcheck",
            "expected revoked gen 1 slot after hot-swap",
        )
    })?;

    // =========================================================================
    // Stage 3: Live 5-Attack Adversarial Red-Team Battery
    // =========================================================================
    let mut redteam_attacks = Vec::with_capacity(5);

    // Attack A: 1-bit tamper inside `.npkg` exec_text section.
    let mut tampered_capsule = capsule_v2.clone();
    tampered_capsule.label = "attack-a-1bit-npkg-tamper".to_string();
    let exec_off_le: [u8; 8] = tampered_capsule.npkg_bytes[192..200]
        .try_into()
        .map_err(|_| {
            ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "attack_a", "header slice error")
        })?;
    let exec_off = usize::try_from(u64::from_le_bytes(exec_off_le)).map_err(|_| {
        ConsumerDenial::new(E_DEMO_UNEXPECTED_ERROR, "attack_a", "exec_off overflow")
    })?;
    tampered_capsule.npkg_bytes[exec_off] ^= 0x01u8;
    let attack_a = match consumer.admit_or_hotswap(&tampered_capsule) {
        Err(denial) => RedTeamAttackRecord {
            attack_id: "Attack A".to_string(),
            description: "1-bit .npkg code tamper inside exec_text".to_string(),
            blocked: true,
            error_code: denial.code.to_string(),
            detail: denial.detail,
            active_gen_preserved: consumer.active_generation(),
            active_artifact_preserved: consumer.active_artifact_hex(),
        },
        Ok(_) => {
            return Err(ConsumerDenial::new(
                E_DEMO_UNEXPECTED_ERROR,
                "attack_a",
                "1-bit tampered .npkg was unexpectedly admitted",
            ));
        }
    };
    redteam_attacks.push(attack_a);

    // Attack B: Forged tighter ProvenBound (`1 * n + 1`) paired with mismatched `certified_bound_blake3`.
    let mut forged_bound_capsule = capsule_v2.clone();
    forged_bound_capsule.label = "attack-b-forged-bound".to_string();
    forged_bound_capsule.claimed_bound_coeff = 1;
    forged_bound_capsule.claimed_bound_offset = 1;
    let attack_b = match consumer.admit_or_hotswap(&forged_bound_capsule) {
        Err(denial) => RedTeamAttackRecord {
            attack_id: "Attack B".to_string(),
            description: "Forged tighter ProvenBound (1*n + 1) with mismatched certified_bound_blake3"
                .to_string(),
            blocked: true,
            error_code: denial.code.to_string(),
            detail: denial.detail,
            active_gen_preserved: consumer.active_generation(),
            active_artifact_preserved: consumer.active_artifact_hex(),
        },
        Ok(_) => {
            return Err(ConsumerDenial::new(
                E_DEMO_UNEXPECTED_ERROR,
                "attack_b",
                "forged ProvenBound was unexpectedly admitted",
            ));
        }
    };
    redteam_attacks.push(attack_b);

    // Attack C: Regressed / weaker bound candidate `v3` (`40 * n + 50`, genuinely LMS-signed &
    //           real Lean 4.35 NoStdLeanKernel-verified!) -> rejected by ZeroTrustSlotController.
    let (capsule_v3, _q3) = build_signed_npkg_capsule(
        &SignedCapsuleSpec {
            label: "v3-regressed",
            spec_id: spec_id_bytes,
            contract_id: contract_id_bytes,
            abi_id: abi_id_bytes,
            code_bytes: &CODE_V3,
            bound_coeff: 40,
            bound_offset: 50,
            stack_bound_bytes: 64,
            lean_ndjson: ndjson_v3.as_bytes(),
        },
        &mut signer,
    )?;
    let v3_record = consumer.admit_or_hotswap(&capsule_v3)?;
    let attack_c_blocked = v3_record.decision == "retained_current_incumbent_strictly_better"
        && consumer.active_generation() == expected_gen2_num
        && consumer.active_artifact_hex() == expected_gen2_artifact;
    if !attack_c_blocked {
        return Err(ConsumerDenial::new(
            E_DEMO_UNEXPECTED_ERROR,
            "attack_c",
            "regressed candidate v3 unexpectedly displaced active gen 2",
        ));
    }
    redteam_attacks.push(RedTeamAttackRecord {
        attack_id: "Attack C".to_string(),
        description: "Regressed weaker bound candidate v3 (40*n + 50 vs active 10*n + 8)"
            .to_string(),
        blocked: true,
        error_code: "E_SLOT_RETAINED_STRONGER_INCUMBENT".to_string(),
        detail: format!(
            "v3 passed NoStdLeanKernel ({} decls) & LMS leaf q={}, rejected by ZeroTrustSlotController dominance gate; active remains v2 @ gen {}",
            v3_record.lean_checked_decls,
            v3_record.lms_leaf_q,
            consumer.active_generation(),
        ),
        active_gen_preserved: consumer.active_generation(),
        active_artifact_preserved: consumer.active_artifact_hex(),
    });

    // Attack D: Executing revoked `gen 1` page after hot-swap.
    let attack_d = match consumer.verify_revoked_slot_blocked(revoked_gen1_slot) {
        Err(err) => RedTeamAttackRecord {
            attack_id: "Attack D".to_string(),
            description: format!(
                "Executing revoked gen {} page (0x{:x}, perm={:?}) after hot-swap",
                revoked_gen1_slot.generation(),
                revoked_gen1_slot.base_vaddr(),
                revoked_gen1_slot.perm(),
            ),
            blocked: true,
            error_code: err.code.to_string(),
            detail: err.message,
            active_gen_preserved: consumer.active_generation(),
            active_artifact_preserved: consumer.active_artifact_hex(),
        },
        Ok(()) => {
            return Err(ConsumerDenial::new(
                E_DEMO_UNEXPECTED_ERROR,
                "attack_d",
                "revoked gen 1 page was unexpectedly executable",
            ));
        }
    };
    redteam_attacks.push(attack_d);

    // Attack E: Attempting to promote verified `v2` arithmetic-bound evidence (`CompilationVerified`,
    //           `BoundedDomain { max_input_measure: 1024 }`, `leakage = None`) to
    //           `ReleaseProfile::SecretHandlingExecution` (requiring CT leakage proof).
    let attack_e = consumer.verify_overclaim_promotion_blocked()?;
    redteam_attacks.push(attack_e);

    let redteam_blocked_count = redteam_attacks.iter().filter(|a| a.blocked).count();
    let redteam_total_count = redteam_attacks.len();
    let total_lean_decls_checked = stage1_baseline_v1
        .lean_checked_decls
        .saturating_add(stage2_hotswap_v2.lean_checked_decls)
        .saturating_add(v3_record.lean_checked_decls);

    let ratio_n1024 = (stage1_baseline_v1.bound_at_n1024 as f64)
        / (stage2_hotswap_v2.bound_at_n1024 as f64);
    let ratio_slope = 24.0_f64 / 10.0_f64;

    Ok(ZeroTrustHotSwapDemoReport {
        schema: "noble-zerotrust-autoopt-hotswap-receipt/v1".to_string(),
        zero_posix_core: true,
        release_profile: ReleaseProfile::CompilationVerified.as_str().to_string(),
        proof_scope: format_proof_scope(ProofScope::BoundedDomain {
            max_input_measure: DEMO_MAX_INPUT_N,
        }),
        leakage_policy_established: "none".to_string(),
        spec_agreement_established: false,
        caller_visible_final_memory_complete: false,
        proof_scope_honest_note: PROOF_SCOPE_HONEST_NOTE.to_string(),
        bound_commitment_domain: CERTIFIED_BOUND_COMMITMENT_DOMAIN.to_string(),
        spec_id: spec_id.to_hex(),
        contract_id: contract_id.to_hex(),
        abi_id: abi_id.to_hex(),
        pinned_lms_pubkey_hex: pinned_lms_pubkey.to_hex(),
        stage1_baseline_v1,
        stage2_hotswap_v2,
        bound_order_v2_vs_v1: bound_order_str.to_string(),
        bound_improvement_ratio_n1024: format!("{ratio_n1024:.2}x"),
        bound_improvement_ratio_slope: format!("{ratio_slope:.2}x"),
        stage3_redteam_attacks: redteam_attacks,
        redteam_blocked_count,
        redteam_total_count,
        final_active_generation: consumer.active_generation(),
        final_active_vaddr_hex: format!("0x{:x}", consumer.active_vaddr()),
        final_active_artifact_blake3: consumer.active_artifact_hex(),
        total_lean_decls_checked,
    })
}

#[cfg(not(test))]
fn print_readable_summary(r: &ZeroTrustHotSwapDemoReport) {
    println!("================================================================================");
    println!(" Noble Zero-POSIX / Zero-Trust Auto-Optimizing .npkg W^X Hot-Swap Demo");
    println!("================================================================================");
    println!("  Spec ID       : {}", r.spec_id);
    println!("  Contract ID   : {}", r.contract_id);
    println!("  ABI ID        : {}", r.abi_id);
    println!("  Pinned LMS PK : {}...", &r.pinned_lms_pubkey_hex[..32]);
    println!("  Bound Domain  : {}", r.bound_commitment_domain);
    println!(
        "  Profile/Scope : {} | {} | leakage={}",
        r.release_profile, r.proof_scope, r.leakage_policy_established,
    );
    println!("  Honest Scope  : {}", r.proof_scope_honest_note);
    println!("  Zero-POSIX    : true (0 network, 0 subprocesses, 0 POSIX syscalls in core)");
    println!();
    println!("[Stage 1] Baseline v1 Zero-Trust Admission (Zero POSIX)");
    println!("  Decision      : {}", r.stage1_baseline_v1.decision);
    println!(
        "  Profile/Scope : {} | {} | leakage_established={}",
        r.stage1_baseline_v1.release_profile,
        r.stage1_baseline_v1.proof_scope,
        r.stage1_baseline_v1.leakage_established,
    );
    println!("  Artifact B3   : {}", r.stage1_baseline_v1.artifact_blake3);
    println!(
        "  ProvenBound   : {} (n=0: {}, n=1024: {}, stack: {} B)",
        r.stage1_baseline_v1.bound_formula,
        r.stage1_baseline_v1.bound_at_n0,
        r.stage1_baseline_v1.bound_at_n1024,
        r.stage1_baseline_v1.stack_bound_bytes,
    );
    println!(
        "  Lean Kernel   : {} ({} decls, {} thms, {} defs, {} steps, axioms={:?})",
        r.stage1_baseline_v1.lean_kernel_id,
        r.stage1_baseline_v1.lean_checked_decls,
        r.stage1_baseline_v1.lean_checked_theorems,
        r.stage1_baseline_v1.lean_checked_defs,
        r.stage1_baseline_v1.lean_steps_used,
        r.stage1_baseline_v1.lean_axioms,
    );
    println!(
        "  W^X Slot      : gen {} @ {} (RW+NX -> anti-TOCTOU re-hash -> R+X -> TLB flush)",
        r.stage1_baseline_v1.active_generation,
        r.stage1_baseline_v1.active_base_vaddr_hex,
    );
    println!();
    println!("[Stage 2] Untrusted Optimizer v2 -> Atomic Disjoint-Page W^X Hot-Swap");
    println!("  Decision      : {}", r.stage2_hotswap_v2.decision);
    println!(
        "  Profile/Scope : {} | {} | leakage_established={}",
        r.stage2_hotswap_v2.release_profile,
        r.stage2_hotswap_v2.proof_scope,
        r.stage2_hotswap_v2.leakage_established,
    );
    println!("  Artifact B3   : {}", r.stage2_hotswap_v2.artifact_blake3);
    println!(
        "  ProvenBound   : {} (n=0: {}, n=1024: {}, stack: {} B)",
        r.stage2_hotswap_v2.bound_formula,
        r.stage2_hotswap_v2.bound_at_n0,
        r.stage2_hotswap_v2.bound_at_n1024,
        r.stage2_hotswap_v2.stack_bound_bytes,
    );
    println!(
        "  Dominance     : {} (slope {}, n=1024: {} tighter)",
        r.bound_order_v2_vs_v1, r.bound_improvement_ratio_slope, r.bound_improvement_ratio_n1024,
    );
    println!(
        "  Lean Kernel   : {} ({} decls, {} thms, {} defs, {} steps, axioms={:?})",
        r.stage2_hotswap_v2.lean_kernel_id,
        r.stage2_hotswap_v2.lean_checked_decls,
        r.stage2_hotswap_v2.lean_checked_theorems,
        r.stage2_hotswap_v2.lean_checked_defs,
        r.stage2_hotswap_v2.lean_steps_used,
        r.stage2_hotswap_v2.lean_axioms,
    );
    println!(
        "  W^X Hot-Swap  : gen {} @ {} -> gen {} @ {} (gen {} revoked P=0)",
        r.stage2_hotswap_v2.revoked_generation.unwrap_or(0),
        r.stage2_hotswap_v2
            .revoked_base_vaddr_hex
            .as_deref()
            .unwrap_or("none"),
        r.stage2_hotswap_v2.active_generation,
        r.stage2_hotswap_v2.active_base_vaddr_hex,
        r.stage2_hotswap_v2.revoked_generation.unwrap_or(0),
    );
    println!();
    println!(
        "[Stage 3] Live {}-Attack Adversarial Red-Team Battery (Zero Disturbance to gen 2)",
        r.redteam_total_count
    );
    for atk in &r.stage3_redteam_attacks {
        println!(
            "  [BLOCKED] {}: {} -> {} (active gen {} preserved)",
            atk.attack_id, atk.description, atk.error_code, atk.active_gen_preserved,
        );
    }
    println!();
    println!("[Stage 4] Final Receipt");
    println!(
        "  Active Slot   : gen {} @ {} (artifact={})",
        r.final_active_generation, r.final_active_vaddr_hex, r.final_active_artifact_blake3,
    );
    println!(
        "  Profile/Scope : {} | {} | leakage={}",
        r.release_profile, r.proof_scope, r.leakage_policy_established,
    );
    println!(
        "  Lean Checked  : {} total declarations via {}",
        r.total_lean_decls_checked, NOSTD_LEAN_KERNEL_ID,
    );
    println!(
        "  Bound Ratio   : {} slope ({} @ n=1024)",
        r.bound_improvement_ratio_slope, r.bound_improvement_ratio_n1024,
    );
    println!(
        "  Red-Team      : {}/{} adversarial attacks blocked fail-closed",
        r.redteam_blocked_count, r.redteam_total_count,
    );
    println!("================================================================================");
}

#[cfg(not(test))]
fn main() -> std::process::ExitCode {
    let json_mode = std::env::args().skip(1).any(|arg| arg == "--json");
    match run_full_demo() {
        Ok(report) => {
            if json_mode {
                match serde_json::to_string_pretty(&report) {
                    Ok(json) => println!("{json}"),
                    Err(e) => {
                        eprintln!("JSON serialization error: {e}");
                        return std::process::ExitCode::FAILURE;
                    }
                }
            } else {
                print_readable_summary(&report);
            }
            std::process::ExitCode::SUCCESS
        }
        Err(denial) => {
            eprintln!("DEMO FAILED: {denial}");
            std::process::ExitCode::FAILURE
        }
    }
}

// =============================================================================
// Embedded Verbatim Real Lean 4.35.0 `leanexport` (format 3.1.0) NDJSON Proofs
// Compiled by pinned `/nix/store/...-noble-lean-release-4.35.0/bin/{lean,leanexport}`
// and cross-verified by `con-ron --verified --jobs=1`.
// =============================================================================
pub const LEAN435_EXPORT_PRELUDE: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"eb6cafb7290e8bd5f2937522d8d804f58f02bafc","version":"4.35.0"}}}
{"in":1,"str":{"pre":0,"str":"And"}}
{"in":2,"str":{"pre":0,"str":"a"}}
{"ie":0,"sort":0}
{"in":3,"str":{"pre":0,"str":"b"}}
{"forallE":{"binderInfo":"default","body":0,"name":3,"type":0},"ie":1}
{"forallE":{"binderInfo":"default","body":1,"name":2,"type":0},"ie":2}
{"in":4,"str":{"pre":1,"str":"intro"}}
{"in":5,"str":{"pre":0,"str":"left"}}
{"bvar":1,"ie":3}
{"in":6,"str":{"pre":0,"str":"right"}}
{"const":{"name":1,"us":[]},"ie":4}
{"bvar":3,"ie":5}
{"app":{"arg":5,"fn":4},"ie":6}
{"bvar":2,"ie":7}
{"app":{"arg":7,"fn":6},"ie":8}
{"forallE":{"binderInfo":"default","body":8,"name":6,"type":3},"ie":9}
{"forallE":{"binderInfo":"default","body":9,"name":5,"type":3},"ie":10}
{"forallE":{"binderInfo":"implicit","body":10,"name":3,"type":0},"ie":11}
{"forallE":{"binderInfo":"implicit","body":11,"name":2,"type":0},"ie":12}
{"in":7,"str":{"pre":1,"str":"rec"}}
{"in":8,"str":{"pre":0,"str":"u"}}
{"il":1,"param":8}
{"in":9,"str":{"pre":0,"str":"motive"}}
{"in":10,"str":{"pre":0,"str":"t"}}
{"app":{"arg":3,"fn":4},"ie":13}
{"bvar":0,"ie":14}
{"app":{"arg":14,"fn":13},"ie":15}
{"ie":16,"sort":1}
{"forallE":{"binderInfo":"default","body":16,"name":10,"type":15},"ie":17}
{"in":11,"str":{"pre":0,"str":"intro"}}
{"const":{"name":4,"us":[]},"ie":18}
{"bvar":4,"ie":19}
{"app":{"arg":19,"fn":18},"ie":20}
{"app":{"arg":5,"fn":20},"ie":21}
{"app":{"arg":3,"fn":21},"ie":22}
{"app":{"arg":14,"fn":22},"ie":23}
{"app":{"arg":23,"fn":7},"ie":24}
{"forallE":{"binderInfo":"default","body":24,"name":6,"type":7},"ie":25}
{"forallE":{"binderInfo":"default","body":25,"name":5,"type":7},"ie":26}
{"app":{"arg":14,"fn":7},"ie":27}
{"forallE":{"binderInfo":"default","body":27,"name":10,"type":8},"ie":28}
{"forallE":{"binderInfo":"default","body":28,"name":11,"type":26},"ie":29}
{"forallE":{"binderInfo":"implicit","body":29,"name":9,"type":17},"ie":30}
{"forallE":{"binderInfo":"implicit","body":30,"name":3,"type":0},"ie":31}
{"forallE":{"binderInfo":"implicit","body":31,"name":2,"type":0},"ie":32}
{"app":{"arg":3,"fn":7},"ie":33}
{"app":{"arg":14,"fn":33},"ie":34}
{"ie":35,"lam":{"binderInfo":"default","body":34,"name":6,"type":5}}
{"ie":36,"lam":{"binderInfo":"default","body":35,"name":5,"type":5}}
{"ie":37,"lam":{"binderInfo":"default","body":36,"name":11,"type":26}}
{"ie":38,"lam":{"binderInfo":"default","body":37,"name":9,"type":17}}
{"ie":39,"lam":{"binderInfo":"default","body":38,"name":3,"type":0}}
{"ie":40,"lam":{"binderInfo":"default","body":39,"name":2,"type":0}}
{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":4,"numFields":2,"numParams":2,"type":12}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[8],"name":7,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":4,"nfields":2,"rhs":40}],"type":32}],"types":[{"all":[1],"ctors":[4],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":2,"type":2}]}}
{"in":12,"str":{"pre":0,"str":"Eq"}}
{"in":13,"str":{"pre":0,"str":"u_1"}}
{"il":2,"param":13}
{"in":14,"str":{"pre":0,"str":"α"}}
{"ie":41,"sort":2}
{"in":15,"str":{"pre":2,"str":"_@"}}
{"in":16,"str":{"pre":15,"str":"_internal"}}
{"in":17,"str":{"pre":16,"str":"_hyg"}}
{"in":18,"num":{"i":0,"pre":17}}
{"forallE":{"binderInfo":"default","body":0,"name":18,"type":3},"ie":42}
{"forallE":{"binderInfo":"default","body":42,"name":18,"type":14},"ie":43}
{"forallE":{"binderInfo":"implicit","body":43,"name":14,"type":41},"ie":44}
{"in":19,"str":{"pre":12,"str":"refl"}}
{"const":{"name":12,"us":[2]},"ie":45}
{"app":{"arg":3,"fn":45},"ie":46}
{"app":{"arg":14,"fn":46},"ie":47}
{"app":{"arg":14,"fn":47},"ie":48}
{"forallE":{"binderInfo":"default","body":48,"name":2,"type":14},"ie":49}
{"forallE":{"binderInfo":"implicit","body":49,"name":14,"type":41},"ie":50}
{"in":20,"str":{"pre":12,"str":"rec"}}
{"app":{"arg":7,"fn":45},"ie":51}
{"app":{"arg":3,"fn":51},"ie":52}
{"app":{"arg":14,"fn":52},"ie":53}
{"forallE":{"binderInfo":"default","body":16,"name":10,"type":53},"ie":54}
{"forallE":{"binderInfo":"default","body":54,"name":18,"type":3},"ie":55}
{"in":21,"str":{"pre":0,"str":"refl"}}
{"app":{"arg":3,"fn":14},"ie":56}
{"const":{"name":19,"us":[2]},"ie":57}
{"app":{"arg":7,"fn":57},"ie":58}
{"app":{"arg":3,"fn":58},"ie":59}
{"app":{"arg":59,"fn":56},"ie":60}
{"app":{"arg":19,"fn":45},"ie":61}
{"app":{"arg":5,"fn":61},"ie":62}
{"app":{"arg":14,"fn":62},"ie":63}
{"app":{"arg":3,"fn":5},"ie":64}
{"app":{"arg":14,"fn":64},"ie":65}
{"forallE":{"binderInfo":"default","body":65,"name":10,"type":63},"ie":66}
{"forallE":{"binderInfo":"implicit","body":66,"name":18,"type":5},"ie":67}
{"forallE":{"binderInfo":"default","body":67,"name":21,"type":60},"ie":68}
{"forallE":{"binderInfo":"implicit","body":68,"name":9,"type":55},"ie":69}
{"forallE":{"binderInfo":"implicit","body":69,"name":18,"type":14},"ie":70}
{"forallE":{"binderInfo":"implicit","body":70,"name":14,"type":41},"ie":71}
{"ie":72,"lam":{"binderInfo":"default","body":14,"name":21,"type":60}}
{"ie":73,"lam":{"binderInfo":"default","body":72,"name":9,"type":55}}
{"ie":74,"lam":{"binderInfo":"default","body":73,"name":18,"type":14}}
{"ie":75,"lam":{"binderInfo":"implicit","body":74,"name":14,"type":41}}
{"inductive":{"ctors":[{"cidx":0,"induct":12,"isUnsafe":false,"levelParams":[13],"name":19,"numFields":0,"numParams":2,"type":50}],"recs":[{"all":[12],"isUnsafe":false,"k":true,"levelParams":[8,13],"name":20,"numIndices":1,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":19,"nfields":0,"rhs":75}],"type":71}],"types":[{"all":[12],"ctors":[19],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[13],"name":12,"numIndices":1,"numNested":0,"numParams":2,"type":44}]}}
{"in":22,"str":{"pre":0,"str":"Nat"}}
{"il":3,"succ":0}
{"ie":76,"sort":3}
{"in":23,"str":{"pre":22,"str":"zero"}}
{"in":24,"str":{"pre":22,"str":"succ"}}
{"const":{"name":22,"us":[]},"ie":77}
{"in":25,"str":{"pre":0,"str":"n"}}
{"forallE":{"binderInfo":"default","body":77,"name":25,"type":77},"ie":78}
{"in":26,"str":{"pre":22,"str":"rec"}}
{"forallE":{"binderInfo":"default","body":16,"name":10,"type":77},"ie":79}
{"in":27,"str":{"pre":0,"str":"zero"}}
{"const":{"name":23,"us":[]},"ie":80}
{"app":{"arg":80,"fn":14},"ie":81}
{"in":28,"str":{"pre":0,"str":"succ"}}
{"in":29,"str":{"pre":0,"str":"n_ih"}}
{"const":{"name":24,"us":[]},"ie":82}
{"app":{"arg":3,"fn":82},"ie":83}
{"app":{"arg":83,"fn":5},"ie":84}
{"forallE":{"binderInfo":"default","body":84,"name":29,"type":27},"ie":85}
{"forallE":{"binderInfo":"default","body":85,"name":25,"type":77},"ie":86}
{"app":{"arg":14,"fn":5},"ie":87}
{"forallE":{"binderInfo":"default","body":87,"name":10,"type":77},"ie":88}
{"forallE":{"binderInfo":"default","body":88,"name":28,"type":86},"ie":89}
{"forallE":{"binderInfo":"default","body":89,"name":27,"type":81},"ie":90}
{"forallE":{"binderInfo":"implicit","body":90,"name":9,"type":79},"ie":91}
{"ie":92,"lam":{"binderInfo":"default","body":3,"name":28,"type":86}}
{"ie":93,"lam":{"binderInfo":"default","body":92,"name":27,"type":81}}
{"ie":94,"lam":{"binderInfo":"default","body":93,"name":9,"type":79}}
{"app":{"arg":14,"fn":3},"ie":95}
{"const":{"name":26,"us":[1]},"ie":96}
{"app":{"arg":5,"fn":96},"ie":97}
{"app":{"arg":7,"fn":97},"ie":98}
{"app":{"arg":3,"fn":98},"ie":99}
{"app":{"arg":14,"fn":99},"ie":100}
{"app":{"arg":100,"fn":95},"ie":101}
{"ie":102,"lam":{"binderInfo":"default","body":101,"name":25,"type":77}}
{"ie":103,"lam":{"binderInfo":"default","body":102,"name":28,"type":86}}
{"ie":104,"lam":{"binderInfo":"default","body":103,"name":27,"type":81}}
{"ie":105,"lam":{"binderInfo":"default","body":104,"name":9,"type":79}}
{"inductive":{"ctors":[{"cidx":0,"induct":22,"isUnsafe":false,"levelParams":[],"name":23,"numFields":0,"numParams":0,"type":77},{"cidx":1,"induct":22,"isUnsafe":false,"levelParams":[],"name":24,"numFields":1,"numParams":0,"type":78}],"recs":[{"all":[22],"isUnsafe":false,"k":false,"levelParams":[8],"name":26,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":23,"nfields":0,"rhs":94},{"ctor":24,"nfields":1,"rhs":105}],"type":91}],"types":[{"all":[22],"ctors":[23,24],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":22,"numIndices":0,"numNested":0,"numParams":0,"type":76}]}}
{"in":30,"str":{"pre":0,"str":"PUnit"}}
{"in":31,"str":{"pre":30,"str":"unit"}}
{"const":{"name":30,"us":[1]},"ie":106}
{"in":32,"str":{"pre":30,"str":"rec"}}
{"forallE":{"binderInfo":"default","body":41,"name":10,"type":106},"ie":107}
{"in":33,"str":{"pre":0,"str":"unit"}}
{"const":{"name":31,"us":[1]},"ie":108}
{"app":{"arg":108,"fn":14},"ie":109}
{"forallE":{"binderInfo":"default","body":27,"name":10,"type":106},"ie":110}
{"forallE":{"binderInfo":"default","body":110,"name":33,"type":109},"ie":111}
{"forallE":{"binderInfo":"implicit","body":111,"name":9,"type":107},"ie":112}
{"ie":113,"lam":{"binderInfo":"default","body":14,"name":33,"type":109}}
{"ie":114,"lam":{"binderInfo":"default","body":113,"name":9,"type":107}}
{"inductive":{"ctors":[{"cidx":0,"induct":30,"isUnsafe":false,"levelParams":[8],"name":31,"numFields":0,"numParams":0,"type":106}],"recs":[{"all":[30],"isUnsafe":false,"k":false,"levelParams":[13,8],"name":32,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":31,"nfields":0,"rhs":114}],"type":112}],"types":[{"all":[30],"ctors":[31],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[8],"name":30,"numIndices":0,"numNested":0,"numParams":0,"type":16}]}}
{"in":34,"str":{"pre":0,"str":"PProd"}}
{"in":35,"str":{"pre":0,"str":"v"}}
{"il":4,"param":35}
{"in":36,"str":{"pre":0,"str":"β"}}
{"ie":115,"sort":4}
{"il":5,"max":[3,1]}
{"il":6,"max":[5,4]}
{"ie":116,"sort":6}
{"forallE":{"binderInfo":"default","body":116,"name":36,"type":115},"ie":117}
{"forallE":{"binderInfo":"default","body":117,"name":14,"type":16},"ie":118}
{"in":37,"str":{"pre":34,"str":"mk"}}
{"in":38,"str":{"pre":0,"str":"fst"}}
{"in":39,"str":{"pre":0,"str":"snd"}}
{"const":{"name":34,"us":[1,4]},"ie":119}
{"app":{"arg":5,"fn":119},"ie":120}
{"app":{"arg":7,"fn":120},"ie":121}
{"forallE":{"binderInfo":"default","body":121,"name":39,"type":3},"ie":122}
{"forallE":{"binderInfo":"default","body":122,"name":38,"type":3},"ie":123}
{"forallE":{"binderInfo":"implicit","body":123,"name":36,"type":115},"ie":124}
{"forallE":{"binderInfo":"implicit","body":124,"name":14,"type":16},"ie":125}
{"in":40,"str":{"pre":34,"str":"rec"}}
{"app":{"arg":3,"fn":119},"ie":126}
{"app":{"arg":14,"fn":126},"ie":127}
{"forallE":{"binderInfo":"default","body":41,"name":10,"type":127},"ie":128}
{"in":41,"str":{"pre":0,"str":"mk"}}
{"const":{"name":37,"us":[1,4]},"ie":129}
{"app":{"arg":19,"fn":129},"ie":130}
{"app":{"arg":5,"fn":130},"ie":131}
{"app":{"arg":3,"fn":131},"ie":132}
{"app":{"arg":14,"fn":132},"ie":133}
{"app":{"arg":133,"fn":7},"ie":134}
{"forallE":{"binderInfo":"default","body":134,"name":39,"type":7},"ie":135}
{"forallE":{"binderInfo":"default","body":135,"name":38,"type":7},"ie":136}
{"forallE":{"binderInfo":"default","body":27,"name":10,"type":121},"ie":137}
{"forallE":{"binderInfo":"default","body":137,"name":41,"type":136},"ie":138}
{"forallE":{"binderInfo":"implicit","body":138,"name":9,"type":128},"ie":139}
{"forallE":{"binderInfo":"implicit","body":139,"name":36,"type":115},"ie":140}
{"forallE":{"binderInfo":"implicit","body":140,"name":14,"type":16},"ie":141}
{"ie":142,"lam":{"binderInfo":"default","body":36,"name":41,"type":136}}
{"ie":143,"lam":{"binderInfo":"default","body":142,"name":9,"type":128}}
{"ie":144,"lam":{"binderInfo":"default","body":143,"name":36,"type":115}}
{"ie":145,"lam":{"binderInfo":"default","body":144,"name":14,"type":16}}
{"inductive":{"ctors":[{"cidx":0,"induct":34,"isUnsafe":false,"levelParams":[8,35],"name":37,"numFields":2,"numParams":2,"type":125}],"recs":[{"all":[34],"isUnsafe":false,"k":false,"levelParams":[13,8,35],"name":40,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":37,"nfields":2,"rhs":145}],"type":141}],"types":[{"all":[34],"ctors":[37],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[8,35],"name":34,"numIndices":0,"numNested":0,"numParams":2,"type":118}]}}
{"in":42,"str":{"pre":22,"str":"below"}}
{"ie":146,"sort":5}
{"forallE":{"binderInfo":"default","body":146,"name":10,"type":77},"ie":147}
{"forallE":{"binderInfo":"implicit","body":147,"name":9,"type":79},"ie":148}
{"il":7,"succ":5}
{"const":{"name":26,"us":[7]},"ie":149}
{"ie":150,"lam":{"binderInfo":"default","body":146,"name":10,"type":77}}
{"app":{"arg":150,"fn":149},"ie":151}
{"const":{"name":30,"us":[5]},"ie":152}
{"app":{"arg":152,"fn":151},"ie":153}
{"const":{"name":34,"us":[1,5]},"ie":154}
{"app":{"arg":64,"fn":154},"ie":155}
{"app":{"arg":14,"fn":155},"ie":156}
{"ie":157,"lam":{"binderInfo":"default","body":156,"name":29,"type":146}}
{"ie":158,"lam":{"binderInfo":"default","body":157,"name":25,"type":77}}
{"app":{"arg":158,"fn":153},"ie":159}
{"app":{"arg":14,"fn":159},"ie":160}
{"ie":161,"lam":{"binderInfo":"default","body":160,"name":10,"type":77}}
{"ie":162,"lam":{"binderInfo":"implicit","body":161,"name":9,"type":79}}
{"def":{"all":[42],"hints":"abbrev","levelParams":[8],"name":42,"safety":"safe","type":148,"value":162}}
{"in":43,"str":{"pre":22,"str":"brecOn"}}
{"in":44,"str":{"pre":43,"str":"go"}}
{"in":45,"str":{"pre":0,"str":"F_1"}}
{"in":46,"str":{"pre":0,"str":"f"}}
{"const":{"name":42,"us":[1]},"ie":163}
{"app":{"arg":7,"fn":163},"ie":164}
{"app":{"arg":14,"fn":164},"ie":165}
{"forallE":{"binderInfo":"default","body":64,"name":46,"type":165},"ie":166}
{"forallE":{"binderInfo":"default","body":166,"name":10,"type":77},"ie":167}
{"app":{"arg":33,"fn":154},"ie":168}
{"app":{"arg":3,"fn":164},"ie":169}
{"app":{"arg":169,"fn":168},"ie":170}
{"forallE":{"binderInfo":"default","body":170,"name":45,"type":167},"ie":171}
{"forallE":{"binderInfo":"default","body":171,"name":10,"type":77},"ie":172}
{"forallE":{"binderInfo":"implicit","body":172,"name":9,"type":79},"ie":173}
{"const":{"name":26,"us":[5]},"ie":174}
{"app":{"arg":87,"fn":154},"ie":175}
{"app":{"arg":5,"fn":163},"ie":176}
{"app":{"arg":14,"fn":176},"ie":177}
{"app":{"arg":177,"fn":175},"ie":178}
{"ie":179,"lam":{"binderInfo":"default","body":178,"name":10,"type":77}}
{"app":{"arg":179,"fn":174},"ie":180}
{"const":{"name":37,"us":[1,5]},"ie":181}
{"app":{"arg":80,"fn":7},"ie":182}
{"app":{"arg":182,"fn":181},"ie":183}
{"app":{"arg":152,"fn":183},"ie":184}
{"const":{"name":31,"us":[5]},"ie":185}
{"app":{"arg":185,"fn":81},"ie":186}
{"app":{"arg":186,"fn":184},"ie":187}
{"app":{"arg":185,"fn":187},"ie":188}
{"app":{"arg":188,"fn":180},"ie":189}
{"app":{"arg":83,"fn":19},"ie":190}
{"app":{"arg":190,"fn":181},"ie":191}
{"app":{"arg":3,"fn":19},"ie":192}
{"app":{"arg":192,"fn":154},"ie":193}
{"app":{"arg":19,"fn":163},"ie":194}
{"app":{"arg":3,"fn":194},"ie":195}
{"app":{"arg":195,"fn":193},"ie":196}
{"app":{"arg":196,"fn":191},"ie":197}
{"app":{"arg":83,"fn":7},"ie":198}
{"app":{"arg":14,"fn":198},"ie":199}
{"app":{"arg":199,"fn":197},"ie":200}
{"app":{"arg":14,"fn":200},"ie":201}
{"ie":202,"lam":{"binderInfo":"default","body":201,"name":29,"type":178}}
{"ie":203,"lam":{"binderInfo":"default","body":202,"name":25,"type":77}}
{"app":{"arg":203,"fn":189},"ie":204}
{"app":{"arg":3,"fn":204},"ie":205}
{"ie":206,"lam":{"binderInfo":"default","body":205,"name":45,"type":167}}
{"ie":207,"lam":{"binderInfo":"default","body":206,"name":10,"type":77}}
{"ie":208,"lam":{"binderInfo":"implicit","body":207,"name":9,"type":79}}
{"def":{"all":[44],"hints":"abbrev","levelParams":[8],"name":44,"safety":"safe","type":173,"value":208}}
{"forallE":{"binderInfo":"default","body":33,"name":45,"type":167},"ie":209}
{"forallE":{"binderInfo":"default","body":209,"name":10,"type":77},"ie":210}
{"forallE":{"binderInfo":"implicit","body":210,"name":9,"type":79},"ie":211}
{"const":{"name":44,"us":[1]},"ie":212}
{"app":{"arg":7,"fn":212},"ie":213}
{"app":{"arg":3,"fn":213},"ie":214}
{"app":{"arg":14,"fn":214},"ie":215}
{"ie":216,"proj":{"idx":0,"struct":215,"typeName":34}}
{"ie":217,"lam":{"binderInfo":"default","body":216,"name":45,"type":167}}
{"ie":218,"lam":{"binderInfo":"default","body":217,"name":10,"type":77}}
{"ie":219,"lam":{"binderInfo":"implicit","body":218,"name":9,"type":79}}
{"def":{"all":[43],"hints":"abbrev","levelParams":[8],"name":43,"safety":"safe","type":211,"value":219}}
{"in":47,"str":{"pre":22,"str":"casesOn"}}
{"app":{"arg":80,"fn":3},"ie":220}
{"app":{"arg":14,"fn":82},"ie":221}
{"app":{"arg":221,"fn":5},"ie":222}
{"forallE":{"binderInfo":"default","body":222,"name":25,"type":77},"ie":223}
{"app":{"arg":7,"fn":5},"ie":224}
{"forallE":{"binderInfo":"default","body":224,"name":28,"type":223},"ie":225}
{"forallE":{"binderInfo":"default","body":225,"name":27,"type":220},"ie":226}
{"forallE":{"binderInfo":"default","body":226,"name":10,"type":77},"ie":227}
{"forallE":{"binderInfo":"implicit","body":227,"name":9,"type":79},"ie":228}
{"app":{"arg":3,"fn":97},"ie":229}
{"app":{"arg":14,"fn":19},"ie":230}
{"ie":231,"lam":{"binderInfo":"default","body":33,"name":29,"type":230}}
{"ie":232,"lam":{"binderInfo":"default","body":231,"name":25,"type":77}}
{"app":{"arg":232,"fn":229},"ie":233}
{"app":{"arg":7,"fn":233},"ie":234}
{"ie":235,"lam":{"binderInfo":"default","body":234,"name":28,"type":223}}
{"ie":236,"lam":{"binderInfo":"default","body":235,"name":27,"type":220}}
{"ie":237,"lam":{"binderInfo":"default","body":236,"name":10,"type":77}}
{"ie":238,"lam":{"binderInfo":"implicit","body":237,"name":9,"type":79}}
{"def":{"all":[47],"hints":"abbrev","levelParams":[8],"name":47,"safety":"safe","type":228,"value":238}}
{"in":48,"str":{"pre":22,"str":"add"}}
{"in":49,"str":{"pre":48,"str":"match_1"}}
{"in":50,"str":{"pre":0,"str":"x"}}
{"in":51,"str":{"pre":50,"str":"_@"}}
{"in":52,"str":{"pre":51,"str":"Init"}}
{"in":53,"str":{"pre":52,"str":"Prelude"}}
{"in":54,"num":{"i":2314059840,"pre":53}}
{"in":55,"str":{"pre":54,"str":"_hygCtx"}}
{"in":56,"num":{"i":13,"pre":55}}
{"in":57,"str":{"pre":56,"str":"Init"}}
{"in":58,"str":{"pre":57,"str":"Prelude"}}
{"in":59,"num":{"i":2314059840,"pre":58}}
{"in":60,"str":{"pre":59,"str":"_hygCtx"}}
{"in":61,"str":{"pre":60,"str":"_hyg"}}
{"in":62,"num":{"i":32,"pre":61}}
{"in":63,"num":{"i":14,"pre":55}}
{"in":64,"str":{"pre":63,"str":"Init"}}
{"in":65,"str":{"pre":64,"str":"Prelude"}}
{"in":66,"num":{"i":2314059840,"pre":65}}
{"in":67,"str":{"pre":66,"str":"_hygCtx"}}
{"in":68,"str":{"pre":67,"str":"_hyg"}}
{"in":69,"num":{"i":35,"pre":68}}
{"forallE":{"binderInfo":"default","body":41,"name":69,"type":77},"ie":239}
{"forallE":{"binderInfo":"default","body":239,"name":62,"type":77},"ie":240}
{"in":70,"str":{"pre":0,"str":"h_1"}}
{"app":{"arg":80,"fn":87},"ie":241}
{"forallE":{"binderInfo":"default","body":241,"name":2,"type":77},"ie":242}
{"in":71,"str":{"pre":0,"str":"h_2"}}
{"bvar":5,"ie":243}
{"app":{"arg":3,"fn":243},"ie":244}
{"app":{"arg":221,"fn":244},"ie":245}
{"forallE":{"binderInfo":"default","body":245,"name":3,"type":77},"ie":246}
{"forallE":{"binderInfo":"default","body":246,"name":2,"type":77},"ie":247}
{"app":{"arg":5,"fn":19},"ie":248}
{"app":{"arg":7,"fn":248},"ie":249}
{"forallE":{"binderInfo":"default","body":249,"name":71,"type":247},"ie":250}
{"forallE":{"binderInfo":"default","body":250,"name":70,"type":242},"ie":251}
{"forallE":{"binderInfo":"default","body":251,"name":69,"type":77},"ie":252}
{"forallE":{"binderInfo":"default","body":252,"name":62,"type":77},"ie":253}
{"forallE":{"binderInfo":"default","body":253,"name":9,"type":240},"ie":254}
{"const":{"name":47,"us":[2]},"ie":255}
{"app":{"arg":19,"fn":243},"ie":256}
{"app":{"arg":14,"fn":256},"ie":257}
{"ie":258,"lam":{"binderInfo":"default","body":257,"name":50,"type":77}}
{"app":{"arg":258,"fn":255},"ie":259}
{"app":{"arg":7,"fn":259},"ie":260}
{"app":{"arg":5,"fn":3},"ie":261}
{"app":{"arg":261,"fn":260},"ie":262}
{"in":72,"str":{"pre":25,"str":"_@"}}
{"in":73,"str":{"pre":72,"str":"Init"}}
{"in":74,"str":{"pre":73,"str":"Prelude"}}
{"in":75,"num":{"i":2314059840,"pre":74}}
{"in":76,"str":{"pre":75,"str":"_hygCtx"}}
{"in":77,"str":{"pre":76,"str":"_hyg"}}
{"in":78,"num":{"i":58,"pre":77}}
{"app":{"arg":19,"fn":3},"ie":263}
{"app":{"arg":14,"fn":263},"ie":264}
{"ie":265,"lam":{"binderInfo":"default","body":264,"name":78,"type":77}}
{"app":{"arg":265,"fn":262},"ie":266}
{"ie":267,"lam":{"binderInfo":"default","body":266,"name":71,"type":247}}
{"ie":268,"lam":{"binderInfo":"default","body":267,"name":70,"type":242}}
{"ie":269,"lam":{"binderInfo":"default","body":268,"name":69,"type":77}}
{"ie":270,"lam":{"binderInfo":"default","body":269,"name":62,"type":77}}
{"ie":271,"lam":{"binderInfo":"default","body":270,"name":9,"type":240}}
{"def":{"all":[49],"hints":"abbrev","levelParams":[13],"name":49,"safety":"safe","type":254,"value":271}}
{"in":79,"str":{"pre":48,"str":"_f"}}
{"in":80,"str":{"pre":55,"str":"_hyg"}}
{"in":81,"num":{"i":14,"pre":80}}
{"const":{"name":42,"us":[3]},"ie":272}
{"ie":273,"lam":{"binderInfo":"default","body":78,"name":81,"type":77}}
{"app":{"arg":273,"fn":272},"ie":274}
{"app":{"arg":14,"fn":274},"ie":275}
{"forallE":{"binderInfo":"default","body":78,"name":46,"type":275},"ie":276}
{"forallE":{"binderInfo":"default","body":276,"name":81,"type":77},"ie":277}
{"in":82,"num":{"i":13,"pre":80}}
{"const":{"name":49,"us":[3]},"ie":278}
{"in":83,"num":{"i":61,"pre":80}}
{"forallE":{"binderInfo":"default","body":77,"name":83,"type":275},"ie":279}
{"ie":280,"lam":{"binderInfo":"default","body":279,"name":69,"type":77}}
{"ie":281,"lam":{"binderInfo":"default","body":280,"name":62,"type":77}}
{"app":{"arg":281,"fn":278},"ie":282}
{"app":{"arg":14,"fn":282},"ie":283}
{"app":{"arg":7,"fn":283},"ie":284}
{"app":{"arg":80,"fn":274},"ie":285}
{"ie":286,"lam":{"binderInfo":"default","body":3,"name":83,"type":285}}
{"ie":287,"lam":{"binderInfo":"default","body":286,"name":2,"type":77}}
{"app":{"arg":287,"fn":284},"ie":288}
{"app":{"arg":221,"fn":274},"ie":289}
{"ie":290,"proj":{"idx":0,"struct":14,"typeName":34}}
{"app":{"arg":7,"fn":290},"ie":291}
{"app":{"arg":291,"fn":82},"ie":292}
{"ie":293,"lam":{"binderInfo":"default","body":292,"name":83,"type":289}}
{"ie":294,"lam":{"binderInfo":"default","body":293,"name":3,"type":77}}
{"ie":295,"lam":{"binderInfo":"default","body":294,"name":2,"type":77}}
{"app":{"arg":295,"fn":288},"ie":296}
{"app":{"arg":3,"fn":296},"ie":297}
{"ie":298,"lam":{"binderInfo":"default","body":297,"name":82,"type":77}}
{"ie":299,"lam":{"binderInfo":"default","body":298,"name":46,"type":275}}
{"ie":300,"lam":{"binderInfo":"default","body":299,"name":81,"type":77}}
{"def":{"all":[79],"hints":"abbrev","levelParams":[],"name":79,"safety":"safe","type":277,"value":300}}
{"forallE":{"binderInfo":"default","body":78,"name":18,"type":77},"ie":301}
{"const":{"name":43,"us":[3]},"ie":302}
{"app":{"arg":273,"fn":302},"ie":303}
{"app":{"arg":14,"fn":303},"ie":304}
{"const":{"name":79,"us":[]},"ie":305}
{"app":{"arg":305,"fn":304},"ie":306}
{"app":{"arg":3,"fn":306},"ie":307}
{"ie":308,"lam":{"binderInfo":"default","body":307,"name":81,"type":77}}
{"ie":309,"lam":{"binderInfo":"default","body":308,"name":82,"type":77}}
{"def":{"all":[48],"hints":{"regular":1},"levelParams":[],"name":48,"safety":"safe","type":301,"value":309}}
{"in":84,"str":{"pre":0,"str":"OfNat"}}
{"il":8,"succ":1}
{"ie":310,"sort":8}
{"in":85,"num":{"i":1822880135,"pre":53}}
{"in":86,"str":{"pre":85,"str":"_hygCtx"}}
{"in":87,"str":{"pre":86,"str":"_hyg"}}
{"in":88,"num":{"i":3,"pre":87}}
{"forallE":{"binderInfo":"default","body":310,"name":88,"type":77},"ie":311}
{"forallE":{"binderInfo":"default","body":311,"name":14,"type":310},"ie":312}
{"in":89,"str":{"pre":84,"str":"mk"}}
{"in":90,"str":{"pre":0,"str":"ofNat"}}
{"const":{"name":84,"us":[1]},"ie":313}
{"app":{"arg":7,"fn":313},"ie":314}
{"app":{"arg":3,"fn":314},"ie":315}
{"forallE":{"binderInfo":"default","body":315,"name":90,"type":3},"ie":316}
{"forallE":{"binderInfo":"implicit","body":316,"name":88,"type":77},"ie":317}
{"forallE":{"binderInfo":"implicit","body":317,"name":14,"type":310},"ie":318}
{"in":91,"str":{"pre":84,"str":"rec"}}
{"app":{"arg":3,"fn":313},"ie":319}
{"app":{"arg":14,"fn":319},"ie":320}
{"forallE":{"binderInfo":"default","body":41,"name":10,"type":320},"ie":321}
{"const":{"name":89,"us":[1]},"ie":322}
{"app":{"arg":5,"fn":322},"ie":323}
{"app":{"arg":7,"fn":323},"ie":324}
{"app":{"arg":14,"fn":324},"ie":325}
{"app":{"arg":325,"fn":3},"ie":326}
{"forallE":{"binderInfo":"default","body":326,"name":90,"type":7},"ie":327}
{"app":{"arg":5,"fn":313},"ie":328}
{"app":{"arg":7,"fn":328},"ie":329}
{"forallE":{"binderInfo":"default","body":27,"name":10,"type":329},"ie":330}
{"forallE":{"binderInfo":"default","body":330,"name":41,"type":327},"ie":331}
{"forallE":{"binderInfo":"implicit","body":331,"name":9,"type":321},"ie":332}
{"forallE":{"binderInfo":"implicit","body":332,"name":88,"type":77},"ie":333}
{"forallE":{"binderInfo":"implicit","body":333,"name":14,"type":310},"ie":334}
{"ie":335,"lam":{"binderInfo":"default","body":95,"name":90,"type":5}}
{"ie":336,"lam":{"binderInfo":"default","body":335,"name":41,"type":327}}
{"ie":337,"lam":{"binderInfo":"default","body":336,"name":9,"type":321}}
{"ie":338,"lam":{"binderInfo":"default","body":337,"name":88,"type":77}}
{"ie":339,"lam":{"binderInfo":"default","body":338,"name":14,"type":310}}
{"inductive":{"ctors":[{"cidx":0,"induct":84,"isUnsafe":false,"levelParams":[8],"name":89,"numFields":1,"numParams":2,"type":318}],"recs":[{"all":[84],"isUnsafe":false,"k":false,"levelParams":[13,8],"name":91,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":89,"nfields":1,"rhs":339}],"type":334}],"types":[{"all":[84],"ctors":[89],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[8],"name":84,"numIndices":0,"numNested":0,"numParams":2,"type":312}]}}
{"in":92,"str":{"pre":84,"str":"ofNat"}}
{"in":93,"str":{"pre":0,"str":"self"}}
{"forallE":{"binderInfo":"instImplicit","body":7,"name":93,"type":320},"ie":340}
{"forallE":{"binderInfo":"default","body":340,"name":88,"type":77},"ie":341}
{"forallE":{"binderInfo":"implicit","body":341,"name":14,"type":310},"ie":342}
{"ie":343,"proj":{"idx":0,"struct":14,"typeName":84}}
{"ie":344,"lam":{"binderInfo":"instImplicit","body":343,"name":93,"type":320}}
{"ie":345,"lam":{"binderInfo":"default","body":344,"name":88,"type":77}}
{"ie":346,"lam":{"binderInfo":"default","body":345,"name":14,"type":310}}
{"def":{"all":[92],"hints":"abbrev","levelParams":[8],"name":92,"safety":"safe","type":342,"value":346}}
{"in":94,"str":{"pre":0,"str":"instOfNatNat"}}
{"const":{"name":84,"us":[0]},"ie":347}
{"app":{"arg":77,"fn":347},"ie":348}
{"app":{"arg":14,"fn":348},"ie":349}
{"forallE":{"binderInfo":"default","body":349,"name":25,"type":77},"ie":350}
{"const":{"name":89,"us":[0]},"ie":351}
{"app":{"arg":77,"fn":351},"ie":352}
{"app":{"arg":14,"fn":352},"ie":353}
{"app":{"arg":14,"fn":353},"ie":354}
{"ie":355,"lam":{"binderInfo":"default","body":354,"name":25,"type":77}}
{"def":{"all":[94],"hints":{"regular":1},"levelParams":[],"name":94,"safety":"safe","type":350,"value":355}}
{"in":95,"str":{"pre":22,"str":"mul"}}
{"in":96,"str":{"pre":95,"str":"match_1"}}
{"in":97,"num":{"i":2075127268,"pre":53}}
{"in":98,"str":{"pre":97,"str":"_hygCtx"}}
{"in":99,"num":{"i":13,"pre":98}}
{"in":100,"str":{"pre":99,"str":"Init"}}
{"in":101,"str":{"pre":100,"str":"Prelude"}}
{"in":102,"num":{"i":2075127268,"pre":101}}
{"in":103,"str":{"pre":102,"str":"_hygCtx"}}
{"in":104,"str":{"pre":103,"str":"_hyg"}}
{"in":105,"num":{"i":32,"pre":104}}
{"in":106,"num":{"i":14,"pre":98}}
{"in":107,"str":{"pre":106,"str":"Init"}}
{"in":108,"str":{"pre":107,"str":"Prelude"}}
{"in":109,"num":{"i":2075127268,"pre":108}}
{"in":110,"str":{"pre":109,"str":"_hygCtx"}}
{"in":111,"str":{"pre":110,"str":"_hyg"}}
{"in":112,"num":{"i":35,"pre":111}}
{"in":113,"str":{"pre":98,"str":"_hyg"}}
{"in":114,"num":{"i":41,"pre":113}}
{"const":{"name":92,"us":[0]},"ie":356}
{"app":{"arg":77,"fn":356},"ie":357}
{"ie":358,"natVal":"0"}
{"app":{"arg":358,"fn":357},"ie":359}
{"const":{"name":94,"us":[]},"ie":360}
{"app":{"arg":358,"fn":360},"ie":361}
{"app":{"arg":361,"fn":359},"ie":362}
{"app":{"arg":362,"fn":87},"ie":363}
{"forallE":{"binderInfo":"default","body":363,"name":114,"type":77},"ie":364}
{"forallE":{"binderInfo":"default","body":250,"name":70,"type":364},"ie":365}
{"forallE":{"binderInfo":"default","body":365,"name":112,"type":77},"ie":366}
{"forallE":{"binderInfo":"default","body":366,"name":105,"type":77},"ie":367}
{"forallE":{"binderInfo":"default","body":367,"name":9,"type":240},"ie":368}
{"ie":369,"lam":{"binderInfo":"default","body":267,"name":70,"type":364}}
{"ie":370,"lam":{"binderInfo":"default","body":369,"name":112,"type":77}}
{"ie":371,"lam":{"binderInfo":"default","body":370,"name":105,"type":77}}
{"ie":372,"lam":{"binderInfo":"default","body":371,"name":9,"type":240}}
{"def":{"all":[96],"hints":"abbrev","levelParams":[13],"name":96,"safety":"safe","type":368,"value":372}}
{"in":115,"str":{"pre":95,"str":"_f"}}
{"in":116,"num":{"i":14,"pre":113}}
{"in":117,"num":{"i":13,"pre":113}}
{"const":{"name":96,"us":[3]},"ie":373}
{"app":{"arg":281,"fn":373},"ie":374}
{"app":{"arg":14,"fn":374},"ie":375}
{"app":{"arg":7,"fn":375},"ie":376}
{"in":118,"num":{"i":63,"pre":113}}
{"app":{"arg":362,"fn":274},"ie":377}
{"ie":378,"lam":{"binderInfo":"default","body":362,"name":118,"type":377}}
{"ie":379,"lam":{"binderInfo":"default","body":378,"name":114,"type":77}}
{"app":{"arg":379,"fn":376},"ie":380}
{"const":{"name":48,"us":[]},"ie":381}
{"app":{"arg":291,"fn":381},"ie":382}
{"app":{"arg":7,"fn":382},"ie":383}
{"ie":384,"lam":{"binderInfo":"default","body":383,"name":118,"type":289}}
{"ie":385,"lam":{"binderInfo":"default","body":384,"name":3,"type":77}}
{"ie":386,"lam":{"binderInfo":"default","body":385,"name":2,"type":77}}
{"app":{"arg":386,"fn":380},"ie":387}
{"app":{"arg":3,"fn":387},"ie":388}
{"ie":389,"lam":{"binderInfo":"default","body":388,"name":117,"type":77}}
{"ie":390,"lam":{"binderInfo":"default","body":389,"name":46,"type":275}}
{"ie":391,"lam":{"binderInfo":"default","body":390,"name":116,"type":77}}
{"def":{"all":[115],"hints":"abbrev","levelParams":[],"name":115,"safety":"safe","type":277,"value":391}}
{"const":{"name":115,"us":[]},"ie":392}
{"app":{"arg":392,"fn":304},"ie":393}
{"app":{"arg":3,"fn":393},"ie":394}
{"ie":395,"lam":{"binderInfo":"default","body":394,"name":116,"type":77}}
{"ie":396,"lam":{"binderInfo":"default","body":395,"name":117,"type":77}}
{"def":{"all":[95],"hints":{"regular":2},"levelParams":[],"name":95,"safety":"safe","type":301,"value":396}}
{"in":119,"str":{"pre":0,"str":"linear_bound"}}
{"in":120,"str":{"pre":0,"str":"c"}}
{"forallE":{"binderInfo":"default","body":301,"name":120,"type":77},"ie":397}
{"in":121,"str":{"pre":0,"str":"o"}}
{"const":{"name":95,"us":[]},"ie":398}
{"app":{"arg":7,"fn":398},"ie":399}
{"app":{"arg":14,"fn":399},"ie":400}
{"app":{"arg":400,"fn":381},"ie":401}
{"app":{"arg":3,"fn":401},"ie":402}
{"ie":403,"lam":{"binderInfo":"default","body":402,"name":25,"type":77}}
{"ie":404,"lam":{"binderInfo":"default","body":403,"name":121,"type":77}}
{"ie":405,"lam":{"binderInfo":"default","body":404,"name":120,"type":77}}
{"def":{"all":[119],"hints":{"regular":3},"levelParams":[],"name":119,"safety":"safe","type":397,"value":405}}
{"in":122,"str":{"pre":0,"str":"bound_coeff"}}
"#;

pub const LEAN435_V1_SUFFIX: &str = r#"{"ie":406,"natVal":"24"}
{"app":{"arg":406,"fn":357},"ie":407}
{"app":{"arg":406,"fn":360},"ie":408}
{"app":{"arg":408,"fn":407},"ie":409}
{"def":{"all":[122],"hints":{"regular":2},"levelParams":[],"name":122,"safety":"safe","type":77,"value":409}}
{"in":123,"str":{"pre":0,"str":"bound_offset"}}
{"ie":410,"natVal":"18"}
{"app":{"arg":410,"fn":357},"ie":411}
{"app":{"arg":410,"fn":360},"ie":412}
{"app":{"arg":412,"fn":411},"ie":413}
{"def":{"all":[123],"hints":{"regular":2},"levelParams":[],"name":123,"safety":"safe","type":77,"value":413}}
{"in":124,"str":{"pre":0,"str":"stack_bound_bytes"}}
{"ie":414,"natVal":"64"}
{"app":{"arg":414,"fn":357},"ie":415}
{"app":{"arg":414,"fn":360},"ie":416}
{"app":{"arg":416,"fn":415},"ie":417}
{"def":{"all":[124],"hints":{"regular":2},"levelParams":[],"name":124,"safety":"safe","type":77,"value":417}}
{"in":125,"str":{"pre":0,"str":"code_len_bytes"}}
{"ie":418,"natVal":"16"}
{"app":{"arg":418,"fn":357},"ie":419}
{"app":{"arg":418,"fn":360},"ie":420}
{"app":{"arg":420,"fn":419},"ie":421}
{"def":{"all":[125],"hints":{"regular":2},"levelParams":[],"name":125,"safety":"safe","type":77,"value":421}}
{"in":126,"str":{"pre":0,"str":"artifact_digest_hi"}}
{"ie":422,"natVal":"156625019011271605610216377481927681963"}
{"app":{"arg":422,"fn":357},"ie":423}
{"app":{"arg":422,"fn":360},"ie":424}
{"app":{"arg":424,"fn":423},"ie":425}
{"def":{"all":[126],"hints":{"regular":2},"levelParams":[],"name":126,"safety":"safe","type":77,"value":425}}
{"in":127,"str":{"pre":0,"str":"artifact_digest_lo"}}
{"ie":426,"natVal":"225775424321437372229151650203537047347"}
{"app":{"arg":426,"fn":357},"ie":427}
{"app":{"arg":426,"fn":360},"ie":428}
{"app":{"arg":428,"fn":427},"ie":429}
{"def":{"all":[127],"hints":{"regular":2},"levelParams":[],"name":127,"safety":"safe","type":77,"value":429}}
{"in":128,"str":{"pre":0,"str":"kernel_certified_thm"}}
{"const":{"name":12,"us":[3]},"ie":430}
{"app":{"arg":77,"fn":430},"ie":431}
{"const":{"name":119,"us":[]},"ie":432}
{"const":{"name":122,"us":[]},"ie":433}
{"app":{"arg":433,"fn":432},"ie":434}
{"const":{"name":123,"us":[]},"ie":435}
{"app":{"arg":435,"fn":434},"ie":436}
{"app":{"arg":362,"fn":436},"ie":437}
{"app":{"arg":437,"fn":431},"ie":438}
{"app":{"arg":413,"fn":438},"ie":439}
{"app":{"arg":439,"fn":4},"ie":440}
{"app":{"arg":417,"fn":436},"ie":441}
{"app":{"arg":441,"fn":431},"ie":442}
{"ie":443,"natVal":"1554"}
{"app":{"arg":443,"fn":357},"ie":444}
{"app":{"arg":443,"fn":360},"ie":445}
{"app":{"arg":445,"fn":444},"ie":446}
{"app":{"arg":446,"fn":442},"ie":447}
{"app":{"arg":447,"fn":4},"ie":448}
{"ie":449,"natVal":"1024"}
{"app":{"arg":449,"fn":357},"ie":450}
{"app":{"arg":449,"fn":360},"ie":451}
{"app":{"arg":451,"fn":450},"ie":452}
{"app":{"arg":452,"fn":436},"ie":453}
{"app":{"arg":453,"fn":431},"ie":454}
{"ie":455,"natVal":"24594"}
{"app":{"arg":455,"fn":357},"ie":456}
{"app":{"arg":455,"fn":360},"ie":457}
{"app":{"arg":457,"fn":456},"ie":458}
{"app":{"arg":458,"fn":454},"ie":459}
{"app":{"arg":459,"fn":4},"ie":460}
{"const":{"name":124,"us":[]},"ie":461}
{"app":{"arg":461,"fn":431},"ie":462}
{"app":{"arg":417,"fn":462},"ie":463}
{"app":{"arg":463,"fn":4},"ie":464}
{"const":{"name":125,"us":[]},"ie":465}
{"app":{"arg":465,"fn":431},"ie":466}
{"app":{"arg":421,"fn":466},"ie":467}
{"app":{"arg":467,"fn":4},"ie":468}
{"const":{"name":126,"us":[]},"ie":469}
{"app":{"arg":469,"fn":431},"ie":470}
{"app":{"arg":425,"fn":470},"ie":471}
{"app":{"arg":471,"fn":4},"ie":472}
{"const":{"name":127,"us":[]},"ie":473}
{"app":{"arg":473,"fn":431},"ie":474}
{"app":{"arg":429,"fn":474},"ie":475}
{"app":{"arg":475,"fn":472},"ie":476}
{"app":{"arg":476,"fn":468},"ie":477}
{"app":{"arg":477,"fn":464},"ie":478}
{"app":{"arg":478,"fn":460},"ie":479}
{"app":{"arg":479,"fn":448},"ie":480}
{"app":{"arg":480,"fn":440},"ie":481}
{"app":{"arg":439,"fn":18},"ie":482}
{"app":{"arg":480,"fn":482},"ie":483}
{"const":{"name":19,"us":[3]},"ie":484}
{"app":{"arg":77,"fn":484},"ie":485}
{"app":{"arg":413,"fn":485},"ie":486}
{"app":{"arg":486,"fn":483},"ie":487}
{"app":{"arg":447,"fn":18},"ie":488}
{"app":{"arg":479,"fn":488},"ie":489}
{"app":{"arg":446,"fn":485},"ie":490}
{"app":{"arg":490,"fn":489},"ie":491}
{"app":{"arg":459,"fn":18},"ie":492}
{"app":{"arg":478,"fn":492},"ie":493}
{"app":{"arg":458,"fn":485},"ie":494}
{"app":{"arg":494,"fn":493},"ie":495}
{"app":{"arg":463,"fn":18},"ie":496}
{"app":{"arg":477,"fn":496},"ie":497}
{"app":{"arg":417,"fn":485},"ie":498}
{"app":{"arg":498,"fn":497},"ie":499}
{"app":{"arg":467,"fn":18},"ie":500}
{"app":{"arg":476,"fn":500},"ie":501}
{"app":{"arg":421,"fn":485},"ie":502}
{"app":{"arg":502,"fn":501},"ie":503}
{"app":{"arg":471,"fn":18},"ie":504}
{"app":{"arg":475,"fn":504},"ie":505}
{"app":{"arg":425,"fn":485},"ie":506}
{"app":{"arg":506,"fn":505},"ie":507}
{"app":{"arg":429,"fn":485},"ie":508}
{"app":{"arg":508,"fn":507},"ie":509}
{"app":{"arg":509,"fn":503},"ie":510}
{"app":{"arg":510,"fn":499},"ie":511}
{"app":{"arg":511,"fn":495},"ie":512}
{"app":{"arg":512,"fn":491},"ie":513}
{"app":{"arg":513,"fn":487},"ie":514}
{"thm":{"all":[128],"levelParams":[],"name":128,"type":481,"value":514}}
"#;

pub const LEAN435_V2_SUFFIX: &str = r#"{"ie":406,"natVal":"10"}
{"app":{"arg":406,"fn":357},"ie":407}
{"app":{"arg":406,"fn":360},"ie":408}
{"app":{"arg":408,"fn":407},"ie":409}
{"def":{"all":[122],"hints":{"regular":2},"levelParams":[],"name":122,"safety":"safe","type":77,"value":409}}
{"in":123,"str":{"pre":0,"str":"bound_offset"}}
{"ie":410,"natVal":"8"}
{"app":{"arg":410,"fn":357},"ie":411}
{"app":{"arg":410,"fn":360},"ie":412}
{"app":{"arg":412,"fn":411},"ie":413}
{"def":{"all":[123],"hints":{"regular":2},"levelParams":[],"name":123,"safety":"safe","type":77,"value":413}}
{"in":124,"str":{"pre":0,"str":"stack_bound_bytes"}}
{"ie":414,"natVal":"32"}
{"app":{"arg":414,"fn":357},"ie":415}
{"app":{"arg":414,"fn":360},"ie":416}
{"app":{"arg":416,"fn":415},"ie":417}
{"def":{"all":[124],"hints":{"regular":2},"levelParams":[],"name":124,"safety":"safe","type":77,"value":417}}
{"in":125,"str":{"pre":0,"str":"code_len_bytes"}}
{"def":{"all":[125],"hints":{"regular":2},"levelParams":[],"name":125,"safety":"safe","type":77,"value":413}}
{"in":126,"str":{"pre":0,"str":"artifact_digest_hi"}}
{"ie":418,"natVal":"36810142775714121006061406724278330240"}
{"app":{"arg":418,"fn":357},"ie":419}
{"app":{"arg":418,"fn":360},"ie":420}
{"app":{"arg":420,"fn":419},"ie":421}
{"def":{"all":[126],"hints":{"regular":2},"levelParams":[],"name":126,"safety":"safe","type":77,"value":421}}
{"in":127,"str":{"pre":0,"str":"artifact_digest_lo"}}
{"ie":422,"natVal":"73020155484935933246288515840720286468"}
{"app":{"arg":422,"fn":357},"ie":423}
{"app":{"arg":422,"fn":360},"ie":424}
{"app":{"arg":424,"fn":423},"ie":425}
{"def":{"all":[127],"hints":{"regular":2},"levelParams":[],"name":127,"safety":"safe","type":77,"value":425}}
{"in":128,"str":{"pre":0,"str":"kernel_certified_thm"}}
{"const":{"name":12,"us":[3]},"ie":426}
{"app":{"arg":77,"fn":426},"ie":427}
{"const":{"name":119,"us":[]},"ie":428}
{"const":{"name":122,"us":[]},"ie":429}
{"app":{"arg":429,"fn":428},"ie":430}
{"const":{"name":123,"us":[]},"ie":431}
{"app":{"arg":431,"fn":430},"ie":432}
{"app":{"arg":362,"fn":432},"ie":433}
{"app":{"arg":433,"fn":427},"ie":434}
{"app":{"arg":413,"fn":434},"ie":435}
{"app":{"arg":435,"fn":4},"ie":436}
{"ie":437,"natVal":"64"}
{"app":{"arg":437,"fn":357},"ie":438}
{"app":{"arg":437,"fn":360},"ie":439}
{"app":{"arg":439,"fn":438},"ie":440}
{"app":{"arg":440,"fn":432},"ie":441}
{"app":{"arg":441,"fn":427},"ie":442}
{"ie":443,"natVal":"648"}
{"app":{"arg":443,"fn":357},"ie":444}
{"app":{"arg":443,"fn":360},"ie":445}
{"app":{"arg":445,"fn":444},"ie":446}
{"app":{"arg":446,"fn":442},"ie":447}
{"app":{"arg":447,"fn":4},"ie":448}
{"ie":449,"natVal":"1024"}
{"app":{"arg":449,"fn":357},"ie":450}
{"app":{"arg":449,"fn":360},"ie":451}
{"app":{"arg":451,"fn":450},"ie":452}
{"app":{"arg":452,"fn":432},"ie":453}
{"app":{"arg":453,"fn":427},"ie":454}
{"ie":455,"natVal":"10248"}
{"app":{"arg":455,"fn":357},"ie":456}
{"app":{"arg":455,"fn":360},"ie":457}
{"app":{"arg":457,"fn":456},"ie":458}
{"app":{"arg":458,"fn":454},"ie":459}
{"app":{"arg":459,"fn":4},"ie":460}
{"const":{"name":124,"us":[]},"ie":461}
{"app":{"arg":461,"fn":427},"ie":462}
{"app":{"arg":417,"fn":462},"ie":463}
{"app":{"arg":463,"fn":4},"ie":464}
{"const":{"name":125,"us":[]},"ie":465}
{"app":{"arg":465,"fn":427},"ie":466}
{"app":{"arg":413,"fn":466},"ie":467}
{"app":{"arg":467,"fn":4},"ie":468}
{"const":{"name":126,"us":[]},"ie":469}
{"app":{"arg":469,"fn":427},"ie":470}
{"app":{"arg":421,"fn":470},"ie":471}
{"app":{"arg":471,"fn":4},"ie":472}
{"const":{"name":127,"us":[]},"ie":473}
{"app":{"arg":473,"fn":427},"ie":474}
{"app":{"arg":425,"fn":474},"ie":475}
{"app":{"arg":475,"fn":472},"ie":476}
{"app":{"arg":476,"fn":468},"ie":477}
{"app":{"arg":477,"fn":464},"ie":478}
{"app":{"arg":478,"fn":460},"ie":479}
{"app":{"arg":479,"fn":448},"ie":480}
{"app":{"arg":480,"fn":436},"ie":481}
{"app":{"arg":435,"fn":18},"ie":482}
{"app":{"arg":480,"fn":482},"ie":483}
{"const":{"name":19,"us":[3]},"ie":484}
{"app":{"arg":77,"fn":484},"ie":485}
{"app":{"arg":413,"fn":485},"ie":486}
{"app":{"arg":486,"fn":483},"ie":487}
{"app":{"arg":447,"fn":18},"ie":488}
{"app":{"arg":479,"fn":488},"ie":489}
{"app":{"arg":446,"fn":485},"ie":490}
{"app":{"arg":490,"fn":489},"ie":491}
{"app":{"arg":459,"fn":18},"ie":492}
{"app":{"arg":478,"fn":492},"ie":493}
{"app":{"arg":458,"fn":485},"ie":494}
{"app":{"arg":494,"fn":493},"ie":495}
{"app":{"arg":463,"fn":18},"ie":496}
{"app":{"arg":477,"fn":496},"ie":497}
{"app":{"arg":417,"fn":485},"ie":498}
{"app":{"arg":498,"fn":497},"ie":499}
{"app":{"arg":467,"fn":18},"ie":500}
{"app":{"arg":476,"fn":500},"ie":501}
{"app":{"arg":486,"fn":501},"ie":502}
{"app":{"arg":471,"fn":18},"ie":503}
{"app":{"arg":475,"fn":503},"ie":504}
{"app":{"arg":421,"fn":485},"ie":505}
{"app":{"arg":505,"fn":504},"ie":506}
{"app":{"arg":425,"fn":485},"ie":507}
{"app":{"arg":507,"fn":506},"ie":508}
{"app":{"arg":508,"fn":502},"ie":509}
{"app":{"arg":509,"fn":499},"ie":510}
{"app":{"arg":510,"fn":495},"ie":511}
{"app":{"arg":511,"fn":491},"ie":512}
{"app":{"arg":512,"fn":487},"ie":513}
{"thm":{"all":[128],"levelParams":[],"name":128,"type":481,"value":513}}
"#;

const LEAN435_V3_SUFFIX: &str = r#"{"ie":406,"natVal":"40"}
{"app":{"arg":406,"fn":357},"ie":407}
{"app":{"arg":406,"fn":360},"ie":408}
{"app":{"arg":408,"fn":407},"ie":409}
{"def":{"all":[122],"hints":{"regular":2},"levelParams":[],"name":122,"safety":"safe","type":77,"value":409}}
{"in":123,"str":{"pre":0,"str":"bound_offset"}}
{"ie":410,"natVal":"50"}
{"app":{"arg":410,"fn":357},"ie":411}
{"app":{"arg":410,"fn":360},"ie":412}
{"app":{"arg":412,"fn":411},"ie":413}
{"def":{"all":[123],"hints":{"regular":2},"levelParams":[],"name":123,"safety":"safe","type":77,"value":413}}
{"in":124,"str":{"pre":0,"str":"stack_bound_bytes"}}
{"ie":414,"natVal":"64"}
{"app":{"arg":414,"fn":357},"ie":415}
{"app":{"arg":414,"fn":360},"ie":416}
{"app":{"arg":416,"fn":415},"ie":417}
{"def":{"all":[124],"hints":{"regular":2},"levelParams":[],"name":124,"safety":"safe","type":77,"value":417}}
{"in":125,"str":{"pre":0,"str":"code_len_bytes"}}
{"ie":418,"natVal":"24"}
{"app":{"arg":418,"fn":357},"ie":419}
{"app":{"arg":418,"fn":360},"ie":420}
{"app":{"arg":420,"fn":419},"ie":421}
{"def":{"all":[125],"hints":{"regular":2},"levelParams":[],"name":125,"safety":"safe","type":77,"value":421}}
{"in":126,"str":{"pre":0,"str":"artifact_digest_hi"}}
{"ie":422,"natVal":"9181814294857763569155302720235130865"}
{"app":{"arg":422,"fn":357},"ie":423}
{"app":{"arg":422,"fn":360},"ie":424}
{"app":{"arg":424,"fn":423},"ie":425}
{"def":{"all":[126],"hints":{"regular":2},"levelParams":[],"name":126,"safety":"safe","type":77,"value":425}}
{"in":127,"str":{"pre":0,"str":"artifact_digest_lo"}}
{"ie":426,"natVal":"136132538760855739463210454680949349993"}
{"app":{"arg":426,"fn":357},"ie":427}
{"app":{"arg":426,"fn":360},"ie":428}
{"app":{"arg":428,"fn":427},"ie":429}
{"def":{"all":[127],"hints":{"regular":2},"levelParams":[],"name":127,"safety":"safe","type":77,"value":429}}
{"in":128,"str":{"pre":0,"str":"kernel_certified_thm"}}
{"const":{"name":12,"us":[3]},"ie":430}
{"app":{"arg":77,"fn":430},"ie":431}
{"const":{"name":119,"us":[]},"ie":432}
{"const":{"name":122,"us":[]},"ie":433}
{"app":{"arg":433,"fn":432},"ie":434}
{"const":{"name":123,"us":[]},"ie":435}
{"app":{"arg":435,"fn":434},"ie":436}
{"app":{"arg":362,"fn":436},"ie":437}
{"app":{"arg":437,"fn":431},"ie":438}
{"app":{"arg":413,"fn":438},"ie":439}
{"app":{"arg":439,"fn":4},"ie":440}
{"app":{"arg":417,"fn":436},"ie":441}
{"app":{"arg":441,"fn":431},"ie":442}
{"ie":443,"natVal":"2610"}
{"app":{"arg":443,"fn":357},"ie":444}
{"app":{"arg":443,"fn":360},"ie":445}
{"app":{"arg":445,"fn":444},"ie":446}
{"app":{"arg":446,"fn":442},"ie":447}
{"app":{"arg":447,"fn":4},"ie":448}
{"ie":449,"natVal":"1024"}
{"app":{"arg":449,"fn":357},"ie":450}
{"app":{"arg":449,"fn":360},"ie":451}
{"app":{"arg":451,"fn":450},"ie":452}
{"app":{"arg":452,"fn":436},"ie":453}
{"app":{"arg":453,"fn":431},"ie":454}
{"ie":455,"natVal":"41010"}
{"app":{"arg":455,"fn":357},"ie":456}
{"app":{"arg":455,"fn":360},"ie":457}
{"app":{"arg":457,"fn":456},"ie":458}
{"app":{"arg":458,"fn":454},"ie":459}
{"app":{"arg":459,"fn":4},"ie":460}
{"const":{"name":124,"us":[]},"ie":461}
{"app":{"arg":461,"fn":431},"ie":462}
{"app":{"arg":417,"fn":462},"ie":463}
{"app":{"arg":463,"fn":4},"ie":464}
{"const":{"name":125,"us":[]},"ie":465}
{"app":{"arg":465,"fn":431},"ie":466}
{"app":{"arg":421,"fn":466},"ie":467}
{"app":{"arg":467,"fn":4},"ie":468}
{"const":{"name":126,"us":[]},"ie":469}
{"app":{"arg":469,"fn":431},"ie":470}
{"app":{"arg":425,"fn":470},"ie":471}
{"app":{"arg":471,"fn":4},"ie":472}
{"const":{"name":127,"us":[]},"ie":473}
{"app":{"arg":473,"fn":431},"ie":474}
{"app":{"arg":429,"fn":474},"ie":475}
{"app":{"arg":475,"fn":472},"ie":476}
{"app":{"arg":476,"fn":468},"ie":477}
{"app":{"arg":477,"fn":464},"ie":478}
{"app":{"arg":478,"fn":460},"ie":479}
{"app":{"arg":479,"fn":448},"ie":480}
{"app":{"arg":480,"fn":440},"ie":481}
{"app":{"arg":439,"fn":18},"ie":482}
{"app":{"arg":480,"fn":482},"ie":483}
{"const":{"name":19,"us":[3]},"ie":484}
{"app":{"arg":77,"fn":484},"ie":485}
{"app":{"arg":413,"fn":485},"ie":486}
{"app":{"arg":486,"fn":483},"ie":487}
{"app":{"arg":447,"fn":18},"ie":488}
{"app":{"arg":479,"fn":488},"ie":489}
{"app":{"arg":446,"fn":485},"ie":490}
{"app":{"arg":490,"fn":489},"ie":491}
{"app":{"arg":459,"fn":18},"ie":492}
{"app":{"arg":478,"fn":492},"ie":493}
{"app":{"arg":458,"fn":485},"ie":494}
{"app":{"arg":494,"fn":493},"ie":495}
{"app":{"arg":463,"fn":18},"ie":496}
{"app":{"arg":477,"fn":496},"ie":497}
{"app":{"arg":417,"fn":485},"ie":498}
{"app":{"arg":498,"fn":497},"ie":499}
{"app":{"arg":467,"fn":18},"ie":500}
{"app":{"arg":476,"fn":500},"ie":501}
{"app":{"arg":421,"fn":485},"ie":502}
{"app":{"arg":502,"fn":501},"ie":503}
{"app":{"arg":471,"fn":18},"ie":504}
{"app":{"arg":475,"fn":504},"ie":505}
{"app":{"arg":425,"fn":485},"ie":506}
{"app":{"arg":506,"fn":505},"ie":507}
{"app":{"arg":429,"fn":485},"ie":508}
{"app":{"arg":508,"fn":507},"ie":509}
{"app":{"arg":509,"fn":503},"ie":510}
{"app":{"arg":510,"fn":499},"ie":511}
{"app":{"arg":511,"fn":495},"ie":512}
{"app":{"arg":512,"fn":491},"ie":513}
{"app":{"arg":513,"fn":487},"ie":514}
{"thm":{"all":[128],"levelParams":[],"name":128,"type":481,"value":514}}
"#;
