#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Consumer-Owned `@pre`/`@post`/`@inv` VC +
//! `NobleNativeRefine` + `NobleRegionBridge` Option B Certification Pipeline
//! (`noble-verify-core::vcgen_refine_pipeline`).
//!
//! Enforces strict zero-hand-proof consumer authority from annotated `.nssa` source
//! through untrusted compiler hints and `#![no_std]` CIC kernel verification
//! (`option_b_dag` + `lean_kernel_nostd::NoStdLeanKernel`) to a sealed
//! [`CertifiedNativeRefineReceipt`] carrying a private-constructor [`AdmissionCapability`]:
//! - [`AnnotatedNssaSpec`] parses `@pre`/`@post`/`@inv` directives directly from `.nssa`
//!   source, extracts 4-layer content-addressed identities (`spec_id`, `contract_id`,
//!   `abi_id`), and constructs a checked linear [`ProvenBound`] (`A * S + B` in
//!   [`ResourceUnit::InclusiveNativeInstructions`], rejecting `u64::MAX` / overflow).
//! - [`UntrustedLocationHints`] parses untrusted compiler hints (`fragment_offsets`,
//!   `spill_frame_bytes`, `callee_saved_mask`) strictly as advisory data — NEVER trusted
//!   as authority for the source program or theorem statement.
//! - [`ConsumerNativeRefineStatement`] validates fragment coverage against loader-view
//!   executable bytes, computes `certified_bound_blake3` under
//!   [`CERTIFIED_BOUND_COMMITMENT_DOMAIN`], renders the consumer-owned Lean 4.35
//!   statement anchored to `NobleNssaVcGen` + `NobleNativeRefine` + `NobleRegionBridge`,
//!   and constructs the exact [`NoStdOptionBBinding`].
//! - [`verify_native_refine_export_nostd`] verifies an untrusted `leanexport` NDJSON
//!   proof in `#![no_std]` via [`NoStdLeanKernel`], enforces `certified_bound_blake3`,
//!   and mints a private-constructor [`CertifiedNativeRefineReceipt`] (`AdmissionCapability`).

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

use crate::evidence::{
    AdapterSoundnessMeta, AdmissionCapability, AdmittedTargetModel, BridgeTransferredProperty,
    BridgedSourceModel, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    ConsumerAuthorityToken, EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities,
    ExecutionModel, ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence,
    ResourceObserverKind, SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
    TrustedBridgeRule,
};
use crate::lean_kernel_nostd::KernelCheckLimits;
use crate::option_b_dag::{
    decode_hex32_strict, ByteListLayout, ExportDag, ExportExpr, ExportLit, NoStdOptionBBinding,
    OptionBNoStdExpectedDef, OptionBNoStdExpectedDefValue, OptionBNoStdExprAst,
    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
    E_NOSTD_OPTB_DEF_VALUE_MISMATCH, E_NOSTD_OPTB_FORBIDDEN_AXIOM, E_NOSTD_OPTB_PARSE_INVALID,
    E_NOSTD_OPTB_STMT_MISMATCH, E_NOSTD_OPTB_THEOREM_MISSING, E_NOSTD_OPTB_UNBOUND_CONST,
};
use crate::pilot_binding::{
    HintFragment, ValidatedImageBinding, E_IMAGE_EXTRA_EXEC_BYTES, E_IMAGE_FRAGMENT_DISPLACED,
    E_IMAGE_FRAGMENT_DUPLICATE, E_IMAGE_INVALID_JUMP_TARGET, E_IMAGE_LOADER_BYTES_MISMATCH,
    E_IMAGE_UNDECODABLE_GAP, E_IMAGE_UNDECODABLE_INSTRUCTION, E_IMAGE_UNDECLARED_BRANCH_TARGET,
};
use crate::ports::{CheckedExportReceipt, NoStdLeanKernel, ProofKernelError, ProofKernelPort};
use crate::pqc_lms::{decode_hex, encode_hex};
use crate::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, InputParamRange, ProvenBound, ResourceEvidence,
    ResourceUnit,
};
use crate::witness_envelope::mini_json::{parse_strict_json, JsonValue};

/// Domain separator for canonical `ProvenBound` commitment stored inside receipts
/// (bit-exact with `crates/noble-pcc/src/release/receipt.rs::CERTIFIED_BOUND_COMMITMENT_DOMAIN`).
pub const CERTIFIED_BOUND_COMMITMENT_DOMAIN: &str = "noble-certified-bound-commitment/v1";

/// 4-layer content-addressed identity domains.
pub const VCGEN_SPEC_ID_DOMAIN: &str = "noble-spec/v1";
pub const VCGEN_CONTRACT_ID_DOMAIN: &str = "noble-contract/v1";
pub const VCGEN_ABI_ID_DOMAIN: &str = "noble-abi/v1";
pub const VCGEN_CLAIM_ID_DOMAIN: &str = "noble-native-refine-claim/v1";
pub const VCGEN_STMT_DIGEST_DOMAIN: &str = "noble-native-refine-vcgen-stmt/v1";
pub const VCGEN_RECEIPT_DIGEST_DOMAIN: &str = "noble-native-refine-vcgen-receipt/v1";

/// Canonical Lean semantic anchor identifiers.
pub const VCGEN_REFINE_MODULE: &str = "NobleNssaVcGen";
pub const VCGEN_REFINE_THEOREM_REF: &str = "NobleNssaVcGen.vcGen_to_bridge_spec_verified";
pub const VCGEN_BRIDGE_MODULE: &str = "NobleRegionBridge";
pub const VCGEN_BRIDGE_THEOREM_REF: &str = "NobleRegionBridge.bridge_transfer";
pub const VCGEN_OBLIGATION_CONST: &str = "NobleNativeRefineVcObligation";

/// Consumer-owned Option B C1 value-binding declaration names.
pub const VCGEN_DEF_SPEC_ID: &str = "noble_optb_spec_id";
pub const VCGEN_DEF_CONTRACT_ID: &str = "noble_optb_contract_id";
pub const VCGEN_DEF_ABI_ID: &str = "noble_optb_abi_id";
pub const VCGEN_DEF_POST_BLAKE3: &str = "noble_optb_post_blake3";
pub const VCGEN_DEF_INV_BLAKE3: &str = "noble_optb_inv_blake3";
pub const VCGEN_DEF_LOOP_MEASURE_BLAKE3: &str = "noble_optb_loop_measure_blake3";
pub const VCGEN_DEF_BOUND_A: &str = "noble_optb_bound_a";
pub const VCGEN_DEF_BOUND_B: &str = "noble_optb_bound_b";
pub const VCGEN_DEF_CERTIFIED_BOUND_BLAKE3: &str = "noble_optb_certified_bound_blake3";
pub const VCGEN_DEF_ARTIFACT_BYTES: &str = "noble_optb_artifact_bytes";
pub const VCGEN_DEF_SOURCE_PROG: &str = "noble_optb_source_prog";
pub const VCGEN_DEF_POST_SPEC: &str = "noble_optb_post_spec";

/// Domain separators for bounded-loop termination measures and VC obligation bundles.
pub const VCGEN_LOOP_MEASURE_DOMAIN: &str = "noble-nssa-loop-measures/v1";
pub const VCGEN_VC_BUNDLE_DOMAIN: &str = "noble-nssa-vc-bundle/v1";

/// Honest stage labels separating static preflight (`execution_admitted: false`) from
/// full `#![no_std]` CIC kernel VC discharge (`execution_admitted: true`).
pub const VCGEN_STAGE_STATIC_PREFLIGHT_ONLY: &str = "static_preflight_only";
pub const VCGEN_STAGE_KERNEL_CHECKED_VC_DISCHARGE: &str = "kernel_checked_vc_discharge";

/// Conservative `#![no_std]` CIC kernel limits sized for real `NobleNssaVcGen` +
/// `NobleNativeRefine` + `NobleRegionBridge` exports (~4,062 transitive Lean 4.35 decls).
pub const VCGEN_REFINE_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 100_000_000,
    max_depth: 512,
    max_expr_nodes: 10_000_000,
    max_decls: 50_000,
};

/// System V AMD64 callee-saved register bitmask (`rbx, rbp, r12, r13, r14, r15`).
pub const CALLEE_SAVED_RBX_BIT: u16 = 1 << 0;
pub const CALLEE_SAVED_RBP_BIT: u16 = 1 << 1;
pub const CALLEE_SAVED_R12_BIT: u16 = 1 << 2;
pub const CALLEE_SAVED_R13_BIT: u16 = 1 << 3;
pub const CALLEE_SAVED_R14_BIT: u16 = 1 << 4;
pub const CALLEE_SAVED_R15_BIT: u16 = 1 << 5;
pub const CALLEE_SAVED_VALID_MASK: u16 = 0x003f;

/// Upper caps to prevent unbounded allocations in `#![no_std]`.
pub const MAX_VCGEN_ANNOTATIONS: usize = 64;
pub const MAX_VCGEN_FRAGMENTS: usize = 2048;

/// Canonical Lean 4.35 preamble defining [`NobleNativeRefineVcObligation`] anchored directly
/// to the real Merkle-pinned `NobleNssaVcGen`, `NobleNative.Refine`, `NobleRegionMachine`,
/// and `NobleRegionBridge` semantics (ZERO vacuous `Bool`/`Prop` existential witnesses).
pub const VCGEN_OBLIGATION_PREAMBLE_LEAN: &str = "\
import NobleNssaVcGen\n\
\n\
def NobleNativeRefineVcObligation\n\
    (sourceProg : NobleBoundedBreakSem.SWBreakProg)\n\
    (postSpec : X86_64RegAllocSem.RegFile → Nat → X86_64ScalarSuperoptSem.W → NobleNssaVcGen.StatePred)\n\
    (boundA boundB : Nat)\n\
    (artifactBytes : List UInt8) : Prop :=\n\
  ∃ (L : NobleNative.Layout)\n\
    (H : NobleNative.Refine.Hints)\n\
    (annProg : X86_64RegAllocSem.RegFile → Nat → NobleNssaVcGen.AnnProg)\n\
    (fuel : Nat)\n\
    (depthOf : Nat → Nat),\n\
    NobleNative.imageBytes L.image = artifactBytes ∧\n\
    (∀ regs roSize, (annProg regs roSize).erase = sourceProg) ∧\n\
    NobleNative.Refine.validateBound L artifactBytes H sourceProg fuel = true ∧\n\
    (NobleNative.layoutConstants L).insnPerSeg = boundA ∧\n\
    (NobleNative.layoutConstants L).insnOverhead = boundB ∧\n\
    NobleRegionBridge.BridgeProgramClass L artifactBytes depthOf ∧\n\
    (∀ (regs : X86_64RegAllocSem.RegFile) (stk : NobleMemSem.Mem)\n\
       (ro : Array UInt8) (out0 : NobleNative.Buf),\n\
      let a : NobleNative.Call :=\n\
        ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],\n\
          ro.map some ++ out0⟩\n\
      NobleNative.valid L a = true →\n\
      (regs .rdx).toNat ≤ out0.size →\n\
      NobleNssaVcGen.AllVCs\n\
        (NobleNssaVcGen.vcGen a (annProg regs ro.size)\n\
          (fun e mw g =>\n\
            e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧\n\
            mw = ⟨NobleNative.Refine.memOf a⟩ ∧\n\
            g = ⟨fun _ => false, true⟩)\n\
          (postSpec regs ro.size))) ∧\n\
    (∃ (regs : X86_64RegAllocSem.RegFile) (stk : NobleMemSem.Mem)\n\
       (ro : Array UInt8) (out0 : NobleNative.Buf),\n\
      NobleNative.valid L\n\
        ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],\n\
          ro.map some ++ out0⟩ = true ∧\n\
      (regs .rdx).toNat ≤ out0.size ∧\n\
      0 < (regs .rdx).toNat)\n";

/// Compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle digests for the real
/// `NobleNativeRefineVcObligation` and its `NobleNssaVcGen`, `NobleNative.Refine`,
/// `NobleRegionMachine`, `NobleRegionBridge`, `NobleBoundedBreakSem`, and Lean 4.35 prelude anchors.
pub const PINNED_VCGEN_REFINE_BASE_DECLS: &[(&str, &str)] = &[
    (
        "NobleNativeRefineVcObligation",
        "55cc486bbc688003489d0ebfbe887f67265f4e9c16fbff5e09ffbc61d9240255",
    ),
    (
        "NobleNssaVcGen.vcGen",
        "46e97cb3b851db7af35c41072b054966db68580dc78e3e61daa24ccb656dc00b",
    ),
    (
        "NobleNssaVcGen.AllVCs",
        "8fe83b56bac78f57622b8260736b3843586866fc88882a38c078372decd91525",
    ),
    (
        "NobleNssaVcGen.AnnProg",
        "ee691a1cd647161a9ed7818a5725dcb28edaf4cd77cd3145b72cade7fc4f2afb",
    ),
    (
        "NobleNssaVcGen.AnnProg.erase",
        "dc7378ca17ed5e31999ececb959d9317bbaf12e0c9f84371ef625530c150da94",
    ),
    (
        "NobleNative.Refine.validateBound",
        "0b1229212fe3bae2dbb968e4be7082c9957c518827042261d6220544e3f7a4c5",
    ),
    (
        "NobleNative.imageBytes",
        "1ddaf7f8b6dc179ff32800e1a2c91af1f31a82301f39e35987518219f680866c",
    ),
    (
        "NobleNative.layoutConstants",
        "d17e11eef1410d0dccd293a433552f66233c65abd2579f0b297737591b92da93",
    ),
    (
        "NobleNative.valid",
        "bcecf7edebcd8aa91483c63aa16048bbc953336eae6559c369681aa6b8e3afc9",
    ),
    (
        "NobleNative.Refine.memOf",
        "d3b1704daf77c3d1129ab099e4b924f2867c36995e05a7e48ebc1d9e9e7d61e7",
    ),
    (
        "NobleRegionBridge.BridgeProgramClass",
        "1ca1793679796916203442f50b883dff7b4e2256891ffab548855e27ec6c211c",
    ),
    (
        "NobleBoundedBreakSem.SWBreakProg",
        "b75e7ce7698d40cf1e85353d1309e84d8af9581b0d036b0da81107b792483cea",
    ),
    (
        "NobleBoundedBreakSem.SWBreakStmt",
        "5eea7d535716128082e5018410f4924764ea853e4e8c3db222d54f1de8cc6e3f",
    ),
    (
        "X86_64CallLinkSem.initSlotEnv",
        "8c29714d635ef9330c67e304b32f87bf48e7fde01723d916ee24046ac890ca1b",
    ),
    (
        "X86_64CallLinkSem.ScalarBinOp",
        "1330f0458e49827a8615105b63a0ad9a3edc06cc942047a9d57a392db675e7b5",
    ),
    (
        "X86_64StoreWorldSem.World",
        "3e1a5089f756dca376b63219f2c588c2199c1326b21b6672fc27a0051a3554c2",
    ),
    (
        "X86_64StoreWorldSem.World.mem",
        "94cd20e26c0b53cc1bcab115d1215aaa71f8ef80dd2fb34a54cd5a5cb6cff122",
    ),
    (
        "X86_64StoreWorldSem.StoreWidth",
        "632b7a844470f77ad607245c771901434fbb642e87f969be4a690c8f65f7e9ff",
    ),
    (
        "X86_64StoreWorldSem.MemRegionClass",
        "bda841cafc7174cd067610f7ca12f41e682fdd67060ecf2d35cbf30b4fbc1b0b",
    ),
    (
        "X86_64RegAllocSem.RegFile",
        "ad0c4c5dff35fe5e80a1d75ffdbaba301f0dfe4da943a979b8d176a00c25a50a",
    ),
    (
        "X86_64RegAllocSem.Gpr",
        "dfb8694890cfc2d13530b9737ee099543230bf68c3a0a506a98ce6db914651ca",
    ),
    (
        "X86_64ScalarSuperoptSem.W",
        "db6195d3789842813d6ea8f3a75523d3813b930a5a9319e1fb20dbf02909c6e9",
    ),
    (
        "NobleNative.Refine.SEnv",
        "5d3033b4072d659b6d6ca849832fc5c0d425091bb778106d8f89301e0064c80c",
    ),
    (
        "NobleNative.Refine.Gh",
        "f667e108607d5a04b3d62370215efc93a9546bfdfc99918ca20ccd75f3a75165",
    ),
    (
        "NobleNative.Refine.Gh.init",
        "621126baf4b7502163083c09d6938c0488e619f73b1e0a6c61b7c5d503cf03fe",
    ),
    (
        "NobleMemSem.Mem",
        "274e7248c8fe09ce758c6878a88d820745536e69f269f58a373d00d0c2a66163",
    ),
    (
        "BitVec",
        "a03691d4099c4ae29bee85134f8843205a4490626e69d94c73e46d01db914b7e",
    ),
    (
        "BitVec.ofNat",
        "a8e99e0e7ea9f718e17b804f31aea92dc8d84faf07aaaac25ff3d560445d988c",
    ),
    (
        "BitVec.toNat",
        "5a41abb3d7ecd0c694ce157660ecfca1d62b4099b4df933b419e3e51a920a9e3",
    ),
    (
        "BitVec.add",
        "80911755ca7af49b88bcfd23996aeab82f37e25056e88547ab77ddf07becc104",
    ),
    (
        "BitVec.and",
        "db33ee09827f0ba865cc57f15171d180a3e8a16fa65a504bed4ca40ddcd24a86",
    ),
    (
        "Nat.lt",
        "c35eba996dc24a4be93c3429b5a009f62cb68795e0f414b56e9ad91d1bc0c610",
    ),
    (
        "Nat.le",
        "b622cb9addfb29bfb68e62d75c32a2340901b57d09f8771a5b3b96b6bdb49175",
    ),
    (
        "Nat.add",
        "50892bd369446be7ebf69b0bfa4f8cbcaba53f2cf0c912f54584387d2d50c5bd",
    ),
    (
        "Nat.toUInt8",
        "899220f4deed61b51cd07e8e5f33961efff5ee0b8d2fa91a08177d3a31262fcf",
    ),
    (
        "OfNat.ofNat",
        "e2a5b12a21a130fdca9d68c8a0b7812fa38cdda61bec6a8d52a2365f2376b2ce",
    ),
    (
        "instOfNatNat",
        "63c0868c131166e1ac69b6cd3d9fc5b14e8fb139248fc5889fc92beb909c7a0d",
    ),
    (
        "UInt8.instOfNat",
        "bc241a23002026e04227ff42a95895a6a83aecb8f735b42a8f2f53ad6226477b",
    ),
    (
        "UInt8",
        "d5161aac730a47748885b448695b49fcd903a4c25f9209aba8611cb0c5ef0c6b",
    ),
    (
        "Nat",
        "6d89b885a6ae3c9b7f6353f26ffa67f60bdba5a3cacd840d246ebfa42b61da57",
    ),
    (
        "List",
        "7e778d602d4bb1a5375460f43f4bd7f2c9ff08ad4069b6b11b3ad205ed1d83b8",
    ),
    (
        "List.cons",
        "e584e10dc2933054a696125708ada9569cfae7cf6b56de2be8ae873851e965c6",
    ),
    (
        "List.nil",
        "0a087ac32a07f858d36eab8c6444f6c343e2f3f1650cf2f9ba897b617efd7915",
    ),
    (
        "String",
        "ff939cd749f32c89e078bbc82d1a525f7556685763c8279a9ccfbf7406695ba6",
    ),
    (
        "Eq",
        "deb623c512e7634c9b19b33f6e3b037a9a4e624b15f997cc9c0ae489fb7ca3d2",
    ),
    (
        "And",
        "00d265a2f74ee472a25d850a39064ad05017dacc235ba094edd4e9005b47be3f",
    ),
    (
        "Bool",
        "a9f0859ca6d24eaac58c16eaa95e594127fa75eaa44a64ab24e66bf061da6630",
    ),
    (
        "propext",
        "058ed42bc1c2439945697caed0a1d80585771f64ffaf84e93b7e971ff334f97a",
    ),
    (
        "Classical.choice",
        "33f85606a192824cba6fbde975f0d53a9f4641e51331fe90d80fb2fd37b65b52",
    ),
    (
        "Quot.sound",
        "a61d69833baf16308cb4655d5ee1ab263ffe73bd63f850f5f329e7b940ddd651",
    ),
];

/// Returns the compiled-in pinned Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle map for
/// [`verify_native_refine_export_nostd`].
pub fn compiled_in_vcgen_pinned_base_decls() -> BTreeMap<String, [u8; 32]> {
    let mut out = BTreeMap::new();
    for &(name, hex) in PINNED_VCGEN_REFINE_BASE_DECLS {
        let digest = decode_hex32_strict(hex)
            .unwrap_or_else(|_| unreachable!("compiled-in 64-char hex pin must decode"));
        out.insert(name.to_string(), digest);
    }
    out
}

/// Denial code: source/spec/annotation identity or base-pin mismatch.
pub const E_VCGEN_SPEC_MISMATCH: &str = "E_VCGEN_SPEC_MISMATCH";
/// Denial code: `@post` / `@inv` verification condition unproved, missing, or kernel-rejected.
pub const E_VCGEN_POST_UNPROVED: &str = "E_VCGEN_POST_UNPROVED";
/// Denial code: bounded-loop `@inv` violates entry, preservation, or write-footprint consistency.
pub const E_VCGEN_INV_PRESERVATION_FAILED: &str = "E_VCGEN_INV_PRESERVATION_FAILED";
/// Denial code: bounded-loop `@decreases` termination measure is non-decreasing or invalid.
pub const E_VCGEN_MEASURE_NON_DECREASING: &str = "E_VCGEN_MEASURE_NON_DECREASING";
/// Denial code: linear instruction bound `(a, b)`, overflow, `u64::MAX`, or `certified_bound_blake3` mismatch.
pub const E_VCGEN_BOUND_MISMATCH: &str = "E_VCGEN_BOUND_MISMATCH";
/// Denial code: displaced/duplicate/invalid compiler location hint fragment or ABI spill/mask mismatch.
pub const E_VCGEN_HINT_DISPLACED: &str = "E_VCGEN_HINT_DISPLACED";
/// Denial code: 1-bit or multi-byte native code tamper or loader-view byte mismatch.
pub const E_VCGEN_TAMPERED_BYTES: &str = "E_VCGEN_TAMPERED_BYTES";

/// Fail-closed error returned across the `@pre`/`@post`/`@inv` VC + `NobleNativeRefine` pipeline.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VcGenRefineError {
    pub code: &'static str,
    pub message: String,
}

impl VcGenRefineError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for VcGenRefineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Compute the canonical `certified_bound_blake3` commitment digest under
/// [`CERTIFIED_BOUND_COMMITMENT_DOMAIN`], bit-exact with `noble-pcc::release::receipt`.
pub fn compute_certified_bound_commitment(
    claim_id: &[u8; 32],
    artifact_blake3: &[u8; 32],
    bound: &ProvenBound,
) -> [u8; 32] {
    let unit = bound.unit().as_str();
    let accounting_rule = bound.accounting_rule().as_str();
    let execution_model = bound.execution_model().label();
    let expr_json = bound.expr().to_canonical_json();
    let theorem_ref = bound.theorem_ref();
    let mut h = blake3::Hasher::new();
    h.update(CERTIFIED_BOUND_COMMITMENT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(claim_id);
    h.update(artifact_blake3);
    for field in [
        unit,
        accounting_rule,
        execution_model,
        expr_json.trim(),
        theorem_ref.trim(),
    ] {
        h.update(&(field.len() as u64).to_le_bytes());
        h.update(field.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

fn hash_str_list(domain: &str, items: &[String]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    h.update(&(items.len() as u64).to_le_bytes());
    for item in items {
        h.update(&(item.len() as u64).to_le_bytes());
        h.update(item.as_bytes());
        h.update(&[0u8]);
    }
    *h.finalize().as_bytes()
}

fn canonical_bridge_theorem_ref() -> TheoremRef {
    let digest = *blake3::hash(b"noble-region-bridge/v1\0NobleRegionBridge.bridge_transfer").as_bytes();
    TheoremRef::new(VCGEN_BRIDGE_MODULE, VCGEN_BRIDGE_THEOREM_REF, digest)
        .unwrap_or_else(|_| unreachable!("static non-empty bridge TheoremRef"))
}

/// Checked linear native-instruction bound `A * S + B` (private fields, ZERO `Deserialize`, ZERO `Default`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinearInsnBound {
    a: u64,
    b: u64,
    max_s: u64,
}

impl LinearInsnBound {
    /// Constructs a checked linear bound `a * S + b` over `0 <= S <= max_s`,
    /// rejecting `u64::MAX` placeholders, vacuous `0 * S + 0`, and checked-arithmetic overflow.
    pub fn new(a: u64, b: u64, max_s: u64) -> Result<Self, VcGenRefineError> {
        if a == u64::MAX || b == u64::MAX || max_s == u64::MAX {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                "linear instruction bound rejects u64::MAX placeholder sentinel",
            ));
        }
        if a == 0 && b == 0 {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                "linear instruction bound 0 * S + 0 is vacuous",
            ));
        }
        let prod = a.checked_mul(max_s).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("linear instruction bound overflow: {a} * {max_s} exceeds u64"),
            )
        })?;
        let total = prod.checked_add(b).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("linear instruction bound overflow: ({a} * {max_s}) + {b} exceeds u64"),
            )
        })?;
        if total == u64::MAX {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                "linear instruction bound evaluates to forbidden u64::MAX sentinel",
            ));
        }
        Ok(Self { a, b, max_s })
    }

    pub const fn a(&self) -> u64 {
        self.a
    }

    pub const fn b(&self) -> u64 {
        self.b
    }

    pub const fn max_s(&self) -> u64 {
        self.max_s
    }

    /// Evaluates `a * s + b` using checked `u64` arithmetic within `0..=max_s`.
    pub fn eval_at(&self, s: u64) -> Result<u64, VcGenRefineError> {
        if s > self.max_s {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("source measure S={s} exceeds declared domain max_s={}", self.max_s),
            ));
        }
        let prod = self.a.checked_mul(s).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("checked multiplication overflow in {} * {s}", self.a),
            )
        })?;
        prod.checked_add(self.b).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                format!("checked addition overflow in ({} * {s}) + {}", self.a, self.b),
            )
        })
    }

    /// Converts this checked linear bound into a validated [`ProvenBound`] in
    /// [`ResourceUnit::InclusiveNativeInstructions`].
    pub fn to_proven_bound(
        &self,
        execution_model: ExecutionModel,
        theorem_ref: &str,
    ) -> Result<ProvenBound, VcGenRefineError> {
        let mut params = BTreeMap::new();
        params.insert(
            "S".to_string(),
            InputParamRange {
                min: 0,
                max: Some(self.max_s),
            },
        );
        let domain = InputDomain::new("source_measure_S", params)
            .map_err(|e| VcGenRefineError::new(E_VCGEN_BOUND_MISMATCH, e.message))?;
        let expr = BoundExpr::Linear {
            coeff: self.a,
            var: "S".to_string(),
            offset: self.b,
        };
        let pb = ProvenBound::new(
            ResourceUnit::InclusiveNativeInstructions,
            domain,
            expr,
            execution_model,
            AccountingRule::InclusiveNativeInsnCount,
            theorem_ref,
        )
        .map_err(|e| VcGenRefineError::new(E_VCGEN_BOUND_MISMATCH, e.message))?;
        let mut check_env = BTreeMap::new();
        check_env.insert("S".to_string(), self.max_s);
        let _ = pb
            .eval_u64(&check_env)
            .map_err(|e| VcGenRefineError::new(E_VCGEN_BOUND_MISMATCH, e.message))?;
        Ok(pb)
    }
}

/// Parsed executable `NobleBoundedBreakSem.SWBreakStmt` AST node built directly from `.nssa`.
#[derive(Clone, Debug, PartialEq, Eq)]
enum SwBreakStmtAst {
    Nop,
    SetConst { dst: u64, imm: u64 },
    Copy { dst: u64, src: u64 },
    BinOp { op: &'static str, dst: u64, lhs: u64, rhs: u64 },
    Load { width: &'static str, dst: u64, base: u64, idx: u64 },
    Store { width: &'static str, base: u64, idx: u64, val: u64 },
    ForLoop { count: u64, iter: u64, body: Box<SwBreakStmtAst> },
    BreakIf { cond: u64 },
    Pair(Box<SwBreakStmtAst>, Box<SwBreakStmtAst>),
}

/// Parsed executable `NobleBoundedBreakSem.SWBreakProg` built directly from `.nssa`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct SwBreakProgAst {
    num_slots: u64,
    frame_bytes: u64,
    ret_slot: u64,
    body: SwBreakStmtAst,
}

/// Parsed scalar expression appearing in a consumer `@post` clause.
#[derive(Clone, Debug, PartialEq, Eq)]
enum PostValExprAst {
    ParamGpr(&'static str),
    Const64(u64),
    BitAndConst { gpr: &'static str, mask: u64 },
}

/// Parsed consumer `@post` clause compiled into exact Lean `Prop` + `OptionBNoStdExprAst`.
#[derive(Clone, Debug, PartialEq, Eq)]
enum PostClauseAst {
    RetEq(PostValExprAst),
    ForallMemU8Eq {
        buf_gpr: &'static str,
        len_gpr: &'static str,
        val: PostValExprAst,
    },
    WritesOnly {
        len_gpr: &'static str,
    },
}

fn nat_ofnat_ast(n: u64) -> OptionBNoStdExprAst {
    let s = format!("{n}");
    OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("OfNat.ofNat".to_string()),
        vec![
            OptionBNoStdExprAst::Const("Nat".to_string()),
            OptionBNoStdExprAst::NatVal(s.clone()),
            OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::Const("instOfNatNat".to_string()),
                OptionBNoStdExprAst::NatVal(s),
            ),
        ],
    )
}

fn bitvec64_ofnat_ast(n: u64) -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app_chain(
        OptionBNoStdExprAst::Const("BitVec.ofNat".to_string()),
        vec![nat_ofnat_ast(64), nat_ofnat_ast(n)],
    )
}

impl SwBreakStmtAst {
    fn render_lean(&self) -> String {
        match self {
            Self::Nop => "NobleBoundedBreakSem.SWBreakStmt.nop".to_string(),
            Self::SetConst { dst, imm } => format!(
                "(NobleBoundedBreakSem.SWBreakStmt.setConst {dst} (BitVec.ofNat 64 {imm}))"
            ),
            Self::Copy { dst, src } => {
                format!("(NobleBoundedBreakSem.SWBreakStmt.copy {dst} {src})")
            }
            Self::BinOp { op, dst, lhs, rhs } => format!(
                "(NobleBoundedBreakSem.SWBreakStmt.binOp X86_64CallLinkSem.ScalarBinOp.{op} {dst} {lhs} {rhs})"
            ),
            Self::Load {
                width,
                dst,
                base,
                idx,
            } => format!(
                "(NobleBoundedBreakSem.SWBreakStmt.load X86_64StoreWorldSem.MemRegionClass.ram X86_64CallLinkSem.LoadWidth.{width} {dst} {base} {idx})"
            ),
            Self::Store {
                width,
                base,
                idx,
                val,
            } => format!(
                "(NobleBoundedBreakSem.SWBreakStmt.store X86_64StoreWorldSem.MemRegionClass.ram X86_64StoreWorldSem.StoreWidth.{width} {base} {idx} {val})"
            ),
            Self::ForLoop { count, iter, body } => format!(
                "(NobleBoundedBreakSem.SWBreakStmt.forLoop {count} {iter} {})",
                body.render_lean()
            ),
            Self::BreakIf { cond } => {
                format!("(NobleBoundedBreakSem.SWBreakStmt.breakIf {cond})")
            }
            Self::Pair(a, b) => format!(
                "(NobleBoundedBreakSem.SWBreakStmt.pair {} {})",
                a.render_lean(),
                b.render_lean()
            ),
        }
    }

    fn to_expr_ast(&self) -> OptionBNoStdExprAst {
        match self {
            Self::Nop => OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.nop".to_string()),
            Self::SetConst { dst, imm } => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.setConst".to_string()),
                vec![nat_ofnat_ast(*dst), bitvec64_ofnat_ast(*imm)],
            ),
            Self::Copy { dst, src } => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.copy".to_string()),
                vec![nat_ofnat_ast(*dst), nat_ofnat_ast(*src)],
            ),
            Self::BinOp { op, dst, lhs, rhs } => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.binOp".to_string()),
                vec![
                    OptionBNoStdExprAst::Const(format!("X86_64CallLinkSem.ScalarBinOp.{op}")),
                    nat_ofnat_ast(*dst),
                    nat_ofnat_ast(*lhs),
                    nat_ofnat_ast(*rhs),
                ],
            ),
            Self::Load {
                width,
                dst,
                base,
                idx,
            } => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.load".to_string()),
                vec![
                    OptionBNoStdExprAst::Const("X86_64StoreWorldSem.MemRegionClass.ram".to_string()),
                    OptionBNoStdExprAst::Const(format!("X86_64CallLinkSem.LoadWidth.{width}")),
                    nat_ofnat_ast(*dst),
                    nat_ofnat_ast(*base),
                    nat_ofnat_ast(*idx),
                ],
            ),
            Self::Store {
                width,
                base,
                idx,
                val,
            } => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.store".to_string()),
                vec![
                    OptionBNoStdExprAst::Const("X86_64StoreWorldSem.MemRegionClass.ram".to_string()),
                    OptionBNoStdExprAst::Const(format!("X86_64StoreWorldSem.StoreWidth.{width}")),
                    nat_ofnat_ast(*base),
                    nat_ofnat_ast(*idx),
                    nat_ofnat_ast(*val),
                ],
            ),
            Self::ForLoop { count, iter, body } => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.forLoop".to_string()),
                vec![nat_ofnat_ast(*count), nat_ofnat_ast(*iter), body.to_expr_ast()],
            ),
            Self::BreakIf { cond } => OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.breakIf".to_string()),
                nat_ofnat_ast(*cond),
            ),
            Self::Pair(a, b) => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakStmt.pair".to_string()),
                vec![a.to_expr_ast(), b.to_expr_ast()],
            ),
        }
    }
}

impl SwBreakProgAst {
    fn render_lean(&self) -> String {
        format!(
            "NobleBoundedBreakSem.SWBreakProg.mk {} {} {} {}",
            self.num_slots,
            self.frame_bytes,
            self.ret_slot,
            self.body.render_lean()
        )
    }

    fn to_expr_ast(&self) -> OptionBNoStdExprAst {
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const("NobleBoundedBreakSem.SWBreakProg.mk".to_string()),
            vec![
                nat_ofnat_ast(self.num_slots),
                nat_ofnat_ast(self.frame_bytes),
                nat_ofnat_ast(self.ret_slot),
                self.body.to_expr_ast(),
            ],
        )
    }
}

impl PostValExprAst {
    fn render_lean(&self) -> String {
        match self {
            Self::ParamGpr(g) => format!("(regs X86_64RegAllocSem.Gpr.{g})"),
            Self::Const64(c) => format!("(BitVec.ofNat 64 {c})"),
            Self::BitAndConst { gpr, mask } => format!(
                "(BitVec.and (regs X86_64RegAllocSem.Gpr.{gpr}) (BitVec.ofNat 64 {mask}))"
            ),
        }
    }

    fn to_expr_ast(&self, regs_bvar: u64) -> OptionBNoStdExprAst {
        match self {
            Self::ParamGpr(g) => OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::BVar(regs_bvar),
                OptionBNoStdExprAst::Const(format!("X86_64RegAllocSem.Gpr.{g}")),
            ),
            Self::Const64(c) => bitvec64_ofnat_ast(*c),
            Self::BitAndConst { gpr, mask } => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("BitVec.and".to_string()),
                vec![
                    nat_ofnat_ast(64),
                    OptionBNoStdExprAst::app(
                        OptionBNoStdExprAst::BVar(regs_bvar),
                        OptionBNoStdExprAst::Const(format!("X86_64RegAllocSem.Gpr.{gpr}")),
                    ),
                    bitvec64_ofnat_ast(*mask),
                ],
            ),
        }
    }
}

impl PostClauseAst {
    fn render_lean(&self) -> String {
        match self {
            Self::RetEq(val) => format!("(Eq retVal {})", val.render_lean()),
            Self::ForallMemU8Eq {
                buf_gpr,
                len_gpr,
                val,
            } => format!(
                "(∀ i : Nat, Nat.lt i (BitVec.toNat (regs X86_64RegAllocSem.Gpr.{len_gpr})) → Eq (mw.mem (BitVec.add (regs X86_64RegAllocSem.Gpr.{buf_gpr}) (BitVec.ofNat 64 i))) (Nat.toUInt8 (BitVec.toNat {})))",
                val.render_lean()
            ),
            Self::WritesOnly { len_gpr } => format!(
                "(And (∀ i : Nat, Nat.lt i (BitVec.toNat (regs X86_64RegAllocSem.Gpr.{len_gpr})) → Eq (g.init (Nat.add roSize i)) Bool.true) (∀ i : Nat, Nat.le (BitVec.toNat (regs X86_64RegAllocSem.Gpr.{len_gpr})) i → Eq (g.init (Nat.add roSize i)) Bool.false))"
            ),
        }
    }

    fn to_expr_ast(&self) -> OptionBNoStdExprAst {
        // Outer 6 lambdas: regs=BV(5), roSize=BV(4), retVal=BV(3), env=BV(2), mw=BV(1), g=BV(0).
        match self {
            Self::RetEq(val) => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("Eq".to_string()),
                vec![
                    OptionBNoStdExprAst::Const("X86_64ScalarSuperoptSem.W".to_string()),
                    OptionBNoStdExprAst::BVar(3),
                    val.to_expr_ast(5),
                ],
            ),
            Self::ForallMemU8Eq {
                buf_gpr,
                len_gpr,
                val,
            } => {
                // Under `∀ i : Nat`, regs=BV(6), i=BV(0)
                let dom = OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("Nat.lt".to_string()),
                    vec![
                        OptionBNoStdExprAst::BVar(0),
                        OptionBNoStdExprAst::app_chain(
                            OptionBNoStdExprAst::Const("BitVec.toNat".to_string()),
                            vec![
                                nat_ofnat_ast(64),
                                OptionBNoStdExprAst::app(
                                    OptionBNoStdExprAst::BVar(6),
                                    OptionBNoStdExprAst::Const(format!(
                                        "X86_64RegAllocSem.Gpr.{len_gpr}"
                                    )),
                                ),
                            ],
                        ),
                    ],
                );
                // Under `∀ i : Nat, ∀ _ : dom`, regs=BV(7), mw=BV(3), i=BV(1)
                let addr = OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("BitVec.add".to_string()),
                    vec![
                        nat_ofnat_ast(64),
                        OptionBNoStdExprAst::app(
                            OptionBNoStdExprAst::BVar(7),
                            OptionBNoStdExprAst::Const(format!("X86_64RegAllocSem.Gpr.{buf_gpr}")),
                        ),
                        OptionBNoStdExprAst::app_chain(
                            OptionBNoStdExprAst::Const("BitVec.ofNat".to_string()),
                            vec![nat_ofnat_ast(64), OptionBNoStdExprAst::BVar(1)],
                        ),
                    ],
                );
                let lhs = OptionBNoStdExprAst::app(
                    OptionBNoStdExprAst::app(
                        OptionBNoStdExprAst::Const("X86_64StoreWorldSem.World.mem".to_string()),
                        OptionBNoStdExprAst::BVar(3),
                    ),
                    addr,
                );
                let rhs = OptionBNoStdExprAst::app(
                    OptionBNoStdExprAst::Const("Nat.toUInt8".to_string()),
                    OptionBNoStdExprAst::app_chain(
                        OptionBNoStdExprAst::Const("BitVec.toNat".to_string()),
                        vec![nat_ofnat_ast(64), val.to_expr_ast(7)],
                    ),
                );
                let body = OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("Eq".to_string()),
                    vec![OptionBNoStdExprAst::Const("UInt8".to_string()), lhs, rhs],
                );
                OptionBNoStdExprAst::ForallE {
                    ty: Box::new(OptionBNoStdExprAst::Const("Nat".to_string())),
                    body: Box::new(OptionBNoStdExprAst::ForallE {
                        ty: Box::new(dom),
                        body: Box::new(body),
                    }),
                }
            }
            Self::WritesOnly { len_gpr } => {
                let len_d1 = OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("BitVec.toNat".to_string()),
                    vec![
                        nat_ofnat_ast(64),
                        OptionBNoStdExprAst::app(
                            OptionBNoStdExprAst::BVar(6),
                            OptionBNoStdExprAst::Const(format!("X86_64RegAllocSem.Gpr.{len_gpr}")),
                        ),
                    ],
                );
                let dom_lt = OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("Nat.lt".to_string()),
                    vec![OptionBNoStdExprAst::BVar(0), len_d1.clone()],
                );
                let dom_le = OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("Nat.le".to_string()),
                    vec![len_d1, OptionBNoStdExprAst::BVar(0)],
                );
                // Under `∀ i : Nat, ∀ _ : dom`, roSize=BV(6), g=BV(2), i=BV(1)
                let g_init_at = OptionBNoStdExprAst::app(
                    OptionBNoStdExprAst::app(
                        OptionBNoStdExprAst::Const("NobleNative.Refine.Gh.init".to_string()),
                        OptionBNoStdExprAst::BVar(2),
                    ),
                    OptionBNoStdExprAst::app_chain(
                        OptionBNoStdExprAst::Const("Nat.add".to_string()),
                        vec![OptionBNoStdExprAst::BVar(6), OptionBNoStdExprAst::BVar(1)],
                    ),
                );
                let body_true = OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("Eq".to_string()),
                    vec![
                        OptionBNoStdExprAst::Const("Bool".to_string()),
                        g_init_at.clone(),
                        OptionBNoStdExprAst::Const("Bool.true".to_string()),
                    ],
                );
                let body_false = OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("Eq".to_string()),
                    vec![
                        OptionBNoStdExprAst::Const("Bool".to_string()),
                        g_init_at,
                        OptionBNoStdExprAst::Const("Bool.false".to_string()),
                    ],
                );
                let part1 = OptionBNoStdExprAst::ForallE {
                    ty: Box::new(OptionBNoStdExprAst::Const("Nat".to_string())),
                    body: Box::new(OptionBNoStdExprAst::ForallE {
                        ty: Box::new(dom_lt),
                        body: Box::new(body_true),
                    }),
                };
                let part2 = OptionBNoStdExprAst::ForallE {
                    ty: Box::new(OptionBNoStdExprAst::Const("Nat".to_string())),
                    body: Box::new(OptionBNoStdExprAst::ForallE {
                        ty: Box::new(dom_le),
                        body: Box::new(body_false),
                    }),
                };
                OptionBNoStdExprAst::app_chain(
                    OptionBNoStdExprAst::Const("And".to_string()),
                    vec![part1, part2],
                )
            }
        }
    }
}

fn render_post_spec_lean(clauses: &[PostClauseAst]) -> String {
    fn fold_lean(clauses: &[PostClauseAst]) -> String {
        match clauses {
            [] => "True".to_string(),
            [single] => single.render_lean(),
            [first, rest @ ..] => format!("(And {} {})", first.render_lean(), fold_lean(rest)),
        }
    }
    format!(
        "fun regs roSize retVal _ mw g => {}",
        fold_lean(clauses)
    )
}

fn build_post_spec_expr_ast(clauses: &[PostClauseAst]) -> OptionBNoStdExprAst {
    fn fold_ast(clauses: &[PostClauseAst]) -> OptionBNoStdExprAst {
        match clauses {
            [] => OptionBNoStdExprAst::Const("True".to_string()),
            [single] => single.to_expr_ast(),
            [first, rest @ ..] => OptionBNoStdExprAst::app_chain(
                OptionBNoStdExprAst::Const("And".to_string()),
                vec![first.to_expr_ast(), fold_ast(rest)],
            ),
        }
    }
    let body = fold_ast(clauses);
    OptionBNoStdExprAst::Lam {
        ty: Box::new(OptionBNoStdExprAst::Const("X86_64RegAllocSem.RegFile".to_string())),
        body: Box::new(OptionBNoStdExprAst::Lam {
            ty: Box::new(OptionBNoStdExprAst::Const("Nat".to_string())),
            body: Box::new(OptionBNoStdExprAst::Lam {
                ty: Box::new(OptionBNoStdExprAst::Const("X86_64ScalarSuperoptSem.W".to_string())),
                body: Box::new(OptionBNoStdExprAst::Lam {
                    ty: Box::new(OptionBNoStdExprAst::Const("NobleNative.Refine.SEnv".to_string())),
                    body: Box::new(OptionBNoStdExprAst::Lam {
                        ty: Box::new(OptionBNoStdExprAst::Const("X86_64StoreWorldSem.World".to_string())),
                        body: Box::new(OptionBNoStdExprAst::Lam {
                            ty: Box::new(OptionBNoStdExprAst::Const("NobleNative.Refine.Gh".to_string())),
                            body: Box::new(body),
                        }),
                    }),
                }),
            }),
        }),
    }
}

fn extract_param_ident(param_decl: &str) -> Result<String, VcGenRefineError> {
    for tok in param_decl.split_whitespace() {
        let trimmed = tok.trim_end_matches(':');
        if trimmed.starts_with('%') && trimmed.len() > 1 {
            return Ok(trimmed.to_string());
        }
    }
    Err(VcGenRefineError::new(
        E_VCGEN_SPEC_MISMATCH,
        format!("fn parameter `{param_decl}` missing `%name` identifier"),
    ))
}

fn param_index_to_gpr(idx: usize) -> Result<&'static str, VcGenRefineError> {
    match idx {
        0 => Ok("rdi"),
        1 => Ok("rsi"),
        2 => Ok("rdx"),
        3 => Ok("rcx"),
        other => Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("parameter index {other} exceeds 4-argument System V NSSA register ABI"),
        )),
    }
}

fn parse_post_val_expr(
    raw: &str,
    param_gprs: &BTreeMap<String, &'static str>,
) -> Result<PostValExprAst, VcGenRefineError> {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        if let Some((lhs, rhs)) = inner.split_once('&') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            let gpr = *param_gprs.get(lhs).ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_POST_UNPROVED,
                    format!("unknown parameter `{lhs}` in `@post` bitwise-and expression `{raw}`"),
                )
            })?;
            let mask = rhs.parse::<u64>().map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_POST_UNPROVED,
                    format!("invalid integer mask `{rhs}` in `@post` expression `{raw}`"),
                )
            })?;
            return Ok(PostValExprAst::BitAndConst { gpr, mask });
        }
    }
    if let Some(&gpr) = param_gprs.get(trimmed) {
        return Ok(PostValExprAst::ParamGpr(gpr));
    }
    if let Ok(c) = trimmed.parse::<u64>() {
        return Ok(PostValExprAst::Const64(c));
    }
    Err(VcGenRefineError::new(
        E_VCGEN_POST_UNPROVED,
        format!("unsupported value expression `{raw}` in `@post` clause"),
    ))
}

fn parse_post_clause(
    clause: &str,
    param_gprs: &BTreeMap<String, &'static str>,
) -> Result<PostClauseAst, VcGenRefineError> {
    let trimmed = clause.trim();
    if let Some(rhs) = trimmed.strip_prefix("ret ==") {
        let val = parse_post_val_expr(rhs.trim(), param_gprs)?;
        return Ok(PostClauseAst::RetEq(val));
    }
    if let Some(rest) = trimmed.strip_prefix("forall ") {
        // Expected: `forall %j in 0..%len: mem.u8[%out + %j] == <expr>`
        let Some((header, body)) = rest.split_once(':') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("malformed `forall` `@post` clause `{clause}`"),
            ));
        };
        let Some((iter_part, range_part)) = header.split_once(" in ") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("`forall` `@post` clause missing `in` range: `{clause}`"),
            ));
        };
        let iter_var = iter_part.trim();
        let Some(len_ident) = range_part.trim().strip_prefix("0..") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("`forall` `@post` range must start at `0..`: `{clause}`"),
            ));
        };
        let len_gpr = *param_gprs.get(len_ident.trim()).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("unknown length parameter `{len_ident}` in `@post` clause `{clause}`"),
            )
        })?;
        let Some((lhs_mem, rhs_val)) = body.split_once("==") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("`forall` `@post` body missing `==`: `{clause}`"),
            ));
        };
        let lhs_mem = lhs_mem.trim();
        let inner = lhs_mem
            .strip_prefix("mem.u8[")
            .and_then(|s| s.strip_suffix(']'))
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_POST_UNPROVED,
                    format!("unsupported memory predicate `{lhs_mem}` in `@post` clause `{clause}`"),
                )
            })?;
        let Some((buf_ident, idx_ident)) = inner.split_once('+') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("`mem.u8[...]` address must have form `%buf + %j`: `{clause}`"),
            ));
        };
        if idx_ident.trim() != iter_var {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("`mem.u8[...]` index `{}` disagrees with quantifier `{iter_var}`", idx_ident.trim()),
            ));
        }
        let buf_gpr = *param_gprs.get(buf_ident.trim()).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("unknown buffer parameter `{}` in `@post` clause `{clause}`", buf_ident.trim()),
            )
        })?;
        let val = parse_post_val_expr(rhs_val.trim(), param_gprs)?;
        return Ok(PostClauseAst::ForallMemU8Eq {
            buf_gpr,
            len_gpr,
            val,
        });
    }
    if let Some(rest) = trimmed.strip_prefix("writes_only ") {
        // Expected: `writes_only %out[0..%len)` where `%out` is the 2nd SysV parameter (`rsi`),
        // matching the hardcoded 2-buffer calling convention of `VCGEN_OBLIGATION_PREAMBLE_LEAN`.
        let Some((buf_ident, range_raw)) = rest.trim().split_once('[') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("malformed `writes_only` `@post` clause `{clause}`"),
            ));
        };
        let buf_key = buf_ident.trim();
        match param_gprs.get(buf_key).copied() {
            Some("rsi") => {}
            Some(other_gpr) => {
                return Err(VcGenRefineError::new(
                    E_VCGEN_POST_UNPROVED,
                    format!(
                        "`writes_only` buffer parameter `{buf_key}` maps to `{other_gpr}`, but `VCGEN_OBLIGATION_PREAMBLE_LEAN` binds writable buffer strictly to `rsi`"
                    ),
                ));
            }
            None => {
                return Err(VcGenRefineError::new(
                    E_VCGEN_POST_UNPROVED,
                    format!("unknown buffer parameter `{buf_key}` in `writes_only` `@post` clause"),
                ));
            }
        }
        let range_inner = range_raw.strip_suffix(')').ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("`writes_only` range must end with `)`: `{clause}`"),
            )
        })?;
        let len_ident = range_inner.strip_prefix("0..").ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("`writes_only` range must start with `0..`: `{clause}`"),
            )
        })?;
        let len_gpr = *param_gprs.get(len_ident.trim()).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("unknown length parameter `{len_ident}` in `writes_only` `@post` clause"),
            )
        })?;
        return Ok(PostClauseAst::WritesOnly { len_gpr });
    }
    Err(VcGenRefineError::new(
        E_VCGEN_POST_UNPROVED,
        format!("unsupported `@post` clause `{clause}` (consumer refuses to ignore unparsed `@post`)"),
    ))
}

fn parse_nssa_binop_name(op: &str) -> Option<&'static str> {
    match op {
        "i64.add" => Some("add"),
        "i64.sub" => Some("sub"),
        "i64.mul" => Some("mul"),
        "i64.and" => Some("band"),
        "i64.or" => Some("bor"),
        "i64.xor" => Some("bxor"),
        "i64.shl" => Some("shl"),
        "i64.shr" => Some("shr"),
        "i64.eq" => Some("eq"),
        "i64.ne" => Some("ne"),
        "i64.ult" => Some("ult"),
        "i64.ule" => Some("ule"),
        "i64.slt" => Some("slt"),
        "i64.sle" => Some("sle"),
        _ => None,
    }
}

fn fold_stmt_list(stmts: Vec<SwBreakStmtAst>) -> SwBreakStmtAst {
    let mut iter = stmts.into_iter().rev();
    let Some(mut acc) = iter.next() else {
        return SwBreakStmtAst::Nop;
    };
    for s in iter {
        acc = SwBreakStmtAst::Pair(Box::new(s), Box::new(acc));
    }
    acc
}

const MAX_SW_BREAK_DEPTH: usize = 32;

fn parse_sw_break_block(
    lines: &[String],
    pos: &mut usize,
    slots: &mut BTreeMap<String, u64>,
    next_slot: &mut u64,
    ret_slot: &mut Option<u64>,
    is_top_level: bool,
    depth: usize,
) -> Result<SwBreakStmtAst, VcGenRefineError> {
    if depth > MAX_SW_BREAK_DEPTH {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("NSSA block nesting depth exceeds maximum {MAX_SW_BREAK_DEPTH}"),
        ));
    }
    let mut stmts: Vec<SwBreakStmtAst> = Vec::new();
    let alloc_slot = |name: &str, slots: &mut BTreeMap<String, u64>, next_slot: &mut u64| -> Result<u64, VcGenRefineError> {
        if let Some(&existing) = slots.get(name) {
            return Ok(existing);
        }
        let id = *next_slot;
        *next_slot = next_slot.checked_add(1).ok_or_else(|| {
            VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "NSSA slot count overflow")
        })?;
        slots.insert(name.to_string(), id);
        Ok(id)
    };
    let lookup_slot = |name: &str, slots: &BTreeMap<String, u64>| -> Result<u64, VcGenRefineError> {
        slots.get(name).copied().ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("reference to undefined NSSA slot `{name}`"),
            )
        })
    };

    while *pos < lines.len() {
        let line = lines[*pos].trim();
        *pos = pos.saturating_add(1);
        if line == "}" {
            return Ok(fold_stmt_list(stmts));
        }
        if let Some(rest) = line.strip_prefix("ret ") {
            if !is_top_level {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    "`ret` is only permitted at top-level function end",
                ));
            }
            if ret_slot.is_some() {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    "duplicate `ret` in NSSA body",
                ));
            }
            let r = lookup_slot(rest.trim(), slots)?;
            *ret_slot = Some(r);
            continue;
        }
        if ret_slot.is_some() {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("unreachable statement `{line}` after `ret`"),
            ));
        }
        if let Some(rest) = line.strip_prefix("for ") {
            // `for %i in 0..%len {`
            let header = rest.strip_suffix('{').ok_or_else(|| {
                VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, format!("malformed `for` header `{line}`"))
            })?;
            let Some((iter_raw, range_raw)) = header.split_once(" in ") else {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("`for` header missing `in`: `{line}`"),
                ));
            };
            let iter_name = iter_raw.trim();
            let count_name = range_raw.trim().strip_prefix("0..").ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("`for` range must start with `0..`: `{line}`"),
                )
            })?;
            let count = lookup_slot(count_name.trim(), slots)?;
            let iter = alloc_slot(iter_name, slots, next_slot)?;
            let body = parse_sw_break_block(
                lines,
                pos,
                slots,
                next_slot,
                ret_slot,
                false,
                depth.saturating_add(1),
            )?;
            stmts.push(SwBreakStmtAst::ForLoop {
                count,
                iter,
                body: Box::new(body),
            });
            continue;
        }
        if let Some(rest) = line.strip_prefix("break_if ") {
            let cond = lookup_slot(rest.trim(), slots)?;
            stmts.push(SwBreakStmtAst::BreakIf { cond });
            continue;
        }
        if let Some(rest) = line.strip_prefix("buf.store.") {
            // `buf.store.u8 %out, %i, %byte`
            let Some((width_raw, operands)) = rest.split_once(' ') else {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("malformed `buf.store` `{line}`"),
                ));
            };
            let width = match width_raw.trim() {
                "u8" => "u8",
                "u16" => "u16",
                "u32" => "u32",
                "u64" => "u64",
                other => {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("unsupported store width `{other}` in `{line}`"),
                    ));
                }
            };
            let ops: Vec<&str> = operands.split(',').map(str::trim).collect();
            if ops.len() != 3 {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("`buf.store.{width}` requires 3 operands: `{line}`"),
                ));
            }
            let base = lookup_slot(ops[0], slots)?;
            let idx = lookup_slot(ops[1], slots)?;
            let val = lookup_slot(ops[2], slots)?;
            stmts.push(SwBreakStmtAst::Store {
                width,
                base,
                idx,
                val,
            });
            continue;
        }
        if let Some((lhs_raw, rhs_raw)) = line.split_once('=') {
            let dst_name = lhs_raw.trim();
            if !dst_name.starts_with('%') {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("assignment LHS `{dst_name}` must start with `%`"),
                ));
            }
            let rhs = rhs_raw.trim();
            if let Some(imm_raw) = rhs.strip_prefix("const ") {
                let imm_str = imm_raw.trim();
                let imm = if let Some(hex) = imm_str.strip_prefix("0x") {
                    u64::from_str_radix(hex, 16)
                } else {
                    imm_str.parse::<u64>()
                }
                .map_err(|_| {
                    VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("invalid `const` immediate `{imm_str}`"),
                    )
                })?;
                let dst = alloc_slot(dst_name, slots, next_slot)?;
                stmts.push(SwBreakStmtAst::SetConst { dst, imm });
                continue;
            }
            if let Some(load_rest) = rhs.strip_prefix("buf.load.") {
                let Some((width_raw, operands)) = load_rest.split_once(' ') else {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("malformed `buf.load` `{line}`"),
                    ));
                };
                let width = match width_raw.trim() {
                    "u8" => "u8",
                    "u16" => "u16",
                    "u32" => "u32",
                    "u64" => "u64",
                    other => {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!("unsupported load width `{other}` in `{line}`"),
                        ));
                    }
                };
                let ops: Vec<&str> = operands.split(',').map(str::trim).collect();
                if ops.len() != 2 {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("`buf.load.{width}` requires 2 operands: `{line}`"),
                    ));
                }
                let base = lookup_slot(ops[0], slots)?;
                let idx = lookup_slot(ops[1], slots)?;
                let dst = alloc_slot(dst_name, slots, next_slot)?;
                stmts.push(SwBreakStmtAst::Load {
                    width,
                    dst,
                    base,
                    idx,
                });
                continue;
            }
            if let Some((op_raw, operands)) = rhs.split_once(' ') {
                if let Some(op) = parse_nssa_binop_name(op_raw.trim()) {
                    let ops: Vec<&str> = operands.split(',').map(str::trim).collect();
                    if ops.len() != 2 {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!("`{op_raw}` requires 2 operands: `{line}`"),
                        ));
                    }
                    let lhs = lookup_slot(ops[0], slots)?;
                    let rhs_s = lookup_slot(ops[1], slots)?;
                    let dst = alloc_slot(dst_name, slots, next_slot)?;
                    stmts.push(SwBreakStmtAst::BinOp {
                        op,
                        dst,
                        lhs,
                        rhs: rhs_s,
                    });
                    continue;
                }
            }
            if rhs.starts_with('%') {
                let src = lookup_slot(rhs, slots)?;
                let dst = alloc_slot(dst_name, slots, next_slot)?;
                stmts.push(SwBreakStmtAst::Copy { dst, src });
                continue;
            }
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("unsupported NSSA assignment RHS `{rhs}` in `{line}`"),
            ));
        }
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("unsupported NSSA body statement `{line}`"),
        ));
    }
    Err(VcGenRefineError::new(
        E_VCGEN_SPEC_MISMATCH,
        "unexpected EOF while parsing NSSA block (missing `}`)",
    ))
}

/// Parsed scalar expression appearing in a consumer `@inv` clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvValExprAst {
    Var(String),
    Const64(u64),
    BitAndConst { var: String, mask: u64 },
}

/// Parsed bounded-loop `@inv` clause (zero silent ignores).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InvClauseAst {
    IterBound {
        iter_var: String,
        bound: InvValExprAst,
    },
    ForallMemU8Eq {
        buf_var: String,
        iter_var: String,
        val: InvValExprAst,
    },
    WritesOnly {
        buf_var: String,
        iter_var: String,
    },
    Preserved {
        buf_var: String,
        bound_var: String,
    },
    SlotCmp {
        lhs_var: String,
        op: &'static str,
        rhs: InvValExprAst,
    },
}

/// Checked decreasing termination measure for a bounded `for %iter in 0..%count` loop.
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopTerminationMeasure {
    count_var: String,
    iter_var: String,
    explicit_annotation: bool,
    canonical_expr: String,
    step_decrease: u64,
    well_founded_nat: bool,
}

impl LoopTerminationMeasure {
    pub fn count_var(&self) -> &str {
        &self.count_var
    }
    pub fn iter_var(&self) -> &str {
        &self.iter_var
    }
    pub const fn explicit_annotation(&self) -> bool {
        self.explicit_annotation
    }
    pub fn canonical_expr(&self) -> &str {
        &self.canonical_expr
    }
    pub const fn step_decrease(&self) -> u64 {
        self.step_decrease
    }
    pub const fn well_founded_nat(&self) -> bool {
        self.well_founded_nat
    }
}

/// Closed enum enumerating the 4 generated VC obligation kinds per bounded loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VcObligationKind {
    LoopEntry,
    LoopPreservation,
    LoopTermination,
    LoopExit,
}

impl VcObligationKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LoopEntry => "loop_entry",
            Self::LoopPreservation => "loop_preservation",
            Self::LoopTermination => "loop_termination_decreases",
            Self::LoopExit => "loop_exit",
        }
    }
}

/// Single consumer-generated verification condition obligation for a bounded loop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GeneratedVcObligation {
    kind: VcObligationKind,
    loop_idx: usize,
    lean_obligation: String,
    digest_blake3: [u8; 32],
}

impl GeneratedVcObligation {
    pub const fn kind(&self) -> VcObligationKind {
        self.kind
    }
    pub const fn loop_idx(&self) -> usize {
        self.loop_idx
    }
    pub fn lean_obligation(&self) -> &str {
        &self.lean_obligation
    }
    pub const fn digest_blake3(&self) -> [u8; 32] {
        self.digest_blake3
    }
}

/// Consumer-generated bounded-loop `@inv` + decreasing termination measure VC plan.
/// Private fields, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundedLoopVcPlan {
    loop_idx: usize,
    iter_var: String,
    count_var: String,
    iter_slot: u64,
    count_slot: u64,
    inv_clauses: Vec<InvClauseAst>,
    termination_measure: LoopTerminationMeasure,
    obligations: Vec<GeneratedVcObligation>,
    plan_blake3: [u8; 32],
}

impl BoundedLoopVcPlan {
    pub const fn loop_idx(&self) -> usize {
        self.loop_idx
    }
    pub fn iter_var(&self) -> &str {
        &self.iter_var
    }
    pub fn count_var(&self) -> &str {
        &self.count_var
    }
    pub const fn iter_slot(&self) -> u64 {
        self.iter_slot
    }
    pub const fn count_slot(&self) -> u64 {
        self.count_slot
    }
    pub fn inv_clauses(&self) -> &[InvClauseAst] {
        &self.inv_clauses
    }
    pub fn termination_measure(&self) -> &LoopTerminationMeasure {
        &self.termination_measure
    }
    pub fn obligations(&self) -> &[GeneratedVcObligation] {
        &self.obligations
    }
    pub const fn plan_blake3(&self) -> [u8; 32] {
        self.plan_blake3
    }
}

/// Deterministic static-preflight VC summary.
/// ALWAYS reports `verification_stage == "static_preflight_only"` and `execution_admitted == false`
/// — kernel admission is minted ONLY by [`verify_native_refine_export_nostd`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VcGenPreflightSummary {
    verification_stage: &'static str,
    execution_admitted: bool,
    bounded_loop_count: usize,
    generated_vc_count: usize,
    all_measures_strictly_decreasing: bool,
    inv_preservation_preflight_ok: bool,
    vc_bundle_blake3: [u8; 32],
}

impl VcGenPreflightSummary {
    pub const fn verification_stage(&self) -> &'static str {
        self.verification_stage
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub const fn bounded_loop_count(&self) -> usize {
        self.bounded_loop_count
    }
    pub const fn generated_vc_count(&self) -> usize {
        self.generated_vc_count
    }
    pub const fn all_measures_strictly_decreasing(&self) -> bool {
        self.all_measures_strictly_decreasing
    }
    pub const fn inv_preservation_preflight_ok(&self) -> bool {
        self.inv_preservation_preflight_ok
    }
    pub const fn vc_bundle_blake3(&self) -> [u8; 32] {
        self.vc_bundle_blake3
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SymbolicSlotExpr {
    Param(String),
    Const(u64),
    BitAndConst { var: String, mask: u64 },
    CopyOf(String),
    Other,
}

#[derive(Clone, Debug)]
struct RawLoopAnnotationGroup {
    loop_idx: usize,
    iter_var: String,
    count_var: String,
    raw_invs: Vec<String>,
    raw_decreases: Option<String>,
    direct_u8_stores: Vec<(String, String, String)>,
}

fn parse_u64_lit_strict(raw: &str) -> Option<u64> {
    let t = raw.trim();
    if let Some(hex) = t.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).ok()
    } else {
        t.parse::<u64>().ok()
    }
}

fn parse_inv_val_expr(raw: &str) -> Result<InvValExprAst, VcGenRefineError> {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        if let Some((lhs, rhs)) = inner.split_once('&') {
            let lhs = lhs.trim();
            let rhs = rhs.trim();
            if lhs.starts_with('%') && lhs.len() > 1 {
                if let Some(mask) = parse_u64_lit_strict(rhs) {
                    return Ok(InvValExprAst::BitAndConst {
                        var: lhs.to_string(),
                        mask,
                    });
                }
            }
        }
    }
    if trimmed.starts_with('%') && trimmed.len() > 1 {
        return Ok(InvValExprAst::Var(trimmed.to_string()));
    }
    if let Some(c) = parse_u64_lit_strict(trimmed) {
        return Ok(InvValExprAst::Const64(c));
    }
    Err(VcGenRefineError::new(
        E_VCGEN_INV_PRESERVATION_FAILED,
        format!("unsupported value expression `{raw}` in `@inv` clause"),
    ))
}

fn parse_inv_clause(
    clause: &str,
    expected_iter_var: &str,
) -> Result<InvClauseAst, VcGenRefineError> {
    let trimmed = clause.trim();
    if let Some(rest) = trimmed.strip_prefix("forall ") {
        let Some((header, body)) = rest.split_once(':') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("malformed `forall` `@inv` clause `{clause}`"),
            ));
        };
        let Some((qvar_raw, range_raw)) = header.split_once(" in ") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`forall` `@inv` missing `in`: `{clause}`"),
            ));
        };
        let qvar = qvar_raw.trim();
        let Some(hi_var) = range_raw.trim().strip_prefix("0..") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`forall` `@inv` range must start with `0..`: `{clause}`"),
            ));
        };
        let hi_var = hi_var.trim();
        if hi_var != expected_iter_var {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!(
                    "`forall` `@inv` upper bound `{hi_var}` disagrees with loop iterator `{expected_iter_var}`"
                ),
            ));
        }
        let Some((lhs_mem, rhs_val)) = body.split_once("==") else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`forall` `@inv` body missing `==`: `{clause}`"),
            ));
        };
        let inner = lhs_mem
            .trim()
            .strip_prefix("mem.u8[")
            .and_then(|s| s.strip_suffix(']'))
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_INV_PRESERVATION_FAILED,
                    format!("unsupported memory predicate `{}` in `@inv`", lhs_mem.trim()),
                )
            })?;
        let Some((buf_var, idx_var)) = inner.split_once('+') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`mem.u8[...]` in `@inv` must have form `%buf + %j`: `{clause}`"),
            ));
        };
        if idx_var.trim() != qvar {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`mem.u8[...]` index `{}` disagrees with quantifier `{qvar}`", idx_var.trim()),
            ));
        }
        let val = parse_inv_val_expr(rhs_val.trim())?;
        return Ok(InvClauseAst::ForallMemU8Eq {
            buf_var: buf_var.trim().to_string(),
            iter_var: hi_var.to_string(),
            val,
        });
    }
    if let Some(rest) = trimmed.strip_prefix("writes_only ") {
        let Some((buf_raw, range_raw)) = rest.trim().split_once('[') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("malformed `writes_only` `@inv` clause `{clause}`"),
            ));
        };
        let range_inner = range_raw.strip_suffix(')').ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`writes_only` `@inv` range must end with `)`: `{clause}`"),
            )
        })?;
        let hi_var = range_inner.strip_prefix("0..").ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`writes_only` `@inv` range must start with `0..`: `{clause}`"),
            )
        })?;
        let hi_var = hi_var.trim();
        if hi_var != expected_iter_var {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!(
                    "`writes_only` `@inv` bound `{hi_var}` disagrees with loop iterator `{expected_iter_var}`"
                ),
            ));
        }
        return Ok(InvClauseAst::WritesOnly {
            buf_var: buf_raw.trim().to_string(),
            iter_var: hi_var.to_string(),
        });
    }
    if let Some(rest) = trimmed.strip_prefix("preserved ") {
        let Some((buf_raw, range_raw)) = rest.trim().split_once('[') else {
            return Err(VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("malformed `preserved` `@inv` clause `{clause}`"),
            ));
        };
        let range_inner = range_raw.strip_suffix(')').ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`preserved` `@inv` range must end with `)`: `{clause}`"),
            )
        })?;
        let hi_var = range_inner.strip_prefix("0..").ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_INV_PRESERVATION_FAILED,
                format!("`preserved` `@inv` range must start with `0..`: `{clause}`"),
            )
        })?;
        return Ok(InvClauseAst::Preserved {
            buf_var: buf_raw.trim().to_string(),
            bound_var: hi_var.trim().to_string(),
        });
    }
    for (sym, op_name) in [("<=", "ule"), ("==", "eq"), (">=", "uge"), ("<", "ult")] {
        if let Some((lhs_raw, rhs_raw)) = trimmed.split_once(sym) {
            let lhs = lhs_raw.trim();
            if !lhs.starts_with('%') || lhs.len() <= 1 {
                return Err(VcGenRefineError::new(
                    E_VCGEN_INV_PRESERVATION_FAILED,
                    format!("`@inv` comparison LHS `{lhs}` must be a `%var`"),
                ));
            }
            let rhs = parse_inv_val_expr(rhs_raw.trim())?;
            if lhs == expected_iter_var && sym == "<=" {
                return Ok(InvClauseAst::IterBound {
                    iter_var: lhs.to_string(),
                    bound: rhs,
                });
            }
            return Ok(InvClauseAst::SlotCmp {
                lhs_var: lhs.to_string(),
                op: op_name,
                rhs,
            });
        }
    }
    Err(VcGenRefineError::new(
        E_VCGEN_INV_PRESERVATION_FAILED,
        format!("unsupported `@inv` clause `{clause}` (consumer refuses to ignore unparsed `@inv`)"),
    ))
}

fn validate_loop_termination_measure(
    count_var: &str,
    iter_var: &str,
    raw_decreases: Option<&str>,
) -> Result<LoopTerminationMeasure, VcGenRefineError> {
    let canonical_expr = format!("{count_var} - {iter_var}");
    let explicit_annotation = match raw_decreases {
        Some(raw) => {
            let compact: String = raw.chars().filter(|c| !c.is_ascii_whitespace()).collect();
            let expected_compact = format!("{count_var}-{iter_var}");
            if compact != expected_compact {
                return Err(VcGenRefineError::new(
                    E_VCGEN_MEASURE_NON_DECREASING,
                    format!(
                        "`@decreases {raw}` is not a strictly decreasing well-founded measure for `for {iter_var} in 0..{count_var}` (expected `{canonical_expr}`)"
                    ),
                ));
            }
            true
        }
        None => false,
    };
    Ok(LoopTerminationMeasure {
        count_var: count_var.to_string(),
        iter_var: iter_var.to_string(),
        explicit_annotation,
        canonical_expr,
        step_decrease: 1,
        well_founded_nat: true,
    })
}

fn resolve_symbolic_var(
    var: &str,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
    depth: usize,
) -> SymbolicSlotExpr {
    if depth >= 16 {
        return SymbolicSlotExpr::Other;
    }
    match slot_defs.get(var) {
        Some(SymbolicSlotExpr::CopyOf(next)) => {
            resolve_symbolic_var(next, slot_defs, depth.saturating_add(1))
        }
        Some(other) => other.clone(),
        None => SymbolicSlotExpr::Other,
    }
}

fn resolve_inv_val_expr(
    expr: &InvValExprAst,
    slot_defs: &BTreeMap<String, SymbolicSlotExpr>,
) -> SymbolicSlotExpr {
    match expr {
        InvValExprAst::Var(v) => resolve_symbolic_var(v, slot_defs, 0),
        InvValExprAst::Const64(c) => SymbolicSlotExpr::Const(*c),
        InvValExprAst::BitAndConst { var, mask } => {
            let base = resolve_symbolic_var(var, slot_defs, 0);
            match base {
                SymbolicSlotExpr::Const(c) => SymbolicSlotExpr::Const(c & mask),
                SymbolicSlotExpr::Param(p) => SymbolicSlotExpr::BitAndConst { var: p, mask: *mask },
                _ => SymbolicSlotExpr::BitAndConst {
                    var: var.clone(),
                    mask: *mask,
                },
            }
        }
    }
}

fn symbolic_u8_exprs_agree(lhs: &SymbolicSlotExpr, rhs: &SymbolicSlotExpr) -> bool {
    match (lhs, rhs) {
        (SymbolicSlotExpr::Const(a), SymbolicSlotExpr::Const(b)) => (*a & 0xff) == (*b & 0xff),
        (SymbolicSlotExpr::Param(a), SymbolicSlotExpr::Param(b)) => a == b,
        (
            SymbolicSlotExpr::BitAndConst { var: v1, mask: m1 },
            SymbolicSlotExpr::BitAndConst { var: v2, mask: m2 },
        ) => v1 == v2 && (*m1 & 0xff) == (*m2 & 0xff),
        (SymbolicSlotExpr::Param(p), SymbolicSlotExpr::BitAndConst { var, mask })
        | (SymbolicSlotExpr::BitAndConst { var, mask }, SymbolicSlotExpr::Param(p)) => {
            p == var && (*mask & 0xff) == 0xff
        }
        _ => false,
    }
}

fn collect_slot_defs(
    params: &[String],
    body_lines: &[String],
) -> Result<BTreeMap<String, SymbolicSlotExpr>, VcGenRefineError> {
    let mut defs: BTreeMap<String, SymbolicSlotExpr> = BTreeMap::new();
    for p in params {
        let ident = extract_param_ident(p)?;
        defs.insert(ident.clone(), SymbolicSlotExpr::Param(ident));
    }
    for line in body_lines {
        let t = line.trim();
        let assign_line = t
            .strip_prefix("let mut ")
            .or_else(|| t.strip_prefix("set "))
            .unwrap_or(t);
        let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') else {
            continue;
        };
        let lhs = lhs_raw.trim();
        if !lhs.starts_with('%') {
            continue;
        }
        let rhs = rhs_raw.trim();
        let expr = if let Some(imm_raw) = rhs.strip_prefix("const ") {
            match parse_u64_lit_strict(imm_raw) {
                Some(v) => SymbolicSlotExpr::Const(v),
                None => SymbolicSlotExpr::Other,
            }
        } else if let Some(ops_raw) = rhs.strip_prefix("i64.and ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let l = resolve_symbolic_var(ops[0], &defs, 0);
                let r = resolve_symbolic_var(ops[1], &defs, 0);
                match (l, r) {
                    (SymbolicSlotExpr::Param(v), SymbolicSlotExpr::Const(mask))
                    | (SymbolicSlotExpr::Const(mask), SymbolicSlotExpr::Param(v)) => {
                        SymbolicSlotExpr::BitAndConst { var: v, mask }
                    }
                    (SymbolicSlotExpr::Const(a), SymbolicSlotExpr::Const(b)) => {
                        SymbolicSlotExpr::Const(a & b)
                    }
                    _ => SymbolicSlotExpr::Other,
                }
            } else {
                SymbolicSlotExpr::Other
            }
        } else if let Some(src_raw) = rhs.strip_prefix("copy ") {
            SymbolicSlotExpr::CopyOf(src_raw.trim().to_string())
        } else if rhs.starts_with('%') {
            SymbolicSlotExpr::CopyOf(rhs.to_string())
        } else {
            SymbolicSlotExpr::Other
        };
        defs.insert(lhs.to_string(), expr);
    }
    Ok(defs)
}

fn make_vc_obligation(
    kind: VcObligationKind,
    loop_idx: usize,
    lean_obligation: String,
) -> GeneratedVcObligation {
    let mut h = blake3::Hasher::new();
    h.update(VCGEN_VC_BUNDLE_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(kind.as_str().as_bytes());
    h.update(&[0u8]);
    h.update(&(loop_idx as u64).to_le_bytes());
    h.update(&(lean_obligation.len() as u64).to_le_bytes());
    h.update(lean_obligation.as_bytes());
    GeneratedVcObligation {
        kind,
        loop_idx,
        lean_obligation,
        digest_blake3: *h.finalize().as_bytes(),
    }
}

fn audit_and_build_bounded_loop_vcs(
    params: &[String],
    body_lines: &[String],
    param_gprs: &BTreeMap<String, &'static str>,
    slot_map: &BTreeMap<String, u64>,
    raw_loops: &[RawLoopAnnotationGroup],
) -> Result<(Vec<BoundedLoopVcPlan>, [u8; 32], VcGenPreflightSummary), VcGenRefineError> {
    let slot_defs = collect_slot_defs(params, body_lines)?;
    let mut plans: Vec<BoundedLoopVcPlan> = Vec::with_capacity(raw_loops.len());
    let mut measure_strs: Vec<String> = Vec::with_capacity(raw_loops.len());
    let mut bundle_hasher = blake3::Hasher::new();
    bundle_hasher.update(VCGEN_VC_BUNDLE_DOMAIN.as_bytes());
    bundle_hasher.update(&[0u8]);
    bundle_hasher.update(&(raw_loops.len() as u64).to_le_bytes());

    let mut total_vcs = 0usize;
    for grp in raw_loops {
        let iter_slot = *slot_map.get(&grp.iter_var).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("loop {} iterator `{}` missing from slot map", grp.loop_idx, grp.iter_var),
            )
        })?;
        let count_slot = *slot_map.get(&grp.count_var).ok_or_else(|| {
            VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("loop {} bound `{}` missing from slot map", grp.loop_idx, grp.count_var),
            )
        })?;
        let termination_measure = validate_loop_termination_measure(
            &grp.count_var,
            &grp.iter_var,
            grp.raw_decreases.as_deref(),
        )?;
        measure_strs.push(format!(
            "loop#{}:{} (explicit={},step={})",
            grp.loop_idx,
            termination_measure.canonical_expr(),
            termination_measure.explicit_annotation(),
            termination_measure.step_decrease()
        ));

        let mut parsed_invs: Vec<InvClauseAst> = Vec::with_capacity(grp.raw_invs.len());
        for raw in &grp.raw_invs {
            let ast = parse_inv_clause(raw, &grp.iter_var)?;
            // Fail-closed entry & loop-preservation preflight checks for every parsed `@inv`!
            match &ast {
                InvClauseAst::IterBound { iter_var, bound } => {
                    if iter_var != &grp.iter_var {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` references `{iter_var}` instead of iterator `{}`",
                                grp.loop_idx, grp.iter_var
                            ),
                        ));
                    }
                    match bound {
                        InvValExprAst::Var(v) if v == &grp.count_var => {}
                        InvValExprAst::Const64(0) => {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails loop preservation: `{} <= 0` is violated on iteration 0 -> 1 when `{}` > 0",
                                    grp.loop_idx, grp.iter_var, grp.count_var
                                ),
                            ));
                        }
                        _ => {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails preservation check against loop upper bound `{}`",
                                    grp.loop_idx, grp.count_var
                                ),
                            ));
                        }
                    }
                }
                InvClauseAst::ForallMemU8Eq {
                    buf_var,
                    iter_var: _,
                    val,
                } => {
                    let claimed_sym = resolve_inv_val_expr(val, &slot_defs);
                    let matching_store = grp
                        .direct_u8_stores
                        .iter()
                        .find(|(b, idx, _)| b == buf_var && idx == &grp.iter_var);
                    let Some((_, _, stored_var)) = matching_store else {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` fails preservation: loop body has no `buf.store.u8 {buf_var}, {}, _` establishing element `{}`",
                                grp.loop_idx, grp.iter_var, grp.iter_var
                            ),
                        ));
                    };
                    let stored_sym = resolve_symbolic_var(stored_var, &slot_defs, 0);
                    if !symbolic_u8_exprs_agree(&claimed_sym, &stored_sym) {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` violates loop preservation: claimed byte `{claimed_sym:?}` disagrees with stored value `{stored_var}` (`{stored_sym:?}`)",
                                grp.loop_idx
                            ),
                        ));
                    }
                }
                InvClauseAst::WritesOnly {
                    buf_var,
                    iter_var: _,
                } => {
                    if param_gprs.get(buf_var.as_str()).copied() != Some("rsi") {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` targets `{buf_var}`, which is not the writable `rsi` buffer",
                                grp.loop_idx
                            ),
                        ));
                    }
                    for (store_buf, _, _) in &grp.direct_u8_stores {
                        if store_buf != buf_var {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` violated by store to `{store_buf}` outside `{buf_var}`",
                                    grp.loop_idx
                                ),
                            ));
                        }
                    }
                }
                InvClauseAst::Preserved { buf_var, .. } => {
                    for (store_buf, _, _) in &grp.direct_u8_stores {
                        if store_buf == buf_var {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` violated: loop mutates preserved buffer `{buf_var}`",
                                    grp.loop_idx
                                ),
                            ));
                        }
                    }
                }
                InvClauseAst::SlotCmp { lhs_var, op, rhs } => {
                    if lhs_var == &grp.iter_var && *op == "ult" {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_INV_PRESERVATION_FAILED,
                            format!(
                                "loop {} `@inv {raw}` fails loop exit/preservation: strict `<` does not hold at exit `{} == {}`",
                                grp.loop_idx, grp.iter_var, grp.count_var
                            ),
                        ));
                    }
                    if lhs_var == &grp.iter_var && *op == "eq" {
                        if matches!(rhs, InvValExprAst::Const64(_)) {
                            return Err(VcGenRefineError::new(
                                E_VCGEN_INV_PRESERVATION_FAILED,
                                format!(
                                    "loop {} `@inv {raw}` fails preservation: iterator `{}` advances every step",
                                    grp.loop_idx, grp.iter_var
                                ),
                            ));
                        }
                    }
                }
            }
            parsed_invs.push(ast);
        }

        let inv_joined = grp.raw_invs.join(" ∧ ");
        let obligations = vec![
            make_vc_obligation(
                VcObligationKind::LoopEntry,
                grp.loop_idx,
                format!(
                    "∀ e mw g, pre e mw g → ({count_slot} ≠ {iter_slot}) ∧ Inv_{} 0 (updateSlot e {iter_slot} 0#64) mw g  -- [{inv_joined}]",
                    grp.loop_idx
                ),
            ),
            make_vc_obligation(
                VcObligationKind::LoopPreservation,
                grp.loop_idx,
                format!(
                    "∀ k e mw g, k < (e {count_slot}).toNat → Inv_{} k e mw g → wpStmt a body (fun e1 m1 g1 => e1 {count_slot} = e {count_slot} ∧ Inv_{} (k + 1) (updateSlot e1 {iter_slot} (BitVec.ofNat 64 k + 1#64)) m1 g1) Q e mw g",
                    grp.loop_idx, grp.loop_idx
                ),
            ),
            make_vc_obligation(
                VcObligationKind::LoopTermination,
                grp.loop_idx,
                format!(
                    "∀ k n : Nat, k < n → (n - (k + 1)) < (n - k)  -- decreasing measure `{}` (step = 1, well-founded Nat)",
                    termination_measure.canonical_expr()
                ),
            ),
            make_vc_obligation(
                VcObligationKind::LoopExit,
                grp.loop_idx,
                format!(
                    "∀ e mw g, Inv_{} (e {count_slot}).toNat e mw g → g.ok = true ∧ post (e retSlot) e mw g",
                    grp.loop_idx
                ),
            ),
        ];
        total_vcs = total_vcs.saturating_add(obligations.len());

        let mut plan_h = blake3::Hasher::new();
        plan_h.update(VCGEN_VC_BUNDLE_DOMAIN.as_bytes());
        plan_h.update(&[0u8]);
        plan_h.update(&(grp.loop_idx as u64).to_le_bytes());
        plan_h.update(&iter_slot.to_le_bytes());
        plan_h.update(&count_slot.to_le_bytes());
        plan_h.update(termination_measure.canonical_expr().as_bytes());
        plan_h.update(&[0u8]);
        for ob in &obligations {
            plan_h.update(&ob.digest_blake3);
        }
        let plan_blake3 = *plan_h.finalize().as_bytes();
        bundle_hasher.update(&plan_blake3);

        plans.push(BoundedLoopVcPlan {
            loop_idx: grp.loop_idx,
            iter_var: grp.iter_var.clone(),
            count_var: grp.count_var.clone(),
            iter_slot,
            count_slot,
            inv_clauses: parsed_invs,
            termination_measure,
            obligations,
            plan_blake3,
        });
    }

    let loop_measure_blake3 = hash_str_list(VCGEN_LOOP_MEASURE_DOMAIN, &measure_strs);
    bundle_hasher.update(&loop_measure_blake3);
    let vc_bundle_blake3 = *bundle_hasher.finalize().as_bytes();
    let summary = VcGenPreflightSummary {
        verification_stage: VCGEN_STAGE_STATIC_PREFLIGHT_ONLY,
        execution_admitted: false,
        bounded_loop_count: plans.len(),
        generated_vc_count: total_vcs,
        all_measures_strictly_decreasing: plans
            .iter()
            .all(|p| p.termination_measure.well_founded_nat && p.termination_measure.step_decrease > 0),
        inv_preservation_preflight_ok: true,
        vc_bundle_blake3,
    };
    Ok((plans, loop_measure_blake3, summary))
}

fn compile_nssa_body_to_sw_break_prog(
    params: &[String],
    body_lines: &[String],
) -> Result<(SwBreakProgAst, BTreeMap<String, &'static str>, BTreeMap<String, u64>), VcGenRefineError> {
    let mut slots: BTreeMap<String, u64> = BTreeMap::new();
    let mut param_gprs: BTreeMap<String, &'static str> = BTreeMap::new();
    for (idx, p) in params.iter().enumerate() {
        let ident = extract_param_ident(p)?;
        let gpr = param_index_to_gpr(idx)?;
        if slots.insert(ident.clone(), idx as u64).is_some() {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("duplicate fn parameter `{ident}`"),
            ));
        }
        param_gprs.insert(ident, gpr);
    }
    let mut next_slot = params.len() as u64;
    let mut pos = 0usize;
    let mut ret_slot: Option<u64> = None;
    let body = parse_sw_break_block(body_lines, &mut pos, &mut slots, &mut next_slot, &mut ret_slot, true, 0)?;
    if pos != body_lines.len() {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            "trailing statements after closing function `}`",
        ));
    }
    let ret = ret_slot.ok_or_else(|| {
        VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "NSSA function missing `ret` statement")
    })?;
    Ok((
        SwBreakProgAst {
            num_slots: next_slot,
            frame_bytes: 0,
            ret_slot: ret,
            body,
        },
        param_gprs,
        slots,
    ))
}

/// Consumer-parsed `@pre`/`@post`/`@inv` annotated `.nssa` specification carrying
/// 4-layer content-addressed identities (`spec_id`, `contract_id`, `abi_id`),
/// consumer-lowered `NobleBoundedBreakSem.SWBreakProg`, consumer-compiled `@post` Lean predicate,
/// bounded-loop `@inv` + decreasing termination measure VC plans, and a checked linear [`ProvenBound`].
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnnotatedNssaSpec {
    fn_name: String,
    params: Vec<String>,
    pre_clauses: Vec<String>,
    post_clauses: Vec<String>,
    inv_clauses: Vec<String>,
    has_loop: bool,
    stripped_body_blake3: [u8; 32],
    authoritative_ssa_blake3: Option<[u8; 32]>,
    pre_blake3: [u8; 32],
    post_blake3: [u8; 32],
    inv_blake3: [u8; 32],
    loop_measure_blake3: [u8; 32],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    target_abi: String,
    max_stack_bytes: u64,
    callee_saved_mask: u16,
    linear_bound: LinearInsnBound,
    proven_bound: ProvenBound,
    source_prog: SwBreakProgAst,
    parsed_post_clauses: Vec<PostClauseAst>,
    loop_vc_plans: Vec<BoundedLoopVcPlan>,
    preflight_summary: VcGenPreflightSummary,
}

fn contains_ident_token(haystack: &str, token: &str) -> bool {
    let bytes = haystack.as_bytes();
    let tok = token.as_bytes();
    if tok.is_empty() || bytes.len() < tok.len() {
        return false;
    }
    let is_word = |b: u8| b.is_ascii_alphanumeric() || b == b'_' || b == b'%';
    let mut i = 0usize;
    while i + tok.len() <= bytes.len() {
        if &bytes[i..i + tok.len()] == tok {
            let left_ok = i == 0 || !is_word(bytes[i - 1]);
            let right_ok = i + tok.len() == bytes.len() || !is_word(bytes[i + tok.len()]);
            if left_ok && right_ok {
                return true;
            }
        }
        i = i.saturating_add(1);
    }
    false
}

fn parse_optional_bound_directive(raw: &str) -> Result<(u64, u64), VcGenRefineError> {
    // Accepts `<A> * S + <B>` with optional whitespace.
    let compact: String = raw.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    let Some((lhs, rhs)) = compact.split_once("*S+") else {
        return Err(VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            format!("invalid `@bound` syntax `{raw}` (expected `<A> * S + <B>`)"),
        ));
    };
    let a = lhs.parse::<u64>().map_err(|_| {
        VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            format!("invalid `@bound` slope `{lhs}`"),
        )
    })?;
    let b = rhs.parse::<u64>().map_err(|_| {
        VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            format!("invalid `@bound` offset `{rhs}`"),
        )
    })?;
    Ok((a, b))
}

fn parse_fn_header(line: &str) -> Result<(String, Vec<String>), VcGenRefineError> {
    let rest = line.strip_prefix("fn ").ok_or_else(|| {
        VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "expected `fn <name>(...) -> ... {`")
    })?;
    let open = rest.find('(').ok_or_else(|| {
        VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "fn header missing `(`")
    })?;
    let close = rest.find(')').ok_or_else(|| {
        VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "fn header missing `)`")
    })?;
    if close <= open {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            "malformed parameter list in fn header",
        ));
    }
    let fn_name = rest[..open].trim();
    if fn_name.is_empty()
        || !fn_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("invalid NSSA function name `{fn_name}`"),
        ));
    }
    let after_close = rest[close + 1..].trim();
    if !after_close.starts_with("->") || !after_close.ends_with('{') {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("fn `{fn_name}` header must end with `-> <type> {{`"),
        ));
    }
    let params_raw = rest[open + 1..close].trim();
    let mut params = Vec::new();
    if !params_raw.is_empty() {
        for part in params_raw.split(',') {
            let trimmed = part.trim();
            if trimmed.is_empty() {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    "empty parameter entry in fn header",
                ));
            }
            params.push(trimmed.to_string());
        }
    }
    Ok((fn_name.to_string(), params))
}

/// Explicit consumer configuration for parsing an [`AnnotatedNssaSpec`]
/// (prevents swapped primitive arguments).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AnnotatedSpecConfig<'a> {
    pub linear_bound: LinearInsnBound,
    pub target_abi: &'a str,
    pub max_stack_bytes: u64,
    pub callee_saved_mask: u16,
    pub authoritative_ssa_blake3: Option<[u8; 32]>,
}

impl AnnotatedNssaSpec {
    /// Returns the stripped executable `.nssa` source (comments and `@post`/`@inv`/`@decreases`/`@bound`
    /// directives removed, preserving `@pre` and the executable body verbatim) suitable for
    /// feeding directly into `noble_ssa_ast::parse_store_world_ssa`.
    pub fn extract_executable_nssa(source: &str) -> String {
        let mut out = String::new();
        for raw_line in source.lines() {
            let no_comment = match raw_line.split_once("//") {
                Some((before, _)) => before,
                None => raw_line,
            };
            let trimmed = no_comment.trim();
            if trimmed.is_empty()
                || trimmed == "@post"
                || trimmed.starts_with("@post ")
                || trimmed == "@inv"
                || trimmed.starts_with("@inv ")
                || trimmed == "@decreases"
                || trimmed.starts_with("@decreases ")
                || trimmed == "@bound"
                || trimmed.starts_with("@bound ")
            {
                continue;
            }
            out.push_str(no_comment.trim_end());
            out.push('\n');
        }
        out
    }

    /// Parses `@pre`/`@post`/`@inv` annotated `.nssa` source, computes canonical 4-layer
    /// identities (`spec_id`, `contract_id`, `abi_id`), and builds a checked linear
    /// [`ProvenBound`] (`A * S + B` in `InclusiveNativeInstructions`).
    pub fn parse_with_config(
        source: &str,
        config: &AnnotatedSpecConfig<'_>,
    ) -> Result<Self, VcGenRefineError> {
        let AnnotatedSpecConfig {
            linear_bound,
            target_abi,
            max_stack_bytes,
            callee_saved_mask,
            authoritative_ssa_blake3,
        } = *config;
        if target_abi.is_empty()
            || !target_abi
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.'))
        {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!("invalid target_abi `{target_abi}`"),
            ));
        }
        if (callee_saved_mask & !CALLEE_SAVED_VALID_MASK) != 0 {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!("callee_saved_mask 0x{callee_saved_mask:04x} sets non-callee-saved bits"),
            ));
        }
        if max_stack_bytes == u64::MAX {
            return Err(VcGenRefineError::new(
                E_VCGEN_BOUND_MISMATCH,
                "max_stack_bytes rejects u64::MAX placeholder sentinel",
            ));
        }

        let mut pre_clauses: Vec<String> = Vec::new();
        let mut post_clauses: Vec<String> = Vec::new();
        let mut inv_clauses: Vec<String> = Vec::new();
        let mut pending_invs: Vec<String> = Vec::new();
        let mut pending_decreases: Option<String> = None;
        let mut raw_loops: Vec<RawLoopAnnotationGroup> = Vec::new();
        let mut active_loop_stack: Vec<(usize, usize)> = Vec::new();
        let mut stripped_lines: Vec<String> = Vec::new();
        let mut body_lines: Vec<String> = Vec::new();
        let mut fn_header: Option<(String, Vec<String>)> = None;
        let mut brace_depth: usize = 0;
        let mut fn_closed = false;
        let mut has_loop = false;

        for (idx, raw_line) in source.lines().enumerate() {
            let line_no = idx.saturating_add(1);
            let no_comment = match raw_line.split_once("//") {
                Some((before, _)) => before,
                None => raw_line,
            };
            let line = no_comment.trim();
            if line.is_empty() {
                continue;
            }
            if fn_closed {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: trailing tokens after closing `}}` are forbidden"),
                ));
            }
            if fn_header.is_none() {
                if let Some(rest) = line.strip_prefix("@pre ") {
                    let clause = rest.trim();
                    if clause.is_empty() {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!("line {line_no}: empty `@pre` annotation"),
                        ));
                    }
                    if pre_clauses.len() >= MAX_VCGEN_ANNOTATIONS {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!("line {line_no}: too many `@pre` annotations"),
                        ));
                    }
                    pre_clauses.push(clause.to_string());
                    stripped_lines.push(format!("@pre {clause}"));
                    continue;
                }
                if line == "@pre" {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: empty `@pre` annotation"),
                    ));
                }
                if let Some(rest) = line.strip_prefix("@post ") {
                    let clause = rest.trim();
                    if clause.is_empty() {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_POST_UNPROVED,
                            format!("line {line_no}: empty `@post` annotation"),
                        ));
                    }
                    if post_clauses.len() >= MAX_VCGEN_ANNOTATIONS {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_SPEC_MISMATCH,
                            format!("line {line_no}: too many `@post` annotations"),
                        ));
                    }
                    post_clauses.push(clause.to_string());
                    continue;
                }
                if line == "@post" {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_POST_UNPROVED,
                        format!("line {line_no}: empty `@post` annotation"),
                    ));
                }
                if let Some(rest) = line.strip_prefix("@bound ") {
                    let (a_decl, b_decl) = parse_optional_bound_directive(rest.trim())?;
                    if a_decl != linear_bound.a() || b_decl != linear_bound.b() {
                        return Err(VcGenRefineError::new(
                            E_VCGEN_BOUND_MISMATCH,
                            format!(
                                "line {line_no}: `@bound {a_decl} * S + {b_decl}` disagrees with requested linear bound `{} * S + {}`",
                                linear_bound.a(),
                                linear_bound.b()
                            ),
                        ));
                    }
                    continue;
                }
                if line == "@inv" || line.starts_with("@inv ") {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: `@inv` is only permitted immediately before a `for` loop"),
                    ));
                }
                if line == "@decreases" || line.starts_with("@decreases ") {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_MEASURE_NON_DECREASING,
                        format!("line {line_no}: `@decreases` is only permitted immediately before a `for` loop"),
                    ));
                }
                if line.starts_with("fn ") {
                    let parsed = parse_fn_header(line)?;
                    fn_header = Some(parsed);
                    brace_depth = 1;
                    stripped_lines.push(line.to_string());
                    continue;
                }
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: unexpected top-level line `{line}` before `fn`"),
                ));
            }

            // Inside function body
            if line == "@post" || line.starts_with("@post ") || line == "@pre" || line.starts_with("@pre ") {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: `@pre`/`@post` annotations must appear before `fn`"),
                ));
            }
            if line == "@inv" {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: empty `@inv` annotation"),
                ));
            }
            if let Some(rest) = line.strip_prefix("@inv ") {
                let clause = rest.trim();
                if clause.is_empty() {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: empty `@inv` annotation"),
                    ));
                }
                if contains_ident_token(clause, "ret") {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: `@inv` must not reference `ret`"),
                    ));
                }
                if inv_clauses.len() >= MAX_VCGEN_ANNOTATIONS {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_SPEC_MISMATCH,
                        format!("line {line_no}: too many `@inv` annotations"),
                    ));
                }
                inv_clauses.push(clause.to_string());
                pending_invs.push(clause.to_string());
                continue;
            }
            if line == "@decreases" {
                return Err(VcGenRefineError::new(
                    E_VCGEN_MEASURE_NON_DECREASING,
                    format!("line {line_no}: empty `@decreases` termination measure"),
                ));
            }
            if let Some(rest) = line.strip_prefix("@decreases ") {
                let measure = rest.trim();
                if measure.is_empty() {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_MEASURE_NON_DECREASING,
                        format!("line {line_no}: empty `@decreases` termination measure"),
                    ));
                }
                if pending_decreases.is_some() {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_MEASURE_NON_DECREASING,
                        format!("line {line_no}: duplicate `@decreases` annotation before `for` loop"),
                    ));
                }
                pending_decreases = Some(measure.to_string());
                continue;
            }

            let is_for = line.starts_with("for ") && line.ends_with('{');
            if (!pending_invs.is_empty() || pending_decreases.is_some()) && !is_for {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!("line {line_no}: `@inv`/`@decreases` must be immediately followed by a `for` loop"),
                ));
            }
            let mut opened_loop_idx: Option<usize> = None;
            if is_for {
                has_loop = true;
                if pending_invs.is_empty() {
                    return Err(VcGenRefineError::new(
                        E_VCGEN_POST_UNPROVED,
                        format!("line {line_no}: `for` loop requires at least one `@inv` invariant"),
                    ));
                }
                let header_inner = line
                    .strip_prefix("for ")
                    .and_then(|s| s.strip_suffix('{'))
                    .unwrap_or("");
                let (iter_var, count_var) = match header_inner.split_once(" in ") {
                    Some((it, rng)) => (
                        it.trim().to_string(),
                        rng.trim()
                            .strip_prefix("0..")
                            .unwrap_or(rng.trim())
                            .trim()
                            .to_string(),
                    ),
                    None => (String::new(), String::new()),
                };
                let loop_idx = raw_loops.len();
                raw_loops.push(RawLoopAnnotationGroup {
                    loop_idx,
                    iter_var,
                    count_var,
                    raw_invs: core::mem::take(&mut pending_invs),
                    raw_decreases: pending_decreases.take(),
                    direct_u8_stores: Vec::new(),
                });
                opened_loop_idx = Some(loop_idx);
            }

            if let Some(&(cur_loop_idx, _)) = active_loop_stack.last() {
                if let Some(rest) = line.strip_prefix("buf.store.u8 ") {
                    let ops: Vec<&str> = rest.split(',').map(str::trim).collect();
                    if ops.len() == 3 {
                        raw_loops[cur_loop_idx].direct_u8_stores.push((
                            ops[0].to_string(),
                            ops[1].to_string(),
                            ops[2].to_string(),
                        ));
                    }
                }
            }

            for ch in line.chars() {
                match ch {
                    '{' => {
                        brace_depth = brace_depth.checked_add(1).ok_or_else(|| {
                            VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "brace nesting overflow")
                        })?;
                        if let Some(lidx) = opened_loop_idx.take() {
                            active_loop_stack.push((lidx, brace_depth));
                        }
                    }
                    '}' => {
                        if let Some(&(_, loop_depth)) = active_loop_stack.last() {
                            if loop_depth == brace_depth {
                                active_loop_stack.pop();
                            }
                        }
                        brace_depth = brace_depth.checked_sub(1).ok_or_else(|| {
                            VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, "unbalanced `}` in NSSA body")
                        })?;
                        if brace_depth == 0 {
                            fn_closed = true;
                        }
                    }
                    _ => {}
                }
            }
            stripped_lines.push(line.to_string());
            body_lines.push(line.to_string());
        }

        let Some((fn_name, params)) = fn_header else {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                "annotated NSSA source missing `fn` definition",
            ));
        };
        if !fn_closed || brace_depth != 0 {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                "unclosed function body in annotated NSSA source",
            ));
        }
        if post_clauses.is_empty() {
            return Err(VcGenRefineError::new(
                E_VCGEN_POST_UNPROVED,
                format!("fn `{fn_name}` requires at least one `@post` postcondition"),
            ));
        }

        let (source_prog, param_gprs, slot_map) =
            compile_nssa_body_to_sw_break_prog(&params, &body_lines)?;
        let mut parsed_post_clauses: Vec<PostClauseAst> = Vec::with_capacity(post_clauses.len());
        for clause in &post_clauses {
            parsed_post_clauses.push(parse_post_clause(clause, &param_gprs)?);
        }
        let (loop_vc_plans, loop_measure_blake3, preflight_summary) =
            audit_and_build_bounded_loop_vcs(
                &params,
                &body_lines,
                &param_gprs,
                &slot_map,
                &raw_loops,
            )?;

        let stripped_body_blake3 = hash_str_list("noble-nssa-stripped-body/v1", &stripped_lines);
        let pre_blake3 = hash_str_list("noble-nssa-pre/v1", &pre_clauses);
        let post_blake3 = hash_str_list("noble-nssa-post/v1", &post_clauses);
        let inv_blake3 = hash_str_list("noble-nssa-inv/v1", &inv_clauses);

        let effective_ssa = match authoritative_ssa_blake3 {
            Some(hash) => hash,
            None => stripped_body_blake3,
        };

        // Layer 1: spec_id = BLAKE3("noble-spec/v1", canon{fn_name, pre, post, inv, body})
        let spec_id = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_SPEC_ID_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&(fn_name.len() as u64).to_le_bytes());
            h.update(fn_name.as_bytes());
            h.update(&[0u8]);
            h.update(&pre_blake3);
            h.update(&post_blake3);
            h.update(&inv_blake3);
            h.update(&effective_ssa);
            *h.finalize().as_bytes()
        };

        // Layer 2: contract_id = BLAKE3("noble-contract/v1", canon{spec_id, params, arity})
        let contract_id = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_CONTRACT_ID_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&spec_id);
            h.update(&(params.len() as u64).to_le_bytes());
            for p in &params {
                h.update(&(p.len() as u64).to_le_bytes());
                h.update(p.as_bytes());
                h.update(&[0u8]);
            }
            *h.finalize().as_bytes()
        };

        // Layer 3: abi_id = BLAKE3("noble-abi/v1", canon{contract_id, target_abi, max_stack_bytes, callee_saved_mask})
        let abi_id = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_ABI_ID_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&contract_id);
            h.update(&(target_abi.len() as u64).to_le_bytes());
            h.update(target_abi.as_bytes());
            h.update(&[0u8]);
            h.update(&max_stack_bytes.to_le_bytes());
            h.update(&callee_saved_mask.to_le_bytes());
            *h.finalize().as_bytes()
        };

        let bridged_model = ExecutionModel::BridgedToAdmitted {
            source_model: BridgedSourceModel::NobleRegionMachine,
            target_model: AdmittedTargetModel::X86_64RegAllocLinked,
            bridge_theorem: canonical_bridge_theorem_ref(),
        };
        let proven_bound = linear_bound.to_proven_bound(bridged_model, VCGEN_REFINE_THEOREM_REF)?;

        Ok(Self {
            fn_name,
            params,
            pre_clauses,
            post_clauses,
            inv_clauses,
            has_loop,
            stripped_body_blake3,
            authoritative_ssa_blake3,
            pre_blake3,
            post_blake3,
            inv_blake3,
            loop_measure_blake3,
            spec_id,
            contract_id,
            abi_id,
            target_abi: target_abi.to_string(),
            max_stack_bytes,
            callee_saved_mask,
            linear_bound,
            proven_bound,
            source_prog,
            parsed_post_clauses,
            loop_vc_plans,
            preflight_summary,
        })
    }

    /// Convenience constructor for standard System V AMD64 (`x86_64-sysv`) kernels.
    pub fn parse(
        source: &str,
        linear_bound: LinearInsnBound,
        max_stack_bytes: u64,
        callee_saved_mask: u16,
    ) -> Result<Self, VcGenRefineError> {
        Self::parse_with_config(
            source,
            &AnnotatedSpecConfig {
                linear_bound,
                target_abi: "x86_64-sysv",
                max_stack_bytes,
                callee_saved_mask,
                authoritative_ssa_blake3: None,
            },
        )
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn params(&self) -> &[String] {
        &self.params
    }

    pub fn pre_clauses(&self) -> &[String] {
        &self.pre_clauses
    }

    pub fn post_clauses(&self) -> &[String] {
        &self.post_clauses
    }

    pub fn inv_clauses(&self) -> &[String] {
        &self.inv_clauses
    }

    pub const fn has_loop(&self) -> bool {
        self.has_loop
    }

    pub const fn stripped_body_blake3(&self) -> [u8; 32] {
        self.stripped_body_blake3
    }

    pub const fn authoritative_ssa_blake3(&self) -> Option<[u8; 32]> {
        self.authoritative_ssa_blake3
    }

    pub const fn pre_blake3(&self) -> [u8; 32] {
        self.pre_blake3
    }

    pub const fn post_blake3(&self) -> [u8; 32] {
        self.post_blake3
    }

    pub const fn inv_blake3(&self) -> [u8; 32] {
        self.inv_blake3
    }

    pub const fn loop_measure_blake3(&self) -> [u8; 32] {
        self.loop_measure_blake3
    }

    pub fn loop_vc_plans(&self) -> &[BoundedLoopVcPlan] {
        &self.loop_vc_plans
    }

    pub fn preflight_summary(&self) -> &VcGenPreflightSummary {
        &self.preflight_summary
    }

    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub const fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub fn target_abi(&self) -> &str {
        &self.target_abi
    }

    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    pub const fn callee_saved_mask(&self) -> u16 {
        self.callee_saved_mask
    }

    pub const fn linear_bound(&self) -> LinearInsnBound {
        self.linear_bound
    }

    pub fn proven_bound(&self) -> &ProvenBound {
        &self.proven_bound
    }
}

/// Untrusted compiler location hint envelope (`fragment_offsets`, `spill_frame_bytes`,
/// `callee_saved_mask`).
///
/// Explicitly NEVER trusted as authority for the source program, `@post`/`@inv` spec,
/// or consumer theorem statement — every fragment offset and byte range is re-checked
/// fail-closed against the loader-view executable bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedLocationHints {
    pub claimed_fn_name: String,
    pub claimed_ssa_blake3: Option<[u8; 32]>,
    pub claimed_text_blake3: Option<[u8; 32]>,
    pub claimed_text_bytes: u64,
    pub epilogue_offset: u64,
    pub spill_frame_bytes: u64,
    pub callee_saved_mask: u16,
    pub fragment_offsets: Vec<HintFragment>,
}

fn callee_saved_reg_bit(name: &str) -> Result<u16, VcGenRefineError> {
    match name {
        "rbx" => Ok(CALLEE_SAVED_RBX_BIT),
        "rbp" => Ok(CALLEE_SAVED_RBP_BIT),
        "r12" => Ok(CALLEE_SAVED_R12_BIT),
        "r13" => Ok(CALLEE_SAVED_R13_BIT),
        "r14" => Ok(CALLEE_SAVED_R14_BIT),
        "r15" => Ok(CALLEE_SAVED_R15_BIT),
        other => Err(VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("unsupported callee-saved register name `{other}` in location hints"),
        )),
    }
}

fn parse_u64_json(val: &JsonValue, field: &str) -> Result<u64, VcGenRefineError> {
    val.as_u64_strict().map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("invalid u64 field `{field}` in location hints: {e:?}"),
        )
    })
}

fn parse_str_json<'a>(val: &'a JsonValue, field: &str) -> Result<&'a str, VcGenRefineError> {
    val.as_str().map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("invalid string field `{field}` in location hints: {e:?}"),
        )
    })
}

fn parse_hex32_opt(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
) -> Result<Option<[u8; 32]>, VcGenRefineError> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    let s = parse_str_json(val, key)?;
    let d = decode_hex32_strict(s).map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("invalid 32-byte hex in hint field `{key}`: {e}"),
        )
    })?;
    Ok(Some(d))
}

impl UntrustedLocationHints {
    /// Parses untrusted compiler location hints from strict `#![no_std]` JSON (rejecting
    /// duplicate keys, deep nesting, malformed hex, or missing fragment offsets).
    pub fn parse_strict_json(raw_json: &str) -> Result<Self, VcGenRefineError> {
        let root = parse_strict_json(raw_json).map_err(|e| {
            VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!("untrusted location hints strict JSON parse failed: {e:?}"),
            )
        })?;
        let obj = root.as_object().map_err(|_| {
            VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                "untrusted location hints JSON root must be an object",
            )
        })?;

        let claimed_fn_name = obj
            .get("fn_name")
            .ok_or_else(|| {
                VcGenRefineError::new(E_VCGEN_HINT_DISPLACED, "location hints missing `fn_name`")
            })
            .and_then(|v| parse_str_json(v, "fn_name"))?
            .to_string();

        let claimed_ssa_blake3 = parse_hex32_opt(obj, "ssa_blake3")?;
        let claimed_text_blake3 = match parse_hex32_opt(obj, "raw_text_blake3")? {
            Some(h) => Some(h),
            None => parse_hex32_opt(obj, "text_blake3")?,
        };

        let claimed_text_bytes = obj
            .get("text_bytes")
            .ok_or_else(|| {
                VcGenRefineError::new(E_VCGEN_HINT_DISPLACED, "location hints missing `text_bytes`")
            })
            .and_then(|v| parse_u64_json(v, "text_bytes"))?;

        let epilogue_offset = obj
            .get("epilogue_offset")
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `epilogue_offset`",
                )
            })
            .and_then(|v| parse_u64_json(v, "epilogue_offset"))?;

        let spill_frame_bytes = match obj.get("spill_frame_bytes").or_else(|| obj.get("frame_bytes"))
        {
            Some(v) => parse_u64_json(v, "spill_frame_bytes")?,
            None => {
                return Err(VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `spill_frame_bytes` / `frame_bytes`",
                ));
            }
        };

        let callee_saved_mask = if let Some(mask_val) = obj.get("callee_saved_mask") {
            let raw_u64 = parse_u64_json(mask_val, "callee_saved_mask")?;
            u16::try_from(raw_u64).map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    format!("callee_saved_mask {raw_u64} exceeds u16"),
                )
            })?
        } else if let Some(regs_val) = obj.get("saved_callee_regs") {
            let regs = regs_val.as_array().map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "`saved_callee_regs` must be a JSON array",
                )
            })?;
            let mut mask = 0u16;
            for item in regs {
                let name = parse_str_json(item, "saved_callee_regs[]")?;
                mask |= callee_saved_reg_bit(name)?;
            }
            mask
        } else {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                "location hints missing `callee_saved_mask` or `saved_callee_regs`",
            ));
        };

        let frags_arr = obj
            .get("fragment_offsets")
            .or_else(|| obj.get("fragments"))
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `fragment_offsets` array",
                )
            })?
            .as_array()
            .map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "`fragment_offsets` must be a JSON array",
                )
            })?;

        if frags_arr.is_empty() || frags_arr.len() > MAX_VCGEN_FRAGMENTS {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!(
                    "fragment_offsets length {} outside 1..={MAX_VCGEN_FRAGMENTS}",
                    frags_arr.len()
                ),
            ));
        }

        let mut fragment_offsets = Vec::with_capacity(frags_arr.len());
        for (idx, item) in frags_arr.iter().enumerate() {
            let fobj = item.as_object().map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    format!("fragment_offsets[{idx}] must be an object"),
                )
            })?;
            let offset = fobj
                .get("offset")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `offset`"),
                    )
                })
                .and_then(|v| parse_u64_json(v, "fragment.offset"))?;
            let len = fobj
                .get("len")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `len`"),
                    )
                })
                .and_then(|v| parse_u64_json(v, "fragment.len"))?;
            let bytes_hex = fobj
                .get("bytes_hex")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `bytes_hex`"),
                    )
                })
                .and_then(|v| parse_str_json(v, "fragment.bytes_hex"))?;
            let bytes = decode_hex(bytes_hex).map_err(|e| {
                VcGenRefineError::new(
                    E_VCGEN_TAMPERED_BYTES,
                    format!("fragment_offsets[{idx}] invalid `bytes_hex`: {e}"),
                )
            })?;
            let mut jump_targets = Vec::new();
            if let Some(jt_val) = fobj.get("jump_targets") {
                let jt_arr = jt_val.as_array().map_err(|_| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}].jump_targets must be an array"),
                    )
                })?;
                for jt in jt_arr {
                    jump_targets.push(parse_u64_json(jt, "fragment.jump_targets[]")?);
                }
            }
            fragment_offsets.push(HintFragment {
                offset,
                len,
                bytes,
                jump_targets,
            });
        }

        Ok(Self {
            claimed_fn_name,
            claimed_ssa_blake3,
            claimed_text_blake3,
            claimed_text_bytes,
            epilogue_offset,
            spill_frame_bytes,
            callee_saved_mask,
            fragment_offsets,
        })
    }
}

/// Consumer-owned Lean 4.35 statement anchored directly to `NobleNssaVcGen` +
/// `NobleNativeRefine` + `NobleRegionBridge`, carrying `stmt_blake3` and
/// `certified_bound_blake3` (`CERTIFIED_BOUND_COMMITMENT_DOMAIN`).
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConsumerNativeRefineStatement {
    spec: AnnotatedNssaSpec,
    image_binding: ValidatedImageBinding,
    loader_rx_bytes: Vec<u8>,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    certified_bound_blake3: [u8; 32],
    theorem_name: String,
    lean_statement_source: String,
    stmt_blake3: [u8; 32],
    authority_token: ConsumerAuthorityToken,
    spill_frame_bytes: u64,
    callee_saved_mask: u16,
}

fn render_lean_byte_list(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().saturating_mul(6).saturating_add(2));
    out.push('[');
    for (idx, b) in bytes.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("0x{b:02x}"));
    }
    out.push(']');
    out
}

fn render_consumer_lean_statement(
    spec: &AnnotatedNssaSpec,
    theorem_name: &str,
    certified_bound_blake3: &[u8; 32],
    loader_rx_bytes: &[u8],
    spill_frame_bytes: u64,
    callee_saved_mask: u16,
) -> String {
    let spec_hex = encode_hex(&spec.spec_id());
    let contract_hex = encode_hex(&spec.contract_id());
    let abi_hex = encode_hex(&spec.abi_id());
    let post_hex = encode_hex(&spec.post_blake3());
    let inv_hex = encode_hex(&spec.inv_blake3());
    let measure_hex = encode_hex(&spec.loop_measure_blake3());
    let bound_hex = encode_hex(certified_bound_blake3);
    let bytes_lit = render_lean_byte_list(loader_rx_bytes);
    let source_prog_lean = spec.source_prog.render_lean();
    let post_spec_lean = render_post_spec_lean(&spec.parsed_post_clauses);
    let a = spec.linear_bound().a();
    let b = spec.linear_bound().b();
    let fn_name = spec.fn_name();
    let mut loop_vc_comments = String::new();
    for plan in spec.loop_vc_plans() {
        loop_vc_comments.push_str(&format!(
            "-- BoundedLoop#{} ({} in 0..{}) | @decreases {} (step={}, well_founded_nat={}):\n",
            plan.loop_idx(),
            plan.iter_var(),
            plan.count_var(),
            plan.termination_measure().canonical_expr(),
            plan.termination_measure().step_decrease(),
            plan.termination_measure().well_founded_nat(),
        ));
        for ob in plan.obligations() {
            loop_vc_comments.push_str(&format!(
                "--   VC[{}]: {}\n",
                ob.kind().as_str(),
                ob.lean_obligation()
            ));
        }
    }

    format!(
        "-- Consumer-owned NobleNativeRefine + NobleNssaVcGen + NobleRegionBridge Option B statement\n\
         -- Kernel: {fn_name} | target_abi: {} | spill_frame_bytes: {spill_frame_bytes} | callee_saved_mask: 0x{callee_saved_mask:04x}\n\
         -- Anchors: NobleNssaVcGen.vcGen, NobleNssaVcGen.AllVCs, NobleNative.Refine.validateBound, NobleNative.layoutConstants, NobleRegionBridge.BridgeProgramClass\n\
         {loop_vc_comments}\
         def {VCGEN_DEF_SPEC_ID} : String := \"{spec_hex}\"\n\
         def {VCGEN_DEF_CONTRACT_ID} : String := \"{contract_hex}\"\n\
         def {VCGEN_DEF_ABI_ID} : String := \"{abi_hex}\"\n\
         def {VCGEN_DEF_POST_BLAKE3} : String := \"{post_hex}\"\n\
         def {VCGEN_DEF_INV_BLAKE3} : String := \"{inv_hex}\"\n\
         def {VCGEN_DEF_LOOP_MEASURE_BLAKE3} : String := \"{measure_hex}\"\n\
         def {VCGEN_DEF_CERTIFIED_BOUND_BLAKE3} : String := \"{bound_hex}\"\n\
         def {VCGEN_DEF_SOURCE_PROG} : NobleBoundedBreakSem.SWBreakProg :=\n\
         \x20 {source_prog_lean}\n\
         def {VCGEN_DEF_POST_SPEC} :\n\
         \x20 X86_64RegAllocSem.RegFile → Nat → X86_64ScalarSuperoptSem.W → NobleNssaVcGen.StatePred :=\n\
         \x20 {post_spec_lean}\n\
         def {VCGEN_DEF_BOUND_A} : Nat := {a}\n\
         def {VCGEN_DEF_BOUND_B} : Nat := {b}\n\
         def {VCGEN_DEF_ARTIFACT_BYTES} : List UInt8 := {bytes_lit}\n\
         \n\
         -- Target theorem obligation (directly bound to Merkle-pinned NobleNssaVcGen +\n\
         -- NobleNative.Refine.validateBound + NobleNative.layoutConstants ({a} * S + {b}) +\n\
         -- NobleRegionBridge.BridgeProgramClass over exact sourceProg, postSpec, and artifactBytes):\n\
         -- theorem {theorem_name} :\n\
         --   {VCGEN_OBLIGATION_CONST}\n\
         --     {VCGEN_DEF_SOURCE_PROG} {VCGEN_DEF_POST_SPEC}\n\
         --     {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B} {VCGEN_DEF_ARTIFACT_BYTES}\n",
        spec.target_abi()
    )
}

impl ConsumerNativeRefineStatement {
    /// Builds a consumer-owned [`ConsumerNativeRefineStatement`] after strictly validating
    /// untrusted hints and loader-view executable bytes against the consumer-parsed [`AnnotatedNssaSpec`].
    pub fn build(
        spec: AnnotatedNssaSpec,
        hints: &UntrustedLocationHints,
        loader_rx_bytes: &[u8],
    ) -> Result<Self, VcGenRefineError> {
        let UntrustedLocationHints {
            claimed_fn_name,
            claimed_ssa_blake3,
            claimed_text_blake3,
            claimed_text_bytes,
            epilogue_offset,
            spill_frame_bytes,
            callee_saved_mask,
            fragment_offsets,
        } = hints;

        if claimed_fn_name != spec.fn_name() {
            return Err(VcGenRefineError::new(
                E_VCGEN_SPEC_MISMATCH,
                format!(
                    "untrusted hint fn_name `{claimed_fn_name}` disagrees with consumer-parsed `{}`",
                    spec.fn_name()
                ),
            ));
        }
        if let (Some(hint_ssa), Some(auth_ssa)) =
            (*claimed_ssa_blake3, spec.authoritative_ssa_blake3())
        {
            if hint_ssa != auth_ssa {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!(
                        "untrusted hint ssa_blake3 `{}` disagrees with consumer-parsed `{}`",
                        encode_hex(&hint_ssa),
                        encode_hex(&auth_ssa)
                    ),
                ));
            }
        }
        if *spill_frame_bytes % 16 != 0 {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!("spill_frame_bytes ({spill_frame_bytes}) is not 16-byte System V aligned"),
            ));
        }
        if *spill_frame_bytes > spec.max_stack_bytes() {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!(
                    "spill_frame_bytes ({spill_frame_bytes}) exceeds ABI max_stack_bytes ({})",
                    spec.max_stack_bytes()
                ),
            ));
        }
        if (*callee_saved_mask & !CALLEE_SAVED_VALID_MASK) != 0
            || (*callee_saved_mask & !spec.callee_saved_mask()) != 0
        {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!(
                    "hint callee_saved_mask 0x{callee_saved_mask:04x} exceeds ABI mask 0x{:04x}",
                    spec.callee_saved_mask()
                ),
            ));
        }

        let artifact_blake3 = *blake3::hash(loader_rx_bytes).as_bytes();
        if let Some(hint_text_b3) = *claimed_text_blake3 {
            if hint_text_b3 != artifact_blake3 {
                return Err(VcGenRefineError::new(
                    E_VCGEN_TAMPERED_BYTES,
                    format!(
                        "loader-view code BLAKE3 `{}` disagrees with hint `raw_text_blake3` `{}`",
                        encode_hex(&artifact_blake3),
                        encode_hex(&hint_text_b3)
                    ),
                ));
            }
        }

        let image_binding = ValidatedImageBinding::check(
            loader_rx_bytes,
            *claimed_text_bytes,
            fragment_offsets,
            *epilogue_offset,
        )
        .map_err(|err| {
            let mapped_code = match err.code {
                E_IMAGE_FRAGMENT_DISPLACED
                | E_IMAGE_FRAGMENT_DUPLICATE
                | E_IMAGE_INVALID_JUMP_TARGET
                | E_IMAGE_UNDECLARED_BRANCH_TARGET => E_VCGEN_HINT_DISPLACED,
                E_IMAGE_LOADER_BYTES_MISMATCH
                | E_IMAGE_EXTRA_EXEC_BYTES
                | E_IMAGE_UNDECODABLE_GAP
                | E_IMAGE_UNDECODABLE_INSTRUCTION => E_VCGEN_TAMPERED_BYTES,
                _ => E_VCGEN_HINT_DISPLACED,
            };
            VcGenRefineError::new(mapped_code, format!("image binding failed ({}): {}", err.code, err.message))
        })?;

        let claim_id = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_CLAIM_ID_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&spec.spec_id());
            h.update(&spec.contract_id());
            h.update(&spec.abi_id());
            h.update(&artifact_blake3);
            *h.finalize().as_bytes()
        };

        let certified_bound_blake3 =
            compute_certified_bound_commitment(&claim_id, &artifact_blake3, spec.proven_bound());

        let theorem_name = format!("noble_optb_{}_vcgen_refine_sound", spec.fn_name());
        let lean_statement_source = render_consumer_lean_statement(
            &spec,
            &theorem_name,
            &certified_bound_blake3,
            loader_rx_bytes,
            *spill_frame_bytes,
            *callee_saved_mask,
        );

        let stmt_blake3 = {
            let mut h = blake3::Hasher::new();
            h.update(VCGEN_STMT_DIGEST_DOMAIN.as_bytes());
            h.update(&[0u8]);
            h.update(&spec.spec_id());
            h.update(&spec.contract_id());
            h.update(&spec.abi_id());
            h.update(&spec.pre_blake3());
            h.update(&spec.post_blake3());
            h.update(&spec.inv_blake3());
            h.update(&spec.loop_measure_blake3());
            h.update(&spec.preflight_summary().vc_bundle_blake3());
            h.update(&artifact_blake3);
            h.update(&image_binding.binding_blake3());
            h.update(&claim_id);
            h.update(&certified_bound_blake3);
            h.update(&spec.linear_bound().a().to_le_bytes());
            h.update(&spec.linear_bound().b().to_le_bytes());
            h.update(&spec.linear_bound().max_s().to_le_bytes());
            h.update(&spill_frame_bytes.to_le_bytes());
            h.update(&callee_saved_mask.to_le_bytes());
            h.update(&(theorem_name.len() as u64).to_le_bytes());
            h.update(theorem_name.as_bytes());
            h.update(&(lean_statement_source.len() as u64).to_le_bytes());
            h.update(lean_statement_source.as_bytes());
            *h.finalize().as_bytes()
        };

        let authority_token = ConsumerAuthorityToken::mint_consumer_owned(stmt_blake3)
            .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?;

        Ok(Self {
            spec,
            image_binding,
            loader_rx_bytes: loader_rx_bytes.to_vec(),
            artifact_blake3,
            claim_id,
            certified_bound_blake3,
            theorem_name,
            lean_statement_source,
            stmt_blake3,
            authority_token,
            spill_frame_bytes: *spill_frame_bytes,
            callee_saved_mask: *callee_saved_mask,
        })
    }

    pub fn spec(&self) -> &AnnotatedNssaSpec {
        &self.spec
    }

    pub fn image_binding(&self) -> &ValidatedImageBinding {
        &self.image_binding
    }

    pub fn loader_rx_bytes(&self) -> &[u8] {
        &self.loader_rx_bytes
    }

    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    pub const fn claim_id(&self) -> [u8; 32] {
        self.claim_id
    }

    pub const fn certified_bound_blake3(&self) -> [u8; 32] {
        self.certified_bound_blake3
    }

    pub fn theorem_name(&self) -> &str {
        &self.theorem_name
    }

    pub fn lean_statement_source(&self) -> &str {
        &self.lean_statement_source
    }

    pub const fn stmt_blake3(&self) -> [u8; 32] {
        self.stmt_blake3
    }

    pub const fn authority_token(&self) -> ConsumerAuthorityToken {
        self.authority_token
    }

    pub const fn spill_frame_bytes(&self) -> u64 {
        self.spill_frame_bytes
    }

    pub const fn callee_saved_mask(&self) -> u16 {
        self.callee_saved_mask
    }

    /// Builds the exact consumer-owned Option B theorem type AST checked by `option_b_dag`,
    /// directly binding `NobleNativeRefineVcObligation` to the consumer-parsed `SWBreakProg`,
    /// consumer-compiled `@post` Lean predicate, linear native instruction bound `(boundA, boundB)`,
    /// and exact loader-view `artifactBytes`.
    pub fn build_expected_statement_ast(&self) -> OptionBNoStdExprAst {
        OptionBNoStdExprAst::app_chain(
            OptionBNoStdExprAst::Const(VCGEN_OBLIGATION_CONST.to_string()),
            vec![
                OptionBNoStdExprAst::Const(VCGEN_DEF_SOURCE_PROG.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_POST_SPEC.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_BOUND_A.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_BOUND_B.to_string()),
                OptionBNoStdExprAst::Const(VCGEN_DEF_ARTIFACT_BYTES.to_string()),
            ],
        )
    }

    /// Builds the full consumer-owned [`NoStdOptionBBinding`] with C1 value-binding closure
    /// over all 10 consumer defs (`artifact_bytes`, `post_spec`, `source_prog`, `bound_a`,
    /// `bound_b`, `post_blake3`, `certified_bound_blake3`, `spec_id`, `contract_id`, `abi_id`).
    pub fn to_nostd_option_b_binding(
        &self,
        pinned_base_decls: BTreeMap<String, [u8; 32]>,
        max_export_bytes: usize,
    ) -> NoStdOptionBBinding {
        let expected_defs = vec![
            // Ordered by diagnostic specificity: code bytes -> @post -> sourceProg -> ProvenBound -> 4-layer IDs.
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_ARTIFACT_BYTES.to_string(),
                expected: OptionBNoStdExpectedDefValue::ByteListMatchingBlake3 {
                    layout: ByteListLayout::FlatU8,
                    expected_blake3: self.artifact_blake3,
                    expected_len: self.loader_rx_bytes.len(),
                },
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_POST_SPEC.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    build_post_spec_expr_ast(&self.spec.parsed_post_clauses),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_POST_BLAKE3.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.post_blake3())),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_INV_BLAKE3.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.inv_blake3())),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_LOOP_MEASURE_BLAKE3.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.loop_measure_blake3())),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_SOURCE_PROG.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    self.spec.source_prog.to_expr_ast(),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_BOUND_A.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(nat_ofnat_ast(
                    self.spec.linear_bound().a(),
                )),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_BOUND_B.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(nat_ofnat_ast(
                    self.spec.linear_bound().b(),
                )),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_CERTIFIED_BOUND_BLAKE3.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.certified_bound_blake3)),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_SPEC_ID.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.spec_id())),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_CONTRACT_ID.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.contract_id())),
                ),
            },
            OptionBNoStdExpectedDef {
                name: VCGEN_DEF_ABI_ID.to_string(),
                expected: OptionBNoStdExpectedDefValue::ExactDefValueAst(
                    OptionBNoStdExprAst::StrVal(encode_hex(&self.spec.abi_id())),
                ),
            },
        ];

        NoStdOptionBBinding {
            theorem_name: self.theorem_name.clone(),
            expected_statement: self.build_expected_statement_ast(),
            expected_defs,
            pinned_base_decls,
            // Protect the consumer contract predicate namespace AND explicitly ban the
            // retired vacuous `NobleVcGenRefineWitness` namespace. All semantic definitions
            // referenced by `NobleNativeRefineVcObligation` and `expected_defs` are
            // transitively Merkle-pinned in `pinned_base_decls` and enforced by C1 Step 2
            // + Step 6 (value-binding closure), while proof-term helper lemmas from
            // `NobleNssaVcGen.*` / `NobleNative.*` / `NobleRegionBridge.*` are independently
            // typechecked from first principles by `NoStdLeanKernel`.
            protected_namespaces: vec![
                "NobleNativeRefineVcObligation".to_string(),
                "NobleVcGenRefineWitness".to_string(),
            ],
            max_export_bytes,
        }
    }
}

/// Sealed `#![no_std]` certification receipt minted ONLY by [`verify_native_refine_export_nostd`]
/// after BOTH Option B C1 AST/DAG audit AND `#![no_std]` CIC kernel typechecking succeed.
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertifiedNativeRefineReceipt {
    fn_name: String,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    claim_id: [u8; 32],
    artifact_blake3: [u8; 32],
    stmt_blake3: [u8; 32],
    certified_bound_blake3: [u8; 32],
    export_blake3: [u8; 32],
    proven_bound: ProvenBound,
    checked_export: CheckedExportReceipt,
    admission_capability: AdmissionCapability,
    receipt_blake3: [u8; 32],
}

impl CertifiedNativeRefineReceipt {
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub const fn spec_id(&self) -> [u8; 32] {
        self.spec_id
    }

    pub const fn contract_id(&self) -> [u8; 32] {
        self.contract_id
    }

    pub const fn abi_id(&self) -> [u8; 32] {
        self.abi_id
    }

    pub const fn claim_id(&self) -> [u8; 32] {
        self.claim_id
    }

    pub const fn artifact_blake3(&self) -> [u8; 32] {
        self.artifact_blake3
    }

    pub const fn stmt_blake3(&self) -> [u8; 32] {
        self.stmt_blake3
    }

    pub const fn certified_bound_blake3(&self) -> [u8; 32] {
        self.certified_bound_blake3
    }

    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    pub fn proven_bound(&self) -> &ProvenBound {
        &self.proven_bound
    }

    pub fn checked_export(&self) -> &CheckedExportReceipt {
        &self.checked_export
    }

    pub fn admission_capability(&self) -> &AdmissionCapability {
        &self.admission_capability
    }

    pub const fn receipt_blake3(&self) -> [u8; 32] {
        self.receipt_blake3
    }
}

fn def_str_val_matches(dag: &ExportDag, def_name: &str, expected: &str) -> bool {
    let Some(decl) = dag.get_decl_by_str(def_name) else {
        return false;
    };
    let Some(val_id) = decl.value_expr else {
        return false;
    };
    matches!(dag.get_expr(val_id), Some(ExportExpr::Lit(ExportLit::StrVal(s))) if s == expected)
}

fn classify_def_value_mismatch(
    statement: &ConsumerNativeRefineStatement,
    raw_ndjson: &[u8],
    max_export_bytes: usize,
    msg: &str,
) -> &'static str {
    if msg.contains(VCGEN_DEF_POST_SPEC) || msg.contains(VCGEN_DEF_POST_BLAKE3) {
        return E_VCGEN_POST_UNPROVED;
    }
    if msg.contains(VCGEN_DEF_INV_BLAKE3) {
        return E_VCGEN_INV_PRESERVATION_FAILED;
    }
    if msg.contains(VCGEN_DEF_LOOP_MEASURE_BLAKE3) {
        return E_VCGEN_MEASURE_NON_DECREASING;
    }
    if msg.contains(VCGEN_DEF_BOUND_A)
        || msg.contains(VCGEN_DEF_BOUND_B)
        || msg.contains(VCGEN_DEF_CERTIFIED_BOUND_BLAKE3)
    {
        return E_VCGEN_BOUND_MISMATCH;
    }
    if let Ok(dag) = ExportDag::parse_ndjson(raw_ndjson, max_export_bytes) {
        if !def_str_val_matches(
            &dag,
            VCGEN_DEF_POST_BLAKE3,
            &encode_hex(&statement.spec().post_blake3()),
        ) {
            return E_VCGEN_POST_UNPROVED;
        }
        if !def_str_val_matches(
            &dag,
            VCGEN_DEF_CERTIFIED_BOUND_BLAKE3,
            &encode_hex(&statement.certified_bound_blake3()),
        ) {
            return E_VCGEN_BOUND_MISMATCH;
        }
    }
    E_VCGEN_SPEC_MISMATCH
}

fn classify_proof_kernel_error(
    statement: &ConsumerNativeRefineStatement,
    raw_ndjson: &[u8],
    max_export_bytes: usize,
    err: ProofKernelError,
) -> VcGenRefineError {
    match err {
        ProofKernelError::OptionBAudit(e) => {
            let mapped = match e.code {
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH => E_VCGEN_TAMPERED_BYTES,
                E_NOSTD_OPTB_DEF_VALUE_MISMATCH => {
                    classify_def_value_mismatch(statement, raw_ndjson, max_export_bytes, &e.message)
                }
                E_NOSTD_OPTB_STMT_MISMATCH
                | E_NOSTD_OPTB_THEOREM_MISSING
                | E_NOSTD_OPTB_FORBIDDEN_AXIOM => E_VCGEN_POST_UNPROVED,
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH
                | E_NOSTD_OPTB_UNBOUND_CONST
                | E_NOSTD_OPTB_PARSE_INVALID => E_VCGEN_SPEC_MISMATCH,
                _ => E_VCGEN_POST_UNPROVED,
            };
            VcGenRefineError::new(
                mapped,
                format!("Option B C1 audit failed ({}): {}", e.code, e.message),
            )
        }
        ProofKernelError::KernelCheck(e) => VcGenRefineError::new(
            E_VCGEN_POST_UNPROVED,
            format!("NoStdLeanKernel CIC check failed ({}): {}", e.code, e.message),
        ),
        ProofKernelError::Sandbox(e) => VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("sandbox error ({}): {}", e.code, e.message),
        ),
    }
}

/// Verifies an untrusted Option B `leanexport` NDJSON proof against a consumer-owned
/// [`ConsumerNativeRefineStatement`] inside `#![no_std]` (`option_b_dag` +
/// `lean_kernel_nostd::NoStdLeanKernel`), enforces `certified_bound_blake3`, and mints a
/// private-constructor [`CertifiedNativeRefineReceipt`] carrying an [`AdmissionCapability`].
pub fn verify_native_refine_export_nostd(
    statement: &ConsumerNativeRefineStatement,
    raw_ndjson: &[u8],
    pinned_base_decls: BTreeMap<String, [u8; 32]>,
    expected_certified_bound_blake3: &[u8; 32],
    limits: &KernelCheckLimits,
    max_export_bytes: usize,
) -> Result<CertifiedNativeRefineReceipt, VcGenRefineError> {
    if statement.certified_bound_blake3() != *expected_certified_bound_blake3 {
        return Err(VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            format!(
                "consumer statement certified_bound_blake3 `{}` disagrees with expected `{}`",
                encode_hex(&statement.certified_bound_blake3()),
                encode_hex(expected_certified_bound_blake3)
            ),
        ));
    }
    // Never-Regress Invariant #5: every compiled-in real semantic pin (`NobleNativeRefineVcObligation`,
    // `NobleNssaVcGen.vcGen`, `NobleNssaVcGen.AllVCs`, `NobleNative.Refine.validateBound`,
    // `NobleNative.imageBytes`, `NobleNative.layoutConstants`, `NobleRegionBridge.BridgeProgramClass`,
    // `NobleBoundedBreakSem.SWBreakProg`, and all Lean 4.35 prelude anchors) MUST match the exact
    // compiled-in `PINNED_VCGEN_REFINE_BASE_DECLS` — callers can NEVER omit or override base pins!
    let compiled_in = compiled_in_vcgen_pinned_base_decls();
    for (required_name, expected_digest) in &compiled_in {
        match pinned_base_decls.get(required_name) {
            Some(actual) if actual == expected_digest => {}
            Some(actual) => {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!(
                        "pinned_base_decls override rejected for `{required_name}`: caller `{}` != compiled-in `{}`",
                        encode_hex(actual),
                        encode_hex(expected_digest)
                    ),
                ));
            }
            None => {
                return Err(VcGenRefineError::new(
                    E_VCGEN_SPEC_MISMATCH,
                    format!(
                        "pinned_base_decls omits required compiled-in semantic anchor `{required_name}`"
                    ),
                ));
            }
        }
    }

    let recomputed_bound_b3 = compute_certified_bound_commitment(
        &statement.claim_id(),
        &statement.artifact_blake3(),
        statement.spec().proven_bound(),
    );
    if recomputed_bound_b3 != statement.certified_bound_blake3() {
        return Err(VcGenRefineError::new(
            E_VCGEN_BOUND_MISMATCH,
            "recomputed ProvenBound commitment disagrees with statement certified_bound_blake3",
        ));
    }

    let binding = statement.to_nostd_option_b_binding(pinned_base_decls, max_export_bytes);
    let kernel = NoStdLeanKernel::new();
    let checked_export = ProofKernelPort::verify_option_b_export(&kernel, raw_ndjson, &binding, limits)
        .map_err(|err| classify_proof_kernel_error(statement, raw_ndjson, max_export_bytes, err))?;

    // Honest ReleaseProfile gating: `SpecVerified` admission is ONLY minted after C1 + CIC kernel
    // verified every compiled-in `NobleNssaVcGen` + `NobleNative.Refine` + `NobleRegionBridge` anchor!
    if checked_export.verified_base_decls() < compiled_in.len() {
        return Err(VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!(
                "checked export verified only {} base decls (required >= {} compiled-in semantic pins)",
                checked_export.verified_base_decls(),
                compiled_in.len()
            ),
        ));
    }

    // Mint AdmissionCapability via ConsumerAdmissionPolicy with explicit NobleRegionBridge transfer rule
    // scoped honestly to `ReleaseProfile::SpecVerified`.
    let bridge_ref = canonical_bridge_theorem_ref();
    let mut transferred = BTreeSet::new();
    for prop in BridgeTransferredProperty::required_for_profile(ReleaseProfile::SpecVerified) {
        transferred.insert(*prop);
    }
    let bridge_rule = TrustedBridgeRule::new(
        BridgedSourceModel::NobleRegionMachine,
        AdmittedTargetModel::X86_64RegAllocLinked,
        bridge_ref.statement_blake3(),
        transferred,
    )
    .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?;

    let checker_digest = *blake3::hash(checked_export.kernel_id().as_bytes()).as_bytes();
    let mut policy = ConsumerAdmissionPolicy::strict(checker_digest)
        .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?
        .with_trusted_bridge(bridge_rule);
    policy.required_pinned_spec_id = Some(statement.spec().spec_id());

    let thm_ref = TheoremRef::new(
        VCGEN_REFINE_MODULE,
        statement.theorem_name(),
        statement.stmt_blake3(),
    )
    .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?;

    let identities = EvidenceIdentities {
        kernel_name: statement.spec().fn_name().to_string(),
        artifact_blake3: statement.artifact_blake3(),
        source_ssa_blake3: match statement.spec().authoritative_ssa_blake3() {
            Some(h) => h,
            None => statement.spec().stripped_body_blake3(),
        },
        spec_id: Some(statement.spec().spec_id()),
        checker_digest,
        statement_authority: statement.authority_token(),
    };
    let execution_model = ExecutionModel::BridgedToAdmitted {
        source_model: BridgedSourceModel::NobleRegionMachine,
        target_model: AdmittedTargetModel::X86_64RegAllocLinked,
        bridge_theorem: bridge_ref,
    };
    let adapter_meta = AdapterSoundnessMeta {
        stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
        entry_precondition: EntryPreconditionWitness::Inhabited(thm_ref.clone()),
        resource_observer: ResourceObserverKind::ConcreteComputable,
    };
    let properties = EstablishedProperties {
        return_value: PropertyStatus::Established(thm_ref.clone()),
        final_memory: CallerVisibleMemoryObligations::none_established(),
        spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
            spec_id: statement.spec().spec_id(),
            behavioral_spec_ref: thm_ref.clone(),
        }),
        termination: PropertyStatus::Established(thm_ref.clone()),
        execution_bound: ResourceEvidence::Proven(Box::new(
            statement.spec().proven_bound().clone(),
        )),
        access_safety: PropertyStatus::Established(thm_ref.clone()),
        abi_restoration: PropertyStatus::Established(thm_ref),
        leakage: None,
    };
    let research = ResearchEvidence::new(
        identities,
        execution_model,
        ProofScope::UnboundedSymbolic,
        adapter_meta,
        properties,
    )
    .map_err(|e| VcGenRefineError::new(E_VCGEN_SPEC_MISMATCH, e.message))?;

    let admission_capability = policy
        .authorize(&research, ReleaseProfile::SpecVerified)
        .map_err(|e| VcGenRefineError::new(E_VCGEN_POST_UNPROVED, e.message))?;

    let fn_name = statement.spec().fn_name().to_string();
    let spec_id = statement.spec().spec_id();
    let contract_id = statement.spec().contract_id();
    let abi_id = statement.spec().abi_id();
    let claim_id = statement.claim_id();
    let artifact_blake3 = statement.artifact_blake3();
    let stmt_blake3 = statement.stmt_blake3();
    let certified_bound_blake3 = statement.certified_bound_blake3();
    let export_blake3 = checked_export.export_blake3();
    let proven_bound = statement.spec().proven_bound().clone();

    let receipt_blake3 = {
        let mut h = blake3::Hasher::new();
        h.update(VCGEN_RECEIPT_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(&(fn_name.len() as u64).to_le_bytes());
        h.update(fn_name.as_bytes());
        h.update(&spec_id);
        h.update(&contract_id);
        h.update(&abi_id);
        h.update(&claim_id);
        h.update(&artifact_blake3);
        h.update(&stmt_blake3);
        h.update(&certified_bound_blake3);
        h.update(&export_blake3);
        h.update(&proven_bound.digest_blake3());
        h.update(&checked_export.theorem_type_blake3());
        h.update(&admission_capability.capability_blake3());
        *h.finalize().as_bytes()
    };

    Ok(CertifiedNativeRefineReceipt {
        fn_name,
        spec_id,
        contract_id,
        abi_id,
        claim_id,
        artifact_blake3,
        stmt_blake3,
        certified_bound_blake3,
        export_blake3,
        proven_bound,
        checked_export,
        admission_capability,
        receipt_blake3,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const MEM_FILL_ANNOTATED: &str = "\
@pre readable_const 0 8\n\
@post ret == %len\n\
@post forall %j in 0..%len: mem.u8[%out + %j] == (%val & 255)\n\
@post writes_only %out[0..%len)\n\
fn noble_mem_fill(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {\n\
  %c255 = const 255\n\
  %byte = i64.and %val, %c255\n\
  @inv %i <= %len\n\
  @inv forall %j in 0..%i: mem.u8[%out + %j] == %byte\n\
  @inv writes_only %out[0..%i)\n\
  for %i in 0..%len {\n\
    buf.store.u8 %out, %i, %byte\n\
  }\n\
  ret %len\n\
}\n";

    // Verbatim 47-byte x86-64 machine code for NoblePilot.MemFill (5 fragments).
    const MEM_FILL_BYTES: [u8; 47] = [
        0x49, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x49, 0x89, 0xc8, 0x4d, 0x89, 0xc2, 0x49, 0x81, 0xe2,
        0xff, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x4d, 0x39, 0xc8, 0x0f, 0x83, 0x0c, 0x00, 0x00,
        0x00, 0x47, 0x88, 0x14, 0x03, 0x49, 0xff, 0xc0, 0xe9, 0xeb, 0xff, 0xff, 0xff, 0x4c, 0x89,
        0xc8, 0xc3,
    ];

    fn mem_fill_hints() -> UntrustedLocationHints {
        UntrustedLocationHints {
            claimed_fn_name: "noble_mem_fill".to_string(),
            claimed_ssa_blake3: None,
            claimed_text_blake3: Some(*blake3::hash(&MEM_FILL_BYTES).as_bytes()),
            claimed_text_bytes: 47,
            epilogue_offset: 0x2b,
            spill_frame_bytes: 0,
            callee_saved_mask: 0,
            fragment_offsets: vec![
                HintFragment {
                    offset: 0x00,
                    len: 22,
                    bytes: MEM_FILL_BYTES[0..22].to_vec(),
                    jump_targets: vec![],
                },
                HintFragment {
                    offset: 0x16,
                    len: 9,
                    bytes: MEM_FILL_BYTES[22..31].to_vec(),
                    jump_targets: vec![0x2b],
                },
                HintFragment {
                    offset: 0x1f,
                    len: 4,
                    bytes: MEM_FILL_BYTES[31..35].to_vec(),
                    jump_targets: vec![],
                },
                HintFragment {
                    offset: 0x23,
                    len: 8,
                    bytes: MEM_FILL_BYTES[35..43].to_vec(),
                    jump_targets: vec![0x16],
                },
                HintFragment {
                    offset: 0x2b,
                    len: 4,
                    bytes: MEM_FILL_BYTES[43..47].to_vec(),
                    jump_targets: vec![],
                },
            ],
        }
    }

    #[test]
    fn parse_annotated_spec_and_build_consumer_statement() {
        let bound = LinearInsnBound::new(30, 6, 1_000_000).expect("valid 30*S+6 bound");
        let spec = AnnotatedNssaSpec::parse(MEM_FILL_ANNOTATED, bound, 0, 0)
            .expect("parse mem_fill annotated spec");
        assert_eq!(spec.fn_name(), "noble_mem_fill");
        assert_eq!(spec.pre_clauses().len(), 1);
        assert_eq!(spec.post_clauses().len(), 3);
        assert_eq!(spec.inv_clauses().len(), 3);
        assert!(spec.has_loop());
        assert_eq!(
            spec.proven_bound().unit(),
            ResourceUnit::InclusiveNativeInstructions
        );
        assert_eq!(
            spec.proven_bound().accounting_rule(),
            AccountingRule::InclusiveNativeInsnCount
        );

        let hints = mem_fill_hints();
        let stmt = ConsumerNativeRefineStatement::build(spec, &hints, &MEM_FILL_BYTES)
            .expect("build consumer native refine statement");
        assert_eq!(stmt.theorem_name(), "noble_optb_noble_mem_fill_vcgen_refine_sound");
        assert!(stmt.lean_statement_source().contains("NobleNssaVcGen"));
        assert!(stmt.lean_statement_source().contains("NobleNative.Refine.validateBound"));
        assert!(stmt.lean_statement_source().contains("NobleRegionBridge.BridgeProgramClass"));
        assert!(stmt.lean_statement_source().contains("noble_optb_source_prog"));
        assert!(stmt.lean_statement_source().contains("noble_optb_post_spec"));
        assert!(!VCGEN_OBLIGATION_PREAMBLE_LEAN.contains("NobleVcGenRefineWitness"));
        assert!(stmt.authority_token().is_consumer_owned());
        assert_ne!(stmt.stmt_blake3(), [0u8; 32]);
        assert_ne!(stmt.certified_bound_blake3(), [0u8; 32]);
    }

    #[test]
    fn rejects_bound_u64_max_and_overflow_fail_closed() {
        let e1 = LinearInsnBound::new(u64::MAX, 1, 10).expect_err("u64::MAX slope rejected");
        assert_eq!(e1.code, E_VCGEN_BOUND_MISMATCH);
        let e2 = LinearInsnBound::new(10, u64::MAX, 10).expect_err("u64::MAX offset rejected");
        assert_eq!(e2.code, E_VCGEN_BOUND_MISMATCH);
        let e3 = LinearInsnBound::new(u64::MAX / 2, 10, 4).expect_err("mul overflow rejected");
        assert_eq!(e3.code, E_VCGEN_BOUND_MISMATCH);
        let e4 = LinearInsnBound::new(0, 0, 10).expect_err("vacuous 0*S+0 rejected");
        assert_eq!(e4.code, E_VCGEN_BOUND_MISMATCH);
    }

    #[test]
    fn rejects_tampered_bytes_and_displaced_hints() {
        let bound = LinearInsnBound::new(30, 6, 1_000_000).expect("valid bound");
        let spec = AnnotatedNssaSpec::parse(MEM_FILL_ANNOTATED, bound, 0, 0).expect("spec");
        let hints = mem_fill_hints();

        // 1-bit byte tamper -> E_VCGEN_TAMPERED_BYTES
        let mut bad_bytes = MEM_FILL_BYTES;
        bad_bytes[15] ^= 0x01;
        let err_tamper = ConsumerNativeRefineStatement::build(spec.clone(), &hints, &bad_bytes)
            .expect_err("1-bit byte tamper must fail closed");
        assert_eq!(err_tamper.code, E_VCGEN_TAMPERED_BYTES);

        // Displaced/swapped fragment offset -> E_VCGEN_HINT_DISPLACED
        let mut displaced = hints.clone();
        displaced.fragment_offsets.swap(1, 2);
        let err_disp = ConsumerNativeRefineStatement::build(spec.clone(), &displaced, &MEM_FILL_BYTES)
            .expect_err("displaced fragment must fail closed");
        assert_eq!(err_disp.code, E_VCGEN_HINT_DISPLACED);

        // Duplicate fragment offset -> E_VCGEN_HINT_DISPLACED
        let mut dup = hints;
        dup.fragment_offsets[2].offset = dup.fragment_offsets[1].offset;
        let err_dup = ConsumerNativeRefineStatement::build(spec, &dup, &MEM_FILL_BYTES)
            .expect_err("duplicate fragment offset must fail closed");
        assert_eq!(err_dup.code, E_VCGEN_HINT_DISPLACED);
    }

    #[test]
    fn rejects_missing_post_or_orphan_inv() {
        let bound = LinearInsnBound::new(10, 4, 100).expect("valid bound");
        let no_post = "fn f(%x: i64) -> i64 {\n  ret %x\n}\n";
        let err = AnnotatedNssaSpec::parse(no_post, bound, 0, 0)
            .expect_err("missing @post must fail closed");
        assert_eq!(err.code, E_VCGEN_POST_UNPROVED);

        let orphan_inv = "@post ret == %x\nfn f(%x: i64) -> i64 {\n  @inv %x >= 0\n  ret %x\n}\n";
        let err2 = AnnotatedNssaSpec::parse(orphan_inv, bound, 0, 0)
            .expect_err("orphan @inv must fail closed");
        assert_eq!(err2.code, E_VCGEN_SPEC_MISMATCH);
    }

    #[test]
    fn p2_9_rejects_writes_only_non_rsi_and_excessive_for_nesting_depth() {
        let bound = LinearInsnBound::new(10, 4, 100).expect("valid bound");

        // `writes_only %src[0..%len)` where `%src` is arg 0 (`rdi`, NOT `rsi`) MUST fail closed!
        let bad_writes_only = "\
@post writes_only %src[0..%len)
@post ret == %len
fn bad_wo(%src: i64, %dst: i64, %len: i64) -> i64 {
  ret %len
}
";
        let err = AnnotatedNssaSpec::parse(bad_writes_only, bound, 0, 0)
            .expect_err("writes_only on non-rsi buffer param must fail closed");
        assert_eq!(err.code, E_VCGEN_POST_UNPROVED);

        // Deeply nested `for` blocks (> MAX_SW_BREAK_DEPTH = 32) MUST fail closed cleanly!
        let mut lines: Vec<String> = Vec::new();
        for i in 0..35usize {
            lines.push(format!("for %i{i} in 0..%len {{"));
        }
        for _ in 0..35usize {
            lines.push("}".to_string());
        }
        lines.push("ret %len".to_string());
        lines.push("}".to_string());
        let mut pos = 0usize;
        let mut slots = BTreeMap::new();
        slots.insert("%len".to_string(), 0u64);
        let mut next_slot = 1u64;
        let mut ret_slot = None;
        let err_depth = super::parse_sw_break_block(
            &lines,
            &mut pos,
            &mut slots,
            &mut next_slot,
            &mut ret_slot,
            true,
            0,
        )
        .expect_err("for-loop nesting > 32 must fail closed");
        assert_eq!(err_depth.code, E_VCGEN_SPEC_MISMATCH);
    }

    #[test]
    fn bounded_loop_vcgen_generates_termination_measure_and_rejects_broken_inv_and_measure() {
        let bound = LinearInsnBound::new(30, 6, 1_000_000).expect("valid bound");
        let with_decreases = MEM_FILL_ANNOTATED.replace(
            "@inv writes_only %out[0..%i)\n",
            "@inv writes_only %out[0..%i)\n  @decreases %len - %i\n",
        );
        let spec = AnnotatedNssaSpec::parse(&with_decreases, bound, 0, 0)
            .expect("valid annotated loop with @decreases");
        assert_eq!(spec.loop_vc_plans().len(), 1);
        let plan = &spec.loop_vc_plans()[0];
        assert_eq!(plan.iter_var(), "%i");
        assert_eq!(plan.count_var(), "%len");
        assert_eq!(plan.termination_measure().canonical_expr(), "%len - %i");
        assert!(plan.termination_measure().explicit_annotation());
        assert!(plan.termination_measure().well_founded_nat());
        assert_eq!(plan.obligations().len(), 4);
        assert_eq!(
            spec.preflight_summary().verification_stage(),
            VCGEN_STAGE_STATIC_PREFLIGHT_ONLY
        );
        assert!(!spec.preflight_summary().execution_admitted());
        assert_eq!(spec.preflight_summary().bounded_loop_count(), 1);
        assert_eq!(spec.preflight_summary().generated_vc_count(), 4);
        assert!(spec.preflight_summary().all_measures_strictly_decreasing());

        // Mutated @inv violating loop preservation: claims mem.u8 == 0 when loop stores %byte
        let mutated_inv = MEM_FILL_ANNOTATED.replace(
            "@inv forall %j in 0..%i: mem.u8[%out + %j] == %byte",
            "@inv forall %j in 0..%i: mem.u8[%out + %j] == 0",
        );
        let err_inv = AnnotatedNssaSpec::parse(&mutated_inv, bound, 0, 0)
            .expect_err("mutated @inv violating loop preservation must fail closed");
        assert_eq!(err_inv.code, E_VCGEN_INV_PRESERVATION_FAILED);

        // Mutated @inv bound `%i <= 0` violating loop preservation on 0 -> 1
        let mutated_bound = MEM_FILL_ANNOTATED.replace("@inv %i <= %len", "@inv %i <= 0");
        let err_bnd = AnnotatedNssaSpec::parse(&mutated_bound, bound, 0, 0)
            .expect_err("mutated @inv %i <= 0 must fail closed");
        assert_eq!(err_bnd.code, E_VCGEN_INV_PRESERVATION_FAILED);

        // Non-decreasing @decreases %i rejected fail-closed
        let bad_decreases = MEM_FILL_ANNOTATED.replace(
            "@inv writes_only %out[0..%i)\n",
            "@inv writes_only %out[0..%i)\n  @decreases %i\n",
        );
        let err_dec = AnnotatedNssaSpec::parse(&bad_decreases, bound, 0, 0)
            .expect_err("non-decreasing @decreases %i must fail closed");
        assert_eq!(err_dec.code, E_VCGEN_MEASURE_NON_DECREASING);
    }
}
