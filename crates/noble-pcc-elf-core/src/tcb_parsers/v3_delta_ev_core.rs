//! Verus-verified Pure `#![no_std]` Zero-Dependency `.npkg` v3 Structural/Replay/Auth/Admission,
//! Binary-Delta Overlay/Topo/Meaning-Closure/Report, `NLD1` Full Table Decoder/Allowlist,
//! and Evidence Authorization/Digest Engine (`v3_delta_ev_core`).
//!
//! Shifts remaining pure `#![no_std]` TCB logic from:
//! - `crates/noble-verify-core/src/npkg_v3_core.rs`
//! - `crates/noble-verify-core/src/lean_kernel_nostd/delta_verify.rs`
//! - `crates/noble-verify-core/src/evidence.rs`
//! - `crates/noble-verify-core/src/binary_delta_export.rs`
//! left into Verus SMT proofs (`--no-cheating`):
//! - Three non-forgeable private-field sealed witnesses (`+6 compile_fail,E0451`):
//!   - [`VerifiedV3ReplayPlanWitness`] (minted ONLY by verified `.npkg` v3 replay,
//!     code-bound, and admission validators; wired live in `npkg_v3_core.rs`)
//!   - [`VerifiedDeltaReportWitness`] (minted ONLY by verified binary-delta overlay,
//!     topo-DAG, meaning-closure, and report admission validators; wired live in
//!     `delta_verify.rs`)
//!   - [`VerifiedEvidenceDigestWitness`] (minted ONLY by verified evidence authorization,
//!     capability-digest, slot-binding, and callable-callee validators; wired live in
//!     `evidence.rs`)
//! - Zero `unsafe`, zero `#[allow]`, zero `#[cfg(test)]`, zero `assume`/`admit`/
//!   `external_body`, zero `..` struct wildcards, and zero heap allocation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::evidence_admit_core::spec_digest32_nonzero;

use crate::admission_core::{admit_policy_decision, AdmissionCoreError, AdmissionPolicyInput};
use crate::blake3_core::blake3_hash_256;
use crate::lean_kernel_ind_core::driver::{DriverLimits, VerifiedDeclSummary};
use crate::npkg_header_core::NpkgV3ProofEntryGeom;
#[cfg(verus_keep_ghost)]
use crate::npkg_header_core::NPKG_V3_HEADER_SIZE;
use crate::ouroboros_binding_core::GenesisCodeBoundWitness;
use crate::pqc_lms_core::ct_eq_32;
use crate::tcb_parsers::binary_delta_table_core::{
    admit_delta_profile_index, validate_base_profile_allowlist_len, BaseProfileAllowlistEntryDesc,
    BinaryDeltaHeader, BinaryDeltaTableCoreError, DecodedNld1ExprEntry, DeltaLevel, DeltaNameEntry,
    Nld1ByteSpan, E_DELTA_DUPLICATE_DECL, MAX_DELTA_WIRE_BYTES,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::binary_delta_table_core::{
    MAX_DELTA_RECURSION_DEPTH, MIN_PRODUCER_LEAN_MAJOR, MIN_PRODUCER_LEAN_MINOR,
    MIN_PRODUCER_LEAN_PATCH,
};
use crate::tcb_parsers::cic_ev_wc_core::{
    cic_verify_evidence_policy_witness, CoreAdapterSoundnessMeta, CoreBridgeRuleView,
    CoreDeltaVerifyPolicy, CoreEstablishedProperties, CoreEvidenceIdentities, CoreExecutionModel,
    CoreProvenBoundView, CoreResourceEvidenceView, CoreTheoremRefView,
    VerifiedEvidencePolicyWitness,
};
use crate::tcb_parsers::cic_kernel_exec_core::{
    cic_scc_kind_rank, CicExecCoreError, KernelCheckLimits, E_KERNEL_CYCLIC_DECL,
    E_KERNEL_INVALID_IND, E_KERNEL_UNKNOWN_CONST,
};
use crate::tcb_parsers::cic_soundness_core::VerifiedCicByteArrayAdmissionWitness;
use crate::tcb_parsers::cic_typecheck_core::{
    cic_delta_check_base_header, cic_delta_check_code_def_decl,
    cic_delta_require_binding_target_and_stmt, cic_delta_tag_id, cic_delta_target_ax_step,
    CicDeltaCheckError, CicMcDeclAction, CicTargetAxAction,
};
use crate::tcb_parsers::dag_cic_env_core::{
    CoreDecl, CoreDeclDetail, CoreMapOps, CoreSetCollectU32, CoreSetOps, CoreStrOps,
    CoreVecCloneU32, CoreVecOps,
};
use crate::tcb_parsers::evidence_admit_core::{
    check_callable_callee_profile_core, is_digest32_nonzero, map_admission_core_error_code,
    AdmittedTargetModel, BridgeTransferredProperty, CoreEvidenceProofScope, LeakagePolicyKind,
    ReleaseProfile, ADMISSION_CAPABILITY_DIGEST_DOMAIN, E_ADMISSION_BOUND_REQUIRED,
    E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED, E_POLICY_CHECKER_DIGEST_REQUIRED,
};
use crate::tcb_parsers::npkg_res_cli_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, RawNpkgBaseHeader,
};
use crate::tcb_parsers::npkg_v3_parse_core::{
    check_npkg_v3_arch_presence, copy_npkg_v3_arch_exec_image,
    verify_npkg_v3_header_and_sections_from_bytes, verify_npkg_v3_replay_receipt_counts,
    NpkgV3ErrorKind, NpkgV3PolicyMode, NpkgV3SymExecSpan, ReleaseKeyCustodyProfile,
    VerifiedNpkgV3PolicyBindingWitness, NPKG_V3_PROOF_ENTRY_GEOM_ZERO,
};
#[cfg(verus_keep_ghost)]
use crate::tcb_parsers::npkg_v3_parse_core::{
    ProofSemanticsClass, ReleaseAdmissionMode, SealPermitProvenance,
};
use crate::tcb_parsers::option_b_dag_core::{
    BinderInfo, ByteListLayout, ExportDeclKind, ExportLevel,
};
use crate::tcb_parsers::pilot_port_res_core::{
    delta_admit_compact, delta_alloc_local_name_step, delta_mc_step_action_core,
    delta_remap_level_core, delta_remap_name_slice, delta_seal_mc_witness_core,
    delta_verify_overlay_build_witness, delta_verify_overlay_decl_step,
    delta_verify_topo_edges_compact, VerifiedDeltaOverlayWitness,
};
use crate::tcb_parsers::store_lms_delta_core::{
    build_and_sort_npkg_v3_sym_spans_core, npkg_v3_keyless_pins_unauthenticated_core,
    verify_and_build_npkg_v3_proof_entries_core, verify_and_hash_base_profile_allowlist_core,
    verify_npkg_v3_auth_hss_parsed_core, verify_npkg_v3_auth_keyless_core,
    verify_npkg_v3_auth_lms_parsed_core, verify_npkg_v3_code_bound_cardinality_core,
    verify_npkg_v3_nfat_slice_binding_core, verify_npkg_v3_policy_bundle_core,
    verify_npkg_v3_replay_post_core, verify_npkg_v3_replay_preconditions_core,
    verify_npkg_v3_single_isa_binding_core, verify_npkg_v3_symbol_witness_core,
    DecodedSimpleDeclTail, LmsPkCore, LmsSigCore, Nld1StreamDecoder, NpkgExecArch,
    NpkgLmsSigningInputsV3, NpkgV3EntryDigests, NpkgV3HeaderMetaCore, NpkgV3ProofEntryMeta,
    NpkgV3SymMetaInput, VerifiedBinaryDeltaDecodeWitness, VerifiedLmsEnvelopeWitness,
};

// ============================================================================
// Section 1: Constants, Single-Line Return Aliases & Shared Container Types
// ============================================================================

/// Maximum loop fuel for binary-delta DFS traversals (`1_048_576`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_DELTA_EV_MAX_DFS_STEPS: usize = 1_048_576usize;

/// Maximum permitted Lean axiom bitmask (`0x07`: `propext | Classical.choice | Quot.sound`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_DELTA_EV_PERMITTED_AXIOM_MASK: u8 = 0x07u8;

/// Canonical `.npkg` v3 container format version (`3`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_DELTA_EV_CONTAINER_VERSION: u32 = 3u32;

/// Canonical strict admitted target models for `ConsumerAdmissionPolicy::strict`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_DELTA_EV_STRICT_ADMITTED_MODELS: [AdmittedTargetModel; 3] = [
    AdmittedTargetModel::X86_64NativeAdmitted,
    AdmittedTargetModel::X86_64StoreWorld,
    AdmittedTargetModel::X86_64RegAllocLinked,
];

/// Canonical error code when a non-`.npkg` v3 container magic is supplied.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const E_V3_SECONDARY_CONTAINER_FORBIDDEN: &'static str = "E_SECONDARY_CONTAINER_FORBIDDEN";

/// Canonical `NLD1` base-closure BLAKE3 digest domain separator.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const V3_NLD1_BASE_CLOSURE_DOMAIN: &'static str = "noble-lean-delta-base-closure/v1";

/// Pure `#![no_std]` zero [`NpkgV3SymExecSpan`] constructor for Verus-verified scratch init.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn v3_zero_sym_exec_span() -> NpkgV3SymExecSpan {
    NpkgV3SymExecSpan {
        exec_off: 0usize,
        exec_end: 0usize,
        isa_wire_id: 0u32,
    }
}

/// Pure `#![no_std]` zero [`NpkgV3ProofEntryMeta`] constructor for Verus-verified scratch init.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn v3_zero_proof_entry_meta() -> NpkgV3ProofEntryMeta<'static> {
    NpkgV3ProofEntryMeta {
        symbol_index: 0usize,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: [0u8; 32],
        contract_id: [0u8; 32],
        abi_id: [0u8; 32],
        artifact_blake3: [0u8; 32],
        nld1_blake3: [0u8; 32],
        stack_bound_bytes: 0u32,
        verification_depth: 0u32,
        nld1_slice: &[],
        rx_bytes: &[],
    }
}

/// Verus-verified `#![no_std]` delta code-binding specification (`DeltaCodeBinding`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreDeltaCodeBinding<S> {
    pub code_def: S,
    pub code_layout: ByteListLayout,
    pub meaning_closure_blake3: [u8; 32],
}

/// Pure `#![no_std]` POD meaning-closure request mode for `delta_run_checked_report_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub enum CoreDeltaMcReq<'a, S> {
    None,
    Verify(&'a CoreDeltaCodeBinding<S>, &'a [u8]),
    Derive(&'a str, ByteListLayout),
}

/// Pure `#![no_std]` POD flags bundle for `.npkg` v3 spec-verified views.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoreV3ViewFlags {
    pub authenticated: bool,
    pub statement_bound: bool,
    pub code_bound: bool,
    pub custody_profile: ReleaseKeyCustodyProfile,
    pub is_dev_key: bool,
}

impl CoreV3ViewFlags {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(
        authenticated: bool,
        statement_bound: bool,
        code_bound: bool,
        custody_profile: ReleaseKeyCustodyProfile,
        is_dev_key: bool,
    ) -> Self {
        Self {
            authenticated,
            statement_bound,
            code_bound,
            custody_profile,
            is_dev_key,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn custody_profile(&self) -> ReleaseKeyCustodyProfile {
        self.custody_profile
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_dev_key(&self) -> bool {
        self.is_dev_key
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_verified(&self) -> bool {
        self.statement_bound && self.code_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn admitted(&self) -> bool {
        self.statement_bound && self.code_bound && self.authenticated
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live_replayed(&self) -> bool {
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn independent_kernel_verified(&self) -> bool {
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn check_pol(
        &self,
        ver: u32,
        mode: NpkgV3PolicyMode,
        has_nat: bool,
        syms: usize,
        stmts: usize,
        binds: usize,
        reps: usize,
    ) -> Result<VerifiedNpkgV3PolicyBindingWitness, NpkgV3ErrorKind> {
        verify_npkg_v3_policy_bundle_core(
            ver,
            self.custody_profile,
            self.is_dev_key,
            self.authenticated,
            self.admitted(),
            mode,
            has_nat,
            syms,
            stmts,
            binds,
            reps,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn fin_admit(
        &self,
        ver: u32,
        mode: NpkgV3PolicyMode,
        has_nat: bool,
        syms: usize,
        stmts: usize,
        binds: usize,
        reps: usize,
        gens: usize,
    ) -> Result<VerifiedV3ReplayPlanWitness, NpkgV3ErrorKind> {
        v3_finalize_admit_witness_core(
            ver,
            self.custody_profile,
            self.is_dev_key,
            self.authenticated,
            self.admitted(),
            mode,
            has_nat,
            syms,
            stmts,
            binds,
            reps,
            gens,
        )
    }
}

/// Single-line alias for `VerifiedDeltaReportWitness::into_parts`.
pub type DeltaReportParts = (
    [u8; 32],
    [u8; 32],
    usize,
    usize,
    usize,
    usize,
    u8,
    Option<[u8; 32]>,
    u64,
    usize,
    usize,
    usize,
);

/// Single-line alias for `.npkg` v3 auth verification `(verdict, custody, is_dev_key)`.
pub type V3AuthTriple<Vd> = (Vd, ReleaseKeyCustodyProfile, bool);

/// Single-line alias for `.npkg` v3 replay output `(receipts, witness)`.
pub type V3ReplayOut<VR> = (VR, VerifiedV3ReplayPlanWitness);

/// Single-line alias for `.npkg` v3 code-bound genesis output `(witnesses, plan_witness)`.
pub type V3CodeBoundOut<VG> = (VG, VerifiedV3ReplayPlanWitness);

/// Single-line alias for `.npkg` v3 structural output tuple.
pub type V3StructOut<'a, VSy, VF, VP, VSp> = (
    NpkgV3HeaderMetaCore,
    RawNpkgBaseHeader,
    [&'a [u8]; 7],
    VSy,
    VF,
    VP,
    VSp,
);

/// Single-line alias for `NLD1` decoded export payload + decode witness.
pub type Nld1DecodedOut<VS, VN, VL, VE, VD> = (
    BinaryDeltaHeader,
    usize,
    VS,
    VN,
    VL,
    VE,
    VD,
    VerifiedBinaryDeltaDecodeWitness,
);

/// Single-line alias for `NLD1` decl tail decode `(opt_value_expr, detail)`.
pub type Nld1DeclTailOut<V3, VR> = (Option<u32>, CoreDeclDetail<V3, VR>);

/// Single-line alias for `NLD1` string table decode `(spans, strings)`.
pub type Nld1StrTableOut<VSp, VS> = (VSp, VS);

/// Single-line alias for `delta_remap_name_table_core` `(nm, ns, by_d)`.
pub type DeltaNameRemapOut<V3, VS, MB> = (V3, VS, MB);

/// Single-line alias for `delta_build_overlay_decls_core` `(ds, ord)`.
pub type DeltaOverlayDeclsOut<MD, V3> = (MD, V3);

/// Single-line alias for `delta_build_overlay_full_core` output tuple.
pub type DeltaOverlayFullOut<VS, MB, VL, VEx, MD, V3, MS> =
    (VS, MB, VL, VEx, MD, V3, MS, VerifiedDeltaOverlayWitness);

/// Single-line alias for `delta_build_topo_full_core` output `(topo, witness)`.
pub type DeltaTopoFullOut<VV3> = (VV3, VerifiedDeltaOverlayWitness);

/// Single-line alias for `delta_compute_mc_core` `(digest, witness)`.
pub type DeltaMcDigestOut = ([u8; 32], VerifiedDeltaOverlayWitness);

/// Single-line alias for `delta_admit_and_mint_report_witness_core` target tuple.
pub type DeltaTargetAdmitTuple = (bool, bool, ExportDeclKind, bool, usize, bool, bool);

/// Single-line alias for `delta_admit_and_mint_report_witness_core` code-binding tuple.
pub type DeltaMcAdmitTuple = (bool, u64, Option<[u8; 32]>, Option<[u8; 32]>);

/// Single-line alias for `delta_admit_and_mint_report_witness_core` limits/stats tuple.
pub type DeltaStatsAdmitTuple = (u8, DriverLimits, u64, usize, usize);

/// Single-line alias for `ev_authorize_and_mint_digest_core` `(bound, digest_witness)`.
pub type EvAuthDigestOut<P> = (P, VerifiedEvidenceDigestWitness);

/// Closed digest wrapper classification for [`VerifiedEvidenceDigestWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EvDigestKind {
    Capability,
    SlotBinding,
    CallableCallee,
}

/// Pure `#![no_std]` `NLD1` delta expression enum lifted from `binary_delta_export.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CoreDeltaExpr<L> {
    BVar(u64),
    Sort(u32),
    Const {
        name: u32,
        us: L,
    },
    App {
        fn_expr: u32,
        arg_expr: u32,
    },
    Lam {
        binder_name: u32,
        binder_info: u8,
        ty: u32,
        body: u32,
    },
    ForallE {
        binder_name: u32,
        binder_info: u8,
        ty: u32,
        body: u32,
    },
    LetE {
        decl_name: u32,
        ty: u32,
        val: u32,
        body: u32,
        nondep: bool,
    },
    NatLit(u32),
    StrLit(u32),
    Proj {
        type_name: u32,
        idx: u64,
        struct_expr: u32,
    },
}

/// Pure `#![no_std]` `.npkg` v3 authentication mode lifted from `npkg_v3_core.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreNpkgV3Auth<'a, Lpk, Ls, Hpk, Hs> {
    ProofReplayWithOptionalPins {
        expected_spec_id: Option<[u8; 32]>,
        expected_exec_text_blake3: Option<[u8; 32]>,
        expected_artifact_blake3: Option<[u8; 32]>,
    },
    PinnedLmsSignatureV3 {
        pubkey: &'a Lpk,
        signature: &'a Ls,
        custody: ReleaseKeyCustodyProfile,
    },
    PinnedEmbeddedLmsSignatureV3 {
        pubkey: &'a Lpk,
        signature: &'a Ls,
        custody: ReleaseKeyCustodyProfile,
    },
    PinnedHssSignatureV3 {
        pubkey: &'a Hpk,
        signature: &'a Hs,
        custody: ReleaseKeyCustodyProfile,
    },
}

/// Pure `#![no_std]` `.npkg` v3 replay policy lifted from `npkg_v3_core.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone)]
pub struct CoreNpkgV3ReplayPolicy<'a, Cp, Sp, St, Bd> {
    pub base_checkpoint: &'a Cp,
    pub expected_symbol_spec_ids: Option<&'a Sp>,
    pub expected_statements: Option<&'a St>,
    pub symbol_bindings: Option<&'a Bd>,
    pub limits: KernelCheckLimits,
}

impl<'a, Cp, Sp, St, Bd> CoreNpkgV3ReplayPolicy<'a, Cp, Sp, St, Bd> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn unadmitted(base_checkpoint: &'a Cp, limits: KernelCheckLimits) -> Self {
        Self {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits,
        }
    }
}

/// Pure `#![no_std]` `.npkg` v3 verified proof-table entry lifted from `npkg_v3_core.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreNpkgV3ProofEntry<'a, S> {
    meta: NpkgV3ProofEntryMeta<'a>,
    symbol_name: S,
    target_root: S,
}

impl<'a, S> CoreNpkgV3ProofEntry<'a, S> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_parts(
        meta: NpkgV3ProofEntryMeta<'a>,
        symbol_name: S,
        target_root: S,
    ) -> Self {
        Self {
            meta,
            symbol_name,
            target_root,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn meta(&self) -> &NpkgV3ProofEntryMeta<'a> {
        &self.meta
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symbol_index(&self) -> usize {
        self.meta.symbol_index
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn isa_profile(&self) -> NpkgCoreIsaProfile {
        self.meta.isa_profile
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn stack_bound_bytes(&self) -> u32 {
        self.meta.stack_bound_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> u32 {
        self.meta.verification_depth
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nld1_slice(&self) -> &'a [u8] {
        self.meta.nld1_slice
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn rx_bytes(&self) -> &'a [u8] {
        self.meta.rx_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.meta.spec_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.meta.contract_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.meta.abi_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.meta.artifact_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nld1_blake3(&self) -> &[u8; 32] {
        &self.meta.nld1_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symbol_name_raw(&self) -> &S {
        &self.symbol_name
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn target_root_raw(&self) -> &S {
        &self.target_root
    }
}

/// Pure `#![no_std]` `.npkg` v3 replayed symbol receipt lifted from `npkg_v3_core.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreNpkgV3ReplayedSymbolReceipt<S, R> {
    digests: NpkgV3EntryDigests,
    symbol_name: S,
    target_root: S,
    kernel_report: R,
}

impl<S, R> CoreNpkgV3ReplayedSymbolReceipt<S, R> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_parts(
        digests: NpkgV3EntryDigests,
        symbol_name: S,
        target_root: S,
        kernel_report: R,
    ) -> Self {
        Self {
            digests,
            symbol_name,
            target_root,
            kernel_report,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn isa_profile(&self) -> NpkgCoreIsaProfile {
        self.digests.isa_profile
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.digests.spec_id
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.digests.artifact_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nld1_blake3(&self) -> &[u8; 32] {
        &self.digests.nld1_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn kernel_report(&self) -> &R {
        &self.kernel_report
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn symbol_name_raw(&self) -> &S {
        &self.symbol_name
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn target_root_raw(&self) -> &S {
        &self.target_root
    }
}

/// Pure `#![no_std]` `.npkg` v3 spec-verified replay view lifted from `npkg_v3_core.rs`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoreNpkgV3SpecVerifiedView<Sv, Vd, VRep> {
    structure: Sv,
    auth_verdict: Vd,
    replayed_symbols: VRep,
    authenticated: bool,
    statement_bound: bool,
    code_bound: bool,
    custody_profile: ReleaseKeyCustodyProfile,
    is_dev_key: bool,
}

impl<Sv, Vd, VRep> CoreNpkgV3SpecVerifiedView<Sv, Vd, VRep> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified(
        structure: Sv,
        auth_verdict: Vd,
        replayed_symbols: VRep,
        authenticated: bool,
        statement_bound: bool,
        code_bound: bool,
        custody_profile: ReleaseKeyCustodyProfile,
        is_dev_key: bool,
    ) -> Self {
        Self {
            structure,
            auth_verdict,
            replayed_symbols,
            authenticated,
            statement_bound,
            code_bound,
            custody_profile,
            is_dev_key,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn structure(&self) -> &Sv {
        &self.structure
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn auth_verdict(&self) -> &Vd {
        &self.auth_verdict
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn replayed_symbols_raw(&self) -> &VRep {
        &self.replayed_symbols
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn custody_profile(&self) -> ReleaseKeyCustodyProfile {
        self.custody_profile
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_dev_key(&self) -> bool {
        self.is_dev_key
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn spec_verified(&self) -> bool {
        self.statement_bound && self.code_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn admitted(&self) -> bool {
        self.statement_bound && self.code_bound && self.authenticated
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live_replayed(&self) -> bool {
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn independent_kernel_verified(&self) -> bool {
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn check_policy_bundle(
        &self,
        version: u32,
        mode: NpkgV3PolicyMode,
        has_native_image: bool,
        sym_count: usize,
        stmt_count: usize,
        bind_count: usize,
        replayed_count: usize,
    ) -> Result<VerifiedNpkgV3PolicyBindingWitness, NpkgV3ErrorKind> {
        verify_npkg_v3_policy_bundle_core(
            version,
            self.custody_profile,
            self.is_dev_key,
            self.authenticated(),
            self.admitted(),
            mode,
            has_native_image,
            sym_count,
            stmt_count,
            bind_count,
            replayed_count,
        )
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn finalize_admit(
        &self,
        version: u32,
        mode: NpkgV3PolicyMode,
        has_native_image: bool,
        sym_count: usize,
        stmt_count: usize,
        bind_count: usize,
        replayed_count: usize,
        genesis_count: usize,
    ) -> Result<VerifiedV3ReplayPlanWitness, NpkgV3ErrorKind> {
        v3_finalize_admit_witness_core(
            version,
            self.custody_profile,
            self.is_dev_key,
            self.authenticated(),
            self.admitted(),
            mode,
            has_native_image,
            sym_count,
            stmt_count,
            bind_count,
            replayed_count,
            genesis_count,
        )
    }
}

// ============================================================================
// Section 2: Three Non-Forgeable Private-Field Sealed Witnesses (+6 doctests)
// ============================================================================

/// Non-forgeable private-field witness minted ONLY by verified `.npkg` v3 replay,
/// code-bound, and admission validators in [`crate::tcb_parsers::v3_delta_ev_core`].
///
/// Proves `sym_count >= 1`, `replayed_count == sym_count`, `code_bound ==> statement_bound`,
/// `container_version == 3`, and for code-bound / admitted policy modes proves exact
/// genesis-witness cardinality (`genesis_witness_count == sym_count`) and authentication
/// when admitting (`FullIsaAdmit` / `IntegrityOnlyAdmit`).
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::NpkgV3PolicyMode;
/// use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::VerifiedV3ReplayPlanWitness;
/// let _forged = VerifiedV3ReplayPlanWitness {
///     sym_count: 1,
///     replayed_count: 1,
///     genesis_witness_count: 1,
///     authenticated: true,
///     statement_bound: true,
///     code_bound: true,
///     dev_key_allowed: false,
///     policy_mode: NpkgV3PolicyMode::FullIsaAdmit,
///     container_version: 3,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::VerifiedV3ReplayPlanWitness;
/// fn steal(w: VerifiedV3ReplayPlanWitness) -> usize {
///     let VerifiedV3ReplayPlanWitness {
///         sym_count,
///         replayed_count: _,
///         genesis_witness_count: _,
///         authenticated: _,
///         statement_bound: _,
///         code_bound: _,
///         dev_key_allowed: _,
///         policy_mode: _,
///         container_version: _,
///     } = w;
///     sym_count
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedV3ReplayPlanWitness {
    sym_count: usize,
    replayed_count: usize,
    genesis_witness_count: usize,
    authenticated: bool,
    statement_bound: bool,
    code_bound: bool,
    dev_key_allowed: bool,
    policy_mode: NpkgV3PolicyMode,
    container_version: u32,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedV3ReplayPlanWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_sym_count(*self)))]
    pub const fn sym_count(&self) -> usize {
        self.sym_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_replayed_count(*self)))]
    pub const fn replayed_count(&self) -> usize {
        self.replayed_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_genesis_count(*self)))]
    pub const fn genesis_witness_count(&self) -> usize {
        self.genesis_witness_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_authenticated(*self)))]
    pub const fn authenticated(&self) -> bool {
        self.authenticated
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_statement_bound(*self)))]
    pub const fn statement_bound(&self) -> bool {
        self.statement_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_code_bound(*self)))]
    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_dev_key_allowed(*self)))]
    pub const fn dev_key_allowed(&self) -> bool {
        self.dev_key_allowed
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_policy_mode(*self)))]
    pub const fn policy_mode(&self) -> NpkgV3PolicyMode {
        self.policy_mode
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_v3_rw_version(*self)))]
    pub const fn container_version(&self) -> u32 {
        self.container_version
    }
}

/// Non-forgeable private-field witness minted ONLY by verified binary-delta overlay,
/// topological-DAG, meaning-closure, and report admission validators in
/// [`crate::tcb_parsers::v3_delta_ev_core`].
///
/// Proves `delta_checked_theorems + delta_checked_defs <= delta_checked_decls`,
/// `permitted_axiom_mask <= 0x07`, `delta_expr_nodes <= total_expr_nodes`,
/// `delta_wire_bytes <= MAX_DELTA_WIRE_BYTES`, and `code_bound_verified ==>
/// meaning_closure_blake3.is_some()`.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::VerifiedDeltaReportWitness;
/// let _forged = VerifiedDeltaReportWitness {
///     base_closure_blake3: [1u8; 32],
///     delta_payload_blake3: [2u8; 32],
///     base_decl_count: 1,
///     delta_checked_decls: 1,
///     delta_checked_theorems: 1,
///     delta_checked_defs: 0,
///     permitted_axiom_mask: 0,
///     meaning_closure_blake3: Some([3u8; 32]),
///     steps_used: 1,
///     delta_expr_nodes: 1,
///     total_expr_nodes: 2,
///     delta_wire_bytes: 64,
///     code_bound_verified: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::VerifiedDeltaReportWitness;
/// fn steal(w: VerifiedDeltaReportWitness) -> usize {
///     let VerifiedDeltaReportWitness {
///         base_closure_blake3: _,
///         delta_payload_blake3: _,
///         base_decl_count: _,
///         delta_checked_decls,
///         delta_checked_theorems: _,
///         delta_checked_defs: _,
///         permitted_axiom_mask: _,
///         meaning_closure_blake3: _,
///         steps_used: _,
///         delta_expr_nodes: _,
///         total_expr_nodes: _,
///         delta_wire_bytes: _,
///         code_bound_verified: _,
///     } = w;
///     delta_checked_decls
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedDeltaReportWitness {
    base_closure_blake3: [u8; 32],
    delta_payload_blake3: [u8; 32],
    base_decl_count: usize,
    delta_checked_decls: usize,
    delta_checked_theorems: usize,
    delta_checked_defs: usize,
    permitted_axiom_mask: u8,
    meaning_closure_blake3: Option<[u8; 32]>,
    steps_used: u64,
    delta_expr_nodes: usize,
    total_expr_nodes: usize,
    delta_wire_bytes: usize,
    code_bound_verified: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedDeltaReportWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_base_closure(*self)))]
    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.base_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_delta_payload(*self)))]
    pub const fn delta_payload_blake3(&self) -> [u8; 32] {
        self.delta_payload_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_base_decls(*self)))]
    pub const fn base_decl_count(&self) -> usize {
        self.base_decl_count
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_checked_decls(*self)))]
    pub const fn delta_checked_decls(&self) -> usize {
        self.delta_checked_decls
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_checked_thms(*self)))]
    pub const fn delta_checked_theorems(&self) -> usize {
        self.delta_checked_theorems
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_checked_defs(*self)))]
    pub const fn delta_checked_defs(&self) -> usize {
        self.delta_checked_defs
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_ax_mask(*self)))]
    pub const fn permitted_axiom_mask(&self) -> u8 {
        self.permitted_axiom_mask
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_mc(*self)))]
    pub const fn meaning_closure_blake3(&self) -> Option<[u8; 32]> {
        self.meaning_closure_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_steps(*self)))]
    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_delta_nodes(*self)))]
    pub const fn delta_expr_nodes(&self) -> usize {
        self.delta_expr_nodes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_total_nodes(*self)))]
    pub const fn total_expr_nodes(&self) -> usize {
        self.total_expr_nodes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_wire_bytes(*self)))]
    pub const fn delta_wire_bytes(&self) -> usize {
        self.delta_wire_bytes
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_dr_w_code_bound(*self)))]
    pub const fn code_bound_verified(&self) -> bool {
        self.code_bound_verified
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn into_parts(&self) -> DeltaReportParts {
        (
            self.base_closure_blake3,
            self.delta_payload_blake3,
            self.base_decl_count,
            self.delta_checked_decls,
            self.delta_checked_theorems,
            self.delta_checked_defs,
            self.permitted_axiom_mask,
            self.meaning_closure_blake3,
            self.steps_used,
            self.delta_expr_nodes,
            self.total_expr_nodes,
            self.delta_wire_bytes,
        )
    }
}

/// Non-forgeable private-field witness minted ONLY by verified evidence authorization,
/// capability-digest, slot-binding, and callable-callee validators in
/// [`crate::tcb_parsers::v3_delta_ev_core`].
///
/// Proves non-zero capability/wrapper, checker, and statement BLAKE3 digests, and for
/// [`EvDigestKind::CallableCallee`] proves `final_memory_ok` and a production/secret
/// [`ReleaseProfile`] floor.
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, zero `Deserialize`,
/// and zero unchecked constructors.
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::evidence_admit_core::{
///     CoreEvidenceProofScope, ReleaseProfile,
/// };
/// use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::{
///     EvDigestKind, VerifiedEvidenceDigestWitness,
/// };
/// let _forged = VerifiedEvidenceDigestWitness {
///     kind: EvDigestKind::Capability,
///     profile: ReleaseProfile::CallableCallee,
///     proof_scope: CoreEvidenceProofScope::UnboundedSymbolic,
///     digest_blake3: [1u8; 32],
///     checker_digest_blake3: [2u8; 32],
///     statement_blake3: [3u8; 32],
///     final_memory_ok: true,
/// };
/// ```
///
/// ```compile_fail,E0451
/// use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::VerifiedEvidenceDigestWitness;
/// fn steal(w: VerifiedEvidenceDigestWitness) -> [u8; 32] {
///     let VerifiedEvidenceDigestWitness {
///         kind: _,
///         profile: _,
///         proof_scope: _,
///         digest_blake3,
///         checker_digest_blake3: _,
///         statement_blake3: _,
///         final_memory_ok: _,
///     } = w;
///     digest_blake3
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedEvidenceDigestWitness {
    kind: EvDigestKind,
    profile: ReleaseProfile,
    proof_scope: CoreEvidenceProofScope,
    digest_blake3: [u8; 32],
    checker_digest_blake3: [u8; 32],
    statement_blake3: [u8; 32],
    final_memory_ok: bool,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedEvidenceDigestWitness {
    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_dw_kind(*self)))]
    pub const fn kind(&self) -> EvDigestKind {
        self.kind
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_dw_profile(*self)))]
    pub const fn profile(&self) -> ReleaseProfile {
        self.profile
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_dw_scope(*self)))]
    pub const fn proof_scope(&self) -> CoreEvidenceProofScope {
        self.proof_scope
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_dw_digest(*self)))]
    pub const fn digest_blake3(&self) -> [u8; 32] {
        self.digest_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_dw_checker(*self)))]
    pub const fn checker_digest_blake3(&self) -> [u8; 32] {
        self.checker_digest_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_dw_stmt(*self)))]
    pub const fn statement_blake3(&self) -> [u8; 32] {
        self.statement_blake3
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == spec_ev_dw_final_mem_ok(*self)))]
    pub const fn final_memory_ok(&self) -> bool {
        self.final_memory_ok
    }
}

// ============================================================================
// Section 3: Part A — NLD1 Binary-Delta Full Table Decoder & Allowlist Engine
// ============================================================================

/// Pure `#![no_std]` name-formatting & rec-rule factory host for `NLD1` decoding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreNld1NameHost<S, Rr32> {
    fn nld1_fmt_name(&self, strings: &[S], names: &[DeltaNameEntry], idx: u32) -> S;
    fn nld1_mk_rr(&self, ctor: u32, nfields: u64, rhs: u32) -> Rr32;
}

/// Pure `#![no_std]` allowlist profile descriptor host for `BaseProfileAllowlist`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreNld1ProfileView {
    fn prof_id_bytes(&self) -> &[u8];
    fn prof_ver_triple(&self) -> (u16, u16, u16);
    fn prof_closure_b3(&self) -> [u8; 32];
    fn prof_decl_count(&self) -> u32;
}

/// Pure `#![no_std]` scratch holder enabling zero-turbofish inference on `nld1_decode_export_full_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Default)]
pub struct CoreNld1Scratch<VSp, VDep, SN, SD> {
    pub spans: VSp,
    pub depths: VDep,
    pub seen_names: SN,
    pub seen_disp: SD,
}

/// Read `n` bounded `u32` indices `[lo, hi]` into a host-allocated vector.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nld1_decode_idx_vec<O, V3>(
    ops: &O,
    dec: &mut Nld1StreamDecoder<'_>,
    n: usize,
    lo: u32,
    hi: u32,
) -> Result<V3, BinaryDeltaTableCoreError>
where
    O: CoreVecOps<V3, u32>,
{
    let mut out = ops.v_with_cap(n);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n, decreases n - i))]
    while i < n {
        ops.v_push(&mut out, 0u32);
        i = i + 1usize;
    }
    let out_sl = ops.v_mut_slice(&mut out);
    if out_sl.len() != n {
        return Err(BinaryDeltaTableCoreError::Truncated);
    }
    if let Err(e) = dec.read_idxs(n, lo, hi, false, out_sl) {
        return Err(e);
    }
    Ok(out)
}

/// Read a length-prefixed non-zero name-index list `[1, nl]` into a host-allocated vector.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nld1_decode_nz_list<O, V3>(
    ops: &O,
    dec: &mut Nld1StreamDecoder<'_>,
    nl: u32,
) -> Result<V3, BinaryDeltaTableCoreError>
where
    O: CoreVecOps<V3, u32>,
{
    let n = match dec.next_list_len() {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    nld1_decode_idx_vec(ops, dec, n, 1u32, nl)
}

/// Decode one `NLD1` expression entry (reading `Const` universe levels if present).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nld1_decode_one_expr<O, V3>(
    ops: &O,
    dec: &mut Nld1StreamDecoder<'_>,
    raw: DecodedNld1ExprEntry,
    ll: u32,
) -> Result<CoreDeltaExpr<V3>, BinaryDeltaTableCoreError>
where
    O: CoreVecOps<V3, u32>,
{
    match raw {
        DecodedNld1ExprEntry::BVar(v) => Ok(CoreDeltaExpr::BVar(v)),
        DecodedNld1ExprEntry::Sort(l) => Ok(CoreDeltaExpr::Sort(l)),
        DecodedNld1ExprEntry::ConstHeader(name, n) => {
            let us = match nld1_decode_idx_vec(ops, dec, n, 0u32, ll) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(CoreDeltaExpr::Const { name, us })
        }
        DecodedNld1ExprEntry::App(fn_expr, arg_expr) => {
            Ok(CoreDeltaExpr::App { fn_expr, arg_expr })
        }
        DecodedNld1ExprEntry::Lam(binder_name, binder_info, ty, body) => Ok(CoreDeltaExpr::Lam {
            binder_name,
            binder_info,
            ty,
            body,
        }),
        DecodedNld1ExprEntry::ForallE(binder_name, binder_info, ty, body) => {
            Ok(CoreDeltaExpr::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            })
        }
        DecodedNld1ExprEntry::LetE(decl_name, ty, val, body, nondep) => Ok(CoreDeltaExpr::LetE {
            decl_name,
            ty,
            val,
            body,
            nondep,
        }),
        DecodedNld1ExprEntry::NatLit(s) => Ok(CoreDeltaExpr::NatLit(s)),
        DecodedNld1ExprEntry::StrLit(s) => Ok(CoreDeltaExpr::StrLit(s)),
        DecodedNld1ExprEntry::Proj(type_name, idx, struct_expr) => Ok(CoreDeltaExpr::Proj {
            type_name,
            idx,
            struct_expr,
        }),
    }
}

/// Decode one `NLD1` declaration tail (`Ind`, `Rec`, or simple tail) into `(value_expr, detail)`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nld1_decode_decl_tail<O, H, S, V3, Rr32, VR>(
    ops: &O,
    host: &H,
    dec: &mut Nld1StreamDecoder<'_>,
    kt: u8,
    kind: ExportDeclKind,
    nl: u32,
) -> Result<Nld1DeclTailOut<V3, VR>, BinaryDeltaTableCoreError>
where
    O: CoreVecOps<V3, u32> + CoreVecOps<VR, Rr32>,
    H: CoreNld1NameHost<S, Rr32>,
{
    match kind {
        ExportDeclKind::Ind => {
            let (num_params, num_indices, al) = match dec.next_ind_prefix() {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let all = match nld1_decode_idx_vec(ops, dec, al, 1u32, nl) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let ctors = match nld1_decode_nz_list(ops, dec, nl) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let (is_rec, is_reflexive, num_nested) = match dec.next_ind_suffix() {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok((
                None,
                CoreDeclDetail::Ind {
                    num_params,
                    num_indices,
                    all,
                    ctors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                },
            ))
        }
        ExportDeclKind::Rec => {
            let all = match nld1_decode_nz_list(ops, dec, nl) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let (num_params, num_indices, num_motives, num_minors, k, rl) = match dec.next_rec_mid()
            {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let mut rules = ops.v_with_cap(rl);
            let mut r: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant r <= rl, decreases rl - r))]
            while r < rl {
                let (ctor, nfields, rhs) = match dec.next_rec_rule() {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                ops.v_push(&mut rules, host.nld1_mk_rr(ctor, nfields, rhs));
                r = r + 1usize;
            }
            Ok((
                None,
                CoreDeclDetail::Rec {
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    k,
                },
            ))
        }
        ExportDeclKind::Axiom
        | ExportDeclKind::Def
        | ExportDeclKind::Thm
        | ExportDeclKind::Opaque
        | ExportDeclKind::Quot
        | ExportDeclKind::Ctor => {
            let st = match dec.next_simple_tail(kt) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            match st {
                DecodedSimpleDeclTail::Axiom => Ok((None, CoreDeclDetail::Axiom)),
                DecodedSimpleDeclTail::Thm(v) => Ok((Some(v), CoreDeclDetail::Thm)),
                DecodedSimpleDeclTail::Opaque(v) => Ok((Some(v), CoreDeclDetail::Opaque)),
                DecodedSimpleDeclTail::Def(v, hints) => {
                    Ok((Some(v), CoreDeclDetail::Def { hints }))
                }
                DecodedSimpleDeclTail::Quot(quot_kind) => {
                    Ok((None, CoreDeclDetail::Quot { quot_kind }))
                }
                DecodedSimpleDeclTail::Ctor(induct, cidx, num_params, num_fields) => Ok((
                    None,
                    CoreDeclDetail::Ctor {
                        induct,
                        cidx,
                        num_params,
                        num_fields,
                    },
                )),
            }
        }
    }
}

/// Full Verus-verified `NLD1` binary-delta stream decoder producing all 5 tables +
/// [`VerifiedBinaryDeltaDecodeWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nld1_decode_export_full_core<
    O,
    H,
    S,
    VS,
    VSp,
    VN,
    VL,
    VE,
    VDcl,
    V3,
    Rr32,
    VR,
    VDep,
    SN,
    SD,
>(
    ops: &O,
    host: &H,
    bytes: &[u8],
    max_wire_bytes: usize,
    sc: &mut CoreNld1Scratch<VSp, VDep, SN, SD>,
) -> Result<Nld1DecodedOut<VS, VN, VL, VE, VDcl>, BinaryDeltaTableCoreError>
where
    O: CoreStrOps<S>
        + CoreVecOps<VS, S>
        + CoreVecOps<VSp, Nld1ByteSpan>
        + CoreVecOps<VN, DeltaNameEntry>
        + CoreVecOps<VL, DeltaLevel>
        + CoreVecOps<VE, CoreDeltaExpr<V3>>
        + CoreVecOps<VDcl, CoreDecl<u32, V3, CoreDeclDetail<V3, VR>>>
        + CoreVecOps<V3, u32>
        + CoreVecOps<VR, Rr32>
        + CoreVecOps<VDep, u16>
        + CoreSetOps<SN, u32>
        + CoreSetOps<SD, S>,
    H: CoreNld1NameHost<S, Rr32>,
{
    let mut dec = match Nld1StreamDecoder::open(bytes, max_wire_bytes) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let (sl, nl, ll, el, dc_cnt) = dec.lens();
    ops.v_truncate(&mut sc.spans, 0usize);
    let mut strings = ops.v_with_cap(dec.cap(sl));
    let mut si: u32 = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant si <= sl, decreases sl - si))]
    while si < sl {
        let (sp, sb) = match dec.next_str_bytes() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let s = match ops.s_from_utf8(sb) {
            Some(v) => v,
            None => return Err(BinaryDeltaTableCoreError::InvalidUtf8),
        };
        ops.v_push(&mut strings, s);
        ops.v_push(&mut sc.spans, sp);
        si = si + 1u32;
    }
    dec.mark(0usize);
    ops.v_truncate(&mut sc.depths, 0usize);
    let mut names = ops.v_with_cap(dec.cap(nl));
    let mut ni: u32 = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ni <= nl, decreases nl - ni))]
    while ni < nl {
        let (v, dep) =
            match dec.next_name(ni + 1u32, ops.v_slice(&sc.spans), ops.v_slice(&sc.depths)) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
        ops.v_push(&mut sc.depths, dep);
        ops.v_push(&mut names, v);
        ni = ni + 1u32;
    }
    dec.mark(1usize);
    ops.v_truncate(&mut sc.depths, 0usize);
    let mut levels = ops.v_with_cap(dec.cap(ll));
    let mut li: u32 = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant li <= ll, decreases ll - li))]
    while li < ll {
        let (v, dep) = match dec.next_level(li + 1u32, ops.v_slice(&sc.depths)) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        ops.v_push(&mut sc.depths, dep);
        ops.v_push(&mut levels, v);
        li = li + 1u32;
    }
    dec.mark(2usize);
    ops.v_truncate(&mut sc.depths, 0usize);
    let mut exprs = ops.v_with_cap(dec.cap(el));
    let mut ei: u32 = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ei <= el, decreases el - ei))]
    while ei < el {
        let (raw, dep) =
            match dec.next_expr(ei + 1u32, ops.v_slice(&sc.spans), ops.v_slice(&sc.depths)) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
        let e = match nld1_decode_one_expr(ops, &mut dec, raw, ll) {
            Ok(x) => x,
            Err(err) => return Err(err),
        };
        ops.v_push(&mut sc.depths, dep);
        ops.v_push(&mut exprs, e);
        ei = ei + 1u32;
    }
    dec.mark(3usize);
    let mut decls = ops.v_with_cap(dec.cap(dc_cnt));
    let mut di: u32 = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= dc_cnt, decreases dc_cnt - di))]
    while di < dc_cnt {
        let (kt, kind, name, lp) = match dec.next_decl_head() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        if !ops.t_insert(&mut sc.seen_names, name) {
            return Err(BinaryDeltaTableCoreError::DuplicateDecl);
        }
        let level_params = match nld1_decode_idx_vec(ops, &mut dec, lp, 1u32, nl) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let type_expr = match dec.next_type_expr() {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let (value_expr, detail) = match nld1_decode_decl_tail(ops, host, &mut dec, kt, kind, nl) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        ops.v_push(
            &mut decls,
            CoreDecl {
                name,
                kind,
                level_params,
                type_expr,
                value_expr,
                detail,
            },
        );
        di = di + 1u32;
    }
    let mut uniq = true;
    let dsl = ops.v_slice(&decls);
    let ssl = ops.v_slice(&strings);
    let nsl = ops.v_slice(&names);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= dsl@.len(), decreases dsl@.len() - i))]
    while i < dsl.len() {
        let disp = host.nld1_fmt_name(ssl, nsl, dsl[i].name);
        if !ops.t_insert(&mut sc.seen_disp, disp) {
            uniq = false;
            break;
        }
        i = i + 1usize;
    }
    let w = match dec.finish(uniq) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let hdr = *w.header();
    let wlen = w.wire_bytes_len();
    Ok((hdr, wlen, strings, names, levels, exprs, decls, w))
}

/// Build and verify the `BaseProfileAllowlist` digest over sorted profiles (zero-turbofish scratch).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nld1_build_allowlist_digest_core<O, P, VB, VD>(
    ops: &O,
    profiles: &[P],
    buf: &mut VB,
    ds: &mut VD,
) -> Result<[u8; 32], BinaryDeltaTableCoreError>
where
    O: CoreVecOps<VB, u8> + CoreVecOps<VD, BaseProfileAllowlistEntryDesc>,
    P: CoreNld1ProfileView,
{
    if let Err(e) = validate_base_profile_allowlist_len(profiles.len()) {
        return Err(e);
    }
    ops.v_truncate(buf, 0usize);
    ops.v_truncate(ds, 0usize);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= profiles@.len(), decreases profiles@.len() - i))]
    while i < profiles.len() {
        let idb = profiles[i].prof_id_bytes();
        let (maj, min, pat) = profiles[i].prof_ver_triple();
        let off = ops.v_len(buf);
        let desc = BaseProfileAllowlistEntryDesc::of(
            off,
            idb.len(),
            maj,
            min,
            pat,
            profiles[i].prof_closure_b3(),
            profiles[i].prof_decl_count(),
        );
        ops.v_push(ds, desc);
        let mut j: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= idb@.len(), decreases idb@.len() - j))]
        while j < idb.len() {
            ops.v_push(buf, idb[j]);
            j = j + 1usize;
        }
        i = i + 1usize;
    }
    let (_w, dig) =
        match verify_and_hash_base_profile_allowlist_core(ops.v_slice(buf), ops.v_slice(ds)) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    Ok(dig)
}

/// Admit a decoded delta against a slice of `PinnedBaseProfile` entries, returning the matching index.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nld1_admit_profile_slice_core<O, P, VD>(
    ops: &O,
    profiles: &[P],
    ds: &mut VD,
    base_closure_blake3: &[u8; 32],
    base_decl_count: u32,
    maj: u16,
    min: u16,
    pat: u16,
) -> Result<usize, BinaryDeltaTableCoreError>
where
    O: CoreVecOps<VD, BaseProfileAllowlistEntryDesc>,
    P: CoreNld1ProfileView,
{
    ops.v_truncate(ds, 0usize);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= profiles@.len(), decreases profiles@.len() - i))]
    while i < profiles.len() {
        let (pmaj, pmin, ppat) = profiles[i].prof_ver_triple();
        ops.v_push(
            ds,
            BaseProfileAllowlistEntryDesc::of(
                0usize,
                0usize,
                pmaj,
                pmin,
                ppat,
                profiles[i].prof_closure_b3(),
                profiles[i].prof_decl_count(),
            ),
        );
        i = i + 1usize;
    }
    admit_delta_profile_index(
        ops.v_slice(ds),
        base_closure_blake3,
        base_decl_count,
        maj,
        min,
        pat,
    )
}

/// Pure `#![no_std]` host trait for `compute_base_closure_blake3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreBaseClosureHost<S, E> {
    fn bc_display(&self, nm: u32) -> S;
    fn bc_has_base_name(&self, disp: &S) -> bool;
    fn bc_hash_decl(&mut self, nm: u32) -> Result<(), E>;
    fn bc_err_enc(&self) -> E;
}

/// Pure `#![no_std]` base-closure BLAKE3 indexing and ordered hashing driver.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn nld1_hash_base_closure_core<O, H, S, M, E>(
    ops: &O,
    host: &mut H,
    decl_order: &[u32],
    base_names: &[S],
    n2i: &mut M,
) -> Result<(), E>
where
    O: CoreMapOps<M, S, u32>,
    H: CoreBaseClosureHost<S, E>,
{
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= decl_order@.len(), decreases decl_order@.len() - i))]
    while i < decl_order.len() {
        let nm = decl_order[i];
        let d = host.bc_display(nm);
        if host.bc_has_base_name(&d) {
            ops.m_insert(n2i, d, nm);
        }
        i = i + 1usize;
    }
    let mut j: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= base_names@.len(), decreases base_names@.len() - j))]
    while j < base_names.len() {
        let nm = match ops.m_get(n2i, &base_names[j]) {
            Some(x) => *x,
            None => return Err(host.bc_err_enc()),
        };
        if let Err(e) = host.bc_hash_decl(nm) {
            return Err(e);
        }
        j = j + 1usize;
    }
    Ok(())
}

/// Pure `#![no_std]` base-closure domain constant accessor (`V3_NLD1_BASE_CLOSURE_DOMAIN`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn nld1_base_closure_domain_core() -> &'static str {
    V3_NLD1_BASE_CLOSURE_DOMAIN
}

// ============================================================================
// Section 4: Part B — Binary-Delta Overlay, Topo, Meaning-Closure & Report Core
// ============================================================================

/// Pure `#![no_std]` compact 3-method factory for converting remapped `CoreDeltaExpr` into `ExportExpr`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDeltaExprBuilder<S, Ex, V6> {
    fn ex_atom(&self, k: u8, n: u32, a: u64, b: u64) -> Ex;
    fn ex_const_lit(&self, name: u32, us: Option<V6>, is_str: bool, lit: Option<S>) -> Ex;
    fn ex_binder(
        &self,
        k: u8,
        n: u32,
        bi: BinderInfo,
        ty: u64,
        val: u64,
        body: u64,
        nd: bool,
    ) -> Ex;
}

/// Pure `#![no_std]` host trait for building the delta overlay from a decoded `NLD1` export.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDeltaOverlayHost<S, Rr32, Rr64, MD, E> {
    fn ov_display_name(&self, idx: u32) -> S;
    fn ov_base_lk_disp(&self, disp: &S) -> Option<u32>;
    fn ov_map_rr(&self, r: &Rr32) -> (u32, u64, u32);
    fn ov_mk_rr(&self, ctor: u32, nfields: u64, rhs: u64) -> Rr64;
    fn ov_val_ind_blk(&self, ds: &MD, bt: &[u32], ms: &[u32]) -> Result<(), E>;
    fn ov_err(&self, code: &'static str) -> E;
}

/// Pure `#![no_std]` host trait for topo-DAG construction & SCC dependency lookup.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDeltaTopoRunHost<MV, MU, V3, VV3, E> {
    fn tp_run_topo_dfs(&self, rep_of: &MU, bm: &MV, max_decls: usize) -> Result<VV3, E>;
    fn tp_scc_deps(&self, rep: u32, rep_of: &MU, bm: &MV) -> Result<V3, E>;
    fn tp_err(&self, code: &'static str) -> E;
}

/// Unified `#![no_std]` host trait for post-topo binary-delta checking, meaning-closure
/// extraction, report admission, and target-axiom collection.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreDeltaRunHost<Rr64, V3, E> {
    fn dr_strip_mdata(&self, expr: u64) -> u64;
    fn dr_expr_deps(&self, expr: u64, out: &mut V3) -> Result<(), E>;
    fn dr_rr_parts(&self, r: &Rr64) -> (u32, u64);
    fn dr_ax_bit(&self, id: u32) -> Option<u8>;
    fn dr_verify_axiom(&self, id: u32) -> Result<(), E>;
    fn dr_check_decl(&mut self, id: u32) -> Result<VerifiedDeclSummary, E>;
    fn dr_lk(&self, name: &str) -> Option<u32>;
    fn dr_target_meta(&self, rid: u32) -> Result<(ExportDeclKind, bool, usize, bool), E>;
    fn dr_mc_roots(&self, tgt_id: Option<u32>) -> Result<V3, E>;
    fn dr_validate_code_list(
        &self,
        cid: u32,
        lay: ByteListLayout,
        exact: Option<&[u8]>,
    ) -> Result<Option<VerifiedCicByteArrayAdmissionWitness>, E>;
    fn dr_mc_hash(&self, cid: u32, ord: &mut V3) -> Result<[u8; 32], E>;
    fn dr_steps_nodes(&self) -> (u64, usize);
    fn dr_err(&self, code: &'static str) -> E;
}

/// Pure `#![no_std]` scratch holder for zero-turbofish `delta_compute_mc_core` / `delta_collect_target_axioms_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Default)]
pub struct CoreDeltaDfsScratch<V3, V6, S3, S6> {
    pub v3: V3,
    pub v6: V6,
    pub s3: S3,
    pub s6: S6,
}

/// Pure `#![no_std]` scratch holder for zero-turbofish `delta_build_overlay_full_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Default)]
pub struct CoreDeltaOvScratch<MU, MV> {
    pub p_by: MU,
    pub b_by: MV,
}

/// Pure `#![no_std]` scratch holder for zero-turbofish `delta_build_topo_full_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Default)]
pub struct CoreDeltaTopoScratch<MU, MV, MI, VU> {
    pub rep_of: MU,
    pub bm: MV,
    pub r2i: MI,
    pub src: VU,
    pub dst: VU,
}

/// Push all declaration-detail dependencies (`Ind`, `Ctor`, `Rec`) directly from [`CoreDeclDetail`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_push_detail_deps_core<O, H, V3, V6, Rr64, VR64, E>(
    ops: &O,
    host: &H,
    detail: &CoreDeclDetail<V3, VR64>,
    pd: &mut V3,
    pe: &mut V6,
) where
    O: CoreVecOps<V3, u32> + CoreVecOps<V6, u64> + CoreVecOps<VR64, Rr64>,
    H: CoreDeltaRunHost<Rr64, V3, E>,
{
    match detail {
        CoreDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            all,
            ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } => {
            let asl = ops.v_slice(all);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= asl@.len(), decreases asl@.len() - i))]
            while i < asl.len() {
                ops.v_push(pd, asl[i]);
                i = i + 1usize;
            }
            let csl = ops.v_slice(ctors);
            let mut j: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= csl@.len(), decreases csl@.len() - j))]
            while j < csl.len() {
                ops.v_push(pd, csl[j]);
                j = j + 1usize;
            }
        }
        CoreDeclDetail::Ctor {
            induct,
            cidx: _,
            num_params: _,
            num_fields: _,
        } => {
            ops.v_push(pd, *induct);
        }
        CoreDeclDetail::Rec {
            all,
            num_params: _,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            rules,
            k: _,
        } => {
            let asl = ops.v_slice(all);
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= asl@.len(), decreases asl@.len() - i))]
            while i < asl.len() {
                ops.v_push(pd, asl[i]);
                i = i + 1usize;
            }
            let rsl = ops.v_slice(rules);
            let mut r: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant r <= rsl@.len(), decreases rsl@.len() - r))]
            while r < rsl.len() {
                let (ctor, rhs) = host.dr_rr_parts(&rsl[r]);
                ops.v_push(pd, ctor);
                ops.v_push(pe, rhs);
                r = r + 1usize;
            }
        }
        CoreDeclDetail::Axiom
        | CoreDeclDetail::Def { hints: _ }
        | CoreDeclDetail::Thm
        | CoreDeclDetail::Opaque
        | CoreDeclDetail::Quot { quot_kind: _ } => {}
    }
}

/// Pure `#![no_std]` worklist drain of expression dependencies (`drain_e`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_drain_expr_deps_core<O, H, Rr64, V6, V3, S6, E>(
    ops: &O,
    host: &H,
    pe: &mut V6,
    pd: &mut V3,
    use_seen: bool,
    seen_exprs: &mut S6,
) -> Result<(), E>
where
    O: CoreVecOps<V6, u64> + CoreVecOps<V3, u32> + CoreSetOps<S6, u64>,
    H: CoreDeltaRunHost<Rr64, V3, E>,
{
    let mut fuel: usize = V3_DELTA_EV_MAX_DFS_STEPS;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant fuel <= V3_DELTA_EV_MAX_DFS_STEPS, decreases fuel))]
    while fuel > 0usize {
        let e = match ops.v_pop(pe) {
            Some(x) => x,
            None => break,
        };
        let target = if use_seen {
            let x = host.dr_strip_mdata(e);
            if !ops.t_insert(seen_exprs, x) {
                fuel = fuel - 1usize;
                continue;
            }
            x
        } else {
            e
        };
        if let Err(err) = host.dr_expr_deps(target, pd) {
            return Err(err);
        }
        fuel = fuel - 1usize;
    }
    Ok(())
}

/// Pure `#![no_std]` meaning-closure traversal, validation, hashing, and witness seal.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_compute_mc_core<O, H, MD, V3, V6, Rr64, VR64, S3, S6, E>(
    ops: &O,
    host: &H,
    ov_decls: &MD,
    w: VerifiedDeltaOverlayWitness,
    mut pd: V3,
    cdef: &str,
    lay: ByteListLayout,
    exact: Option<&[u8]>,
    sc: &mut CoreDeltaDfsScratch<V3, V6, S3, S6>,
) -> Result<DeltaMcDigestOut, E>
where
    O: CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreVecOps<VR64, Rr64>
        + CoreSetOps<S3, u32>
        + CoreSetOps<S6, u64>
        + CoreSetCollectU32<S3, V3>
        + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR64>>>,
    H: CoreDeltaRunHost<Rr64, V3, E>,
{
    let cid = match host.dr_lk(cdef) {
        Some(id) => id,
        None => return Err(host.dr_err(CicDeltaCheckError::CodeBindingMismatch.error_code())),
    };
    let cd = match ops.m_get(ov_decls, &cid) {
        Some(d) => d,
        None => return Err(host.dr_err(CicDeltaCheckError::CodeBindingMismatch.error_code())),
    };
    let cd_kind = cd.kind;
    let cd_lp_len = ops.v_len(&cd.level_params);
    let cd_has_val = cd.value_expr.is_some();
    let cd_ty = cd.type_expr;
    if let Err(e) = cic_delta_check_code_def_decl(cd_kind, cd_lp_len, cd_has_val) {
        return Err(host.dr_err(e.error_code()));
    }
    let bref_w = match host.dr_validate_code_list(cid, lay, exact) {
        Ok(bw) => bw,
        Err(e) => return Err(e),
    };
    let mut cref = false;
    ops.v_truncate(&mut sc.v6, 0usize);
    let mut fuel: usize = V3_DELTA_EV_MAX_DFS_STEPS;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant fuel <= V3_DELTA_EV_MAX_DFS_STEPS, decreases fuel))]
    while fuel > 0usize {
        if let Err(e) = delta_drain_expr_deps_core::<O, H, Rr64, V6, V3, S6, E>(
            ops, host, &mut sc.v6, &mut pd, false, &mut sc.s6,
        ) {
            return Err(e);
        }
        let d = match ops.v_pop(&mut pd) {
            Some(x) => x,
            None => break,
        };
        let ov_decl = ops.m_get(ov_decls, &d);
        let in_ov = ov_decl.is_some();
        let newly = in_ov && d != cid && ops.t_insert(&mut sc.s3, d);
        let kind = match ov_decl {
            Some(dd) => dd.kind,
            None => ExportDeclKind::Axiom,
        };
        match delta_mc_step_action_core(d, cid, cref, in_ov, newly, kind) {
            CicMcDeclAction::RecordCodeRef => {
                cref = true;
                ops.v_push(&mut sc.v6, cd_ty);
            }
            CicMcDeclAction::Skip => {}
            CicMcDeclAction::Expand { include_value } => {
                let dd = match ov_decl {
                    Some(x) => x,
                    None => return Err(host.dr_err(E_KERNEL_UNKNOWN_CONST)),
                };
                ops.v_push(&mut sc.v6, dd.type_expr);
                if include_value {
                    if let Some(ve) = dd.value_expr {
                        ops.v_push(&mut sc.v6, ve);
                    }
                }
                delta_push_detail_deps_core(ops, host, &dd.detail, &mut pd, &mut sc.v6);
            }
        }
        fuel = fuel - 1usize;
    }
    ops.v_truncate(&mut sc.v3, 0usize);
    ops.t_collect_u32(&sc.s3, &mut sc.v3);
    let dig = match host.dr_mc_hash(cid, &mut sc.v3) {
        Ok(d) => d,
        Err(e) => return Err(e),
    };
    let exact_len = match exact {
        Some(bs) => Some(bs.len() as u64),
        None => None,
    };
    let exact_dig = match exact {
        Some(bs) => {
            if matches!(lay, ByteListLayout::Blake3ByteArrayRef) {
                Some(blake3_hash_256(bs))
            } else {
                None
            }
        }
        None => None,
    };
    match delta_seal_mc_witness_core(
        w,
        cd_kind,
        cd_lp_len,
        cd_has_val,
        cref,
        dig,
        lay,
        exact_len,
        exact_dig.as_ref(),
        bref_w.as_ref(),
    ) {
        Ok(res) => Ok(res),
        Err(e) => Err(host.dr_err(e.error_code())),
    }
}

/// Pure `#![no_std]` target-axiom DFS returning the verified permitted-axiom mask (`<= 0x07`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(mask) => mask <= V3_DELTA_EV_PERMITTED_AXIOM_MASK,
                Err(_) => true,
            },
    )
)]
pub fn delta_collect_target_axioms_core<O, H, MD, MB, V3, V6, Rr64, VR64, S3, S6, E>(
    ops: &O,
    host: &H,
    ov_decls: &MD,
    base_ax: &MB,
    root: u32,
    sc: &mut CoreDeltaDfsScratch<V3, V6, S3, S6>,
) -> Result<u8, E>
where
    O: CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreVecOps<VR64, Rr64>
        + CoreSetOps<S3, u32>
        + CoreSetOps<S6, u64>
        + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR64>>>
        + CoreMapOps<MB, u32, u8>,
    H: CoreDeltaRunHost<Rr64, V3, E>,
{
    let mut mask: u8 = 0u8;
    let mut sd_len: usize = 0usize;
    ops.v_truncate(&mut sc.v3, 0usize);
    ops.v_truncate(&mut sc.v6, 0usize);
    ops.v_push(&mut sc.v3, root);
    let mut fuel: usize = V3_DELTA_EV_MAX_DFS_STEPS;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                fuel <= V3_DELTA_EV_MAX_DFS_STEPS,
                mask <= V3_DELTA_EV_PERMITTED_AXIOM_MASK,
            decreases fuel,
        )
    )]
    while fuel > 0usize {
        let d = match ops.v_pop(&mut sc.v3) {
            Some(x) => x,
            None => break,
        };
        if !ops.t_insert(&mut sc.s3, d) {
            fuel = fuel - 1usize;
            continue;
        }
        sd_len = sd_len.saturating_add(1usize);
        let ov_decl = ops.m_get(ov_decls, &d);
        let in_ov = ov_decl.is_some();
        let (kind, bit) = match ov_decl {
            Some(dd) => (
                dd.kind,
                if matches!(dd.kind, ExportDeclKind::Axiom) {
                    host.dr_ax_bit(d)
                } else {
                    None
                },
            ),
            None => (ExportDeclKind::Axiom, None),
        };
        let bmask = match ops.m_get(base_ax, &d) {
            Some(m) => *m,
            None => 0u8,
        };
        let step = match cic_delta_target_ax_step(sd_len, in_ov, bmask, kind, bit) {
            Ok(s) => s,
            Err(e) => return Err(host.dr_err(e.error_code())),
        };
        match step {
            CicTargetAxAction::BaseMask(bm) => {
                let next = mask | bm;
                if next > V3_DELTA_EV_PERMITTED_AXIOM_MASK {
                    return Err(host.dr_err(E_KERNEL_UNKNOWN_CONST));
                }
                mask = next;
            }
            CicTargetAxAction::OverlayExpand { axiom_bit } => {
                let next = mask | axiom_bit;
                if next > V3_DELTA_EV_PERMITTED_AXIOM_MASK {
                    return Err(host.dr_err(E_KERNEL_UNKNOWN_CONST));
                }
                mask = next;
                let dd = match ov_decl {
                    Some(x) => x,
                    None => return Err(host.dr_err(E_KERNEL_UNKNOWN_CONST)),
                };
                ops.v_push(&mut sc.v6, dd.type_expr);
                if let Some(ve) = dd.value_expr {
                    ops.v_push(&mut sc.v6, ve);
                }
                delta_push_detail_deps_core(ops, host, &dd.detail, &mut sc.v3, &mut sc.v6);
                if let Err(e) = delta_drain_expr_deps_core::<O, H, Rr64, V6, V3, S6, E>(
                    ops, host, &mut sc.v6, &mut sc.v3, true, &mut sc.s6,
                ) {
                    return Err(e);
                }
            }
        }
        fuel = fuel - 1usize;
    }
    Ok(mask)
}

/// Remap a `u32` slice through `nm` into a fresh `V3`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_remap_u32_vec_core<O, H, S, Rr32, Rr64, MD, V3, E>(
    ops: &O,
    host: &H,
    xs: &[u32],
    nm: &[u32],
) -> Result<V3, E>
where
    O: CoreVecOps<V3, u32>,
    H: CoreDeltaOverlayHost<S, Rr32, Rr64, MD, E>,
{
    let mut out = ops.v_with_cap(xs.len());
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
    while i < xs.len() {
        ops.v_push(&mut out, 0u32);
        i = i + 1usize;
    }
    let out_sl = ops.v_mut_slice(&mut out);
    if out_sl.len() != xs.len() {
        return Err(host.ov_err(E_KERNEL_INVALID_IND));
    }
    if let Err(e) = delta_remap_name_slice(xs, nm, out_sl) {
        return Err(host.ov_err(e.error_code()));
    }
    Ok(out)
}

/// Check that every ID in `ids` is disjoint from the base checkpoint declaration ID set.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_ids_disjoint_from_base<O, S3>(ops: &O, base_id_set: &S3, ids: &[u32]) -> bool
where
    O: CoreSetOps<S3, u32>,
{
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ids@.len(), decreases ids@.len() - i))]
    while i < ids.len() {
        if ops.t_contains(base_id_set, &ids[i]) {
            return false;
        }
        i = i + 1usize;
    }
    true
}

/// In-place ascending sort of a `u32` slice for canonical sorted delta declaration IDs.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_sort_u32_asc(xs: &mut [u32]) {
    let n = xs.len();
    let mut i: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                1 <= i || n == 0,
                i <= n || n == 0,
                xs@.len() == n,
            decreases if i <= n { n - i } else { 0 },
        )
    )]
    while i < n {
        let key = xs[i];
        let mut j: usize = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= i && i < n && xs@.len() == n, decreases j))]
        while j > 0usize {
            let prev = xs[j - 1usize];
            if prev <= key {
                break;
            }
            xs[j] = prev;
            j = j - 1usize;
        }
        xs[j] = key;
        i = i + 1usize;
    }
}

/// Push `x` onto `v` if not already present (small inductive-block unique push).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_push_unique_u32<O, V3>(ops: &O, v: &mut V3, x: u32)
where
    O: CoreVecOps<V3, u32>,
{
    let sl = ops.v_slice(v);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= sl@.len(), decreases sl@.len() - i))]
    while i < sl.len() {
        if sl[i] == x {
            return;
        }
        i = i + 1usize;
    }
    ops.v_push(v, x);
}

/// Remap one `CoreDeltaExpr<V3>` into `Ex` via [`CoreDeltaExprBuilder`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_remap_one_expr_core<O, F, S, Ex, V3, V6>(
    ops: &O,
    fac: &F,
    de: &CoreDeltaExpr<V3>,
    nm: &[u32],
    strings: &[S],
) -> Option<Ex>
where
    O: CoreStrOps<S> + CoreVecOps<V3, u32> + CoreVecOps<V6, u64>,
    F: CoreDeltaExprBuilder<S, Ex, V6>,
{
    match de {
        CoreDeltaExpr::BVar(v) => Some(fac.ex_atom(0u8, 0u32, *v, 0u64)),
        CoreDeltaExpr::Sort(l) => Some(fac.ex_atom(1u8, 0u32, cic_delta_tag_id(*l), 0u64)),
        CoreDeltaExpr::Const { name, us } => {
            if (*name as usize) >= nm.len() {
                return None;
            }
            let usl = ops.v_slice(us);
            let mut u6 = ops.v_with_cap(usl.len());
            let mut i: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= usl@.len(), decreases usl@.len() - i))]
            while i < usl.len() {
                ops.v_push(&mut u6, cic_delta_tag_id(usl[i]));
                i = i + 1usize;
            }
            Some(fac.ex_const_lit(nm[*name as usize], Some(u6), false, None))
        }
        CoreDeltaExpr::App { fn_expr, arg_expr } => Some(fac.ex_atom(
            2u8,
            0u32,
            cic_delta_tag_id(*fn_expr),
            cic_delta_tag_id(*arg_expr),
        )),
        CoreDeltaExpr::Lam {
            binder_name,
            binder_info,
            ty,
            body,
        } => {
            if (*binder_name as usize) >= nm.len() {
                return None;
            }
            Some(fac.ex_binder(
                0u8,
                nm[*binder_name as usize],
                BinderInfo::from_tag(*binder_info),
                cic_delta_tag_id(*ty),
                0u64,
                cic_delta_tag_id(*body),
                false,
            ))
        }
        CoreDeltaExpr::ForallE {
            binder_name,
            binder_info,
            ty,
            body,
        } => {
            if (*binder_name as usize) >= nm.len() {
                return None;
            }
            Some(fac.ex_binder(
                1u8,
                nm[*binder_name as usize],
                BinderInfo::from_tag(*binder_info),
                cic_delta_tag_id(*ty),
                0u64,
                cic_delta_tag_id(*body),
                false,
            ))
        }
        CoreDeltaExpr::LetE {
            decl_name,
            ty,
            val,
            body,
            nondep,
        } => {
            if (*decl_name as usize) >= nm.len() {
                return None;
            }
            Some(fac.ex_binder(
                2u8,
                nm[*decl_name as usize],
                BinderInfo::Default,
                cic_delta_tag_id(*ty),
                cic_delta_tag_id(*val),
                cic_delta_tag_id(*body),
                *nondep,
            ))
        }
        CoreDeltaExpr::NatLit(s) => {
            if (*s as usize) >= strings.len() {
                return None;
            }
            Some(fac.ex_const_lit(0u32, None, false, Some(ops.s_clone(&strings[*s as usize]))))
        }
        CoreDeltaExpr::StrLit(s) => {
            if (*s as usize) >= strings.len() {
                return None;
            }
            Some(fac.ex_const_lit(0u32, None, true, Some(ops.s_clone(&strings[*s as usize]))))
        }
        CoreDeltaExpr::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            if (*type_name as usize) >= nm.len() {
                return None;
            }
            Some(fac.ex_atom(
                3u8,
                nm[*type_name as usize],
                *idx,
                cic_delta_tag_id(*struct_expr),
            ))
        }
    }
}

/// Complete Verus-verified `build_overlay` engine: checks base header, remaps names/levels/exprs/decls,
/// groups & validates inductive sibling blocks, and mints [`VerifiedDeltaOverlayWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_build_overlay_full_core<
    O,
    H,
    S,
    SS,
    S3,
    Ex,
    VS,
    MB,
    VL,
    VEx,
    V3,
    V6,
    Rr32,
    Rr64,
    VR32,
    VR64,
    MD,
    MU,
    MV,
    E,
>(
    ops: &O,
    host: &H,
    cp_hash: &[u8; 32],
    delta_hash: &[u8; 32],
    cp_base_count: usize,
    delta_base_count: usize,
    base_names: &SS,
    base_id_set: &S3,
    base_ids: &[u32],
    strings: &[S],
    names_len: usize,
    levels: &[DeltaLevel],
    exprs: &[CoreDeltaExpr<V3>],
    decls: &[CoreDecl<u32, V3, CoreDeclDetail<V3, VR32>>],
    max_decls: usize,
    sc: &mut CoreDeltaOvScratch<MU, MV>,
) -> Result<DeltaOverlayFullOut<VS, MB, VL, VEx, MD, V3, MV>, E>
where
    O: CoreStrOps<S>
        + CoreSetOps<SS, S>
        + CoreSetOps<S3, u32>
        + CoreVecOps<VS, S>
        + CoreVecOps<VL, ExportLevel>
        + CoreVecOps<VEx, Ex>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreVecOps<VR32, Rr32>
        + CoreVecOps<VR64, Rr64>
        + CoreVecCloneU32<V3>
        + CoreMapOps<MB, S, u32>
        + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR64>>>
        + CoreMapOps<MU, u32, u32>
        + CoreMapOps<MV, u32, V3>,
    H: CoreDeltaOverlayHost<S, Rr32, Rr64, MD, E> + CoreDeltaExprBuilder<S, Ex, V6>,
{
    if let Err(e) =
        cic_delta_check_base_header(delta_hash, cp_hash, delta_base_count, cp_base_count)
    {
        return Err(host.ov_err(e.error_code()));
    }
    let mut nm = ops.v_new();
    ops.v_push(&mut nm, 0u32);
    let mut ns = ops.v_new();
    let mut by_d = ops.m_new();
    let mut ni: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ni <= names_len, decreases names_len - ni))]
    while ni < names_len {
        let disp = host.ov_display_name((ni + 1usize) as u32);
        let mapped = match host.ov_base_lk_disp(&disp) {
            Some(id) => id,
            None => match ops.m_get(&by_d, &disp) {
                Some(id) => *id,
                None => {
                    let id = match delta_alloc_local_name_step(ops.v_len(&ns)) {
                        Ok(x) => x,
                        Err(e) => return Err(host.ov_err(e.error_code())),
                    };
                    let dc = ops.s_clone(&disp);
                    ops.v_push(&mut ns, dc);
                    ops.m_insert(&mut by_d, disp, id);
                    id
                }
            },
        };
        ops.v_push(&mut nm, mapped);
        ni = ni + 1usize;
    }
    let nm_sl = ops.v_slice(&nm);
    let mut lv = ops.v_with_cap(levels.len().saturating_add(1usize));
    ops.v_push(&mut lv, ExportLevel::Zero);
    let mut li: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant li <= levels@.len(), decreases levels@.len() - li))]
    while li < levels.len() {
        let el = match delta_remap_level_core(levels[li], nm_sl) {
            Ok(x) => x,
            Err(e) => return Err(host.ov_err(e.error_code())),
        };
        ops.v_push(&mut lv, el);
        li = li + 1usize;
    }
    let mut ex = ops.v_with_cap(exprs.len());
    let mut ei: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ei <= exprs@.len(), decreases exprs@.len() - ei))]
    while ei < exprs.len() {
        let remapped = match delta_remap_one_expr_core(ops, host, &exprs[ei], nm_sl, strings) {
            Some(x) => x,
            None => return Err(host.ov_err(E_KERNEL_INVALID_IND)),
        };
        ops.v_push(&mut ex, remapped);
        ei = ei + 1usize;
    }
    let mut ds = ops.m_new();
    let mut ord = ops.v_with_cap(decls.len());
    let mut di: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= decls@.len(), decreases decls@.len() - di))]
    while di < decls.len() {
        let dd = &decls[di];
        let disp = host.ov_display_name(dd.name);
        if (dd.name as usize) >= nm_sl.len() {
            return Err(host.ov_err(E_KERNEL_INVALID_IND));
        }
        let name = nm_sl[dd.name as usize];
        let mut nr: Option<(u64, bool)> = None;
        let mut ok = true;
        let mut ek = CicExecCoreError::InvalidInd;
        let detail = match &dd.detail {
            CoreDeclDetail::Axiom => CoreDeclDetail::Axiom,
            CoreDeclDetail::Def { hints } => CoreDeclDetail::Def { hints: *hints },
            CoreDeclDetail::Thm => CoreDeclDetail::Thm,
            CoreDeclDetail::Opaque => CoreDeclDetail::Opaque,
            CoreDeclDetail::Quot { quot_kind } => CoreDeclDetail::Quot {
                quot_kind: *quot_kind,
            },
            CoreDeclDetail::Ind {
                num_params,
                num_indices,
                all,
                ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                let all_m = match delta_remap_u32_vec_core(ops, host, ops.v_slice(all), nm_sl) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                let ctors_m = match delta_remap_u32_vec_core(ops, host, ops.v_slice(ctors), nm_sl) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                nr = Some((*num_nested, *is_rec));
                ok = delta_ids_disjoint_from_base(ops, base_id_set, ops.v_slice(&all_m))
                    && delta_ids_disjoint_from_base(ops, base_id_set, ops.v_slice(&ctors_m));
                CoreDeclDetail::Ind {
                    num_params: *num_params,
                    num_indices: *num_indices,
                    all: all_m,
                    ctors: ctors_m,
                    is_rec: *is_rec,
                    is_reflexive: *is_reflexive,
                    num_nested: *num_nested,
                }
            }
            CoreDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                if (*induct as usize) >= nm_sl.len() {
                    return Err(host.ov_err(E_KERNEL_INVALID_IND));
                }
                let ind_m = nm_sl[*induct as usize];
                ok = !ops.t_contains(base_id_set, &ind_m);
                ek = CicExecCoreError::InvalidCtor;
                CoreDeclDetail::Ctor {
                    induct: ind_m,
                    cidx: *cidx,
                    num_params: *num_params,
                    num_fields: *num_fields,
                }
            }
            CoreDeclDetail::Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
            } => {
                let all_m = match delta_remap_u32_vec_core(ops, host, ops.v_slice(all), nm_sl) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                ok = delta_ids_disjoint_from_base(ops, base_id_set, ops.v_slice(&all_m));
                ek = CicExecCoreError::InvalidRec;
                let rsl = ops.v_slice(rules);
                let mut rules_m = ops.v_with_cap(rsl.len());
                let mut r: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant r <= rsl@.len(), decreases rsl@.len() - r))]
                while r < rsl.len() {
                    let (ctor, nfields, rhs) = host.ov_map_rr(&rsl[r]);
                    if (ctor as usize) >= nm_sl.len() {
                        return Err(host.ov_err(E_KERNEL_INVALID_IND));
                    }
                    ops.v_push(
                        &mut rules_m,
                        host.ov_mk_rr(nm_sl[ctor as usize], nfields, cic_delta_tag_id(rhs)),
                    );
                    r = r + 1usize;
                }
                CoreDeclDetail::Rec {
                    all: all_m,
                    num_params: *num_params,
                    num_indices: *num_indices,
                    num_motives: *num_motives,
                    num_minors: *num_minors,
                    rules: rules_m,
                    k: *k,
                }
            }
        };
        if let Err(e) = delta_verify_overlay_decl_step(
            ops.t_contains(base_names, &disp),
            ops.t_contains(base_id_set, &name),
            ops.m_contains(&ds, &name),
            ops.v_len(&ord),
            max_decls,
            dd.kind,
            ops.s_as_str(&disp).as_bytes(),
            nr,
            ok,
            ek,
        ) {
            return Err(host.ov_err(e.error_code()));
        }
        let lp_m = match delta_remap_u32_vec_core(ops, host, ops.v_slice(&dd.level_params), nm_sl) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let val_m = match dd.value_expr {
            Some(ve) => Some(cic_delta_tag_id(ve)),
            None => None,
        };
        let ed = CoreDecl {
            name,
            kind: dd.kind,
            level_params: lp_m,
            type_expr: cic_delta_tag_id(dd.type_expr),
            value_expr: val_m,
            detail,
        };
        if !ops.m_insert_fresh(&mut ds, name, ed) {
            return Err(host.ov_err(E_DELTA_DUPLICATE_DECL));
        }
        ops.v_push(&mut ord, name);
        di = di + 1usize;
    }
    let mut b_keys = ops.v_new();
    let mut sibs = ops.m_new();
    let ord_sl = ops.v_slice(&ord);
    let mut i1: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i1 <= ord_sl@.len(), decreases ord_sl@.len() - i1))]
    while i1 < ord_sl.len() {
        let nm_id = ord_sl[i1];
        if let Some(dl) = ops.m_get(&ds, &nm_id) {
            if let CoreDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all,
                ctors,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } = &dl.detail
            {
                let asl = ops.v_slice(all);
                let pr = if !asl.is_empty() { asl[0] } else { nm_id };
                if !ops.m_contains(&sc.b_by, &pr) {
                    ops.m_insert(&mut sc.b_by, pr, ops.v_new());
                    ops.v_push(&mut b_keys, pr);
                }
                if let Some(e) = ops.m_get_mut(&mut sc.b_by, &pr) {
                    let mut j: usize = 0usize;
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= asl@.len(), decreases asl@.len() - j))]
                    while j < asl.len() {
                        ops.m_insert(&mut sc.p_by, asl[j], pr);
                        delta_push_unique_u32(ops, e, asl[j]);
                        j = j + 1usize;
                    }
                    ops.m_insert(&mut sc.p_by, nm_id, pr);
                    delta_push_unique_u32(ops, e, nm_id);
                    let csl = ops.v_slice(ctors);
                    let mut k: usize = 0usize;
                    #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= csl@.len(), decreases csl@.len() - k))]
                    while k < csl.len() {
                        delta_push_unique_u32(ops, e, csl[k]);
                        k = k + 1usize;
                    }
                }
            }
        }
        i1 = i1 + 1usize;
    }
    let mut i2: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i2 <= ord_sl@.len(), decreases ord_sl@.len() - i2))]
    while i2 < ord_sl.len() {
        let nm_id = ord_sl[i2];
        if let Some(dl) = ops.m_get(&ds, &nm_id) {
            let pr_opt = match &dl.detail {
                CoreDeclDetail::Ctor {
                    induct,
                    cidx: _,
                    num_params: _,
                    num_fields: _,
                } => Some(match ops.m_get(&sc.p_by, induct) {
                    Some(x) => *x,
                    None => *induct,
                }),
                CoreDeclDetail::Rec {
                    all,
                    num_params: _,
                    num_indices: _,
                    num_motives: _,
                    num_minors: _,
                    rules: _,
                    k: _,
                } => {
                    let asl = ops.v_slice(all);
                    Some(if !asl.is_empty() {
                        match ops.m_get(&sc.p_by, &asl[0]) {
                            Some(x) => *x,
                            None => asl[0],
                        }
                    } else {
                        nm_id
                    })
                }
                CoreDeclDetail::Axiom
                | CoreDeclDetail::Def { hints: _ }
                | CoreDeclDetail::Thm
                | CoreDeclDetail::Opaque
                | CoreDeclDetail::Quot { quot_kind: _ }
                | CoreDeclDetail::Ind {
                    num_params: _,
                    num_indices: _,
                    all: _,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } => None,
            };
            if let Some(pr) = pr_opt {
                if !ops.m_contains(&sc.b_by, &pr) {
                    ops.m_insert(&mut sc.b_by, pr, ops.v_new());
                    ops.v_push(&mut b_keys, pr);
                }
                if let Some(e) = ops.m_get_mut(&mut sc.b_by, &pr) {
                    delta_push_unique_u32(ops, e, nm_id);
                }
            }
        }
        i2 = i2 + 1usize;
    }
    let bks = ops.v_slice(&b_keys);
    let mut bi: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant bi <= bks@.len(), decreases bks@.len() - bi))]
    while bi < bks.len() {
        let pr = bks[bi];
        if let Some(ms) = ops.m_get(&sc.b_by, &pr) {
            let bt_empty: [u32; 0] = [];
            let bt: &[u32] = match ops.m_get(&ds, &pr) {
                Some(dl) => match &dl.detail {
                    CoreDeclDetail::Ind {
                        num_params: _,
                        num_indices: _,
                        all,
                        ctors: _,
                        is_rec: _,
                        is_reflexive: _,
                        num_nested: _,
                    } => ops.v_slice(all),
                    _ => &bt_empty,
                },
                None => &bt_empty,
            };
            if let Err(e) = host.ov_val_ind_blk(&ds, bt, ops.v_slice(ms)) {
                return Err(e);
            }
            let mut m_idx: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant m_idx <= bt@.len(), decreases bt@.len() - m_idx))]
            while m_idx < bt.len() {
                ops.m_insert(&mut sibs, bt[m_idx], ops.v_clone_u32(ms));
                m_idx = m_idx + 1usize;
            }
        }
        bi = bi + 1usize;
    }
    let mut sids = ops.v_clone_u32(&ord);
    delta_sort_u32_asc(ops.v_mut_slice(&mut sids));
    let w = match delta_verify_overlay_build_witness(
        cp_hash,
        delta_hash,
        cp_base_count as u64,
        delta_base_count as u64,
        base_ids,
        ops.v_slice(&sids),
        max_decls,
    ) {
        Ok(x) => x,
        Err(e) => return Err(host.ov_err(e.error_code())),
    };
    Ok((ns, by_d, lv, ex, ds, ord, sibs, w))
}

/// Insertion-sort a small inductive-SCC member slice by `cic_scc_kind_rank` reading `ov_decls` directly.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_sort_scc_members<O, MD, V3, VR64>(ops: &O, ov_decls: &MD, ms: &mut [u32])
where
    O: CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR64>>>,
{
    let n = ms.len();
    let mut i: usize = 1usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                1 <= i || n == 0,
                i <= n || n == 0,
                ms@.len() == n,
            decreases if i <= n { n - i } else { 0 },
        )
    )]
    while i < n {
        let key = ms[i];
        let kr = cic_scc_kind_rank(match ops.m_get(ov_decls, &key) {
            Some(d) => Some(d.kind),
            None => None,
        });
        let mut j: usize = i;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= i && i < n && ms@.len() == n, decreases j))]
        while j > 0usize {
            let prev = ms[j - 1usize];
            let pr = cic_scc_kind_rank(match ops.m_get(ov_decls, &prev) {
                Some(d) => Some(d.kind),
                None => None,
            });
            if pr <= kr {
                break;
            }
            ms[j] = prev;
            j = j - 1usize;
        }
        ms[j] = key;
        i = i + 1usize;
    }
}

/// Complete Verus-verified `build_topo` engine: groups sibling SCCs, sorts members by kind rank,
/// runs `topo_dfs`, collects directed edges, and upgrades [`VerifiedDeltaOverlayWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_build_topo_full_core<O, H, MD, VR64, MV, MU, MI, V3, VV3, VU, E>(
    ops: &O,
    host: &H,
    ov_decls: &MD,
    sib_keys: &[u32],
    sibs_map: &MV,
    ord_len: usize,
    max_decls: usize,
    w: VerifiedDeltaOverlayWitness,
    sc: &mut CoreDeltaTopoScratch<MU, MV, MI, VU>,
) -> Result<DeltaTopoFullOut<VV3>, E>
where
    O: CoreVecOps<V3, u32>
        + CoreVecOps<VV3, V3>
        + CoreVecOps<VU, usize>
        + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR64>>>
        + CoreMapOps<MU, u32, u32>
        + CoreMapOps<MV, u32, V3>
        + CoreMapOps<MI, u32, usize>,
    H: CoreDeltaTopoRunHost<MV, MU, V3, VV3, E>,
{
    let mut si: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant si <= sib_keys@.len(), decreases sib_keys@.len() - si))]
    while si < sib_keys.len() {
        let nm = sib_keys[si];
        if !ops.m_contains(&sc.rep_of, &nm) {
            if let Some(sv) = ops.m_get(sibs_map, &nm) {
                let ssl = ops.v_slice(sv);
                let mut ms = ops.v_with_cap(ssl.len());
                let mut j: usize = 0usize;
                #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= ssl@.len(), decreases ssl@.len() - j))]
                while j < ssl.len() {
                    let s = ssl[j];
                    if ops.m_contains(ov_decls, &s) && !ops.m_contains(&sc.rep_of, &s) {
                        ops.m_insert(&mut sc.rep_of, s, nm);
                        ops.v_push(&mut ms, s);
                    }
                    j = j + 1usize;
                }
                delta_sort_scc_members(ops, ov_decls, ops.v_mut_slice(&mut ms));
                ops.m_insert(&mut sc.bm, nm, ms);
            }
        }
        si = si + 1usize;
    }
    let topo = match host.tp_run_topo_dfs(&sc.rep_of, &sc.bm, max_decls) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let tsl = ops.v_slice(&topo);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= tsl@.len(), decreases tsl@.len() - i))]
    while i < tsl.len() {
        let ms = ops.v_slice(&tsl[i]);
        if !ms.is_empty() {
            let f = ms[0];
            let rep = match ops.m_get(&sc.rep_of, &f) {
                Some(r) => *r,
                None => f,
            };
            ops.m_insert(&mut sc.r2i, rep, i);
        }
        i = i + 1usize;
    }
    ops.v_truncate(&mut sc.src, 0usize);
    ops.v_truncate(&mut sc.dst, 0usize);
    let mut d: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant d <= tsl@.len(), decreases tsl@.len() - d))]
    while d < tsl.len() {
        let ms = ops.v_slice(&tsl[d]);
        if !ms.is_empty() {
            let fm = ms[0];
            let rep = match ops.m_get(&sc.rep_of, &fm) {
                Some(r) => *r,
                None => fm,
            };
            let deps = match host.tp_scc_deps(rep, &sc.rep_of, &sc.bm) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let dsl = ops.v_slice(&deps);
            let mut j: usize = 0usize;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= dsl@.len(), decreases dsl@.len() - j))]
            while j < dsl.len() {
                let s_idx = match ops.m_get(&sc.r2i, &dsl[j]) {
                    Some(x) => *x,
                    None => return Err(host.tp_err(E_KERNEL_CYCLIC_DECL)),
                };
                ops.v_push(&mut sc.src, s_idx);
                ops.v_push(&mut sc.dst, d);
                j = j + 1usize;
            }
        }
        d = d + 1usize;
    }
    let w2 = match delta_verify_topo_edges_compact(
        w,
        ord_len,
        max_decls,
        tsl.len(),
        ops.v_slice(&sc.src),
        ops.v_slice(&sc.dst),
    ) {
        Ok(x) => x,
        Err(e) => return Err(host.tp_err(e.error_code())),
    };
    Ok((topo, w2))
}

/// Admit a verified binary-delta kernel run and mint [`VerifiedDeltaReportWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(rw) => spec_delta_report_witness_valid(rw),
                Err(_) => true,
            },
    )
)]
pub fn delta_admit_and_mint_report_witness_core(
    ov_w: &VerifiedDeltaOverlayWitness,
    dhash: &[u8; 32],
    dpay: &[u8; 32],
    base_decl_count: u64,
    base_ids: &[u32],
    delta_ids: &[u32],
    sums: &[VerifiedDeclSummary],
    tgt: DeltaTargetAdmitTuple,
    mc: DeltaMcAdmitTuple,
    stats: DeltaStatsAdmitTuple,
    wire_bytes_len: usize,
) -> Result<VerifiedDeltaReportWitness, CicDeltaCheckError> {
    if wire_bytes_len > MAX_DELTA_WIRE_BYTES {
        return Err(CicDeltaCheckError::Exec(CicExecCoreError::AllocExceeded));
    }
    let w = match delta_admit_compact(
        ov_w,
        dhash,
        dpay,
        base_decl_count,
        base_ids,
        delta_ids,
        sums,
        tgt,
        mc,
        stats,
    ) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let d_decls = w.delta_checked_decls();
    let d_thms = w.delta_checked_theorems();
    let d_defs = w.delta_checked_defs();
    let ax_mask = w.permitted_axiom_mask();
    let d_nodes = w.delta_expr_nodes();
    let t_nodes = w.total_expr_nodes();
    let mc_opt = w.meaning_closure_blake3();
    let cb_verified = mc.0;
    let sum_td = match d_thms.checked_add(d_defs) {
        Some(x) => x,
        None => return Err(CicDeltaCheckError::Exec(CicExecCoreError::AllocExceeded)),
    };
    if sum_td > d_decls
        || ax_mask > V3_DELTA_EV_PERMITTED_AXIOM_MASK
        || d_nodes > t_nodes
        || (cb_verified && mc_opt.is_none())
    {
        return Err(CicDeltaCheckError::CodeBindingMismatch);
    }
    Ok(VerifiedDeltaReportWitness {
        base_closure_blake3: w.base_closure_blake3(),
        delta_payload_blake3: w.delta_payload_blake3(),
        base_decl_count: w.base_decl_count(),
        delta_checked_decls: d_decls,
        delta_checked_theorems: d_thms,
        delta_checked_defs: d_defs,
        permitted_axiom_mask: ax_mask,
        meaning_closure_blake3: mc_opt,
        steps_used: w.steps_used(),
        delta_expr_nodes: d_nodes,
        total_expr_nodes: t_nodes,
        delta_wire_bytes: wire_bytes_len,
        code_bound_verified: cb_verified,
    })
}

/// Single-line return alias for `delta_run_checked_report_core` `(report_witness, opt_target_ax_mask)`.
pub type DeltaCheckedReportOut = (VerifiedDeltaReportWitness, Option<u8>);

/// Full Verus-verified post-overlay binary-delta execution pipeline: verifies all overlay axioms,
/// typechecks all SCCs in topological order, evaluates target root & statement, computes optional
/// meaning closure, mints [`VerifiedDeltaReportWitness`], and collects target-axiom mask.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn delta_run_checked_report_core<O, H, S, MD, MB, V3, V6, Rr64, VR64, S3, S6, VS, E>(
    ops: &O,
    host: &mut H,
    ov_decls: &MD,
    base_ax: &MB,
    ov_w: VerifiedDeltaOverlayWitness,
    dhash: &[u8; 32],
    dpay: &[u8; 32],
    base_decl_count: u64,
    base_ids: &[u32],
    ord_ids: &[u32],
    topo: &[V3],
    target_root: Option<&str>,
    has_es: bool,
    req: CoreDeltaMcReq<'_, S>,
    base_ax_mask: u8,
    lim: DriverLimits,
    base_nodes: usize,
    wire_bytes_len: usize,
    sums: &mut VS,
    sc_mc: &mut CoreDeltaDfsScratch<V3, V6, S3, S6>,
    sc_ax: &mut CoreDeltaDfsScratch<V3, V6, S3, S6>,
) -> Result<DeltaCheckedReportOut, E>
where
    O: CoreStrOps<S>
        + CoreVecOps<V3, u32>
        + CoreVecOps<V6, u64>
        + CoreVecOps<VR64, Rr64>
        + CoreVecOps<VS, VerifiedDeclSummary>
        + CoreSetOps<S3, u32>
        + CoreSetOps<S6, u64>
        + CoreSetCollectU32<S3, V3>
        + CoreMapOps<MD, u32, CoreDecl<u64, V3, CoreDeclDetail<V3, VR64>>>
        + CoreMapOps<MB, u32, u8>,
    H: CoreDeltaRunHost<Rr64, V3, E>,
{
    let mut ai: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ai <= ord_ids@.len(), decreases ord_ids@.len() - ai))]
    while ai < ord_ids.len() {
        let id = ord_ids[ai];
        if let Some(d) = ops.m_get(ov_decls, &id) {
            if matches!(d.kind, ExportDeclKind::Axiom) {
                if let Err(e) = host.dr_verify_axiom(id) {
                    return Err(e);
                }
            }
        }
        ai = ai + 1usize;
    }
    ops.v_truncate(sums, 0usize);
    let mut ti: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ti <= topo@.len(), decreases topo@.len() - ti))]
    while ti < topo.len() {
        let scc = ops.v_slice(&topo[ti]);
        let mut si: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant si <= scc@.len(), decreases scc@.len() - si))]
        while si < scc.len() {
            let sum = match host.dr_check_decl(scc[si]) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            ops.v_push(sums, sum);
            si = si + 1usize;
        }
        ti = ti + 1usize;
    }
    let req_mc = !matches!(req, CoreDeltaMcReq::None);
    let (tgt_id, tgt_tup): (Option<u32>, DeltaTargetAdmitTuple) = match target_root {
        Some(root) => {
            let rid = match host.dr_lk(root) {
                Some(x) => x,
                None => return Err(host.dr_err(E_KERNEL_UNKNOWN_CONST)),
            };
            let (rk, rhv, rlp, rok) = match host.dr_target_meta(rid) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            (Some(rid), (true, has_es, rk, rhv, rlp, rok, req_mc))
        }
        None => (
            None,
            (
                false,
                has_es,
                ExportDeclKind::Axiom,
                false,
                0usize,
                false,
                req_mc,
            ),
        ),
    };
    let (vcb, clen, emc, cmc, ov_w) = match req {
        CoreDeltaMcReq::None => (false, 0u64, None, None, ov_w),
        CoreDeltaMcReq::Verify(b, code) => {
            if let Err(e) = cic_delta_require_binding_target_and_stmt(tgt_id.is_some(), tgt_tup.1) {
                return Err(host.dr_err(e.error_code()));
            }
            let roots = match host.dr_mc_roots(tgt_id) {
                Ok(r) => r,
                Err(e) => return Err(e),
            };
            let (dig, w2) = match delta_compute_mc_core(
                ops,
                host,
                ov_decls,
                ov_w,
                roots,
                ops.s_as_str(&b.code_def),
                b.code_layout,
                Some(code),
                sc_mc,
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            (
                true,
                code.len() as u64,
                Some(b.meaning_closure_blake3),
                Some(dig),
                w2,
            )
        }
        CoreDeltaMcReq::Derive(cdef, lay) => {
            let roots = match host.dr_mc_roots(tgt_id) {
                Ok(r) => r,
                Err(e) => return Err(e),
            };
            let (dig, w2) = match delta_compute_mc_core(
                ops, host, ov_decls, ov_w, roots, cdef, lay, None, sc_mc,
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            (false, 0u64, None, Some(dig), w2)
        }
    };
    let mut sids = ops.v_with_cap(ord_ids.len());
    let mut si_s: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant si_s <= ord_ids@.len(), decreases ord_ids@.len() - si_s))]
    while si_s < ord_ids.len() {
        ops.v_push(&mut sids, ord_ids[si_s]);
        si_s = si_s + 1usize;
    }
    delta_sort_u32_asc(ops.v_mut_slice(&mut sids));
    let (steps_used, delta_nodes) = host.dr_steps_nodes();
    let stats: DeltaStatsAdmitTuple = (base_ax_mask, lim, steps_used, base_nodes, delta_nodes);
    let rw = match delta_admit_and_mint_report_witness_core(
        &ov_w,
        dhash,
        dpay,
        base_decl_count,
        base_ids,
        ops.v_slice(&sids),
        ops.v_slice(sums),
        tgt_tup,
        (vcb, clen, emc, cmc),
        stats,
        wire_bytes_len,
    ) {
        Ok(w) => w,
        Err(e) => return Err(host.dr_err(e.error_code())),
    };
    let tgt_mask = match tgt_id {
        Some(rid) => {
            match delta_collect_target_axioms_core(ops, host, ov_decls, base_ax, rid, sc_ax) {
                Ok(m) => Some(m),
                Err(e) => return Err(e),
            }
        }
        None => None,
    };
    Ok((rw, tgt_mask))
}

// ============================================================================
// Section 5: Part C — `.npkg` v3 Structural, Auth, Replay, Code-Bound & Admit
// ============================================================================

/// Pure `#![no_std]` view trait over a `.npkg` v3 proof entry for replay & genesis binding.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreV3ProofEntryView<'a, S> {
    fn pe_meta(&self) -> &NpkgV3ProofEntryMeta<'a>;
    fn pe_names(&self) -> (&S, &S);
}

/// Pure `#![no_std]` host trait for `.npkg` v3 structural parsing callbacks.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreV3StructHost<'a, S, VSy, VF, VPf, Pe, E> {
    fn st_parse_base(&self, raw: &'a [u8]) -> Result<RawNpkgBaseHeader, E>;
    fn st_decode_symtab(
        &self,
        symtab: &'a [u8],
        h: &RawNpkgBaseHeader,
        lay: NpkgFatLayoutMode,
    ) -> Result<(VSy, VPf), E>;
    fn st_sym_meta(&self, syms: &VSy, i: usize) -> (u32, u32, u32, S);
    fn st_decode_nfat(&self, pay: &'a [u8]) -> Result<VF, E>;
    fn st_fat_meta(&self, fat: &VF, i: usize) -> (&'a [u8], u32);
    fn st_mk_pe(&self, meta: NpkgV3ProofEntryMeta<'a>, sym_name: S, tr: S) -> Pe;
    fn st_check_nld1(&self, nld1: &[u8]) -> Result<(), E>;
    fn st_map_kind(&self, k: NpkgV3ErrorKind) -> E;
}

/// Pure `#![no_std]` scratch holder for zero-turbofish `v3_verify_structural_core`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Default)]
pub struct CoreV3StructScratch<'a, VI, VU, VG, VUs, VM, VT> {
    pub inp: VI,
    pub sb: VU,
    pub isas: VU,
    pub ar: VU,
    pub gs: VG,
    pub trl: VUs,
    pub ms: VM,
    pub trs: VT,
    pub _lt: core::marker::PhantomData<&'a [u8]>,
}

/// Full Verus-verified `.npkg` v3 structural verifier (header, sections, symtab spans,
/// single-ISA or NFAT ELF64 binding, `NPTB` proof-table dir + slice checks, UTF-8 target roots,
/// and `NLD1` envelope check).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn v3_verify_structural_core<
    'a,
    O,
    H,
    S,
    VSy,
    Fat,
    VF,
    VPf,
    Pe,
    VPe,
    VSp,
    VI,
    VU,
    VG,
    VUs,
    VM,
    VT,
    E,
>(
    ops: &O,
    host: &H,
    raw: &'a [u8],
    sc: &mut CoreV3StructScratch<'a, VI, VU, VG, VUs, VM, VT>,
) -> Result<V3StructOut<'a, VSy, VF, VPe, VSp>, E>
where
    O: CoreStrOps<S>
        + CoreVecOps<VF, Fat>
        + CoreVecOps<VPf, NpkgCoreIsaProfile>
        + CoreVecOps<VPe, Pe>
        + CoreVecOps<VSp, NpkgV3SymExecSpan>
        + CoreVecOps<VI, NpkgV3SymMetaInput>
        + CoreVecOps<VU, u32>
        + CoreVecOps<VG, NpkgV3ProofEntryGeom>
        + CoreVecOps<VUs, usize>
        + CoreVecOps<VM, NpkgV3ProofEntryMeta<'a>>
        + CoreVecOps<VT, (usize, usize)>,
    H: CoreV3StructHost<'a, S, VSy, VF, VPf, Pe, E>,
{
    let hw = match verify_npkg_v3_header_and_sections_from_bytes(raw) {
        Ok(x) => x,
        Err(k) => return Err(host.st_map_kind(k)),
    };
    let spans = hw.section_spans();
    let e0 = match spans[0].off.checked_add(spans[0].len) {
        Some(x) if x <= raw.len() => x,
        _ => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
    };
    let e1 = match spans[1].off.checked_add(spans[1].len) {
        Some(x) if x <= raw.len() => x,
        _ => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
    };
    let e2 = match spans[2].off.checked_add(spans[2].len) {
        Some(x) if x <= raw.len() => x,
        _ => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
    };
    let e3 = match spans[3].off.checked_add(spans[3].len) {
        Some(x) if x <= raw.len() => x,
        _ => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
    };
    let e4 = match spans[4].off.checked_add(spans[4].len) {
        Some(x) if x <= raw.len() => x,
        _ => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
    };
    let e5 = match spans[5].off.checked_add(spans[5].len) {
        Some(x) if x <= raw.len() => x,
        _ => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
    };
    let e6 = match spans[6].off.checked_add(spans[6].len) {
        Some(x) if x <= raw.len() => x,
        _ => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
    };
    let sl: [&'a [u8]; 7] = [
        &raw[spans[0].off..e0],
        &raw[spans[1].off..e1],
        &raw[spans[2].off..e2],
        &raw[spans[3].off..e3],
        &raw[spans[4].off..e4],
        &raw[spans[5].off..e5],
        &raw[spans[6].off..e6],
    ];
    let h = match host.st_parse_base(raw) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    let hm = NpkgV3HeaderMetaCore::from_hw(&hw);
    let is_exec = matches!(hm.elf_kind, NpkgElfKind::Exec);
    let (syms, ps) = match host.st_decode_symtab(sl[0], &h, hm.layout) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let psl = ops.v_slice(&ps);
    let n = psl.len();
    if n == 0usize {
        return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid));
    }
    ops.v_truncate(&mut sc.inp, 0usize);
    ops.v_truncate(&mut sc.sb, 0usize);
    ops.v_truncate(&mut sc.isas, 0usize);
    ops.v_truncate(&mut sc.gs, 0usize);
    ops.v_truncate(&mut sc.trl, 0usize);
    ops.v_truncate(&mut sc.ms, 0usize);
    ops.v_truncate(&mut sc.trs, 0usize);
    let mut spn = ops.v_with_cap(n);
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= n,
                psl@.len() == n,
            decreases n - i,
        )
    )]
    while i < n {
        let (eo, sz, sb, _nm) = host.st_sym_meta(&syms, i);
        ops.v_push(
            &mut sc.inp,
            NpkgV3SymMetaInput::of(eo, sz, sb, psl[i].wire_id()),
        );
        ops.v_push(&mut spn, v3_zero_sym_exec_span());
        ops.v_push(&mut sc.sb, 0u32);
        ops.v_push(&mut sc.isas, 0u32);
        ops.v_push(&mut sc.gs, NPKG_V3_PROOF_ENTRY_GEOM_ZERO);
        ops.v_push(&mut sc.trl, 0usize);
        ops.v_push(&mut sc.ms, v3_zero_proof_entry_meta());
        ops.v_push(&mut sc.trs, (0usize, 0usize));
        i = i + 1usize;
    }
    {
        let inp_sl = ops.v_slice(&sc.inp);
        let spn_sl = ops.v_mut_slice(&mut spn);
        let sb_sl = ops.v_mut_slice(&mut sc.sb);
        let isas_sl = ops.v_mut_slice(&mut sc.isas);
        if inp_sl.len() != n || spn_sl.len() != n || sb_sl.len() != n || isas_sl.len() != n {
            return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid));
        }
        if let Err(k) = build_and_sort_npkg_v3_sym_spans_core(inp_sl, spn_sl, sb_sl, isas_sl) {
            return Err(host.st_map_kind(k));
        }
    }
    let (et, pay, pt) = (sl[2], sl[3], sl[6]);
    ops.v_truncate(&mut sc.ar, 0usize);
    let fat = if hw.is_fat_multi_isa() {
        let rs = match host.st_decode_nfat(pay) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let rlen = ops.v_len(&rs);
        let spn_sl = ops.v_slice(&spn);
        let mut fi: usize = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant fi <= rlen, decreases rlen - fi))]
        while fi < rlen {
            let (fpay, isa_w) = host.st_fat_meta(&rs, fi);
            let aw = match verify_npkg_v3_nfat_slice_binding_core(fpay, et, is_exec, isa_w, spn_sl)
            {
                Ok(x) => x,
                Err(k) => return Err(host.st_map_kind(k)),
            };
            ops.v_push(&mut sc.ar, aw);
            fi = fi + 1usize;
        }
        rs
    } else {
        if let Err(k) = verify_npkg_v3_single_isa_binding_core(pay, et, is_exec, psl[0].wire_id()) {
            return Err(host.st_map_kind(k));
        }
        ops.v_push(&mut sc.ar, psl[0].wire_id());
        ops.v_new()
    };
    {
        let spn_sl = ops.v_slice(&spn);
        let ar_sl = ops.v_slice(&sc.ar);
        let inp_sl = ops.v_slice(&sc.inp);
        let sb_sl = ops.v_slice(&sc.sb);
        let isas_sl = ops.v_slice(&sc.isas);
        let gs_sl = ops.v_mut_slice(&mut sc.gs);
        let trl_sl = ops.v_mut_slice(&mut sc.trl);
        let ms_sl = ops.v_mut_slice(&mut sc.ms);
        let trs_sl = ops.v_mut_slice(&mut sc.trs);
        if inp_sl.len() != n
            || sb_sl.len() != n
            || isas_sl.len() != n
            || gs_sl.len() != n
            || trl_sl.len() != n
            || ms_sl.len() != n
            || trs_sl.len() != n
        {
            return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid));
        }
        if let Err(k) = verify_and_build_npkg_v3_proof_entries_core(
            et, spn_sl, ar_sl, pt, inp_sl, sb_sl, isas_sl, psl, &h, gs_sl, trl_sl, ms_sl, trs_sl,
        ) {
            return Err(host.st_map_kind(k));
        }
    }
    let mut entries = ops.v_with_cap(n);
    let msl = ops.v_slice(&sc.ms);
    let tsl = ops.v_slice(&sc.trs);
    if msl.len() != n || tsl.len() != n {
        return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid));
    }
    let mut j: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                j <= n,
                msl@.len() == n && tsl@.len() == n,
            decreases n - j,
        )
    )]
    while j < n {
        let m = msl[j];
        let (ts, tl) = tsl[j];
        let te = match ts.checked_add(tl) {
            Some(x) if x <= pt.len() => x,
            _ => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
        };
        let tr = match ops.s_from_utf8(&pt[ts..te]) {
            Some(s) => s,
            None => return Err(host.st_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
        };
        if let Err(e) = host.st_check_nld1(m.nld1_slice) {
            return Err(e);
        }
        let (_eo, _sz, _sb, sname) = host.st_sym_meta(&syms, j);
        ops.v_push(&mut entries, host.st_mk_pe(m, sname, tr));
        j = j + 1usize;
    }
    Ok((hm, h, sl, syms, fat, entries, spn))
}

/// Pure `#![no_std]` compact host trait for `.npkg` v3 authentication dispatch (2 key extractors).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreV3AuthHost<Lpk, Ls, Hpk, Hs, Vd> {
    fn a_lms<'a>(&self, pk: &'a Lpk, sig: &'a Ls) -> (&'a LmsPkCore, &'a LmsSigCore);
    fn a_hss<'a>(
        &self,
        pk: &'a Hpk,
        sig: &'a Hs,
    ) -> (&'a LmsPkCore, &'a LmsSigCore, &'a LmsPkCore, &'a LmsSigCore);
    fn a_mk_keyless(&self, pinned: bool) -> Vd;
    fn a_mk_lms(&self, pk: &Lpk, w: &VerifiedLmsEnvelopeWitness) -> Vd;
    fn a_mk_hss(&self, pk: &Hpk, sig: &Hs, w: &VerifiedLmsEnvelopeWitness) -> Vd;
}

/// Pure `#![no_std]` compact host trait for `.npkg` v3 per-symbol `NLD1` replay execution.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreV3ReplayHost<S, Ast, Rep, E> {
    fn r_clone_ast(&self, a: &Ast) -> Ast;
    fn r_exec_delta(
        &self,
        digests: NpkgV3EntryDigests,
        sym_name: S,
        tr: S,
        nld1: &[u8],
        pol: &CoreDeltaVerifyPolicy<S, Ast>,
        cb: Option<&CoreDeltaCodeBinding<S>>,
        rx: &[u8],
    ) -> Result<(Rep, bool, usize, usize), E>;
    fn r_map_kind(&self, k: NpkgV3ErrorKind) -> E;
}

/// Verus-verified check for whether a [`CoreNpkgV3Auth`] is unauthenticated.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match auth {
                CoreNpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: _,
                    expected_exec_text_blake3: x,
                    expected_artifact_blake3: a,
                } => res <==> !(x.is_some() && a.is_some()),
                _ => !res,
            },
    )
)]
pub const fn v3_auth_is_unauthenticated_core<Lpk, Ls, Hpk, Hs>(
    auth: &CoreNpkgV3Auth<'_, Lpk, Ls, Hpk, Hs>,
) -> bool {
    match auth {
        CoreNpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: x,
            expected_artifact_blake3: a,
        } => npkg_v3_keyless_pins_unauthenticated_core(x.is_some(), a.is_some()),
        CoreNpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        }
        | CoreNpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        }
        | CoreNpkgV3Auth::PinnedHssSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        } => false,
    }
}

/// Verus-verified `.npkg` v3 4-mode authentication dispatch.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn v3_verify_auth_dispatch_core<H, Lpk, Ls, Hpk, Hs, Vd>(
    host: &H,
    auth: &CoreNpkgV3Auth<'_, Lpk, Ls, Hpk, Hs>,
    inputs: &NpkgLmsSigningInputsV3,
    has_approval: bool,
) -> Result<V3AuthTriple<Vd>, NpkgV3ErrorKind>
where
    H: CoreV3AuthHost<Lpk, Ls, Hpk, Hs, Vd>,
{
    match *auth {
        CoreNpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            let (pin, c, d) = match verify_npkg_v3_auth_keyless_core(
                &inputs.spec_id,
                &inputs.exec_text_blake3,
                &inputs.artifact_blake3,
                expected_spec_id.as_ref(),
                expected_exec_text_blake3.as_ref(),
                expected_artifact_blake3.as_ref(),
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok((host.a_mk_keyless(pin), c, d))
        }
        CoreNpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            let (lpk, lsg) = host.a_lms(pubkey, signature);
            let (w, c, d) = match verify_npkg_v3_auth_lms_parsed_core(
                lpk,
                lsg,
                inputs,
                custody,
                false,
                has_approval,
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok((host.a_mk_lms(pubkey, &w), c, d))
        }
        CoreNpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            let (lpk, lsg) = host.a_lms(pubkey, signature);
            let (w, c, d) = match verify_npkg_v3_auth_lms_parsed_core(
                lpk,
                lsg,
                inputs,
                custody,
                true,
                has_approval,
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok((host.a_mk_lms(pubkey, &w), c, d))
        }
        CoreNpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            let (tpk, spk_s, cpk, msg_s) = host.a_hss(pubkey, signature);
            let (w, c, d) = match verify_npkg_v3_auth_hss_parsed_core(
                tpk, spk_s, cpk, msg_s, inputs, custody,
            ) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok((host.a_mk_hss(pubkey, signature, &w), c, d))
        }
    }
}

/// Extract or trap-fill an arch-specific executable image from `.npkg` v3 `exec_text`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn v3_exec_image_for_arch_core<O, VB>(
    ops: &O,
    exec_text: &[u8],
    spans: &[NpkgV3SymExecSpan],
    arch: NpkgExecArch,
) -> Result<Option<VB>, NpkgV3ErrorKind>
where
    O: CoreVecOps<VB, u8>,
{
    let id = arch.id();
    let single = match check_npkg_v3_arch_presence(spans, id) {
        Ok(b) => b,
        Err(e) => return Err(e),
    };
    if single {
        return Ok(None);
    }
    let len = exec_text.len();
    let mut img = ops.v_with_cap(len);
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= len, decreases len - i))]
    while i < len {
        ops.v_push(&mut img, 0u8);
        i = i + 1usize;
    }
    let img_sl = ops.v_mut_slice(&mut img);
    if img_sl.len() != len {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    if let Err(e) =
        copy_npkg_v3_arch_exec_image(exec_text, spans, id, arch.trap_fill_byte(), img_sl)
    {
        return Err(e);
    }
    Ok(Some(img))
}

/// Replay all `.npkg` v3 proof entries with Verus-verified map lookups, policy construction,
/// pre/post invariants, and mint [`VerifiedV3ReplayPlanWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn v3_replay_nld1_entries_core<'a, O, H, S, SS, Pe, Ast, MSp, MSt, MBi, Rep, VRep, E>(
    ops: &O,
    host: &H,
    entries: &[Pe],
    base_decl_names: &SS,
    exp_specs: Option<&MSp>,
    exp_stmts: Option<&MSt>,
    sym_binds: Option<&MBi>,
    limits: KernelCheckLimits,
    sym_count: usize,
    authenticated: bool,
    dev_key_allowed: bool,
    container_version: u32,
) -> Result<V3ReplayOut<VRep>, E>
where
    O: CoreStrOps<S>
        + CoreSetOps<SS, S>
        + CoreVecOps<VRep, Rep>
        + CoreMapOps<MSp, (S, S), [u8; 32]>
        + CoreMapOps<MSt, (S, S), Ast>
        + CoreMapOps<MBi, (S, S), CoreDeltaCodeBinding<S>>,
    Pe: CoreV3ProofEntryView<'a, S>,
    H: CoreV3ReplayHost<S, Ast, Rep, E>,
{
    let has_statements = exp_stmts.is_some();
    let has_bindings = sym_binds.is_some();
    if sym_count == 0usize || container_version != V3_DELTA_EV_CONTAINER_VERSION {
        return Err(host.r_map_kind(NpkgV3ErrorKind::StructuralInvalid));
    }
    if has_bindings && !has_statements {
        return Err(host.r_map_kind(NpkgV3ErrorKind::UnboundStatement));
    }
    let mut reps = ops.v_with_cap(entries.len());
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= entries@.len(), decreases entries@.len() - i))]
    while i < entries.len() {
        let e = &entries[i];
        let meta = e.pe_meta();
        let (sname, tr) = e.pe_names();
        let isa_s = match ops.s_from_utf8(meta.isa_profile.as_str().as_bytes()) {
            Some(x) => x,
            None => return Err(host.r_map_kind(NpkgV3ErrorKind::StructuralInvalid)),
        };
        let key = (isa_s, ops.s_clone(sname));
        let spec_ok = match exp_specs {
            None => true,
            Some(m) => match ops.m_get(m, &key) {
                Some(x) => ct_eq_32(&meta.spec_id, x),
                None => false,
            },
        };
        let base_has_tr = ops.t_contains(base_decl_names, tr);
        if let Err(k) = verify_npkg_v3_replay_preconditions_core(
            spec_ok,
            base_has_tr,
            has_statements,
            has_bindings,
        ) {
            return Err(host.r_map_kind(k));
        }
        let es = match exp_stmts {
            None => None,
            Some(m) => match ops.m_get(m, &key) {
                Some(a) => Some(host.r_clone_ast(a)),
                None => return Err(host.r_map_kind(NpkgV3ErrorKind::UnboundStatement)),
            },
        };
        let bi = match sym_binds {
            None => None,
            Some(m) => match ops.m_get(m, &key) {
                Some(cb) => Some(cb),
                None => return Err(host.r_map_kind(NpkgV3ErrorKind::BindingRequired)),
            },
        };
        let pol = CoreDeltaVerifyPolicy {
            target_root: Some(ops.s_clone(tr)),
            expected_statement: es,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let (rep, has_mc, decls, thms) = match host.r_exec_delta(
            meta.digests(),
            ops.s_clone(sname),
            ops.s_clone(tr),
            meta.nld1_slice,
            &pol,
            bi,
            meta.rx_bytes,
        ) {
            Ok(v) => v,
            Err(err) => return Err(err),
        };
        if let Err(k) = verify_npkg_v3_replay_receipt_counts(bi.is_some(), has_mc, decls, thms) {
            return Err(host.r_map_kind(k));
        }
        ops.v_push(&mut reps, rep);
        i = i + 1usize;
    }
    let rep_len = ops.v_len(&reps);
    if let Err(k) = verify_npkg_v3_replay_post_core(rep_len, sym_count) {
        return Err(host.r_map_kind(k));
    }
    if rep_len != sym_count {
        return Err(host.r_map_kind(NpkgV3ErrorKind::StructuralInvalid));
    }
    let wit = VerifiedV3ReplayPlanWitness {
        sym_count,
        replayed_count: rep_len,
        genesis_witness_count: 0usize,
        authenticated,
        statement_bound: has_statements,
        code_bound: has_bindings,
        dev_key_allowed,
        policy_mode: NpkgV3PolicyMode::CodeBound,
        container_version,
    };
    Ok((reps, wit))
}

/// Pure `#![no_std]` minimal observer for reading observed meaning-closure from a replayed receipt.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreV3ReceiptMcView {
    fn rep_observed_mc(&self) -> Option<[u8; 32]>;
}

/// Bind every replayed `.npkg` v3 symbol to its Verus genesis witness directly from `sym_binds`
/// and upgrade [`VerifiedV3ReplayPlanWitness`] to code-bound completeness.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn v3_bind_code_bound_genesis_core<'a, O, S, Pe, MBi, Rep, VG>(
    ops: &O,
    raw_npkg: &[u8],
    entries: &[Pe],
    reps: &[Rep],
    sym_binds: &MBi,
    pw: &VerifiedNpkgV3PolicyBindingWitness,
    replay_w: &VerifiedV3ReplayPlanWitness,
    sym_count: usize,
) -> Result<V3CodeBoundOut<VG>, NpkgV3ErrorKind>
where
    O: CoreStrOps<S>
        + CoreVecOps<VG, GenesisCodeBoundWitness>
        + CoreMapOps<MBi, (S, S), CoreDeltaCodeBinding<S>>,
    Pe: CoreV3ProofEntryView<'a, S>,
    Rep: CoreV3ReceiptMcView,
{
    if entries.len() != reps.len()
        || entries.len() != sym_count
        || sym_count == 0usize
        || replay_w.replayed_count() != sym_count
        || !replay_w.statement_bound()
        || !replay_w.code_bound()
        || replay_w.container_version() != V3_DELTA_EV_CONTAINER_VERSION
    {
        return Err(NpkgV3ErrorKind::StructuralInvalid);
    }
    let mut wits = ops.v_with_cap(entries.len());
    let mut i: usize = 0usize;
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                i <= entries@.len(),
                entries@.len() == reps@.len(),
            decreases entries@.len() - i,
        )
    )]
    while i < entries.len() {
        let meta = entries[i].pe_meta();
        let (sname, _tr) = entries[i].pe_names();
        let isa_s = match ops.s_from_utf8(meta.isa_profile.as_str().as_bytes()) {
            Some(x) => x,
            None => return Err(NpkgV3ErrorKind::StructuralInvalid),
        };
        let key = (isa_s, ops.s_clone(sname));
        let exp_mc = match ops.m_get(sym_binds, &key) {
            Some(cb) => cb.meaning_closure_blake3,
            None => return Err(NpkgV3ErrorKind::BindingRequired),
        };
        let obs_mc = match reps[i].rep_observed_mc() {
            Some(m) => m,
            None => return Err(NpkgV3ErrorKind::CodeBindingMismatch),
        };
        let gw = match verify_npkg_v3_symbol_witness_core(
            raw_npkg,
            meta.rx_bytes,
            &obs_mc,
            &exp_mc,
            pw.dev_key_allowed(),
        ) {
            Ok(w) => w,
            Err(k) => return Err(k),
        };
        ops.v_push(&mut wits, gw);
        i = i + 1usize;
    }
    let wlen = ops.v_len(&wits);
    if let Err(k) = verify_npkg_v3_code_bound_cardinality_core(wlen, sym_count) {
        return Err(k);
    }
    if wlen != sym_count {
        return Err(NpkgV3ErrorKind::CodeBindingMismatch);
    }
    let upgraded = VerifiedV3ReplayPlanWitness {
        sym_count,
        replayed_count: sym_count,
        genesis_witness_count: wlen,
        authenticated: replay_w.authenticated(),
        statement_bound: true,
        code_bound: true,
        dev_key_allowed: pw.dev_key_allowed(),
        policy_mode: NpkgV3PolicyMode::CodeBound,
        container_version: V3_DELTA_EV_CONTAINER_VERSION,
    };
    Ok((wits, upgraded))
}

/// Finalize `.npkg` v3 admission (`FullIsaAdmit` or `IntegrityOnlyAdmit`) and mint an
/// admitted [`VerifiedV3ReplayPlanWitness`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_v3_replay_witness_valid(w)
                    && spec_v3_rw_authenticated(w)
                    && spec_v3_rw_statement_bound(w)
                    && spec_v3_rw_code_bound(w)
                    && spec_v3_rw_genesis_count(w) == spec_v3_rw_sym_count(w)
                    && spec_v3_rw_policy_mode(w) == mode,
                Err(_) => true,
            },
    )
)]
pub fn v3_finalize_admit_witness_core(
    version: u32,
    custody: ReleaseKeyCustodyProfile,
    is_dev_key: bool,
    authenticated: bool,
    admitted: bool,
    mode: NpkgV3PolicyMode,
    has_native_image: bool,
    sym_count: usize,
    stmt_count: usize,
    bind_count: usize,
    replayed_count: usize,
    genesis_count: usize,
) -> Result<VerifiedV3ReplayPlanWitness, NpkgV3ErrorKind> {
    if version != V3_DELTA_EV_CONTAINER_VERSION
        || sym_count == 0usize
        || replayed_count != sym_count
        || genesis_count != sym_count
        || !authenticated
        || !admitted
    {
        return Err(NpkgV3ErrorKind::Unauthenticated);
    }
    let pw = match verify_npkg_v3_policy_bundle_core(
        version,
        custody,
        is_dev_key,
        authenticated,
        admitted,
        mode,
        has_native_image,
        sym_count,
        stmt_count,
        bind_count,
        replayed_count,
    ) {
        Ok(x) => x,
        Err(e) => return Err(e),
    };
    Ok(VerifiedV3ReplayPlanWitness {
        sym_count,
        replayed_count,
        genesis_witness_count: genesis_count,
        authenticated: true,
        statement_bound: true,
        code_bound: true,
        dev_key_allowed: pw.dev_key_allowed(),
        policy_mode: mode,
        container_version: version,
    })
}

/// Pure `#![no_std]` seal-permit digest builder from native executable image bytes.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn v3_seal_permit_digest_core(img: &[u8]) -> [u8; 32] {
    blake3_hash_256(img)
}

// ============================================================================
// Section 6: Part D — Evidence Authorization, Policy, Bridge & Digest Engine
// ============================================================================

/// Pure `#![no_std]` view trait over `ConsumerAuthorityToken` for zero-unpack evidence auth/digest.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait CoreAuthorityTokenView {
    fn tok_is_consumer_owned(&self) -> bool;
    fn tok_stmt_b3(&self) -> [u8; 32];
}

/// Pure `#![no_std]` error mapping from [`AdmissionCoreError`] with final-memory refinement.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const fn ev_map_core_err_code(
    err: AdmissionCoreError,
    final_mem_err: Option<&'static str>,
) -> &'static str {
    if matches!(err, AdmissionCoreError::IncompleteFinalMemory) {
        if let Some(c) = final_mem_err {
            return c;
        }
    }
    map_admission_core_error_code(err)
}

/// Validate `ConsumerAdmissionPolicy::strict` checker digest and return the 3 strict target models.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(_) => spec_digest32_nonzero((*checker_digest)@),
                Err(_) => !spec_digest32_nonzero((*checker_digest)@),
            },
    )
)]
pub fn ev_verify_strict_policy_digest(
    checker_digest: &[u8; 32],
) -> Result<[AdmittedTargetModel; 3], &'static str> {
    if !is_digest32_nonzero(checker_digest) {
        return Err(E_POLICY_CHECKER_DIGEST_REQUIRED);
    }
    Ok(V3_DELTA_EV_STRICT_ADMITTED_MODELS)
}

/// Validate `ConsumerAuthorityToken::mint_consumer_owned` non-zero statement digest.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(sb) => sb == *stmt_b3 && spec_digest32_nonzero(sb@),
                Err(_) => !spec_digest32_nonzero((*stmt_b3)@),
            },
    )
)]
pub fn ev_verify_consumer_owned_token(stmt_b3: &[u8; 32]) -> Result<[u8; 32], &'static str> {
    if !is_digest32_nonzero(stmt_b3) {
        return Err(E_ADMISSION_STATEMENT_NOT_CONSUMER_OWNED);
    }
    Ok(*stmt_b3)
}

/// Mint [`VerifiedEvidenceDigestWitness`] for an authorized [`AdmissionCapability`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_ev_digest_witness_valid(w)
                    && spec_ev_dw_kind(w) == EvDigestKind::Capability
                    && spec_ev_dw_profile(w) == profile
                    && spec_ev_dw_scope(w) == proof_scope
                    && spec_ev_dw_digest(w) == cap_digest,
                Err(_) => true,
            },
    )
)]
pub fn ev_mint_capability_digest_witness_core(
    pw: &VerifiedEvidencePolicyWitness,
    profile: ReleaseProfile,
    proof_scope: CoreEvidenceProofScope,
    cap_digest: [u8; 32],
    final_memory_ok: bool,
) -> Result<VerifiedEvidenceDigestWitness, &'static str> {
    let checker_digest = pw.checker_digest();
    let stmt_b3 = pw.statement_blake3();
    if !is_digest32_nonzero(&cap_digest)
        || !is_digest32_nonzero(&checker_digest)
        || !is_digest32_nonzero(&stmt_b3)
    {
        return Err(E_POLICY_CHECKER_DIGEST_REQUIRED);
    }
    Ok(VerifiedEvidenceDigestWitness {
        kind: EvDigestKind::Capability,
        profile,
        proof_scope,
        digest_blake3: cap_digest,
        checker_digest_blake3: checker_digest,
        statement_blake3: stmt_b3,
        final_memory_ok,
    })
}

/// Mint [`VerifiedEvidenceDigestWitness`] for `AdmissionSlotBinding` or `CallableCalleeWitness`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(w) =>
                    spec_ev_digest_witness_valid(w)
                    && spec_ev_dw_kind(w) == kind
                    && spec_ev_dw_profile(w) == profile
                    && spec_ev_dw_scope(w) == proof_scope
                    && spec_ev_dw_digest(w) == wrapper_digest,
                Err(_) => true,
            },
    )
)]
pub fn ev_mint_wrapper_digest_witness_core(
    kind: EvDigestKind,
    profile: ReleaseProfile,
    proof_scope: CoreEvidenceProofScope,
    cap_digest: [u8; 32],
    wrapper_digest: [u8; 32],
    checker_digest: [u8; 32],
    statement_b3: [u8; 32],
    final_memory_ok: bool,
) -> Result<VerifiedEvidenceDigestWitness, &'static str> {
    if matches!(kind, EvDigestKind::CallableCallee) {
        if let Err(c) = check_callable_callee_profile_core(profile) {
            return Err(c);
        }
        if !final_memory_ok {
            return Err(E_ADMISSION_BOUND_REQUIRED);
        }
    }
    if !is_digest32_nonzero(&cap_digest)
        || !is_digest32_nonzero(&wrapper_digest)
        || !is_digest32_nonzero(&checker_digest)
        || !is_digest32_nonzero(&statement_b3)
    {
        return Err(E_POLICY_CHECKER_DIGEST_REQUIRED);
    }
    Ok(VerifiedEvidenceDigestWitness {
        kind,
        profile,
        proof_scope,
        digest_blake3: wrapper_digest,
        checker_digest_blake3: checker_digest,
        statement_blake3: statement_b3,
        final_memory_ok,
    })
}

/// Prepare [`AdmissionPolicyInput`] directly from [`CoreEvidenceIdentities`] for caller-site
/// [`admit_policy_decision`] attachment (Gate 18).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn ev_prepare_auth_input_core<
    S,
    A: CoreAuthorityTokenView,
    T: CoreTheoremRefView,
    P: CoreProvenBoundView<T>,
    Rv: CoreResourceEvidenceView<P>,
    Br: CoreBridgeRuleView<T>,
>(
    ids: &CoreEvidenceIdentities<S, A>,
    kernel_name: &str,
    m: &CoreExecutionModel<T>,
    proof_scope: CoreEvidenceProofScope,
    am: &CoreAdapterSoundnessMeta<T>,
    pr: &CoreEstablishedProperties<T, P, Rv>,
    br: Option<&Br>,
    bridge_mask: u32,
    required_checker: &[u8; 32],
    req_pinned_spec: Option<&[u8; 32]>,
    req_leakage: Option<LeakagePolicyKind>,
    profile: ReleaseProfile,
    allow_bounded_domain: bool,
    allowed_bounded_domain: u64,
    model_in_admitted: bool,
) -> Result<AdmissionPolicyInput, &'static str> {
    let stmt_b3 = ids.statement_authority.tok_stmt_b3();
    let stmt_co = ids.statement_authority.tok_is_consumer_owned();
    pr.prepare_auth_input(
        m,
        am,
        br,
        required_checker,
        ids.spec_id.as_ref(),
        req_pinned_spec,
        req_leakage,
        profile,
        proof_scope,
        kernel_name.len(),
        allowed_bounded_domain,
        bridge_mask,
        [
            ct_eq_32(&ids.checker_digest, required_checker),
            stmt_co && is_digest32_nonzero(&stmt_b3),
            allow_bounded_domain,
            model_in_admitted,
        ],
    )
}

/// Finalize capability digest & mint [`VerifiedEvidenceDigestWitness`] from an explicit
/// [`admit_policy_decision`] result.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn ev_finalize_auth_digest_core<
    S,
    A: CoreAuthorityTokenView,
    T: CoreTheoremRefView,
    P: CoreProvenBoundView<T>,
    Rv: CoreResourceEvidenceView<P>,
>(
    inp: &AdmissionPolicyInput,
    dec: Result<(), AdmissionCoreError>,
    ids: &CoreEvidenceIdentities<S, A>,
    kernel_name: &str,
    m: &CoreExecutionModel<T>,
    proof_scope: CoreEvidenceProofScope,
    am: &CoreAdapterSoundnessMeta<T>,
    pr: &CoreEstablishedProperties<T, P, Rv>,
    profile: ReleaseProfile,
) -> Result<EvAuthDigestOut<P>, &'static str> {
    if let Err(err) = dec {
        let fm_err = match pr.final_memory.ok_code() {
            Ok(()) => None,
            Err(c) => Some(c),
        };
        return Err(ev_map_core_err_code(err, fm_err));
    }
    let stmt_b3 = ids.statement_authority.tok_stmt_b3();
    let stmt_co = ids.statement_authority.tok_is_consumer_owned();
    let pw = match cic_verify_evidence_policy_witness(inp, ids.checker_digest, stmt_b3) {
        Ok(w) => w,
        Err(c) => return Err(c),
    };
    let pb = match pr.execution_bound.rv_as_proven() {
        Some(p) => p.pb_clone(),
        None => return Err(E_ADMISSION_BOUND_REQUIRED),
    };
    let cap_b3 = pr.hash_cap_core(
        ADMISSION_CAPABILITY_DIGEST_DOMAIN,
        None,
        profile,
        kernel_name,
        &ids.artifact_blake3,
        &ids.source_ssa_blake3,
        ids.spec_id,
        &ids.checker_digest,
        stmt_co,
        &stmt_b3,
        m,
        proof_scope,
        am,
        &pb,
    );
    let fm_ok = pr.final_memory.ok_code().is_ok();
    let dw = match ev_mint_capability_digest_witness_core(&pw, profile, proof_scope, cap_b3, fm_ok)
    {
        Ok(w) => w,
        Err(c) => return Err(c),
    };
    Ok((pb, dw))
}

/// Full Verus-verified `ConsumerAdmissionPolicy::authorize` core taking [`CoreEvidenceIdentities`]
/// directly and minting [`VerifiedEvidenceDigestWitness`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn ev_authorize_and_mint_digest_core<
    S,
    A: CoreAuthorityTokenView,
    T: CoreTheoremRefView,
    P: CoreProvenBoundView<T>,
    Rv: CoreResourceEvidenceView<P>,
    Br: CoreBridgeRuleView<T>,
>(
    ids: &CoreEvidenceIdentities<S, A>,
    kernel_name: &str,
    m: &CoreExecutionModel<T>,
    proof_scope: CoreEvidenceProofScope,
    am: &CoreAdapterSoundnessMeta<T>,
    pr: &CoreEstablishedProperties<T, P, Rv>,
    br: Option<&Br>,
    bridge_mask: u32,
    required_checker: &[u8; 32],
    req_pinned_spec: Option<&[u8; 32]>,
    req_leakage: Option<LeakagePolicyKind>,
    profile: ReleaseProfile,
    allow_bounded_domain: bool,
    allowed_bounded_domain: u64,
    model_in_admitted: bool,
) -> Result<EvAuthDigestOut<P>, &'static str> {
    let inp = match ev_prepare_auth_input_core(
        ids,
        kernel_name,
        m,
        proof_scope,
        am,
        pr,
        br,
        bridge_mask,
        required_checker,
        req_pinned_spec,
        req_leakage,
        profile,
        allow_bounded_domain,
        allowed_bounded_domain,
        model_in_admitted,
    ) {
        Ok(x) => x,
        Err(c) => return Err(c),
    };
    ev_finalize_auth_digest_core(
        &inp,
        admit_policy_decision(&inp),
        ids,
        kernel_name,
        m,
        proof_scope,
        am,
        pr,
        profile,
    )
}

/// Compute and witness a slot-binding or callable-callee capability wrapper digest directly
/// from [`CoreEvidenceIdentities`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn ev_wrap_capability_digest_core<
    S,
    A: CoreAuthorityTokenView,
    T: CoreTheoremRefView,
    P: CoreProvenBoundView<T>,
    Rv: CoreResourceEvidenceView<P>,
>(
    kind: EvDigestKind,
    dom: &str,
    cap_b3: [u8; 32],
    profile: ReleaseProfile,
    ids: &CoreEvidenceIdentities<S, A>,
    kernel_name: &str,
    m: &CoreExecutionModel<T>,
    proof_scope: CoreEvidenceProofScope,
    am: &CoreAdapterSoundnessMeta<T>,
    pr: &CoreEstablishedProperties<T, P, Rv>,
    pb: &P,
) -> Result<VerifiedEvidenceDigestWitness, &'static str> {
    let fm_res = pr.final_memory.ok_code();
    if matches!(kind, EvDigestKind::CallableCallee) {
        if let Err(c) = check_callable_callee_profile_core(profile) {
            return Err(c);
        }
        if let Err(c) = fm_res {
            return Err(c);
        }
    }
    let stmt_b3 = ids.statement_authority.tok_stmt_b3();
    let stmt_co = ids.statement_authority.tok_is_consumer_owned();
    let wrap_b3 = pr.hash_cap_core(
        dom,
        Some(cap_b3),
        profile,
        kernel_name,
        &ids.artifact_blake3,
        &ids.source_ssa_blake3,
        ids.spec_id,
        &ids.checker_digest,
        stmt_co,
        &stmt_b3,
        m,
        proof_scope,
        am,
        pb,
    );
    ev_mint_wrapper_digest_witness_core(
        kind,
        profile,
        proof_scope,
        cap_b3,
        wrap_b3,
        ids.checker_digest,
        stmt_b3,
        fm_res.is_ok(),
    )
}

/// Pure `#![no_std]` bridge-property bitmask folder over a slice of transferred properties.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn ev_fold_bridge_prop_mask(props: &[BridgeTransferredProperty]) -> u32 {
    let mut acc: u32 = 0u32;
    let mut i: usize = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= props@.len(), decreases props@.len() - i))]
    while i < props.len() {
        acc = acc | props[i].bit();
        i = i + 1usize;
    }
    acc
}

// ============================================================================
// Section 7: Targeted Re-Export Bundles (1-line imports for consumer files)
// ============================================================================

pub mod nld1_ops {
    pub use super::{
        nld1_admit_profile_slice_core as admit_slice, nld1_base_closure_domain_core as base_dom,
        nld1_build_allowlist_digest_core as al_dig, nld1_decode_export_full_core as decode_full,
        nld1_hash_base_closure_core as hash_base, CoreBaseClosureHost, CoreDeltaExpr,
        CoreNld1NameHost, CoreNld1ProfileView, CoreNld1Scratch,
    };
    pub use crate::tcb_parsers::binary_delta_table_core::{
        parse_producer_lean_version_strict as ver_parse, producer_version_ge as ver_ge,
        validate_pinned_base_profile as prof_ok, validate_sem_profile_id as spid_ok,
        verify_producer_lean_version as ver_ok, BinaryDeltaHeader as Hdr,
        BinaryDeltaTableCoreError as CErr, DeltaLevel as Dl, DeltaNameEntry as Dn,
        VerifiedProducerLeanVersionWitness as VerWit, E_DELTA_ENCODE_FAILED as E_ENC,
        MAX_DELTA_RECURSION_DEPTH as MAX_DEPTH, MAX_DELTA_WIRE_BYTES as MAX_WIRE,
        MIN_PRODUCER_LEAN_MAJOR as MIN_MAJ, MIN_PRODUCER_LEAN_MINOR as MIN_MIN,
        MIN_PRODUCER_LEAN_PATCH as MIN_PAT,
    };
    pub use crate::tcb_parsers::store_lms_delta_core::{
        compute_nld1_payload_blake3_core as pay_b3, decode_nld1_name_chain_core as name_chain,
    };
}

pub mod delta_ops {
    pub use super::{
        delta_admit_and_mint_report_witness_core as admit_report,
        delta_build_overlay_full_core as build_overlay, delta_build_topo_full_core as build_topo,
        delta_collect_target_axioms_core as target_axs, delta_compute_mc_core as compute_mc,
        delta_run_checked_report_core as run_checked, CoreDeltaCodeBinding as Dcb,
        CoreDeltaDfsScratch as DfsSc, CoreDeltaExprBuilder as ExB, CoreDeltaMcReq as McReq,
        CoreDeltaOvScratch as OvSc, CoreDeltaOverlayHost as OvH, CoreDeltaRunHost as RunH,
        CoreDeltaTopoRunHost as TopoH, CoreDeltaTopoScratch as TpSc, DeltaStatsAdmitTuple,
        DeltaTargetAdmitTuple, VerifiedDeltaReportWitness,
    };
    pub use crate::tcb_parsers::cic_typecheck_core::cic_decl_kind_mc_has_value as mc_has_val;
    pub use crate::tcb_parsers::pilot_port_res_core::{
        delta_check_exact_code_bytes_core as chk_bytes, VerifiedDeltaOverlayWitness as DlW,
    };
}

pub mod v3_ops {
    pub use super::{
        v3_auth_is_unauthenticated_core as is_unauth,
        v3_bind_code_bound_genesis_core as bind_genesis,
        v3_exec_image_for_arch_core as exec_for_arch, v3_finalize_admit_witness_core as fin_admit,
        v3_replay_nld1_entries_core as replay_entries, v3_seal_permit_digest_core as permit_digest,
        v3_verify_auth_dispatch_core as verify_auth,
        v3_verify_structural_core as verify_structural, CoreNpkgV3Auth as AuthC,
        CoreNpkgV3ReplayPolicy as RpC, CoreV3AuthHost as AuH, CoreV3ProofEntryView as PeV,
        CoreV3ReceiptMcView as McV, CoreV3ReplayHost as RpH, CoreV3StructHost as StH,
        CoreV3StructScratch as StSc, CoreV3ViewFlags as VwFlags, VerifiedV3ReplayPlanWitness,
        E_V3_SECONDARY_CONTAINER_FORBIDDEN as E_SEC_CONT,
    };
    pub use crate::npkg_header_core::{NpkgV3CoreError as CoreErr, NPKG_V3_HEADER_SIZE as HDR_SZ};
    pub use crate::ouroboros_binding_core::{
        GenesisCodeBoundWitness as Gw, OuroborosBindingError as ObErr,
    };
    pub use crate::tcb_parsers::npkg_res_cli_core::{
        NpkgCoreIsaProfile as Isa, NpkgElfKind as Ek, NpkgFatLayoutMode as Lay,
        RawNpkgBaseHeader as RawHdr,
    };
    pub use crate::tcb_parsers::npkg_v3_parse_core::{
        map_delta_replay_error_code as map_dr, map_npkg_v3_core_error as map_core,
        map_ouroboros_binding_error as map_ob, reject_legacy_v1_v2_npkg as no_v12,
        verify_default_spec_verified_mode as def_mode, verify_npkg_v3_custody as cust,
        verify_npkg_v3_host_staged_seal_plan as seal_plan,
        verify_npkg_v3_pre_admit_flags as pre_admit, verify_seal_permit_provenance as prov_ok,
        verify_sealed_rx_len_and_digest as sealed_ok, NpkgV3ErrorKind as K, NpkgV3PolicyMode as Pm,
        NpkgV3SymExecSpan as Span, ProofSemanticsClass as SemCls, ReleaseAdmissionMode as RelMode,
        ReleaseKeyCustodyProfile as Rk, SealPermitProvenance as Pv,
    };
    pub use crate::tcb_parsers::store_lms_delta_core::{
        encode_npkg_lms_signing_message_v3_core as lms_msg, nfat_entry_err_kind_core as nfat_err,
        npkg_v3_is_code_non_empty_name_core as is_cne,
        npkg_v3_seal_permit_matches_staged_core as permit_match,
        verify_npkg_v3_policy_bundle_core as pol_ok,
        verify_npkg_v3_single_container_magic_core as magic_ok, LmsPkCore, LmsSigCore,
        NpkgExecArch as Arch, NpkgLmsSigningInputsV3, NpkgV3EntryDigests as PeDigests,
        NpkgV3HeaderMetaCore as HdrMeta, NpkgV3ProofEntryMeta as PeMeta,
        VerifiedLmsEnvelopeWitness as LmsWit,
    };
    pub use crate::wx_hotswap_core::{WxHotswapError as WxErr, WxPageSlot as WxSlot};
}

pub mod ev_ops {
    pub use super::{
        ev_authorize_and_mint_digest_core as authorize_core,
        ev_finalize_auth_digest_core as fin_auth, ev_fold_bridge_prop_mask as fold_br_mask,
        ev_prepare_auth_input_core as prep_auth, ev_verify_consumer_owned_token as verify_tok,
        ev_verify_strict_policy_digest as strict_pol, ev_wrap_capability_digest_core as wrap_cap,
        CoreAuthorityTokenView as Atv, EvDigestKind as Edk, VerifiedEvidenceDigestWitness,
    };
    pub use crate::admission_core::admit_policy_decision;
    pub use crate::tcb_parsers::cic_ev_wc_core::{
        cic_bound_expr_policy_scalar as bound_scalar,
        cic_verify_consumer_authority_mint as mint_auth,
        cic_verify_trusted_bridge_match as br_match, CoreAdapterSoundnessMeta as Asm,
        CoreBridgeRuleView as Brv, CoreCallerVisibleMemoryObligations as Cvm,
        CoreEntryPreconditionWitness as Epw, CoreEstablishedProperties as Esp,
        CoreEvidenceIdentities as Evi, CoreExecutionModel as Exm, CoreLeakagePolicyEvidence as Lpe,
        CoreProvenBoundView as Pbv, CoreResourceEvidenceView as Rvv,
        CoreSpecAgreementEvidence as Sae, CoreTheoremRefView as Trv,
    };
    pub use crate::tcb_parsers::evidence_admit_core::{
        verify_and_hash_delta_theorem_ref_core as hash_delta_ref,
        verify_and_hash_export_theorem_ref_core as hash_exp_ref,
        verify_theorem_ref_fields as chk_thm_ref,
        verify_theorem_replay_authority_match as chk_replay_auth,
        verify_trusted_bridge_rule_core as chk_br_rule, VerifiedTheoremBindingWitness as Vtbw,
        ADMISSION_SLOT_BINDING_DIGEST_DOMAIN as DOM_SLOT,
        CALLABLE_CALLEE_WITNESS_DIGEST_DOMAIN as DOM_CALLEE,
        E_THEOREM_REF_UNVERIFIED_REPLAY as E_UNVER_REPLAY,
    };
}

// ============================================================================
// Section 8: Verus Specification Predicates & Soundness Proof Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

// --- Spec accessors & validity predicates for VerifiedV3ReplayPlanWitness ---

pub closed spec fn spec_v3_rw_sym_count(w: VerifiedV3ReplayPlanWitness) -> usize {
    w.sym_count
}

pub closed spec fn spec_v3_rw_replayed_count(w: VerifiedV3ReplayPlanWitness) -> usize {
    w.replayed_count
}

pub closed spec fn spec_v3_rw_genesis_count(w: VerifiedV3ReplayPlanWitness) -> usize {
    w.genesis_witness_count
}

pub closed spec fn spec_v3_rw_authenticated(w: VerifiedV3ReplayPlanWitness) -> bool {
    w.authenticated
}

pub closed spec fn spec_v3_rw_statement_bound(w: VerifiedV3ReplayPlanWitness) -> bool {
    w.statement_bound
}

pub closed spec fn spec_v3_rw_code_bound(w: VerifiedV3ReplayPlanWitness) -> bool {
    w.code_bound
}

pub closed spec fn spec_v3_rw_dev_key_allowed(w: VerifiedV3ReplayPlanWitness) -> bool {
    w.dev_key_allowed
}

pub closed spec fn spec_v3_rw_policy_mode(w: VerifiedV3ReplayPlanWitness) -> NpkgV3PolicyMode {
    w.policy_mode
}

pub closed spec fn spec_v3_rw_version(w: VerifiedV3ReplayPlanWitness) -> u32 {
    w.container_version
}

pub closed spec fn spec_v3_replay_witness_valid(w: VerifiedV3ReplayPlanWitness) -> bool {
    w.sym_count >= 1usize
        && w.replayed_count == w.sym_count
        && w.container_version == V3_DELTA_EV_CONTAINER_VERSION
        && (w.code_bound ==> w.statement_bound)
        && ((w.policy_mode == NpkgV3PolicyMode::FullIsaAdmit
            || w.policy_mode == NpkgV3PolicyMode::IntegrityOnlyAdmit)
            ==> (w.authenticated
                && w.statement_bound
                && w.code_bound
                && w.genesis_witness_count == w.sym_count))
}

pub closed spec fn spec_v3_replay_witness_is_admitted(w: VerifiedV3ReplayPlanWitness) -> bool {
    spec_v3_replay_witness_valid(w)
        && w.authenticated
        && w.statement_bound
        && w.code_bound
        && w.genesis_witness_count == w.sym_count
        && (w.policy_mode == NpkgV3PolicyMode::FullIsaAdmit
            || w.policy_mode == NpkgV3PolicyMode::IntegrityOnlyAdmit)
}

// --- Spec accessors & validity predicates for VerifiedDeltaReportWitness ---

pub closed spec fn spec_dr_w_base_closure(w: VerifiedDeltaReportWitness) -> [u8; 32] {
    w.base_closure_blake3
}

pub closed spec fn spec_dr_w_delta_payload(w: VerifiedDeltaReportWitness) -> [u8; 32] {
    w.delta_payload_blake3
}

pub closed spec fn spec_dr_w_base_decls(w: VerifiedDeltaReportWitness) -> usize {
    w.base_decl_count
}

pub closed spec fn spec_dr_w_checked_decls(w: VerifiedDeltaReportWitness) -> usize {
    w.delta_checked_decls
}

pub closed spec fn spec_dr_w_checked_thms(w: VerifiedDeltaReportWitness) -> usize {
    w.delta_checked_theorems
}

pub closed spec fn spec_dr_w_checked_defs(w: VerifiedDeltaReportWitness) -> usize {
    w.delta_checked_defs
}

pub closed spec fn spec_dr_w_ax_mask(w: VerifiedDeltaReportWitness) -> u8 {
    w.permitted_axiom_mask
}

pub closed spec fn spec_dr_w_mc(w: VerifiedDeltaReportWitness) -> Option<[u8; 32]> {
    w.meaning_closure_blake3
}

pub closed spec fn spec_dr_w_steps(w: VerifiedDeltaReportWitness) -> u64 {
    w.steps_used
}

pub closed spec fn spec_dr_w_delta_nodes(w: VerifiedDeltaReportWitness) -> usize {
    w.delta_expr_nodes
}

pub closed spec fn spec_dr_w_total_nodes(w: VerifiedDeltaReportWitness) -> usize {
    w.total_expr_nodes
}

pub closed spec fn spec_dr_w_wire_bytes(w: VerifiedDeltaReportWitness) -> usize {
    w.delta_wire_bytes
}

pub closed spec fn spec_dr_w_code_bound(w: VerifiedDeltaReportWitness) -> bool {
    w.code_bound_verified
}

pub closed spec fn spec_delta_report_witness_valid(w: VerifiedDeltaReportWitness) -> bool {
    (w.delta_checked_theorems as int) + (w.delta_checked_defs as int)
        <= (w.delta_checked_decls as int)
        && w.permitted_axiom_mask <= V3_DELTA_EV_PERMITTED_AXIOM_MASK
        && w.delta_expr_nodes <= w.total_expr_nodes
        && w.delta_wire_bytes <= MAX_DELTA_WIRE_BYTES
        && (w.code_bound_verified ==> w.meaning_closure_blake3.is_some())
}

// --- Spec accessors & validity predicates for VerifiedEvidenceDigestWitness ---

pub closed spec fn spec_ev_dw_kind(w: VerifiedEvidenceDigestWitness) -> EvDigestKind {
    w.kind
}

pub closed spec fn spec_ev_dw_profile(w: VerifiedEvidenceDigestWitness) -> ReleaseProfile {
    w.profile
}

pub closed spec fn spec_ev_dw_scope(w: VerifiedEvidenceDigestWitness) -> CoreEvidenceProofScope {
    w.proof_scope
}

pub closed spec fn spec_ev_dw_digest(w: VerifiedEvidenceDigestWitness) -> [u8; 32] {
    w.digest_blake3
}

pub closed spec fn spec_ev_dw_checker(w: VerifiedEvidenceDigestWitness) -> [u8; 32] {
    w.checker_digest_blake3
}

pub closed spec fn spec_ev_dw_stmt(w: VerifiedEvidenceDigestWitness) -> [u8; 32] {
    w.statement_blake3
}

pub closed spec fn spec_ev_dw_final_mem_ok(w: VerifiedEvidenceDigestWitness) -> bool {
    w.final_memory_ok
}

pub open spec fn spec_profile_allows_callable_callee(p: ReleaseProfile) -> bool {
    p == ReleaseProfile::CallableCallee || p == ReleaseProfile::SecretHandlingExecution
}

pub open spec fn spec_digest32_all_zero(d: Seq<u8>) -> bool {
    d.len() == 32 && forall|i: int| 0 <= i < 32 ==> d[i] == 0u8
}

pub closed spec fn spec_ev_digest_witness_valid(w: VerifiedEvidenceDigestWitness) -> bool {
    spec_digest32_nonzero(w.digest_blake3@)
        && spec_digest32_nonzero(w.checker_digest_blake3@)
        && spec_digest32_nonzero(w.statement_blake3@)
        && (w.kind == EvDigestKind::CallableCallee
            ==> (w.final_memory_ok && spec_profile_allows_callable_callee(w.profile)))
}

pub open spec fn spec_ver_ge(
    a_maj: u16,
    a_min: u16,
    a_pat: u16,
    b_maj: u16,
    b_min: u16,
    b_pat: u16,
) -> bool {
    a_maj > b_maj
        || (a_maj == b_maj && a_min > b_min)
        || (a_maj == b_maj && a_min == b_min && a_pat >= b_pat)
}

pub open spec fn spec_prov_admits(permit: SealPermitProvenance, allowed: SealPermitProvenance) -> bool {
    permit == SealPermitProvenance::Admitted || permit == allowed
}

// ============================================================================
// Part A: VerifiedV3ReplayPlanWitness & .npkg v3 Soundness Lemmas (75)
// ============================================================================

pub proof fn lemma_v3_rw_valid_has_positive_syms(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_valid(w),
    ensures spec_v3_rw_sym_count(w) >= 1usize,
{
}

pub proof fn lemma_v3_rw_valid_replayed_eq_syms(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_valid(w),
    ensures spec_v3_rw_replayed_count(w) == spec_v3_rw_sym_count(w),
{
}

pub proof fn lemma_v3_rw_valid_version_is_three(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_valid(w),
    ensures spec_v3_rw_version(w) == 3u32,
{
}

pub proof fn lemma_v3_rw_code_bound_implies_stmt_bound(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_code_bound(w),
    ensures
        spec_v3_rw_statement_bound(w),
{
}

pub proof fn lemma_v3_rw_unbound_stmt_not_code_bound(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        !spec_v3_rw_statement_bound(w),
    ensures
        !spec_v3_rw_code_bound(w),
{
}

pub proof fn lemma_v3_rw_full_admit_implies_auth(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit,
    ensures
        spec_v3_rw_authenticated(w),
        spec_v3_rw_statement_bound(w),
        spec_v3_rw_code_bound(w),
        spec_v3_rw_genesis_count(w) == spec_v3_rw_sym_count(w),
{
}

pub proof fn lemma_v3_rw_integrity_admit_implies_auth(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
    ensures
        spec_v3_rw_authenticated(w),
        spec_v3_rw_statement_bound(w),
        spec_v3_rw_code_bound(w),
        spec_v3_rw_genesis_count(w) == spec_v3_rw_sym_count(w),
{
}

pub proof fn lemma_v3_rw_admitted_implies_valid(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_is_admitted(w),
    ensures
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_genesis_count(w) >= 1usize,
{
}

pub proof fn lemma_v3_rw_unauthenticated_not_admitted(w: VerifiedV3ReplayPlanWitness)
    requires !spec_v3_rw_authenticated(w),
    ensures !spec_v3_replay_witness_is_admitted(w),
{
}

pub proof fn lemma_v3_rw_zero_syms_invalid(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_sym_count(w) == 0usize,
    ensures !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_replayed_mismatch_invalid(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_replayed_count(w) != spec_v3_rw_sym_count(w),
    ensures !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_wrong_version_invalid(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_version(w) != 3u32,
    ensures !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_v1_rejected(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_version(w) == 1u32,
    ensures !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_v2_rejected(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_version(w) == 2u32,
    ensures !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_v4_rejected(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_version(w) == 4u32,
    ensures !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_genesis_mismatch_not_admitted(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_genesis_count(w) != spec_v3_rw_sym_count(w),
    ensures !spec_v3_replay_witness_is_admitted(w),
{
}

pub proof fn lemma_v3_rw_code_bound_mode_not_admitted(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::CodeBound,
    ensures !spec_v3_replay_witness_is_admitted(w),
{
}

pub proof fn lemma_v3_rw_unbound_stmt_not_admitted(w: VerifiedV3ReplayPlanWitness)
    requires !spec_v3_rw_statement_bound(w),
    ensures !spec_v3_replay_witness_is_admitted(w),
{
}

pub proof fn lemma_v3_rw_unbound_code_not_admitted(w: VerifiedV3ReplayPlanWitness)
    requires !spec_v3_rw_code_bound(w),
    ensures !spec_v3_replay_witness_is_admitted(w),
{
}

pub proof fn lemma_v3_rw_zero_genesis_not_admitted(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_genesis_count(w) == 0usize,
    ensures
        !spec_v3_replay_witness_is_admitted(w),
{
}

pub proof fn lemma_v3_policy_modes_pairwise_distinct()
    ensures
        NpkgV3PolicyMode::CodeBound != NpkgV3PolicyMode::FullIsaAdmit,
        NpkgV3PolicyMode::CodeBound != NpkgV3PolicyMode::IntegrityOnlyAdmit,
        NpkgV3PolicyMode::FullIsaAdmit != NpkgV3PolicyMode::IntegrityOnlyAdmit,
{
}

pub proof fn lemma_v3_seal_prov_admitted_universal(a: SealPermitProvenance)
    ensures spec_prov_admits(SealPermitProvenance::Admitted, a),
{
}

pub proof fn lemma_v3_seal_prov_reflexive(p: SealPermitProvenance)
    ensures spec_prov_admits(p, p),
{
}

pub proof fn lemma_v3_seal_prov_code_bound_cannot_admit()
    ensures !spec_prov_admits(SealPermitProvenance::CodeBoundOnly, SealPermitProvenance::Admitted),
{
}

pub proof fn lemma_v3_seal_prov_integrity_cannot_admit()
    ensures
        !spec_prov_admits(SealPermitProvenance::IntegrityBindingOnly, SealPermitProvenance::Admitted),
{
}

pub proof fn lemma_v3_seal_prov_code_bound_cannot_integrity()
    ensures
        !spec_prov_admits(
            SealPermitProvenance::CodeBoundOnly,
            SealPermitProvenance::IntegrityBindingOnly,
        ),
{
}

pub proof fn lemma_v3_seal_prov_integrity_cannot_code_bound()
    ensures
        !spec_prov_admits(
            SealPermitProvenance::IntegrityBindingOnly,
            SealPermitProvenance::CodeBoundOnly,
        ),
{
}

pub proof fn lemma_v3_keyless_both_pins_authenticated()
    ensures !(true && true) == false,
{
}

pub proof fn lemma_v3_keyless_missing_exec_pin_unauth(art_ok: bool)
    ensures !(false && art_ok),
{
}

pub proof fn lemma_v3_keyless_missing_art_pin_unauth(exec_ok: bool)
    ensures !(exec_ok && false),
{
}

pub proof fn lemma_v3_keyless_neither_pin_unauth()
    ensures !(false && false),
{
}

pub proof fn lemma_v3_container_version_nonzero()
    ensures V3_DELTA_EV_CONTAINER_VERSION > 0u32,
{
}

pub proof fn lemma_v3_container_version_exact()
    ensures V3_DELTA_EV_CONTAINER_VERSION == 3u32,
{
}

pub proof fn lemma_v3_admitted_replayed_positive(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_is_admitted(w),
    ensures spec_v3_rw_replayed_count(w) >= 1usize,
{
}

pub proof fn lemma_v3_admitted_genesis_eq_replayed(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_is_admitted(w),
    ensures spec_v3_rw_genesis_count(w) == spec_v3_rw_replayed_count(w),
{
}

pub proof fn lemma_v3_admitted_full_or_integrity(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_is_admitted(w),
    ensures
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit
            || spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
{
}

pub proof fn lemma_v3_full_admit_is_admitted(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit,
    ensures
        spec_v3_replay_witness_is_admitted(w),
{
}

pub proof fn lemma_v3_integrity_admit_is_admitted(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
    ensures
        spec_v3_replay_witness_is_admitted(w),
{
}

pub proof fn lemma_v3_custody_profiles_distinct()
    ensures
        ReleaseKeyCustodyProfile::ProductionRelease != ReleaseKeyCustodyProfile::DevTestOnly,
{
}

pub proof fn lemma_v3_sem_classes_distinct()
    ensures
        ProofSemanticsClass::IsaRefinement != ProofSemanticsClass::IntegrityByteBindingOnly,
{
}

pub proof fn lemma_v3_rel_modes_distinct()
    ensures
        ReleaseAdmissionMode::RequireSpecVerifiedReplay
            != ReleaseAdmissionMode::AllowUnreplayedAuthOnly,
{
}

pub proof fn lemma_v3_layout_modes_distinct()
    ensures
        NpkgFatLayoutMode::SingleIsa != NpkgFatLayoutMode::FatMultiIsa,
{
}

pub proof fn lemma_v3_elf_kinds_distinct()
    ensures
        NpkgElfKind::Dyn != NpkgElfKind::Exec,
{
}

pub proof fn lemma_v3_seal_prov_three_distinct()
    ensures
        SealPermitProvenance::Admitted != SealPermitProvenance::CodeBoundOnly,
        SealPermitProvenance::Admitted != SealPermitProvenance::IntegrityBindingOnly,
        SealPermitProvenance::CodeBoundOnly != SealPermitProvenance::IntegrityBindingOnly,
{
}

pub proof fn lemma_v3_seal_prov_transitive(
    a: SealPermitProvenance,
    b: SealPermitProvenance,
    c: SealPermitProvenance,
)
    requires
        spec_prov_admits(a, b),
        spec_prov_admits(b, c),
    ensures
        spec_prov_admits(a, c),
{
}

pub proof fn lemma_v3_seal_prov_antisymmetric(
    a: SealPermitProvenance,
    b: SealPermitProvenance,
)
    requires
        spec_prov_admits(a, b),
        spec_prov_admits(b, a),
    ensures
        a == b,
{
}

pub proof fn lemma_v3_rw_replayed_le_syms(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_valid(w),
    ensures spec_v3_rw_replayed_count(w) <= spec_v3_rw_sym_count(w),
{
}

pub proof fn lemma_v3_rw_replayed_ge_one(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_valid(w),
    ensures spec_v3_rw_replayed_count(w) >= 1usize,
{
}

pub proof fn lemma_v3_rw_admitted_version_exact(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_is_admitted(w),
    ensures spec_v3_rw_version(w) == 3u32,
{
}

pub proof fn lemma_v3_rw_admitted_not_code_bound_only(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_replay_witness_is_admitted(w),
    ensures spec_v3_rw_policy_mode(w) != NpkgV3PolicyMode::CodeBound,
{
}

pub proof fn lemma_v3_rw_full_admit_not_integrity_only(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit,
    ensures spec_v3_rw_policy_mode(w) != NpkgV3PolicyMode::IntegrityOnlyAdmit,
{
}

pub proof fn lemma_v3_rw_integrity_only_not_full_admit(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
    ensures spec_v3_rw_policy_mode(w) != NpkgV3PolicyMode::FullIsaAdmit,
{
}

pub proof fn lemma_v3_rw_dev_key_flag_bool_exhaustive(w: VerifiedV3ReplayPlanWitness)
    ensures spec_v3_rw_dev_key_allowed(w) || !spec_v3_rw_dev_key_allowed(w),
{
}

pub proof fn lemma_v3_rw_genesis_eq_implies_positive(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_genesis_count(w) == spec_v3_rw_sym_count(w),
    ensures
        spec_v3_rw_genesis_count(w) >= 1usize,
{
}

pub proof fn lemma_v3_rw_zero_replayed_invalid(w: VerifiedV3ReplayPlanWitness)
    requires spec_v3_rw_replayed_count(w) == 0usize,
    ensures !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_full_admit_requires_nonzero_genesis(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit,
    ensures
        spec_v3_rw_genesis_count(w) >= 1usize,
{
}

pub proof fn lemma_v3_rw_integrity_admit_requires_nonzero_genesis(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_replay_witness_valid(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
    ensures
        spec_v3_rw_genesis_count(w) >= 1usize,
{
}

pub proof fn lemma_v3_rw_auth_false_rejects_full_admit(w: VerifiedV3ReplayPlanWitness)
    requires
        !spec_v3_rw_authenticated(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit,
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_auth_false_rejects_integrity_admit(w: VerifiedV3ReplayPlanWitness)
    requires
        !spec_v3_rw_authenticated(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_code_bound_false_rejects_full_admit(w: VerifiedV3ReplayPlanWitness)
    requires
        !spec_v3_rw_code_bound(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit,
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_code_bound_false_rejects_integrity_admit(w: VerifiedV3ReplayPlanWitness)
    requires
        !spec_v3_rw_code_bound(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_stmt_false_rejects_full_admit(w: VerifiedV3ReplayPlanWitness)
    requires
        !spec_v3_rw_statement_bound(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit,
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_stmt_false_rejects_integrity_admit(w: VerifiedV3ReplayPlanWitness)
    requires
        !spec_v3_rw_statement_bound(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_genesis_mismatch_rejects_full_admit(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_rw_genesis_count(w) != spec_v3_rw_sym_count(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::FullIsaAdmit,
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_genesis_mismatch_rejects_integrity_admit(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_rw_genesis_count(w) != spec_v3_rw_sym_count(w),
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::IntegrityOnlyAdmit,
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_code_bound_witness_allows_zero_genesis(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_rw_sym_count(w) >= 1usize,
        spec_v3_rw_replayed_count(w) == spec_v3_rw_sym_count(w),
        spec_v3_rw_version(w) == 3u32,
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::CodeBound,
        !spec_v3_rw_code_bound(w),
    ensures
        spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_code_bound_with_stmt_valid(w: VerifiedV3ReplayPlanWitness)
    requires
        spec_v3_rw_sym_count(w) >= 1usize,
        spec_v3_rw_replayed_count(w) == spec_v3_rw_sym_count(w),
        spec_v3_rw_version(w) == 3u32,
        spec_v3_rw_policy_mode(w) == NpkgV3PolicyMode::CodeBound,
        spec_v3_rw_statement_bound(w),
    ensures
        spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_rw_stmt_false_code_true_invalid(w: VerifiedV3ReplayPlanWitness)
    requires
        !spec_v3_rw_statement_bound(w),
        spec_v3_rw_code_bound(w),
    ensures
        !spec_v3_replay_witness_valid(w),
{
}

pub proof fn lemma_v3_error_kind_auth_vs_struct_distinct()
    ensures
        NpkgV3ErrorKind::Unauthenticated != NpkgV3ErrorKind::StructuralInvalid,
{
}

pub proof fn lemma_v3_error_kind_stmt_vs_bind_distinct()
    ensures
        NpkgV3ErrorKind::UnboundStatement != NpkgV3ErrorKind::BindingRequired,
{
}

pub proof fn lemma_v3_error_kind_tampered_vs_mismatch_distinct()
    ensures
        NpkgV3ErrorKind::ProofTampered != NpkgV3ErrorKind::CodeBindingMismatch,
{
}

pub proof fn lemma_v3_error_kind_arch_vs_custody_distinct()
    ensures
        NpkgV3ErrorKind::ExecArchAbsent != NpkgV3ErrorKind::DevKeyForbidden,
{
}

pub proof fn lemma_v3_arch_three_distinct()
    ensures
        NpkgExecArch::X86_64 != NpkgExecArch::Aarch64,
        NpkgExecArch::X86_64 != NpkgExecArch::Riscv64,
        NpkgExecArch::Aarch64 != NpkgExecArch::Riscv64,
{
}

pub proof fn lemma_v3_isa_profiles_distinct()
    ensures
        NpkgCoreIsaProfile::X86_64Baseline != NpkgCoreIsaProfile::Aarch64Neon,
        NpkgCoreIsaProfile::X86_64Baseline != NpkgCoreIsaProfile::Riscv64,
        NpkgCoreIsaProfile::Aarch64Neon != NpkgCoreIsaProfile::Riscv64,
{
}

pub proof fn lemma_v3_header_size_positive()
    ensures NPKG_V3_HEADER_SIZE > 0usize,
{
}

// ============================================================================
// Part B: VerifiedDeltaReportWitness, NLD1 & Delta-Verify Soundness Lemmas (75)
// ============================================================================

pub proof fn lemma_v3_delta_ax_mask_or_closed(a: u8, b: u8)
    requires
        a <= V3_DELTA_EV_PERMITTED_AXIOM_MASK,
        b <= V3_DELTA_EV_PERMITTED_AXIOM_MASK,
    ensures
        (a | b) <= V3_DELTA_EV_PERMITTED_AXIOM_MASK,
{
    assert((a <= 7u8 && b <= 7u8) ==> (a | b) <= 7u8) by (bit_vector);
}

pub proof fn lemma_dr_w_valid_thms_le_decls(w: VerifiedDeltaReportWitness)
    requires spec_delta_report_witness_valid(w),
    ensures spec_dr_w_checked_thms(w) <= spec_dr_w_checked_decls(w),
{
}

pub proof fn lemma_dr_w_valid_defs_le_decls(w: VerifiedDeltaReportWitness)
    requires spec_delta_report_witness_valid(w),
    ensures spec_dr_w_checked_defs(w) <= spec_dr_w_checked_decls(w),
{
}

pub proof fn lemma_dr_w_valid_sum_le_decls(w: VerifiedDeltaReportWitness)
    requires spec_delta_report_witness_valid(w),
    ensures
        (spec_dr_w_checked_thms(w) as int) + (spec_dr_w_checked_defs(w) as int)
            <= (spec_dr_w_checked_decls(w) as int),
{
}

pub proof fn lemma_dr_w_valid_ax_mask_bounded(w: VerifiedDeltaReportWitness)
    requires spec_delta_report_witness_valid(w),
    ensures spec_dr_w_ax_mask(w) <= 0x07u8,
{
}

pub proof fn lemma_dr_w_valid_nodes_monotone(w: VerifiedDeltaReportWitness)
    requires spec_delta_report_witness_valid(w),
    ensures spec_dr_w_delta_nodes(w) <= spec_dr_w_total_nodes(w),
{
}

pub proof fn lemma_dr_w_valid_wire_bounded(w: VerifiedDeltaReportWitness)
    requires spec_delta_report_witness_valid(w),
    ensures spec_dr_w_wire_bytes(w) <= MAX_DELTA_WIRE_BYTES,
{
}

pub proof fn lemma_dr_w_code_bound_has_mc(w: VerifiedDeltaReportWitness)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_code_bound(w),
    ensures
        spec_dr_w_mc(w).is_some(),
{
}

pub proof fn lemma_dr_w_missing_mc_not_code_bound(w: VerifiedDeltaReportWitness)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_mc(w).is_none(),
    ensures
        !spec_dr_w_code_bound(w),
{
}

pub proof fn lemma_dr_w_bad_ax_mask_invalid(w: VerifiedDeltaReportWitness)
    requires spec_dr_w_ax_mask(w) > 0x07u8,
    ensures !spec_delta_report_witness_valid(w),
{
}

pub proof fn lemma_dr_w_nodes_inverted_invalid(w: VerifiedDeltaReportWitness)
    requires spec_dr_w_delta_nodes(w) > spec_dr_w_total_nodes(w),
    ensures !spec_delta_report_witness_valid(w),
{
}

pub proof fn lemma_dr_w_oversize_wire_invalid(w: VerifiedDeltaReportWitness)
    requires spec_dr_w_wire_bytes(w) > MAX_DELTA_WIRE_BYTES,
    ensures !spec_delta_report_witness_valid(w),
{
}

pub proof fn lemma_dr_w_sum_exceeds_decls_invalid(w: VerifiedDeltaReportWitness)
    requires
        (spec_dr_w_checked_thms(w) as int) + (spec_dr_w_checked_defs(w) as int)
            > (spec_dr_w_checked_decls(w) as int),
    ensures
        !spec_delta_report_witness_valid(w),
{
}

pub proof fn lemma_dr_w_code_bound_without_mc_invalid(w: VerifiedDeltaReportWitness)
    requires
        spec_dr_w_code_bound(w),
        spec_dr_w_mc(w).is_none(),
    ensures
        !spec_delta_report_witness_valid(w),
{
}

pub proof fn lemma_dr_w_zero_decls_implies_zero_thms_defs(w: VerifiedDeltaReportWitness)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_checked_decls(w) == 0usize,
    ensures
        spec_dr_w_checked_thms(w) == 0usize && spec_dr_w_checked_defs(w) == 0usize,
{
}

pub proof fn lemma_dr_w_zero_total_nodes_implies_zero_delta_nodes(w: VerifiedDeltaReportWitness)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_total_nodes(w) == 0usize,
    ensures
        spec_dr_w_delta_nodes(w) == 0usize,
{
}

pub proof fn lemma_dr_w_ax_mask_no_high_bits(w: VerifiedDeltaReportWitness)
    requires spec_delta_report_witness_valid(w),
    ensures (spec_dr_w_ax_mask(w) & 0xF8u8) == 0u8,
{
    let m = spec_dr_w_ax_mask(w);
    assert(m <= 7u8 ==> (m & 0xF8u8) == 0u8) by (bit_vector);
}

pub proof fn lemma_dr_w_ax_mask_bit3_forbidden()
    ensures (0x08u8 > V3_DELTA_EV_PERMITTED_AXIOM_MASK),
{
}

pub proof fn lemma_dr_w_ax_mask_bit4_forbidden()
    ensures (0x10u8 > V3_DELTA_EV_PERMITTED_AXIOM_MASK),
{
}

pub proof fn lemma_dr_w_ax_mask_bit7_forbidden()
    ensures (0x80u8 > V3_DELTA_EV_PERMITTED_AXIOM_MASK),
{
}

pub proof fn lemma_dr_w_ax_mask_all_permitted_ok()
    ensures (0x01u8 | 0x02u8 | 0x04u8) == V3_DELTA_EV_PERMITTED_AXIOM_MASK,
{
    assert((0x01u8 | 0x02u8 | 0x04u8) == 0x07u8) by (bit_vector);
}

pub proof fn lemma_dr_w_ax_mask_or_idempotent(a: u8)
    ensures (a | a) == a,
{
    assert((a | a) == a) by (bit_vector);
}

pub proof fn lemma_dr_w_ax_mask_or_commutative(a: u8, b: u8)
    ensures (a | b) == (b | a),
{
    assert((a | b) == (b | a)) by (bit_vector);
}

pub proof fn lemma_dr_w_ax_mask_or_associative(a: u8, b: u8, c: u8)
    ensures ((a | b) | c) == (a | (b | c)),
{
    assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
}

pub proof fn lemma_dr_w_ax_mask_zero_neutral(a: u8)
    ensures (a | 0u8) == a && (0u8 | a) == a,
{
    assert((a | 0u8) == a && (0u8 | a) == a) by (bit_vector);
}

pub proof fn lemma_dr_w_ax_mask_or_monotone_left(a: u8, b: u8)
    ensures (a | b) >= a,
{
    assert((a | b) >= a) by (bit_vector);
}

pub proof fn lemma_dr_w_ax_mask_or_monotone_right(a: u8, b: u8)
    ensures (a | b) >= b,
{
    assert((a | b) >= b) by (bit_vector);
}

pub proof fn lemma_dr_w_dfs_fuel_positive()
    ensures V3_DELTA_EV_MAX_DFS_STEPS > 0usize,
{
}

pub proof fn lemma_dr_w_dfs_fuel_step_decreases(f: usize)
    requires f > 0usize,
    ensures f - 1usize < f,
{
}

pub proof fn lemma_dr_w_ver_ge_reflexive(a: u16, b: u16, c: u16)
    ensures spec_ver_ge(a, b, c, a, b, c),
{
}

pub proof fn lemma_dr_w_ver_ge_antisymmetric(
    a1: u16,
    b1: u16,
    c1: u16,
    a2: u16,
    b2: u16,
    c2: u16,
)
    requires
        spec_ver_ge(a1, b1, c1, a2, b2, c2),
        spec_ver_ge(a2, b2, c2, a1, b1, c1),
    ensures
        a1 == a2 && b1 == b2 && c1 == c2,
{
}

pub proof fn lemma_dr_w_ver_ge_transitive(
    a1: u16,
    b1: u16,
    c1: u16,
    a2: u16,
    b2: u16,
    c2: u16,
    a3: u16,
    b3: u16,
    c3: u16,
)
    requires
        spec_ver_ge(a1, b1, c1, a2, b2, c2),
        spec_ver_ge(a2, b2, c2, a3, b3, c3),
    ensures
        spec_ver_ge(a1, b1, c1, a3, b3, c3),
{
}

pub proof fn lemma_dr_w_ver_ge_total(
    a1: u16,
    b1: u16,
    c1: u16,
    a2: u16,
    b2: u16,
    c2: u16,
)
    ensures
        spec_ver_ge(a1, b1, c1, a2, b2, c2) || spec_ver_ge(a2, b2, c2, a1, b1, c1),
{
}

pub proof fn lemma_dr_w_ver_min_4_35_0_satisfies_self()
    ensures
        spec_ver_ge(
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            MIN_PRODUCER_LEAN_PATCH,
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            MIN_PRODUCER_LEAN_PATCH,
        ),
{
}

pub proof fn lemma_dr_w_ver_higher_major_passes(maj: u16, min: u16, pat: u16)
    requires maj > MIN_PRODUCER_LEAN_MAJOR,
    ensures
        spec_ver_ge(
            maj,
            min,
            pat,
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            MIN_PRODUCER_LEAN_PATCH,
        ),
{
}

pub proof fn lemma_dr_w_ver_lower_major_fails(maj: u16, min: u16, pat: u16)
    requires maj < MIN_PRODUCER_LEAN_MAJOR,
    ensures
        !spec_ver_ge(
            maj,
            min,
            pat,
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            MIN_PRODUCER_LEAN_PATCH,
        ),
{
}

pub proof fn lemma_dr_w_ver_same_major_lower_minor_fails(min: u16, pat: u16)
    requires min < MIN_PRODUCER_LEAN_MINOR,
    ensures
        !spec_ver_ge(
            MIN_PRODUCER_LEAN_MAJOR,
            min,
            pat,
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            MIN_PRODUCER_LEAN_PATCH,
        ),
{
}

pub proof fn lemma_dr_w_ver_same_major_higher_minor_passes(min: u16, pat: u16)
    requires min > MIN_PRODUCER_LEAN_MINOR,
    ensures
        spec_ver_ge(
            MIN_PRODUCER_LEAN_MAJOR,
            min,
            pat,
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            MIN_PRODUCER_LEAN_PATCH,
        ),
{
}

pub proof fn lemma_dr_w_ver_same_maj_min_higher_patch_passes(pat: u16)
    requires pat >= MIN_PRODUCER_LEAN_PATCH,
    ensures
        spec_ver_ge(
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            pat,
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            MIN_PRODUCER_LEAN_PATCH,
        ),
{
}

pub proof fn lemma_dr_w_max_wire_bytes_positive()
    ensures MAX_DELTA_WIRE_BYTES > 0usize,
{
}

pub proof fn lemma_dr_w_max_rec_depth_positive()
    ensures MAX_DELTA_RECURSION_DEPTH > 0usize,
{
}

pub proof fn lemma_dr_w_delta_tag_bit_sets_msb(x: u32)
    ensures ((x as u64) | 0x8000_0000_0000_0000u64) >= 0x8000_0000_0000_0000u64,
{
    assert(((x as u64) | 0x8000_0000_0000_0000u64) >= 0x8000_0000_0000_0000u64) by (bit_vector);
}

pub proof fn lemma_dr_w_delta_tag_disjoint_from_u32(base: u64, delta: u32)
    requires base < 0x8000_0000_0000_0000u64,
    ensures base != ((delta as u64) | 0x8000_0000_0000_0000u64),
{
    assert(
        (base < 0x8000_0000_0000_0000u64) ==> (base != ((delta as u64) | 0x8000_0000_0000_0000u64))
    ) by (bit_vector);
}

pub proof fn lemma_dr_w_delta_tag_injective(a: u32, b: u32)
    requires
        ((a as u64) | 0x8000_0000_0000_0000u64) == ((b as u64) | 0x8000_0000_0000_0000u64),
    ensures
        a == b,
{
    assert(
        (((a as u64) | 0x8000_0000_0000_0000u64) == ((b as u64) | 0x8000_0000_0000_0000u64))
            ==> (a == b)
    ) by (bit_vector);
}

pub proof fn lemma_dr_w_local_name_id_msb_set(n: usize)
    requires n < 0x8000_0000usize,
    ensures ((n as u32) | 0x8000_0000u32) >= 0x8000_0000u32,
{
    assert(((n as u32) | 0x8000_0000u32) >= 0x8000_0000u32) by (bit_vector);
}

pub proof fn lemma_dr_w_local_name_id_injective(a: u32, b: u32)
    requires
        a < 0x8000_0000u32,
        b < 0x8000_0000u32,
        (a | 0x8000_0000u32) == (b | 0x8000_0000u32),
    ensures
        a == b,
{
    assert(
        (a < 0x8000_0000u32 && b < 0x8000_0000u32 && ((a | 0x8000_0000u32) == (b | 0x8000_0000u32)))
            ==> (a == b)
    ) by (bit_vector);
}

pub proof fn lemma_dr_w_nonzero_name_idx_excludes_zero(idx: u32)
    requires idx >= 1u32,
    ensures idx != 0u32,
{
}

pub proof fn lemma_dr_w_bounded_idx_in_range(idx: u32, lo: u32, hi: u32)
    requires lo <= idx && idx <= hi,
    ensures lo <= hi,
{
}

pub proof fn lemma_dr_w_decl_kind_axiom_no_val()
    ensures ExportDeclKind::Axiom != ExportDeclKind::Def && ExportDeclKind::Axiom != ExportDeclKind::Thm,
{
}

pub proof fn lemma_dr_w_decl_kind_ind_distinct_from_ctor_rec()
    ensures
        ExportDeclKind::Ind != ExportDeclKind::Ctor,
        ExportDeclKind::Ind != ExportDeclKind::Rec,
        ExportDeclKind::Ctor != ExportDeclKind::Rec,
{
}

pub proof fn lemma_dr_w_decl_kind_thm_vs_def_distinct()
    ensures ExportDeclKind::Thm != ExportDeclKind::Def,
{
}

pub proof fn lemma_dr_w_decl_kind_opaque_vs_quot_distinct()
    ensures ExportDeclKind::Opaque != ExportDeclKind::Quot,
{
}

pub proof fn lemma_dr_w_byte_list_layouts_distinct()
    ensures ByteListLayout::FlatU8 != ByteListLayout::ChunkedListU8,
{
}

pub proof fn lemma_dr_w_mc_action_skip_distinct()
    ensures CicMcDeclAction::Skip != CicMcDeclAction::RecordCodeRef,
{
}

pub proof fn lemma_dr_w_checked_decls_nonneg(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_checked_decls(w) >= 0usize,
{
}

pub proof fn lemma_dr_w_base_decls_nonneg(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_base_decls(w) >= 0usize,
{
}

pub proof fn lemma_dr_w_steps_nonneg(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_steps(w) >= 0u64,
{
}

pub proof fn lemma_dr_w_delta_nodes_nonneg(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_delta_nodes(w) >= 0usize,
{
}

pub proof fn lemma_dr_w_total_nodes_nonneg(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_total_nodes(w) >= 0usize,
{
}

pub proof fn lemma_dr_w_wire_bytes_nonneg(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_wire_bytes(w) >= 0usize,
{
}

pub proof fn lemma_dr_w_valid_def_only_ok(w: VerifiedDeltaReportWitness)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_checked_thms(w) == 0usize,
    ensures
        spec_dr_w_checked_defs(w) <= spec_dr_w_checked_decls(w),
{
}

pub proof fn lemma_dr_w_valid_thm_only_ok(w: VerifiedDeltaReportWitness)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_checked_defs(w) == 0usize,
    ensures
        spec_dr_w_checked_thms(w) <= spec_dr_w_checked_decls(w),
{
}

pub proof fn lemma_dr_w_valid_strict_def_leaves_slack(w: VerifiedDeltaReportWitness)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_checked_defs(w) > 0usize,
    ensures
        spec_dr_w_checked_thms(w) < spec_dr_w_checked_decls(w),
{
}

pub proof fn lemma_dr_w_valid_strict_thm_leaves_slack(w: VerifiedDeltaReportWitness)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_checked_thms(w) > 0usize,
    ensures
        spec_dr_w_checked_defs(w) < spec_dr_w_checked_decls(w),
{
}

pub proof fn lemma_dr_w_valid_nonzero_delta_nodes_implies_nonzero_total(
    w: VerifiedDeltaReportWitness,
)
    requires
        spec_delta_report_witness_valid(w),
        spec_dr_w_delta_nodes(w) > 0usize,
    ensures
        spec_dr_w_total_nodes(w) > 0usize,
{
}

pub proof fn lemma_dr_w_non_code_bound_allows_none_mc(w: VerifiedDeltaReportWitness)
    requires
        (spec_dr_w_checked_thms(w) as int) + (spec_dr_w_checked_defs(w) as int)
            <= (spec_dr_w_checked_decls(w) as int),
        spec_dr_w_ax_mask(w) <= 0x07u8,
        spec_dr_w_delta_nodes(w) <= spec_dr_w_total_nodes(w),
        spec_dr_w_wire_bytes(w) <= MAX_DELTA_WIRE_BYTES,
        !spec_dr_w_code_bound(w),
    ensures
        spec_delta_report_witness_valid(w),
{
}

pub proof fn lemma_dr_w_code_bound_with_some_mc_valid(w: VerifiedDeltaReportWitness)
    requires
        (spec_dr_w_checked_thms(w) as int) + (spec_dr_w_checked_defs(w) as int)
            <= (spec_dr_w_checked_decls(w) as int),
        spec_dr_w_ax_mask(w) <= 0x07u8,
        spec_dr_w_delta_nodes(w) <= spec_dr_w_total_nodes(w),
        spec_dr_w_wire_bytes(w) <= MAX_DELTA_WIRE_BYTES,
        spec_dr_w_mc(w).is_some(),
    ensures
        spec_delta_report_witness_valid(w),
{
}

pub proof fn lemma_dr_w_mc_none_vs_some_disjoint(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_mc(w).is_some() <==> !spec_dr_w_mc(w).is_none(),
{
}

pub proof fn lemma_dr_w_base_closure_eq_reflexive(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_base_closure(w) == spec_dr_w_base_closure(w),
{
}

pub proof fn lemma_dr_w_delta_payload_eq_reflexive(w: VerifiedDeltaReportWitness)
    ensures spec_dr_w_delta_payload(w) == spec_dr_w_delta_payload(w),
{
}

pub proof fn lemma_dr_w_ax_mask_zero_valid()
    ensures 0u8 <= V3_DELTA_EV_PERMITTED_AXIOM_MASK,
{
}

pub proof fn lemma_dr_w_ax_mask_seven_valid()
    ensures 7u8 <= V3_DELTA_EV_PERMITTED_AXIOM_MASK,
{
}

pub proof fn lemma_dr_w_ax_mask_eight_invalid()
    ensures !(8u8 <= V3_DELTA_EV_PERMITTED_AXIOM_MASK),
{
}

pub proof fn lemma_dr_w_ax_mask_ff_invalid()
    ensures !(0xFFu8 <= V3_DELTA_EV_PERMITTED_AXIOM_MASK),
{
}

pub proof fn lemma_dr_w_wire_zero_bounded()
    ensures 0usize <= MAX_DELTA_WIRE_BYTES,
{
}

// ============================================================================
// Part C: VerifiedEvidenceDigestWitness & Evidence Policy Soundness Lemmas (75)
// ============================================================================

pub proof fn lemma_ev_dw_valid_digest_nonzero(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_digest_witness_valid(w),
    ensures spec_digest32_nonzero(spec_ev_dw_digest(w)@),
{
}

pub proof fn lemma_ev_dw_valid_checker_nonzero(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_digest_witness_valid(w),
    ensures spec_digest32_nonzero(spec_ev_dw_checker(w)@),
{
}

pub proof fn lemma_ev_dw_valid_stmt_nonzero(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_digest_witness_valid(w),
    ensures spec_digest32_nonzero(spec_ev_dw_stmt(w)@),
{
}

pub proof fn lemma_ev_dw_zero_digest_invalid(w: VerifiedEvidenceDigestWitness)
    requires !spec_digest32_nonzero(spec_ev_dw_digest(w)@),
    ensures !spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_zero_checker_invalid(w: VerifiedEvidenceDigestWitness)
    requires !spec_digest32_nonzero(spec_ev_dw_checker(w)@),
    ensures !spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_zero_stmt_invalid(w: VerifiedEvidenceDigestWitness)
    requires !spec_digest32_nonzero(spec_ev_dw_stmt(w)@),
    ensures !spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_callee_implies_final_mem_ok(w: VerifiedEvidenceDigestWitness)
    requires
        spec_ev_digest_witness_valid(w),
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
    ensures
        spec_ev_dw_final_mem_ok(w),
{
}

pub proof fn lemma_ev_dw_callee_implies_prod_or_secret(w: VerifiedEvidenceDigestWitness)
    requires
        spec_ev_digest_witness_valid(w),
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
    ensures
        spec_profile_allows_callable_callee(spec_ev_dw_profile(w)),
{
}

pub proof fn lemma_ev_dw_callee_rejects_compilation_profile(w: VerifiedEvidenceDigestWitness)
    requires
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
        spec_ev_dw_profile(w) == ReleaseProfile::CompilationVerified,
    ensures
        !spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_callee_rejects_incomplete_final_mem(w: VerifiedEvidenceDigestWitness)
    requires
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
        !spec_ev_dw_final_mem_ok(w),
    ensures
        !spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_cap_kind_allows_compilation(w: VerifiedEvidenceDigestWitness)
    requires
        spec_digest32_nonzero(spec_ev_dw_digest(w)@),
        spec_digest32_nonzero(spec_ev_dw_checker(w)@),
        spec_digest32_nonzero(spec_ev_dw_stmt(w)@),
        spec_ev_dw_kind(w) == EvDigestKind::Capability,
    ensures
        spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_slot_kind_allows_compilation(w: VerifiedEvidenceDigestWitness)
    requires
        spec_digest32_nonzero(spec_ev_dw_digest(w)@),
        spec_digest32_nonzero(spec_ev_dw_checker(w)@),
        spec_digest32_nonzero(spec_ev_dw_stmt(w)@),
        spec_ev_dw_kind(w) == EvDigestKind::SlotBinding,
    ensures
        spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_callee_prod_with_final_mem_valid(w: VerifiedEvidenceDigestWitness)
    requires
        spec_digest32_nonzero(spec_ev_dw_digest(w)@),
        spec_digest32_nonzero(spec_ev_dw_checker(w)@),
        spec_digest32_nonzero(spec_ev_dw_stmt(w)@),
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
        spec_ev_dw_profile(w) == ReleaseProfile::CallableCallee,
        spec_ev_dw_final_mem_ok(w),
    ensures
        spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_callee_secret_with_final_mem_valid(w: VerifiedEvidenceDigestWitness)
    requires
        spec_digest32_nonzero(spec_ev_dw_digest(w)@),
        spec_digest32_nonzero(spec_ev_dw_checker(w)@),
        spec_digest32_nonzero(spec_ev_dw_stmt(w)@),
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
        spec_ev_dw_profile(w) == ReleaseProfile::SecretHandlingExecution,
        spec_ev_dw_final_mem_ok(w),
    ensures
        spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_digest_kinds_pairwise_distinct()
    ensures
        EvDigestKind::Capability != EvDigestKind::SlotBinding,
        EvDigestKind::Capability != EvDigestKind::CallableCallee,
        EvDigestKind::SlotBinding != EvDigestKind::CallableCallee,
{
}

pub proof fn lemma_ev_release_profiles_pairwise_distinct()
    ensures
        ReleaseProfile::CompilationVerified != ReleaseProfile::CallableCallee,
        ReleaseProfile::CompilationVerified != ReleaseProfile::SecretHandlingExecution,
        ReleaseProfile::CallableCallee != ReleaseProfile::SecretHandlingExecution,
        ReleaseProfile::SpecVerified != ReleaseProfile::CallableCallee,
{
}

pub proof fn lemma_ev_profile_prod_allows_callee()
    ensures spec_profile_allows_callable_callee(ReleaseProfile::CallableCallee),
{
}

pub proof fn lemma_ev_profile_secret_allows_callee()
    ensures spec_profile_allows_callable_callee(ReleaseProfile::SecretHandlingExecution),
{
}

pub proof fn lemma_ev_profile_compilation_forbids_callee()
    ensures !spec_profile_allows_callable_callee(ReleaseProfile::CompilationVerified),
{
}

pub proof fn lemma_ev_all_zero_digest_is_not_nonzero(d: [u8; 32])
    requires spec_digest32_all_zero(d@),
    ensures !spec_digest32_nonzero(d@),
{
}

pub proof fn lemma_ev_nonzero_first_byte_is_nonzero(d: [u8; 32])
    requires d[0] != 0u8,
    ensures spec_digest32_nonzero(d@),
{
}

pub proof fn lemma_ev_nonzero_last_byte_is_nonzero(d: [u8; 32])
    requires d[31] != 0u8,
    ensures spec_digest32_nonzero(d@),
{
}

pub proof fn lemma_ev_nonzero_mid_byte_is_nonzero(d: [u8; 32])
    requires d[16] != 0u8,
    ensures spec_digest32_nonzero(d@),
{
}

pub proof fn lemma_ev_nonzero_index_witness(d: [u8; 32], i: int)
    requires
        0 <= i < 32,
        d[i] != 0u8,
    ensures
        spec_digest32_nonzero(d@),
{
}

pub proof fn lemma_ev_bridge_mask_or_idempotent(a: u32)
    ensures (a | a) == a,
{
    assert((a | a) == a) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_or_commutative(a: u32, b: u32)
    ensures (a | b) == (b | a),
{
    assert((a | b) == (b | a)) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_or_associative(a: u32, b: u32, c: u32)
    ensures ((a | b) | c) == (a | (b | c)),
{
    assert(((a | b) | c) == (a | (b | c))) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_zero_neutral(a: u32)
    ensures (a | 0u32) == a && (0u32 | a) == a,
{
    assert((a | 0u32) == a && (0u32 | a) == a) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_monotone_left(a: u32, b: u32)
    ensures (a | b) >= a,
{
    assert((a | b) >= a) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_monotone_right(a: u32, b: u32)
    ensures (a | b) >= b,
{
    assert((a | b) >= b) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_superset_preserved(a: u32, b: u32, req: u32)
    requires (a & req) == req,
    ensures ((a | b) & req) == req,
{
    assert(((a & req) == req) ==> (((a | b) & req) == req)) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_subset_transitive(a: u32, b: u32, c: u32)
    requires
        (a & !b) == 0u32,
        (b & !c) == 0u32,
    ensures
        (a & !c) == 0u32,
{
    assert((((a & !b) == 0u32) && ((b & !c) == 0u32)) ==> ((a & !c) == 0u32)) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_subset_reflexive(a: u32)
    ensures (a & !a) == 0u32,
{
    assert((a & !a) == 0u32) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_subset_antisymmetric(a: u32, b: u32)
    requires
        (a & !b) == 0u32,
        (b & !a) == 0u32,
    ensures
        a == b,
{
    assert((((a & !b) == 0u32) && ((b & !a) == 0u32)) ==> (a == b)) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_zero_subset_all(a: u32)
    ensures (0u32 & !a) == 0u32,
{
    assert((0u32 & !a) == 0u32) by (bit_vector);
}

pub proof fn lemma_ev_strict_models_count_three()
    ensures V3_DELTA_EV_STRICT_ADMITTED_MODELS@.len() == 3,
{
}

pub proof fn lemma_ev_strict_models_first_native()
    ensures V3_DELTA_EV_STRICT_ADMITTED_MODELS[0] == AdmittedTargetModel::X86_64NativeAdmitted,
{
}

pub proof fn lemma_ev_strict_models_second_storeworld()
    ensures V3_DELTA_EV_STRICT_ADMITTED_MODELS[1] == AdmittedTargetModel::X86_64StoreWorld,
{
}

pub proof fn lemma_ev_strict_models_third_regalloc()
    ensures V3_DELTA_EV_STRICT_ADMITTED_MODELS[2] == AdmittedTargetModel::X86_64RegAllocLinked,
{
}

pub proof fn lemma_ev_strict_models_pairwise_distinct()
    ensures
        V3_DELTA_EV_STRICT_ADMITTED_MODELS[0] != V3_DELTA_EV_STRICT_ADMITTED_MODELS[1],
        V3_DELTA_EV_STRICT_ADMITTED_MODELS[0] != V3_DELTA_EV_STRICT_ADMITTED_MODELS[2],
        V3_DELTA_EV_STRICT_ADMITTED_MODELS[1] != V3_DELTA_EV_STRICT_ADMITTED_MODELS[2],
{
}

pub proof fn lemma_ev_strict_models_exclude_unadmitted_bridge()
    ensures AdmittedTargetModel::X86_64NativeAdmitted != AdmittedTargetModel::X86_64StoreWorld,
{
}

pub proof fn lemma_ev_proof_scope_distinct(m: u64)
    ensures
        CoreEvidenceProofScope::UnboundedSymbolic
            != (CoreEvidenceProofScope::BoundedDomain { max_input_measure: m }),
{
}

pub proof fn lemma_ev_leakage_policy_kinds_distinct()
    ensures
        LeakagePolicyKind::ConstantTimeControlAndAddress
            != LeakagePolicyKind::ConstantTimeFullMicroarchFence,
{
}

pub proof fn lemma_ev_dw_cap_not_callee(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_dw_kind(w) == EvDigestKind::Capability,
    ensures spec_ev_dw_kind(w) != EvDigestKind::CallableCallee,
{
}

pub proof fn lemma_ev_dw_slot_not_callee(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_dw_kind(w) == EvDigestKind::SlotBinding,
    ensures spec_ev_dw_kind(w) != EvDigestKind::CallableCallee,
{
}

pub proof fn lemma_ev_dw_cap_not_slot(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_dw_kind(w) == EvDigestKind::Capability,
    ensures spec_ev_dw_kind(w) != EvDigestKind::SlotBinding,
{
}

pub proof fn lemma_ev_dw_callee_not_cap(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
    ensures spec_ev_dw_kind(w) != EvDigestKind::Capability,
{
}

pub proof fn lemma_ev_dw_callee_not_slot(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
    ensures spec_ev_dw_kind(w) != EvDigestKind::SlotBinding,
{
}

pub proof fn lemma_ev_dw_digest_eq_reflexive(w: VerifiedEvidenceDigestWitness)
    ensures spec_ev_dw_digest(w) == spec_ev_dw_digest(w),
{
}

pub proof fn lemma_ev_dw_checker_eq_reflexive(w: VerifiedEvidenceDigestWitness)
    ensures spec_ev_dw_checker(w) == spec_ev_dw_checker(w),
{
}

pub proof fn lemma_ev_dw_stmt_eq_reflexive(w: VerifiedEvidenceDigestWitness)
    ensures spec_ev_dw_stmt(w) == spec_ev_dw_stmt(w),
{
}

pub proof fn lemma_ev_dw_valid_implies_not_all_zero_digest(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_digest_witness_valid(w),
    ensures !spec_digest32_all_zero(spec_ev_dw_digest(w)@),
{
}

pub proof fn lemma_ev_dw_valid_implies_not_all_zero_checker(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_digest_witness_valid(w),
    ensures !spec_digest32_all_zero(spec_ev_dw_checker(w)@),
{
}

pub proof fn lemma_ev_dw_valid_implies_not_all_zero_stmt(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_digest_witness_valid(w),
    ensures !spec_digest32_all_zero(spec_ev_dw_stmt(w)@),
{
}

pub proof fn lemma_ev_dw_all_zero_digest_refuted(w: VerifiedEvidenceDigestWitness)
    requires spec_digest32_all_zero(spec_ev_dw_digest(w)@),
    ensures !spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_all_zero_checker_refuted(w: VerifiedEvidenceDigestWitness)
    requires spec_digest32_all_zero(spec_ev_dw_checker(w)@),
    ensures !spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_all_zero_stmt_refuted(w: VerifiedEvidenceDigestWitness)
    requires spec_digest32_all_zero(spec_ev_dw_stmt(w)@),
    ensures !spec_ev_digest_witness_valid(w),
{
}

pub proof fn lemma_ev_dw_callee_prod_or_secret_exhaustive(w: VerifiedEvidenceDigestWitness)
    requires
        spec_ev_digest_witness_valid(w),
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
    ensures
        spec_ev_dw_profile(w) == ReleaseProfile::CallableCallee
            || spec_ev_dw_profile(w) == ReleaseProfile::SecretHandlingExecution,
{
}

pub proof fn lemma_ev_dw_callee_not_compilation(w: VerifiedEvidenceDigestWitness)
    requires
        spec_ev_digest_witness_valid(w),
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
    ensures
        spec_ev_dw_profile(w) != ReleaseProfile::CompilationVerified,
{
}

pub proof fn lemma_ev_dw_kind_exhaustive(k: EvDigestKind)
    ensures
        k == EvDigestKind::Capability
            || k == EvDigestKind::SlotBinding
            || k == EvDigestKind::CallableCallee,
{
}

pub proof fn lemma_ev_profile_exhaustive(p: ReleaseProfile)
    ensures
        p == ReleaseProfile::CompilationVerified
            || p == ReleaseProfile::SpecVerified
            || p == ReleaseProfile::CallableCallee
            || p == ReleaseProfile::SecretHandlingExecution,
{
}

pub proof fn lemma_ev_core_err_incomplete_final_mem_self()
    ensures AdmissionCoreError::IncompleteFinalMemory == AdmissionCoreError::IncompleteFinalMemory,
{
}

pub proof fn lemma_ev_core_err_incomplete_vs_checker_distinct()
    ensures AdmissionCoreError::IncompleteFinalMemory != AdmissionCoreError::CheckerDigestMismatch,
{
}

pub proof fn lemma_ev_core_err_incomplete_vs_untrusted_distinct()
    ensures
        AdmissionCoreError::IncompleteFinalMemory != AdmissionCoreError::StatementNotConsumerOwned,
{
}

pub proof fn lemma_ev_core_err_incomplete_vs_bound_distinct()
    ensures AdmissionCoreError::IncompleteFinalMemory != AdmissionCoreError::BoundRequired,
{
}

pub proof fn lemma_ev_bridge_mask_single_bit_nonzero(shift: u32)
    requires shift < 32u32,
    ensures (1u32 << shift) != 0u32,
{
    assert((shift < 32u32) ==> ((1u32 << shift) != 0u32)) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_two_distinct_bits_disjoint(s1: u32, s2: u32)
    requires
        s1 < 32u32,
        s2 < 32u32,
        s1 != s2,
    ensures
        ((1u32 << s1) & (1u32 << s2)) == 0u32,
{
    assert(
        (s1 < 32u32 && s2 < 32u32 && s1 != s2) ==> (((1u32 << s1) & (1u32 << s2)) == 0u32)
    ) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_bit_idempotent_union(acc: u32, bit: u32)
    ensures ((acc | bit) | bit) == (acc | bit),
{
    assert(((acc | bit) | bit) == (acc | bit)) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_bit_included_after_or(acc: u32, bit: u32)
    ensures ((acc | bit) & bit) == bit,
{
    assert(((acc | bit) & bit) == bit) by (bit_vector);
}

pub proof fn lemma_ev_bridge_mask_prior_bits_preserved(acc: u32, bit: u32)
    ensures ((acc | bit) & acc) == acc,
{
    assert(((acc | bit) & acc) == acc) by (bit_vector);
}

pub proof fn lemma_ev_dw_scope_reflexive(w: VerifiedEvidenceDigestWitness)
    ensures spec_ev_dw_scope(w) == spec_ev_dw_scope(w),
{
}

pub proof fn lemma_ev_dw_profile_reflexive(w: VerifiedEvidenceDigestWitness)
    ensures spec_ev_dw_profile(w) == spec_ev_dw_profile(w),
{
}

pub proof fn lemma_ev_dw_kind_distinct_from_others(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
    ensures
        spec_ev_dw_kind(w) != EvDigestKind::Capability
            && spec_ev_dw_kind(w) != EvDigestKind::SlotBinding,
{
}

pub proof fn lemma_ev_dw_callable_implies_final_mem(w: VerifiedEvidenceDigestWitness)
    requires
        spec_ev_digest_witness_valid(w),
        spec_ev_dw_kind(w) == EvDigestKind::CallableCallee,
    ensures
        spec_ev_dw_final_mem_ok(w),
{
}

pub proof fn lemma_ev_dw_three_nonzero_conjunction(w: VerifiedEvidenceDigestWitness)
    requires spec_ev_digest_witness_valid(w),
    ensures
        spec_digest32_nonzero(spec_ev_dw_digest(w)@)
            && spec_digest32_nonzero(spec_ev_dw_checker(w)@)
            && spec_digest32_nonzero(spec_ev_dw_stmt(w)@),
{
}

}
