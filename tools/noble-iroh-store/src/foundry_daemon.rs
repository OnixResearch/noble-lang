#![forbid(unsafe_code)]
//! Autonomous `noble-foundry` Closed-Loop Superoptimization Engine (`Noble v3.0`, Pillar #1).
//!
//! Wires together a complete, deterministic, zero-trust autonomous foundry cycle:
//! 1. Ingests a sealed [`FrozenFoundrySpec`] verified from a canonical RFC/FIPS/SP-800
//!    Dual-Spec Dossier (`tools/noble-spec-dossier/standards/*.standard.json`) +
//!    `verification/gpu-lower/proofs/NobleStandardsSpecLib.lean` with Verus-verified
//!    100% mutation-kill gate (`mutation_kill_rate_bps == 10_000`), non-empty
//!    consumer-owned `expected_statements`, and a consumer code binding per statement (the
//!    definition that must hold the symbol's exact bytes plus the pinned meaning digest).
//! 2. Streams untrusted `.npkg` v3 candidates over 4 KiB `bao-tree`
//!    (`crate::bao_stream_verify::BaoStreamVerifier`), rejecting chunk-#0 tamper on
//!    packet #1 (`E_BAO_ROOT_MISMATCH`) BEFORE touching the proof kernel.
//! 3. Enforces unconditional consumer-statement- and code-bound `#![no_std]` `NoStdLeanKernel`
//!    CIC replay (`verify_npkg_v3_and_replay_code_bound`) + non-dev SP 800-208 LMS/HSS canonical
//!    `noble-spec-market-candidate-sig/v1` signature checks (rejecting
//!    `DEV_CI_LMS_PUBKEY_BLAKE3` and signature replay fail-closed).
//! 4. Runs bounded-capacity [`SpecMarketIndex`] Pareto tournament + monotonic subtype
//!    non-widening (`peak_stack_bytes` / `fuel_bound`) + live [`FoundrySpecHandle`]
//!    (`SpecHandle(FrozenSpecId)`) W^X hot-swap via [`RevocableExecMemoryPort`]
//!    (`active_rx_region_count == 1`, zero RX leaks, strictly monotonic `logical_generation`).
//! 5. Emits an honest, commit-bound, BLAKE3 hash-chained [`FoundryCycleAuditLog`] recording
//!    every admitted, swapped, rolled-back, and rejected candidate with exact error codes
//!    and ZERO synthetic `independent_kernel_verified: true`.
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards.
//! - Private-constructor validated tokens with ZERO `Deserialize` and ZERO `Default`.
//! - Bounded candidate queues, iteration caps, replay-set caps, and audit-log caps.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::path::Path;

use noble_pcc_core::dossier_gate_core::check_mutation_kill_gate;
use noble_pcc_core::wx_hotswap_core::{
    wx_begin_stage, wx_can_execute, wx_commit_hotswap, wx_seal_rx_after_verify, WxPageSlot,
    WX_MAX_PAGES, WX_PAGE_SIZE_4K,
};
use noble_store_core::nsto_subtype_edges::parse_canonical_refined_type;
use noble_store_core::spec_market::{
    canonical_candidate_signing_message, CandidateAuthProof, ConsumerMeasuredPerf, FrozenSpecId,
    MarketTournamentOutcome, SelectionObjective, TargetIsa, VerifiedReplayEvidence,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    build_npkg_v3_bytes, verify_npkg_v3_and_replay_code_bound, NpkgV3AdmissionPolicy, NpkgV3Auth,
    NpkgV3BuildInputs, NpkgV3BuildSymbol, NpkgV3CodeBound, E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::ports::{
    wx_mark_tlb_flushed_with_witness, ExecMemoryError, ExecMemoryPort, ExecRegionId,
    SealedExecRegion, SimulatedWxMemoryPort, WxPageState, E_EXEC_MEM_UNKNOWN_REGION,
};
use noble_verify_core::pqc_lms::{
    ct_root_eq, decode_hex, encode_hex, shake256, LmsPublicKey, LmsSignature, LMOTS_P,
    LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract,
};
use noble_verify_core::{BaseEnvCheckpoint, ByteListLayout, DeltaCodeBinding, KernelCheckLimits};
use serde::Serialize;
use serde_json::Value;

use crate::bao_stream_verify::{encode_bao_stream, BaoEncodedStream};
use crate::superopt_market::{
    ResolvedMarketCandidate, SuperoptCandidateSubmission, SuperoptMarketError,
    SuperoptMarketStore, SuperoptSubmissionReceipt,
};
use noble_ca_fabric::late_binder::HardwareProfile;
use noble_ca_fabric::revocation::{PolicyRevocationPayload, SignedPolicyRevocation};

/// `foundry-run` has no code-bound proofs for the canonical standard kernels: the foundry admits
/// only theorems about a candidate's exact bytes (audit C1/C2), and none exist for them yet.
pub const E_FOUNDRY_NO_CODE_BOUND_PROOFS: &str = "E_FOUNDRY_NO_CODE_BOUND_PROOFS";

/// Hard upper bound on queued untrusted candidates per foundry cycle (zero unbounded growth).
pub const MAX_FOUNDRY_QUEUE_CANDIDATES: usize = 128;

/// Hard upper bound on autonomous optimization rounds per foundry run.
pub const MAX_FOUNDRY_ROUNDS: usize = 32;

/// Hard upper bound on audit log entries retained per foundry cycle.
pub const MAX_FOUNDRY_AUDIT_ENTRIES: usize = 512;

/// Hard upper bound on tracked LMS/HSS signature replay-defense digests.
pub const MAX_FOUNDRY_SEEN_SIGS: usize = 512;

/// Hard upper bound on W^X rollback history entries in [`FoundrySpecHandle`].
pub const MAX_FOUNDRY_ROLLBACK_HISTORY: usize = 16;

/// Hard upper bound on revoked W^X page ranges tracked for anti-reuse checks.
pub const MAX_FOUNDRY_REVOKED_SLOTS: usize = 64;

/// Hard upper bound on a single executable text payload in [`FoundrySpecHandle`].
pub const MAX_FOUNDRY_EXEC_CODE_BYTES: usize = 256 * 1024;

/// Hard upper bound on a single standard dossier JSON file (1 MiB).
pub const MAX_FOUNDRY_DOSSIER_BYTES: u64 = 1024 * 1024;

/// Required 100.00% mutation-kill rate in basis points (`10_000 == 100%`).
pub const REQUIRED_FOUNDRY_MUTATION_KILL_RATE_BPS: u16 = 10_000;

/// Default 4 KiB-aligned virtual base address for W^X hot-swap slots.
pub const DEFAULT_FOUNDRY_WX_BASE_VADDR: u64 = 0x2000_0000;

/// Default total executable memory cap for [`RevocableInMemoryExecPort`] (16 MiB).
pub const DEFAULT_FOUNDRY_WX_MEMORY_CAP: usize = 16 * 1024 * 1024;

/// Canonical relative path to the mechanized Lean 4.35 standards library.
pub const FOUNDRY_STANDARDS_LIB_REL: &str = "verification/gpu-lower/proofs/NobleStandardsSpecLib.lean";

/// Canonical relative directory holding the 11 RFC/FIPS/SP-800 standard dossiers.
pub const FOUNDRY_STANDARDS_DIR_REL: &str = "tools/noble-spec-dossier/standards";

/// Domain separator for [`FrozenFoundrySpec`] commitment hashes.
pub const DOMAIN_FOUNDRY_FROZEN_SPEC: &str = "noble-foundry-frozen-spec/v1";

/// Domain separator for [`FoundryCycleAuditLog`] hash-chain entries.
pub const DOMAIN_FOUNDRY_AUDIT_ENTRY: &str = "noble-foundry-audit-entry/v1";

/// Domain separator for LMS/HSS signature replay-defense digests.
pub const DOMAIN_FOUNDRY_SIG_SEEN: &str = "noble-foundry-sig-seen/v1";

/// Schema tag emitted by [`FoundryCycleAuditLog`].
pub const FOUNDRY_AUDIT_LOG_SCHEMA: &str = "noble-foundry-cycle-audit-log/v1";

/// Fail-closed error codes emitted by `foundry_daemon`.
pub const E_FOUNDRY_MUTANT_SURVIVED: &str = "E_SPEC_MUTANT_SURVIVED";
pub const E_FOUNDRY_SPEC_INVALID: &str = "E_FOUNDRY_SPEC_INVALID";
pub const E_FOUNDRY_QUEUE_FULL: &str = "E_FOUNDRY_QUEUE_FULL";
pub const E_FOUNDRY_ROUND_CAP_EXCEEDED: &str = "E_FOUNDRY_ROUND_CAP_EXCEEDED";
pub const E_FOUNDRY_SIGNATURE_REPLAY: &str = "E_FOUNDRY_SIGNATURE_REPLAY";
pub const E_FOUNDRY_AUDIT_FULL: &str = "E_FOUNDRY_AUDIT_FULL";
pub const E_FOUNDRY_AUDIT_CHAIN_TAMPERED: &str = "E_FOUNDRY_AUDIT_CHAIN_TAMPERED";
pub const E_FOUNDRY_HOTSWAP_FAILED: &str = "E_FOUNDRY_HOTSWAP_FAILED";
pub const E_FOUNDRY_ROLLBACK_EMPTY: &str = "E_FOUNDRY_ROLLBACK_EMPTY";
pub const E_FOUNDRY_NOT_BOUND: &str = "E_FOUNDRY_NOT_BOUND";
pub const E_FOUNDRY_IO_REJECTED: &str = "E_FOUNDRY_IO_REJECTED";
pub const E_EXEC_MEM_ALREADY_REVOKED: &str = "E_EXEC_MEM_ALREADY_REVOKED";
pub const E_EXEC_MEM_NOT_SEALED: &str = "E_EXEC_MEM_NOT_SEALED";
pub const E_EXEC_MEM_SEAL_MISMATCH: &str = "E_EXEC_MEM_SEAL_MISMATCH";

const FORBIDDEN_LEAN_TOKENS: &[&str] = &[
    "axiom",
    "sorry",
    "admit",
    "native_decide",
    "bv_decide",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.ofReduceNat",
    "Lean.trustCompiler",
    "unsafe",
    "implemented_by",
    "extern",
];

/// Closed machine-readable error kind for [`FoundryDaemon`] and [`FoundrySpecHandle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoundryDaemonErrorKind {
    MutantSurvived,
    SpecInvalid,
    QueueFull,
    RoundCapExceeded,
    SignatureReplay,
    AuditFull,
    AuditChainTampered,
    HotSwapFailed,
    RollbackEmpty,
    NotBound,
    IoRejected,
}

impl FoundryDaemonErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::MutantSurvived => E_FOUNDRY_MUTANT_SURVIVED,
            Self::SpecInvalid => E_FOUNDRY_SPEC_INVALID,
            Self::QueueFull => E_FOUNDRY_QUEUE_FULL,
            Self::RoundCapExceeded => E_FOUNDRY_ROUND_CAP_EXCEEDED,
            Self::SignatureReplay => E_FOUNDRY_SIGNATURE_REPLAY,
            Self::AuditFull => E_FOUNDRY_AUDIT_FULL,
            Self::AuditChainTampered => E_FOUNDRY_AUDIT_CHAIN_TAMPERED,
            Self::HotSwapFailed => E_FOUNDRY_HOTSWAP_FAILED,
            Self::RollbackEmpty => E_FOUNDRY_ROLLBACK_EMPTY,
            Self::NotBound => E_FOUNDRY_NOT_BOUND,
            Self::IoRejected => E_FOUNDRY_IO_REJECTED,
        }
    }
}

/// Fail-closed structured error returned by the autonomous foundry engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoundryDaemonError {
    pub kind: FoundryDaemonErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl FoundryDaemonError {
    pub fn new(kind: FoundryDaemonErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for FoundryDaemonError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for FoundryDaemonError {}

/// Lifecycle state tracked by [`RevocableInMemoryExecPort`] for W^X RX regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RevocableRxState {
    RwNx,
    RxClean,
    GuardUnmapped,
}

/// Hardware/simulator RX revocation extension port for [`ExecMemoryPort`].
///
/// Guarantees that replaced and failed-commit RX regions transition atomically
/// (`RxClean -> GuardUnmapped`) so at most ONE live `RxClean` region exists per handle.
pub trait RevocableExecMemoryPort: ExecMemoryPort {
    /// Permanently revoke / unmap a sealed `RxClean` region (`RxClean -> GuardUnmapped`).
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError>;

    /// Number of currently live, unrevoked `RxClean` executable regions.
    fn active_rx_region_count(&self) -> usize;

    /// Total number of permanently revoked (`GuardUnmapped`) regions.
    fn revoked_rx_region_count(&self) -> usize;
}

/// Safe revocable W^X executable memory port wrapping [`SimulatedWxMemoryPort`] with
/// explicit `RwNx -> RxClean -> GuardUnmapped` state transitions and zero RX leaks.
#[derive(Debug)]
pub struct RevocableInMemoryExecPort {
    inner: SimulatedWxMemoryPort,
    states: BTreeMap<ExecRegionId, RevocableRxState>,
    active_rx_regions: BTreeMap<ExecRegionId, SealedExecRegion>,
    revoked_regions: BTreeMap<ExecRegionId, SealedExecRegion>,
    active_rx_bytes: usize,
}

impl RevocableInMemoryExecPort {
    pub const fn new(max_total_bytes: usize) -> Self {
        Self {
            inner: SimulatedWxMemoryPort::new(max_total_bytes),
            states: BTreeMap::new(),
            active_rx_regions: BTreeMap::new(),
            revoked_regions: BTreeMap::new(),
            active_rx_bytes: 0,
        }
    }

    pub const fn active_rx_bytes(&self) -> usize {
        self.active_rx_bytes
    }

    pub fn revocable_state(&self, region: ExecRegionId) -> Option<RevocableRxState> {
        self.states.get(&region).copied()
    }

    pub fn read_sealed_bytes(&self, region: ExecRegionId) -> Result<&[u8], ExecMemoryError> {
        match self.states.get(&region) {
            Some(RevocableRxState::GuardUnmapped) => Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!("region {} was revoked to GuardUnmapped", region.raw()),
            )),
            _ => self.inner.read_sealed_bytes(region),
        }
    }
}

impl ExecMemoryPort for RevocableInMemoryExecPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        let id = self.inner.alloc_rw_pages(byte_len)?;
        self.states.insert(id, RevocableRxState::RwNx);
        Ok(id)
    }

    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError> {
        if matches!(
            self.states.get(&region),
            Some(RevocableRxState::GuardUnmapped)
        ) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!(
                    "write rejected on revoked GuardUnmapped region {}",
                    region.raw()
                ),
            ));
        }
        self.inner.write_code(region, offset, bytes)
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        if matches!(
            self.states.get(&region),
            Some(RevocableRxState::GuardUnmapped)
        ) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!(
                    "seal rejected on revoked GuardUnmapped region {}",
                    region.raw()
                ),
            ));
        }
        let sealed = self.inner.seal_rx_and_flush(region)?;
        self.states.insert(region, RevocableRxState::RxClean);
        self.active_rx_regions.insert(region, sealed);
        self.active_rx_bytes = self
            .active_rx_bytes
            .saturating_add(sealed.page_aligned_len());
        Ok(sealed)
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        if matches!(
            self.states.get(&region),
            Some(RevocableRxState::GuardUnmapped)
        ) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!("region {} is GuardUnmapped (revoked)", region.raw()),
            ));
        }
        self.inner.region_state(region)
    }
}

impl RevocableExecMemoryPort for RevocableInMemoryExecPort {
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError> {
        let id = region.region_id();
        match self.states.get(&id).copied() {
            Some(RevocableRxState::RxClean) => {
                let recorded = self.active_rx_regions.get(&id).copied().ok_or_else(|| {
                    ExecMemoryError::new(
                        E_EXEC_MEM_UNKNOWN_REGION,
                        format!("active RX table missing region {}", id.raw()),
                    )
                })?;
                if recorded != region {
                    return Err(ExecMemoryError::new(
                        E_EXEC_MEM_SEAL_MISMATCH,
                        format!("revoke_rx_region witness mismatch for region {}", id.raw()),
                    ));
                }
                let _removed = self.active_rx_regions.remove(&id);
                self.states.insert(id, RevocableRxState::GuardUnmapped);
                self.revoked_regions.insert(id, region);
                self.active_rx_bytes = self
                    .active_rx_bytes
                    .saturating_sub(region.page_aligned_len());
                Ok(())
            }
            Some(RevocableRxState::GuardUnmapped) => Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_REVOKED,
                format!("region {} is already revoked (GuardUnmapped)", id.raw()),
            )),
            Some(RevocableRxState::RwNx) => Err(ExecMemoryError::new(
                E_EXEC_MEM_NOT_SEALED,
                format!("cannot revoke unsealed RwNx region {}", id.raw()),
            )),
            None => Err(ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown executable region id {}", id.raw()),
            )),
        }
    }

    fn active_rx_region_count(&self) -> usize {
        self.active_rx_regions.len()
    }

    fn revoked_rx_region_count(&self) -> usize {
        self.revoked_regions.len()
    }
}

/// Sealed, immutable frozen foundry specification record ingested by [`FoundryDaemon`].
///
/// Intentionally has PRIVATE fields, ZERO `Deserialize`, and ZERO `Default` so untrusted
/// candidates or wire inputs cannot forge or mutate a frozen spec or drop `expected_statements`.
#[derive(Clone, Debug)]
pub struct FrozenFoundrySpec {
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    standard_id: String,
    lean_module: String,
    lean_theorem_name: String,
    standard_spec_theorem_blake3: [u8; 32],
    standards_lib_blake3: [u8; 32],
    mutation_kill_rate_bps: u16,
    max_stack_bytes: u64,
    target_isa: TargetIsa,
    objective: SelectionObjective,
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    frozen_spec_digest: [u8; 32],
    _sealed: (),
}

/// Construction parameters for [`FrozenFoundrySpec::from_verified_parts`].
pub struct FrozenFoundrySpecParams {
    pub spec_id: FrozenSpecId,
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub standard_id: String,
    pub lean_module: String,
    pub lean_theorem_name: String,
    pub standard_spec_theorem_blake3: [u8; 32],
    pub standards_lib_blake3: [u8; 32],
    pub mutation_kill_rate_bps: u16,
    pub max_stack_bytes: u64,
    pub target_isa: TargetIsa,
    pub objective: SelectionObjective,
    pub expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    /// Consumer code binding per `expected_statements` key (audit C1/C2).
    pub symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
}

fn parse_nonzero_hex32(raw: &str, label: &str) -> Result<[u8; 32], FoundryDaemonError> {
    if raw.len() != 64 || !raw.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("{label} must be 64 lowercase hex chars"),
        ));
    }
    let decoded = decode_hex(raw).map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("invalid hex for {label}: {e}"),
        )
    })?;
    if decoded.len() != 32 {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("{label} must decode to 32 bytes"),
        ));
    }
    let mut out = [0u8; 32];
    out.copy_from_slice(&decoded);
    if out == [0u8; 32] {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("{label} cannot be all-zero"),
        ));
    }
    Ok(out)
}

fn read_regular_text_bounded(path: &Path, cap_bytes: u64) -> Result<String, FoundryDaemonError> {
    let lmeta = fs::symlink_metadata(path).map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::IoRejected,
            format!("stat `{}`: {e}", path.display()),
        )
    })?;
    if lmeta.file_type().is_symlink() || !lmeta.file_type().is_file() {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::IoRejected,
            format!("refusing non-regular or symlink path `{}`", path.display()),
        ));
    }
    if lmeta.len() > cap_bytes {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::IoRejected,
            format!(
                "file `{}` size {} exceeds hard cap {cap_bytes}",
                path.display(),
                lmeta.len()
            ),
        ));
    }
    let raw = fs::read_to_string(path).map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::IoRejected,
            format!("read `{}`: {e}", path.display()),
        )
    })?;
    if (raw.len() as u64) > cap_bytes {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::IoRejected,
            format!(
                "file `{}` read size {} exceeds hard cap {cap_bytes}",
                path.display(),
                raw.len()
            ),
        ));
    }
    Ok(raw)
}

fn is_lean_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'.'
}

fn strip_lean_comments_simple(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        out.push(bytes[i] as char);
        i += 1;
    }
    out
}

fn find_forbidden_lean_token(src: &str) -> Option<&'static str> {
    let stripped = strip_lean_comments_simple(src);
    let bytes = stripped.as_bytes();
    for &tok in FORBIDDEN_LEAN_TOKENS {
        let tbytes = tok.as_bytes();
        let mut start = 0usize;
        while let Some(pos) = stripped[start..].find(tok) {
            let abs = start + pos;
            let left_ok = abs == 0 || !is_lean_word_byte(bytes[abs - 1]);
            let right_idx = abs + tbytes.len();
            let right_ok = right_idx == bytes.len() || !is_lean_word_byte(bytes[right_idx]);
            if left_ok && right_ok {
                return Some(tok);
            }
            start = abs + 1;
        }
    }
    None
}

impl FrozenFoundrySpec {
    /// Validate and construct a sealed [`FrozenFoundrySpec`] from verified components.
    pub fn from_verified_parts(
        params: FrozenFoundrySpecParams,
    ) -> Result<Self, FoundryDaemonError> {
        let FrozenFoundrySpecParams {
            spec_id,
            contract_id,
            abi_id,
            standard_id,
            lean_module,
            lean_theorem_name,
            standard_spec_theorem_blake3,
            standards_lib_blake3,
            mutation_kill_rate_bps,
            max_stack_bytes,
            target_isa,
            objective,
            expected_statements,
            symbol_bindings,
        } = params;

        if mutation_kill_rate_bps != REQUIRED_FOUNDRY_MUTATION_KILL_RATE_BPS {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::MutantSurvived,
                format!(
                    "mutation_kill_rate_bps ({mutation_kill_rate_bps}) != required {REQUIRED_FOUNDRY_MUTATION_KILL_RATE_BPS}"
                ),
            ));
        }
        if *spec_id.as_bytes() == [0u8; 32]
            || contract_id == [0u8; 32]
            || abi_id == [0u8; 32]
            || standard_spec_theorem_blake3 == [0u8; 32]
            || standards_lib_blake3 == [0u8; 32]
        {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                "frozen foundry spec digests must all be non-zero 32-byte BLAKE3 hashes",
            ));
        }
        if standard_id.trim().is_empty()
            || lean_module.trim().is_empty()
            || lean_theorem_name.trim().is_empty()
        {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                "standard_id, lean_module, and lean_theorem_name must be non-empty",
            ));
        }
        if max_stack_bytes == 0 {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                "max_stack_bytes must be > 0",
            ));
        }
        if expected_statements.is_empty() {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                "consumer-owned expected_statements map must be non-empty",
            ));
        }
        if expected_statements.keys().ne(symbol_bindings.keys()) {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                "consumer symbol_bindings must cover exactly the expected_statements keys",
            ));
        }

        let mut h = blake3::Hasher::new();
        h.update(DOMAIN_FOUNDRY_FROZEN_SPEC.as_bytes());
        h.update(&[0u8]);
        h.update(spec_id.as_bytes());
        h.update(&contract_id);
        h.update(&abi_id);
        h.update(standard_id.as_bytes());
        h.update(&[0u8]);
        h.update(lean_module.as_bytes());
        h.update(&[0u8]);
        h.update(lean_theorem_name.as_bytes());
        h.update(&[0u8]);
        h.update(&standard_spec_theorem_blake3);
        h.update(&standards_lib_blake3);
        h.update(&mutation_kill_rate_bps.to_le_bytes());
        h.update(&max_stack_bytes.to_le_bytes());
        h.update(&[target_isa.wire_byte()]);
        h.update(objective.as_str().as_bytes());
        for ((isa, symbol), binding) in &symbol_bindings {
            let DeltaCodeBinding {
                code_def,
                code_layout,
                meaning_closure_blake3,
            } = binding;
            h.update(&[0u8]);
            h.update(isa.as_bytes());
            h.update(&[0u8]);
            h.update(symbol.as_bytes());
            h.update(&[0u8]);
            h.update(code_def.as_bytes());
            h.update(&[match code_layout {
                ByteListLayout::FlatU8 => 0u8,
                ByteListLayout::ChunkedListU8 => 1u8,
            }]);
            h.update(meaning_closure_blake3);
        }
        let frozen_spec_digest = *h.finalize().as_bytes();

        Ok(Self {
            spec_id,
            contract_id,
            abi_id,
            standard_id,
            lean_module,
            lean_theorem_name,
            standard_spec_theorem_blake3,
            standards_lib_blake3,
            mutation_kill_rate_bps,
            max_stack_bytes,
            target_isa,
            objective,
            expected_statements,
            symbol_bindings,
            frozen_spec_digest,
            _sealed: (),
        })
    }

    /// Single-read fail-closed loader ingesting a canonical RFC/FIPS/SP-800 standard dossier
    /// JSON file (`tools/noble-spec-dossier/standards/*.standard.json`) and verifying its
    /// frozen flag, Verus mutation-kill gate (`10_000 bps`), theorem binding, and on-disk
    /// `NobleStandardsSpecLib.lean` hygiene.
    pub fn load_from_standard_dossier_file(
        dossier_path: &Path,
        repo_root: &Path,
        target_isa: TargetIsa,
        objective: SelectionObjective,
        expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
        symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    ) -> Result<Self, FoundryDaemonError> {
        let raw = read_regular_text_bounded(dossier_path, MAX_FOUNDRY_DOSSIER_BYTES)?;
        let root: Value = serde_json::from_str(&raw).map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                format!("parse standard dossier `{}`: {e}", dossier_path.display()),
            )
        })?;
        let inner = root
            .get("dossier")
            .and_then(Value::as_object)
            .or_else(|| root.as_object())
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "standard dossier root must be a JSON object",
                )
            })?;

        if inner.get("frozen").and_then(Value::as_bool) != Some(true) {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                "standard dossier is not frozen (`frozen != true`)",
            ));
        }
        if inner.get("release_profile").and_then(Value::as_bool) != Some(true) {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                "standard dossier missing `release_profile: true`",
            ));
        }

        // Verus-verified 100% mutation-kill gate
        let summary = inner
            .get("mutation_kill_summary")
            .and_then(Value::as_object)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::MutantSurvived,
                    "dossier missing `mutation_kill_summary`",
                )
            })?;
        let total = summary
            .get("total_mutants")
            .and_then(Value::as_u64)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::MutantSurvived,
                    "missing `total_mutants`",
                )
            })?;
        let killed = summary
            .get("killed_count")
            .and_then(Value::as_u64)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::MutantSurvived,
                    "missing `killed_count`",
                )
            })?;
        let survived = summary
            .get("survived_count")
            .and_then(Value::as_u64)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::MutantSurvived,
                    "missing `survived_count`",
                )
            })?;
        let results_arr = summary
            .get("results")
            .and_then(Value::as_array)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::MutantSurvived,
                    "missing `mutation_kill_summary.results`",
                )
            })?;
        let mut killed_flags = Vec::with_capacity(results_arr.len());
        for entry in results_arr {
            let k = entry.get("killed").and_then(Value::as_bool).ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::MutantSurvived,
                    "mutant result missing boolean `killed`",
                )
            })?;
            killed_flags.push(k);
        }
        check_mutation_kill_gate(total, killed, survived, &killed_flags).map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::MutantSurvived,
                format!("Verus mutation-kill gate failed: {e:?}"),
            )
        })?;
        let mutation_kill_rate_bps = ((u128::from(killed) * 10_000u128) / u128::from(total)) as u16;

        let identity = inner
            .get("identity")
            .and_then(Value::as_object)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "dossier missing `identity`",
                )
            })?;
        let spec_id_hex = identity
            .get("spec_id")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "dossier missing `identity.spec_id`",
                )
            })?;
        let contract_id_hex = identity
            .get("contract_id")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "dossier missing `identity.contract_id`",
                )
            })?;
        let first_abi = identity
            .get("abi_ids")
            .and_then(Value::as_array)
            .and_then(|arr| arr.first())
            .and_then(Value::as_object)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "dossier missing `identity.abi_ids[0]`",
                )
            })?;
        let abi_id_hex = first_abi
            .get("abi_id")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "dossier missing `identity.abi_ids[0].abi_id`",
                )
            })?;
        let max_stack_bytes = first_abi
            .get("max_stack_bytes")
            .and_then(Value::as_u64)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "dossier missing `identity.abi_ids[0].max_stack_bytes`",
                )
            })?;

        let binding = inner
            .get("standard_spec_binding")
            .and_then(Value::as_object)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "dossier missing `standard_spec_binding`",
                )
            })?;
        let standard_id = binding
            .get("standard_id")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "missing `standard_spec_binding.standard_id`",
                )
            })?
            .to_string();
        let lean_module = binding
            .get("standards_lib_module")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "missing `standard_spec_binding.standards_lib_module`",
                )
            })?
            .to_string();
        if lean_module != FOUNDRY_STANDARDS_LIB_REL {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                format!(
                    "standards_lib_module `{lean_module}` != `{FOUNDRY_STANDARDS_LIB_REL}`"
                ),
            ));
        }
        let lean_theorem_name = binding
            .get("standard_spec_theorem")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "missing `standard_spec_binding.standard_spec_theorem`",
                )
            })?
            .to_string();
        let thm_b3_hex = binding
            .get("standard_spec_theorem_blake3")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "missing `standard_spec_binding.standard_spec_theorem_blake3`",
                )
            })?;
        let lib_b3_hex = binding
            .get("standards_lib_blake3")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::SpecInvalid,
                    "missing `standard_spec_binding.standards_lib_blake3`",
                )
            })?;

        // Cross-check on-disk `NobleStandardsSpecLib.lean` exists, is clean of forbidden tokens,
        // and defines the bound correspondence theorem!
        let lib_path = repo_root.join(FOUNDRY_STANDARDS_LIB_REL);
        let lib_src = read_regular_text_bounded(&lib_path, 4 * 1024 * 1024)?;
        if let Some(bad_tok) = find_forbidden_lean_token(&lib_src) {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                format!("`{FOUNDRY_STANDARDS_LIB_REL}` contains forbidden token `{bad_tok}`"),
            ));
        }
        let short_thm = lean_theorem_name
            .rsplit('.')
            .next()
            .unwrap_or(&lean_theorem_name);
        let expected_decl = format!("theorem {short_thm}");
        if !lib_src.contains(&expected_decl) {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                format!(
                    "`{FOUNDRY_STANDARDS_LIB_REL}` missing bound correspondence theorem `{expected_decl}`"
                ),
            ));
        }

        let spec_id = FrozenSpecId::from_bytes(parse_nonzero_hex32(spec_id_hex, "spec_id")?);
        let contract_id = parse_nonzero_hex32(contract_id_hex, "contract_id")?;
        let abi_id = parse_nonzero_hex32(abi_id_hex, "abi_id")?;
        let standard_spec_theorem_blake3 =
            parse_nonzero_hex32(thm_b3_hex, "standard_spec_theorem_blake3")?;
        let standards_lib_blake3 = parse_nonzero_hex32(lib_b3_hex, "standards_lib_blake3")?;

        Self::from_verified_parts(FrozenFoundrySpecParams {
            spec_id,
            contract_id,
            abi_id,
            standard_id,
            lean_module,
            lean_theorem_name,
            standard_spec_theorem_blake3,
            standards_lib_blake3,
            mutation_kill_rate_bps,
            max_stack_bytes,
            target_isa,
            objective,
            expected_statements,
            symbol_bindings,
        })
    }

    pub const fn spec_id(&self) -> FrozenSpecId {
        self.spec_id
    }

    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }

    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }

    pub fn standard_id(&self) -> &str {
        &self.standard_id
    }

    pub fn lean_module(&self) -> &str {
        &self.lean_module
    }

    pub fn lean_theorem_name(&self) -> &str {
        &self.lean_theorem_name
    }

    pub const fn standard_spec_theorem_blake3(&self) -> &[u8; 32] {
        &self.standard_spec_theorem_blake3
    }

    pub const fn standards_lib_blake3(&self) -> &[u8; 32] {
        &self.standards_lib_blake3
    }

    pub const fn mutation_kill_rate_bps(&self) -> u16 {
        self.mutation_kill_rate_bps
    }

    pub const fn max_stack_bytes(&self) -> u64 {
        self.max_stack_bytes
    }

    pub const fn target_isa(&self) -> TargetIsa {
        self.target_isa
    }

    pub const fn objective(&self) -> SelectionObjective {
        self.objective
    }

    pub fn expected_statements(&self) -> &BTreeMap<(String, String), OptionBNoStdExprAst> {
        &self.expected_statements
    }

    pub fn symbol_bindings(&self) -> &BTreeMap<(String, String), DeltaCodeBinding> {
        &self.symbol_bindings
    }

    pub const fn frozen_spec_digest(&self) -> &[u8; 32] {
        &self.frozen_spec_digest
    }
}

#[derive(Clone, Debug)]
struct ActiveHandleGeneration {
    logical_generation: u64,
    wx_slot: WxPageSlot,
    sealed_region: SealedExecRegion,
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    /// BLAKE3 of `exec_code_snapshot`, the native-architecture image that is mapped (audit F5).
    exec_image_blake3: [u8; 32],
    cert_blake3: [u8; 32],
    peak_stack_bytes: u32,
    fuel_bound: u64,
    exec_code_snapshot: Vec<u8>,
}

#[derive(Clone, Debug)]
struct RollbackHandleRecord {
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    exec_image_blake3: [u8; 32],
    cert_blake3: [u8; 32],
    peak_stack_bytes: u32,
    fuel_bound: u64,
    exec_code_snapshot: Vec<u8>,
}

/// Generation-preserving live W^X `SpecHandle(FrozenSpecId)` enforcing:
/// - immutable `(FrozenSpecId, contract_id, abi_id)` pin,
/// - Verus-verified `wx_hotswap_core` transitions (`RwNx -> RxClean -> TLB flushed -> Commit`),
/// - immediate revocation of replaced/failed RX regions via [`RevocableExecMemoryPort`]
///   (`active_rx_region_count == 1`, zero RX leaks),
/// - strictly monotonic `logical_generation` (`1 -> 2 -> 3 ...`) even across rollbacks,
/// - non-reuse of any revoked 4 KiB virtual address range.
#[derive(Clone, Debug)]
pub struct FoundrySpecHandle {
    spec_id: FrozenSpecId,
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    active: ActiveHandleGeneration,
    rollback_stack: Vec<RollbackHandleRecord>,
    revoked_slots: Vec<WxPageSlot>,
    next_vaddr: u64,
    swaps_completed: u64,
}

fn required_pages_4k(code_len: usize) -> Result<u64, FoundryDaemonError> {
    if code_len == 0 || code_len > MAX_FOUNDRY_EXEC_CODE_BYTES {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            format!("executable code length {code_len} out of bounds (1..={MAX_FOUNDRY_EXEC_CODE_BYTES})"),
        ));
    }
    let len_u64 = code_len as u64;
    let pages = len_u64
        .saturating_sub(1)
        .checked_div(WX_PAGE_SIZE_4K)
        .and_then(|q| q.checked_add(1))
        .ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "4 KiB page count overflow",
            )
        })?;
    if pages > WX_MAX_PAGES {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            "page count exceeds WX_MAX_PAGES",
        ));
    }
    Ok(pages)
}

fn ranges_overlap(a_start: u64, a_pages: u64, b_start: u64, b_pages: u64) -> Option<bool> {
    let a_bytes = a_pages.checked_mul(WX_PAGE_SIZE_4K)?;
    let b_bytes = b_pages.checked_mul(WX_PAGE_SIZE_4K)?;
    let a_end = a_start.checked_add(a_bytes)?;
    let b_end = b_start.checked_add(b_bytes)?;
    Some(a_start < b_end && b_start < a_end)
}

/// Bytes to map executable for a code-bound winner: this host's exec image of the package, with
/// other architectures' code replaced by trap filler (audit F5), plus whether the package's
/// `exec_text` still hashes to the digest replay verified (anti-TOCTOU).
fn native_exec_image(
    code_bound: &NpkgV3CodeBound<'_>,
) -> Result<(Vec<u8>, bool), FoundryDaemonError> {
    let structure = code_bound.view().structure();
    let source_ok = ct_root_eq(
        blake3::hash(structure.exec_text_slice()).as_bytes(),
        structure.exec_text_blake3(),
    );
    let image = structure.native_exec_image().map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            format!("{}: {}", e.code, e.message),
        )
    })?;
    Ok((image.into_owned(), source_ok))
}

/// Records the TLB flush of `rx_slot` against the I-cache witness of `sealed` (audit F4),
/// revoking `sealed` if the witness does not cover exactly the expected bytes.
fn flush_with_seal_witness<M: RevocableExecMemoryPort>(
    mem: &mut M,
    rx_slot: WxPageSlot,
    sealed: SealedExecRegion,
    expected_image_blake3: &[u8; 32],
    context: &str,
) -> Result<WxPageSlot, FoundryDaemonError> {
    let flushed = wx_mark_tlb_flushed_with_witness(
        rx_slot,
        sealed.icache_flush_witness(),
        expected_image_blake3,
    )
    .and_then(|slot| wx_can_execute(slot).map(|()| slot));
    flushed.map_err(|e| {
        let _cleanup = mem.revoke_rx_region(sealed);
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            format!("{context} witnessed TLB flush failed: {e:?}"),
        )
    })
}

fn seal_verified_code_rx<M: RevocableExecMemoryPort>(
    mem: &mut M,
    exec_code: &[u8],
    expected_exec_blake3: &[u8; 32],
) -> Result<SealedExecRegion, FoundryDaemonError> {
    let region = mem.alloc_rw_pages(exec_code.len()).map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            format!("alloc_rw_pages failed: {e}"),
        )
    })?;
    mem.write_code(region, 0, exec_code).map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            format!("write_code failed: {e}"),
        )
    })?;
    let sealed = mem.seal_rx_and_flush(region).map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            format!("seal_rx_and_flush failed: {e}"),
        )
    })?;
    if !ct_root_eq(&sealed.code_blake3(), expected_exec_blake3) {
        let _cleanup = mem.revoke_rx_region(sealed);
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            "sealed RX region BLAKE3 diverged from the verified native exec image",
        ));
    }
    Ok(sealed)
}

/// Verified winner parameters passed into [`FoundrySpecHandle::bind_initial`] and
/// [`FoundrySpecHandle::hotswap_verified_winner`]. The code they seal RX is taken from
/// `code_bound`, which only `verify_npkg_v3_and_replay_code_bound` mints, so raw bytes cannot be
/// installed (xtask gate 17 keeps this field):
///
/// ```compile_fail,E0308
/// # use noble_iroh_store::foundry_daemon::HandleInstallPayload;
/// # fn install_raw(payload: HandleInstallPayload<'_>) {
/// let raw: &[u8] = &[0xc3];
/// // Raw bytes are not a code-bound replay: E0308 (mismatched types).
/// let _ = HandleInstallPayload { code_bound: raw, ..payload };
/// # }
/// ```
pub struct HandleInstallPayload<'a> {
    pub spec_id: FrozenSpecId,
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    /// Code-bound replay of the winner; its native-architecture exec image is what gets sealed
    /// RX.
    pub code_bound: &'a NpkgV3CodeBound<'a>,
    pub artifact_blake3: [u8; 32],
    pub cert_blake3: [u8; 32],
    pub peak_stack_bytes: u32,
    pub fuel_bound: u64,
}

impl FoundrySpecHandle {
    pub fn bind_initial<M: RevocableExecMemoryPort>(
        mem: &mut M,
        payload: HandleInstallPayload<'_>,
    ) -> Result<Self, FoundryDaemonError> {
        let HandleInstallPayload {
            spec_id,
            contract_id,
            abi_id,
            code_bound,
            artifact_blake3,
            cert_blake3,
            peak_stack_bytes,
            fuel_bound,
        } = payload;
        let exec_text_blake3 = *code_bound.view().structure().exec_text_blake3();
        let (exec_code, hash_ok) = native_exec_image(code_bound)?;
        let exec_image_blake3 = *blake3::hash(&exec_code).as_bytes();

        let num_pages = required_pages_4k(exec_code.len())?;
        let base_vaddr = DEFAULT_FOUNDRY_WX_BASE_VADDR;
        let staged_slot = wx_begin_stage(base_vaddr, num_pages, exec_code.len() as u64, 1)
            .map_err(|e| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::HotSwapFailed,
                    format!("wx_begin_stage failed: {e:?}"),
                )
            })?;
        let rx_slot = wx_seal_rx_after_verify(staged_slot, true, hash_ok).map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("wx_seal_rx_after_verify failed: {e:?}"),
            )
        })?;

        let mapped_bytes = num_pages.checked_mul(WX_PAGE_SIZE_4K).ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "mapped_bytes overflow",
            )
        })?;
        let next_vaddr = base_vaddr.checked_add(mapped_bytes).ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "next_vaddr overflow",
            )
        })?;

        // Port seal (RX + I-cache barrier) first; the slot is marked flushed only against
        // that seal's witness (audit F4).
        let sealed_region = seal_verified_code_rx(mem, &exec_code, &exec_image_blake3)?;
        let flushed_slot =
            flush_with_seal_witness(mem, rx_slot, sealed_region, &exec_image_blake3, "initial")?;

        Ok(Self {
            spec_id,
            contract_id,
            abi_id,
            active: ActiveHandleGeneration {
                logical_generation: 1,
                wx_slot: flushed_slot,
                sealed_region,
                artifact_blake3,
                exec_text_blake3,
                exec_image_blake3,
                cert_blake3,
                peak_stack_bytes,
                fuel_bound,
                exec_code_snapshot: exec_code,
            },
            rollback_stack: Vec::new(),
            revoked_slots: Vec::new(),
            next_vaddr,
            swaps_completed: 0,
        })
    }

    pub const fn spec_id(&self) -> FrozenSpecId {
        self.spec_id
    }

    pub const fn logical_generation(&self) -> u64 {
        self.active.logical_generation
    }

    pub const fn active_artifact_blake3(&self) -> &[u8; 32] {
        &self.active.artifact_blake3
    }

    pub const fn active_cert_blake3(&self) -> &[u8; 32] {
        &self.active.cert_blake3
    }

    pub const fn active_region(&self) -> SealedExecRegion {
        self.active.sealed_region
    }

    pub const fn swaps_completed(&self) -> u64 {
        self.swaps_completed
    }

    pub fn rollback_depth(&self) -> usize {
        self.rollback_stack.len()
    }

    /// Execute the active W^X-sealed code view after checking Verus `wx_can_execute`.
    pub fn verify_executable(&self) -> Result<[u8; 32], FoundryDaemonError> {
        wx_can_execute(self.active.wx_slot).map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("active W^X slot not executable: {e:?}"),
            )
        })?;
        Ok(self.active.exec_text_blake3)
    }

    fn ensure_vaddr_disjoint(&self, base_vaddr: u64, num_pages: u64) -> Result<(), FoundryDaemonError> {
        if ranges_overlap(
            base_vaddr,
            num_pages,
            self.active.wx_slot.base_vaddr(),
            self.active.wx_slot.num_pages(),
        ) != Some(false)
        {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "staged W^X vaddr overlaps active slot",
            ));
        }
        for rev in &self.revoked_slots {
            if ranges_overlap(base_vaddr, num_pages, rev.base_vaddr(), rev.num_pages()) != Some(false) {
                return Err(FoundryDaemonError::new(
                    FoundryDaemonErrorKind::HotSwapFailed,
                    "staged W^X vaddr overlaps previously revoked slot",
                ));
            }
        }
        Ok(())
    }

    /// Atomically W^X hot-swap to a promoted verified candidate and immediately revoke the
    /// replaced RX region via [`RevocableExecMemoryPort`].
    pub fn hotswap_verified_winner<M: RevocableExecMemoryPort>(
        &mut self,
        mem: &mut M,
        payload: HandleInstallPayload<'_>,
    ) -> Result<u64, FoundryDaemonError> {
        let HandleInstallPayload {
            spec_id,
            contract_id,
            abi_id,
            code_bound,
            artifact_blake3,
            cert_blake3,
            peak_stack_bytes,
            fuel_bound,
        } = payload;
        let exec_text_blake3 = *code_bound.view().structure().exec_text_blake3();
        let (exec_code, hash_ok) = native_exec_image(code_bound)?;
        let exec_image_blake3 = *blake3::hash(&exec_code).as_bytes();

        if !ct_root_eq(spec_id.as_bytes(), self.spec_id.as_bytes())
            || !ct_root_eq(&contract_id, &self.contract_id)
            || !ct_root_eq(&abi_id, &self.abi_id)
        {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "candidate identity disagrees with pinned FoundrySpecHandle",
            ));
        }
        if peak_stack_bytes > self.active.peak_stack_bytes {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!(
                    "candidate peak_stack_bytes ({peak_stack_bytes}) widened beyond active ({})",
                    self.active.peak_stack_bytes
                ),
            ));
        }
        if fuel_bound > self.active.fuel_bound {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!(
                    "candidate fuel_bound ({fuel_bound}) widened beyond active ({})",
                    self.active.fuel_bound
                ),
            ));
        }
        if self.revoked_slots.len() >= MAX_FOUNDRY_REVOKED_SLOTS {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "revoked W^X slot history reached hard cap",
            ));
        }

        let next_gen = self.active.logical_generation.checked_add(1).ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "logical_generation overflow",
            )
        })?;
        let next_wx_epoch = self.active.wx_slot.generation().checked_add(1).ok_or_else(|| {
            FoundryDaemonError::new(FoundryDaemonErrorKind::HotSwapFailed, "wx_epoch overflow")
        })?;

        let num_pages = required_pages_4k(exec_code.len())?;
        let base_vaddr = self.next_vaddr;
        self.ensure_vaddr_disjoint(base_vaddr, num_pages)?;

        let staged_slot = wx_begin_stage(base_vaddr, num_pages, exec_code.len() as u64, next_wx_epoch)
            .map_err(|e| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::HotSwapFailed,
                    format!("wx_begin_stage failed: {e:?}"),
                )
            })?;
        let rx_slot = wx_seal_rx_after_verify(staged_slot, true, hash_ok).map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("wx_seal_rx_after_verify failed: {e:?}"),
            )
        })?;

        let mapped_bytes = num_pages.checked_mul(WX_PAGE_SIZE_4K).ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "mapped_bytes overflow",
            )
        })?;
        let next_vaddr = base_vaddr.checked_add(mapped_bytes).ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "next_vaddr overflow",
            )
        })?;

        let staged_region = seal_verified_code_rx(mem, &exec_code, &exec_image_blake3)?;
        let flushed_slot =
            flush_with_seal_witness(mem, rx_slot, staged_region, &exec_image_blake3, "hot-swap")?;

        let (active_new_slot, revoked_old_slot) =
            match wx_commit_hotswap(self.active.wx_slot, flushed_slot) {
                Ok(pair) => pair,
                Err(wx_err) => {
                    let _cleanup = mem.revoke_rx_region(staged_region);
                    return Err(FoundryDaemonError::new(
                        FoundryDaemonErrorKind::HotSwapFailed,
                        format!("wx_commit_hotswap failed: {wx_err:?}"),
                    ));
                }
            };

        if let Err(rev_err) = mem.revoke_rx_region(self.active.sealed_region) {
            let _cleanup = mem.revoke_rx_region(staged_region);
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("failed to revoke replaced RX region: {rev_err}"),
            ));
        }

        // Preserve bounded rollback history
        if self.rollback_stack.len() >= MAX_FOUNDRY_ROLLBACK_HISTORY {
            self.rollback_stack.remove(0);
        }
        self.rollback_stack.push(RollbackHandleRecord {
            artifact_blake3: self.active.artifact_blake3,
            exec_text_blake3: self.active.exec_text_blake3,
            exec_image_blake3: self.active.exec_image_blake3,
            cert_blake3: self.active.cert_blake3,
            peak_stack_bytes: self.active.peak_stack_bytes,
            fuel_bound: self.active.fuel_bound,
            exec_code_snapshot: self.active.exec_code_snapshot.clone(),
        });

        self.revoked_slots.push(revoked_old_slot);
        self.next_vaddr = next_vaddr;
        self.swaps_completed = self.swaps_completed.saturating_add(1);
        self.active = ActiveHandleGeneration {
            logical_generation: next_gen,
            wx_slot: active_new_slot,
            sealed_region: staged_region,
            artifact_blake3,
            exec_text_blake3,
            exec_image_blake3,
            cert_blake3,
            peak_stack_bytes,
            fuel_bound,
            exec_code_snapshot: exec_code,
        };
        Ok(next_gen)
    }

    /// Atomically roll back to the previous verified artifact into a fresh disjoint W^X slot
    /// with strictly monotonic `logical_generation` (`g -> g + 1`) and zero RX leaks.
    pub fn rollback<M: RevocableExecMemoryPort>(
        &mut self,
        mem: &mut M,
    ) -> Result<u64, FoundryDaemonError> {
        let prev = self.rollback_stack.pop().ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::RollbackEmpty,
                "cannot rollback FoundrySpecHandle: rollback history is empty",
            )
        })?;
        if self.revoked_slots.len() >= MAX_FOUNDRY_REVOKED_SLOTS {
            self.rollback_stack.push(prev);
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "revoked W^X slot history reached hard cap",
            ));
        }

        let next_gen = self.active.logical_generation.checked_add(1).ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "logical_generation overflow",
            )
        })?;
        let next_wx_epoch = self.active.wx_slot.generation().checked_add(1).ok_or_else(|| {
            FoundryDaemonError::new(FoundryDaemonErrorKind::HotSwapFailed, "wx_epoch overflow")
        })?;

        let num_pages = required_pages_4k(prev.exec_code_snapshot.len())?;
        let base_vaddr = self.next_vaddr;
        self.ensure_vaddr_disjoint(base_vaddr, num_pages)?;

        let staged_slot = wx_begin_stage(
            base_vaddr,
            num_pages,
            prev.exec_code_snapshot.len() as u64,
            next_wx_epoch,
        )
        .map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("rollback wx_begin_stage failed: {e:?}"),
            )
        })?;
        let rehashed = *blake3::hash(&prev.exec_code_snapshot).as_bytes();
        let hash_ok = ct_root_eq(&rehashed, &prev.exec_image_blake3);
        let rx_slot = wx_seal_rx_after_verify(staged_slot, true, hash_ok).map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("rollback wx_seal_rx_after_verify failed: {e:?}"),
            )
        })?;

        let mapped_bytes = num_pages.checked_mul(WX_PAGE_SIZE_4K).ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "rollback mapped_bytes overflow",
            )
        })?;
        let next_vaddr = base_vaddr.checked_add(mapped_bytes).ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                "rollback next_vaddr overflow",
            )
        })?;

        let staged_region =
            seal_verified_code_rx(mem, &prev.exec_code_snapshot, &prev.exec_image_blake3)?;
        let flushed_slot = flush_with_seal_witness(
            mem,
            rx_slot,
            staged_region,
            &prev.exec_image_blake3,
            "rollback",
        )?;

        let (active_new_slot, revoked_old_slot) =
            match wx_commit_hotswap(self.active.wx_slot, flushed_slot) {
                Ok(pair) => pair,
                Err(wx_err) => {
                    let _cleanup = mem.revoke_rx_region(staged_region);
                    return Err(FoundryDaemonError::new(
                        FoundryDaemonErrorKind::HotSwapFailed,
                        format!("rollback wx_commit_hotswap failed: {wx_err:?}"),
                    ));
                }
            };

        if let Err(rev_err) = mem.revoke_rx_region(self.active.sealed_region) {
            let _cleanup = mem.revoke_rx_region(staged_region);
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("rollback failed to revoke replaced RX region: {rev_err}"),
            ));
        }

        self.revoked_slots.push(revoked_old_slot);
        self.next_vaddr = next_vaddr;
        self.swaps_completed = self.swaps_completed.saturating_add(1);
        self.active = ActiveHandleGeneration {
            logical_generation: next_gen,
            wx_slot: active_new_slot,
            sealed_region: staged_region,
            artifact_blake3: prev.artifact_blake3,
            exec_text_blake3: prev.exec_text_blake3,
            exec_image_blake3: prev.exec_image_blake3,
            cert_blake3: prev.cert_blake3,
            peak_stack_bytes: prev.peak_stack_bytes,
            fuel_bound: prev.fuel_bound,
            exec_code_snapshot: prev.exec_code_snapshot,
        };
        Ok(next_gen)
    }
}

/// Closed verdict recorded for every candidate evaluated in [`FoundryCycleAuditLog`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FoundryAuditOutcome {
    InstalledInitial,
    PromotedHotswapped,
    RolledBack,
    Rejected,
}

impl FoundryAuditOutcome {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::InstalledInitial => "installed_initial",
            Self::PromotedHotswapped => "promoted_hotswapped",
            Self::RolledBack => "rolled_back",
            Self::Rejected => "rejected",
        }
    }
}

/// Single BLAKE3 hash-chained ledger entry in [`FoundryCycleAuditLog`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FoundryAuditEntry {
    pub seq: u64,
    pub round: u32,
    pub candidate_label: String,
    pub outcome: FoundryAuditOutcome,
    pub error_code: Option<String>,
    pub spec_id_hex: String,
    pub artifact_blake3_hex: Option<String>,
    pub bao_root_hex: String,
    pub logical_generation: u64,
    pub active_rx_region_count: usize,
    pub revoked_rx_region_count: usize,
    pub packets_processed: usize,
    pub replay_latency_us: u64,
    pub prev_entry_blake3_hex: String,
    pub entry_blake3_hex: String,
}

fn compute_audit_entry_hash(
    prev_blake3: &[u8; 32],
    seq: u64,
    round: u32,
    candidate_label: &str,
    outcome: FoundryAuditOutcome,
    error_code: Option<&str>,
    spec_id_hex: &str,
    artifact_blake3_hex: Option<&str>,
    bao_root_hex: &str,
    logical_generation: u64,
    active_rx_region_count: usize,
    revoked_rx_region_count: usize,
    packets_processed: usize,
    replay_latency_us: u64,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DOMAIN_FOUNDRY_AUDIT_ENTRY.as_bytes());
    h.update(&[0u8]);
    h.update(prev_blake3);
    h.update(&seq.to_le_bytes());
    h.update(&round.to_le_bytes());
    h.update(candidate_label.as_bytes());
    h.update(&[0u8]);
    h.update(outcome.as_str().as_bytes());
    h.update(&[0u8]);
    if let Some(code) = error_code {
        h.update(code.as_bytes());
    }
    h.update(&[0u8]);
    h.update(spec_id_hex.as_bytes());
    h.update(&[0u8]);
    if let Some(art) = artifact_blake3_hex {
        h.update(art.as_bytes());
    }
    h.update(&[0u8]);
    h.update(bao_root_hex.as_bytes());
    h.update(&[0u8]);
    h.update(&logical_generation.to_le_bytes());
    h.update(&(active_rx_region_count as u64).to_le_bytes());
    h.update(&(revoked_rx_region_count as u64).to_le_bytes());
    h.update(&(packets_processed as u64).to_le_bytes());
    h.update(&replay_latency_us.to_le_bytes());
    *h.finalize().as_bytes()
}

/// Honest, commit-bound, BLAKE3 hash-chained ledger of every admitted, swapped, rolled-back,
/// and rejected candidate processed during an autonomous foundry run.
///
/// Intentionally has ZERO `Deserialize` and NEVER emits synthetic `independent_kernel_verified: true`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FoundryCycleAuditLog {
    pub schema: &'static str,
    pub git_commit: String,
    pub standard_id: String,
    pub spec_id_hex: String,
    pub contract_id_hex: String,
    pub abi_id_hex: String,
    pub lean_module: String,
    pub lean_theorem_name: String,
    pub standard_spec_theorem_blake3_hex: String,
    pub mutation_kill_rate_bps: u16,
    pub replay_engine: &'static str,
    pub honest_trust_disclosure: &'static str,
    pub admitted_count: u64,
    pub swapped_count: u64,
    pub rejected_count: u64,
    pub active_logical_generation: u64,
    pub active_rx_region_count: usize,
    pub revoked_rx_region_count: usize,
    pub head_blake3_hex: String,
    pub entries: Vec<FoundryAuditEntry>,
}

impl FoundryCycleAuditLog {
    /// Independently recompute and verify the entire BLAKE3 hash chain from genesis `[0u8; 32]`.
    pub fn verify_hash_chain(&self) -> Result<(), FoundryDaemonError> {
        let mut prev = [0u8; 32];
        for (idx, entry) in self.entries.iter().enumerate() {
            let expected_seq = (idx as u64) + 1;
            if entry.seq != expected_seq {
                return Err(FoundryDaemonError::new(
                    FoundryDaemonErrorKind::AuditChainTampered,
                    format!(
                        "audit entry seq mismatch: expected {expected_seq}, got {}",
                        entry.seq
                    ),
                ));
            }
            let expected_prev_hex = encode_hex(&prev);
            if entry.prev_entry_blake3_hex != expected_prev_hex {
                return Err(FoundryDaemonError::new(
                    FoundryDaemonErrorKind::AuditChainTampered,
                    format!("audit entry {} prev_entry_blake3 mismatch", entry.seq),
                ));
            }
            let recomputed = compute_audit_entry_hash(
                &prev,
                entry.seq,
                entry.round,
                &entry.candidate_label,
                entry.outcome,
                entry.error_code.as_deref(),
                &entry.spec_id_hex,
                entry.artifact_blake3_hex.as_deref(),
                &entry.bao_root_hex,
                entry.logical_generation,
                entry.active_rx_region_count,
                entry.revoked_rx_region_count,
                entry.packets_processed,
                entry.replay_latency_us,
            );
            let recomputed_hex = encode_hex(&recomputed);
            if entry.entry_blake3_hex != recomputed_hex {
                return Err(FoundryDaemonError::new(
                    FoundryDaemonErrorKind::AuditChainTampered,
                    format!("audit entry {} entry_blake3 mismatch", entry.seq),
                ));
            }
            prev = recomputed;
        }
        let expected_head = encode_hex(&prev);
        if self.head_blake3_hex != expected_head {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::AuditChainTampered,
                "audit log head_blake3 mismatch",
            ));
        }
        Ok(())
    }
}

/// Untrusted candidate `.npkg` v3 submission queued for autonomous foundry evaluation.
pub struct FoundryCandidatePacket<'a> {
    pub round: u32,
    pub candidate_label: String,
    pub consumer_perf: ConsumerMeasuredPerf,
    pub fuel_bound: u64,
    pub callee_contract: RefinementCalleeContract,
    pub expected_bao_root: [u8; 32],
    pub stream: &'a BaoEncodedStream,
    pub v3_auth: NpkgV3Auth<'a>,
    /// Set `true` to enforce consumer-owned `expected_statements` and code bindings; `false`
    /// passes empty maps, the fail-closed unbound-statement negative control
    /// (`E_NPKG_V3_UNBOUND_STATEMENT` at replay; omitting the maps does not compile).
    pub bind_consumer_statements: bool,
    pub market_auth: CandidateAuthProof<'a>,
}

/// Outcome returned by evaluating a single candidate inside [`FoundryDaemon`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FoundryEvalResult {
    InstalledInitial {
        receipt: SuperoptSubmissionReceipt,
        logical_generation: u64,
        active_rx_region_count: usize,
    },
    PromotedAndSwapped {
        receipt: SuperoptSubmissionReceipt,
        logical_generation: u64,
        active_rx_region_count: usize,
        revoked_rx_region_count: usize,
    },
    Rejected {
        code: String,
        reason: String,
        packets_processed: usize,
    },
}

fn compute_auth_sig_digest(auth: &CandidateAuthProof<'_>) -> Option<[u8; 32]> {
    match auth {
        CandidateAuthProof::PinnedLmsSignature { pubkey, signature } => {
            let mut h = blake3::Hasher::new();
            h.update(DOMAIN_FOUNDRY_SIG_SEEN.as_bytes());
            h.update(&[1u8]);
            h.update(&pubkey.to_bytes());
            h.update(&signature.to_bytes());
            Some(*h.finalize().as_bytes())
        }
        CandidateAuthProof::PinnedHssSignature { pubkey, signature } => {
            let mut h = blake3::Hasher::new();
            h.update(DOMAIN_FOUNDRY_SIG_SEEN.as_bytes());
            h.update(&[2u8]);
            h.update(&pubkey.to_bytes());
            h.update(&signature.to_bytes());
            Some(*h.finalize().as_bytes())
        }
        CandidateAuthProof::PinnedSpecProofReplay {
            expected_spec_id: _,
            expected_artifact_blake3: _,
        } => None,
    }
}

/// Zero-trust autonomous `noble-foundry` closed-loop engine.
pub struct FoundryDaemon<M: RevocableExecMemoryPort> {
    spec: FrozenFoundrySpec,
    git_commit: String,
    store: SuperoptMarketStore,
    mem: M,
    handle: Option<FoundrySpecHandle>,
    seen_sig_digests: BTreeSet<[u8; 32]>,
    audit_entries: Vec<FoundryAuditEntry>,
    audit_head: [u8; 32],
    admitted_count: u64,
    swapped_count: u64,
    rejected_count: u64,
}

impl<M: RevocableExecMemoryPort> FoundryDaemon<M> {
    pub fn new(spec: FrozenFoundrySpec, mem: M, git_commit: impl Into<String>) -> Self {
        Self {
            spec,
            git_commit: git_commit.into(),
            store: SuperoptMarketStore::new(),
            mem,
            handle: None,
            seen_sig_digests: BTreeSet::new(),
            audit_entries: Vec::new(),
            audit_head: [0u8; 32],
            admitted_count: 0,
            swapped_count: 0,
            rejected_count: 0,
        }
    }

    pub fn spec(&self) -> &FrozenFoundrySpec {
        &self.spec
    }

    pub fn mem(&self) -> &M {
        &self.mem
    }

    pub fn handle(&self) -> Option<&FoundrySpecHandle> {
        self.handle.as_ref()
    }

    pub fn store(&self) -> &SuperoptMarketStore {
        &self.store
    }

    /// Pin an SP 800-208 LMS revocation authority public key on the foundry's market store.
    pub fn set_revocation_authority(&mut self, authority_pk: LmsPublicKey) {
        self.store.set_revocation_authority(authority_pk);
    }

    /// Apply an authenticated SP 800-208 LMS policy revocation to the foundry's market store.
    pub fn apply_signed_revocation(
        &mut self,
        signed: &SignedPolicyRevocation,
    ) -> Result<PolicyRevocationPayload, SuperoptMarketError> {
        self.store.apply_signed_revocation(signed)
    }

    /// Resolve the Pareto-optimal non-revoked code-bound candidate for this foundry's frozen
    /// `spec_id` and `profile` via `noble-ca-fabric`'s `HardwareLateBinder` + `ParetoResolver`.
    pub fn resolve_pareto_for_hardware_profile(
        &self,
        profile: HardwareProfile,
    ) -> Result<ResolvedMarketCandidate, SuperoptMarketError> {
        self.store
            .resolve_pareto_for_hardware_profile(self.spec.spec_id(), profile)
    }

    fn record_audit_entry(
        &mut self,
        round: u32,
        candidate_label: &str,
        outcome: FoundryAuditOutcome,
        error_code: Option<&str>,
        artifact_blake3_hex: Option<String>,
        bao_root_hex: String,
        packets_processed: usize,
        replay_latency_us: u64,
    ) -> Result<(), FoundryDaemonError> {
        if self.audit_entries.len() >= MAX_FOUNDRY_AUDIT_ENTRIES {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::AuditFull,
                format!("audit log reached hard cap {MAX_FOUNDRY_AUDIT_ENTRIES}"),
            ));
        }
        let seq = (self.audit_entries.len() as u64) + 1;
        let logical_generation = self.handle.as_ref().map_or(0, FoundrySpecHandle::logical_generation);
        let active_rx_region_count = self.mem.active_rx_region_count();
        let revoked_rx_region_count = self.mem.revoked_rx_region_count();
        let spec_id_hex = self.spec.spec_id().to_hex();
        let prev_entry_blake3_hex = encode_hex(&self.audit_head);
        let entry_hash = compute_audit_entry_hash(
            &self.audit_head,
            seq,
            round,
            candidate_label,
            outcome,
            error_code,
            &spec_id_hex,
            artifact_blake3_hex.as_deref(),
            &bao_root_hex,
            logical_generation,
            active_rx_region_count,
            revoked_rx_region_count,
            packets_processed,
            replay_latency_us,
        );
        self.audit_head = entry_hash;
        self.audit_entries.push(FoundryAuditEntry {
            seq,
            round,
            candidate_label: candidate_label.to_string(),
            outcome,
            error_code: error_code.map(str::to_string),
            spec_id_hex,
            artifact_blake3_hex,
            bao_root_hex,
            logical_generation,
            active_rx_region_count,
            revoked_rx_region_count,
            packets_processed,
            replay_latency_us,
            prev_entry_blake3_hex,
            entry_blake3_hex: encode_hex(&entry_hash),
        });
        Ok(())
    }

    /// Evaluate a single untrusted `.npkg` v3 candidate through:
    /// 1. LMS/HSS signature replay defense (`E_FOUNDRY_SIGNATURE_REPLAY`),
    /// 2. 4 KiB `BaoStreamVerifier` (packet-#1 tamper rejection),
    /// 3. Unconditional consumer-statement- and code-bound `#![no_std]` `NoStdLeanKernel` CIC replay,
    /// 4. `SpecMarketIndex` Pareto tournament + non-widening subtype check + dev-key firewall,
    /// 5. Live [`FoundrySpecHandle`] W^X hot-swap via [`RevocableExecMemoryPort`],
    /// 6. BLAKE3 hash-chained audit logging.
    pub fn evaluate_candidate(
        &mut self,
        checkpoint: &BaseEnvCheckpoint,
        limits: &KernelCheckLimits,
        packet: FoundryCandidatePacket<'_>,
    ) -> Result<FoundryEvalResult, FoundryDaemonError> {
        let FoundryCandidatePacket {
            round,
            candidate_label,
            consumer_perf,
            fuel_bound,
            callee_contract,
            expected_bao_root,
            stream,
            v3_auth,
            bind_consumer_statements,
            market_auth,
        } = packet;

        let bao_root_hex = encode_hex(&expected_bao_root);

        // Stage 0: Explicit LMS/HSS signature replay defense BEFORE admitting into market.
        let sig_digest_opt = compute_auth_sig_digest(&market_auth);
        if let Some(sig_digest) = sig_digest_opt {
            if self.seen_sig_digests.contains(&sig_digest) {
                self.rejected_count = self.rejected_count.saturating_add(1);
                let reason =
                    "LMS/HSS signature was already consumed by a prior candidate (replay rejected)"
                        .to_string();
                self.record_audit_entry(
                    round,
                    &candidate_label,
                    FoundryAuditOutcome::Rejected,
                    Some(E_FOUNDRY_SIGNATURE_REPLAY),
                    None,
                    bao_root_hex,
                    0,
                    0,
                )?;
                return Ok(FoundryEvalResult::Rejected {
                    code: E_FOUNDRY_SIGNATURE_REPLAY.to_string(),
                    reason,
                    packets_processed: 0,
                });
            }
        }

        // A consumer that binds nothing (the `bind_consumer_statements: false` negative
        // control) can only pass empty maps: `NpkgV3AdmissionPolicy` has no way to omit them, and
        // the replay refuses every symbol they do not cover.
        let no_statements: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
        let no_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
        let policy = NpkgV3AdmissionPolicy {
            base_checkpoint: checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: if bind_consumer_statements {
                self.spec.expected_statements()
            } else {
                &no_statements
            },
            symbol_bindings: if bind_consumer_statements {
                self.spec.symbol_bindings()
            } else {
                &no_bindings
            },
            limits: *limits,
        };

        // Stages 1-4: 4 KiB Bao streaming + NoStdLeanKernel CIC replay + SpecMarketIndex tournament
        let submit_res = self.store.submit_candidate_bao_stream(SuperoptCandidateSubmission {
            expected_spec_id: self.spec.spec_id(),
            expected_contract_id: *self.spec.contract_id(),
            expected_abi_id: *self.spec.abi_id(),
            target_isa: self.spec.target_isa(),
            objective: self.spec.objective(),
            consumer_perf,
            fuel_bound,
            callee_contract,
            expected_bao_root,
            stream,
            v3_auth: v3_auth.clone(),
            policy,
            market_auth,
        });

        let receipt = match submit_res {
            Ok(r) => r,
            Err(err) => {
                self.rejected_count = self.rejected_count.saturating_add(1);
                self.record_audit_entry(
                    round,
                    &candidate_label,
                    FoundryAuditOutcome::Rejected,
                    Some(err.code),
                    None,
                    bao_root_hex,
                    err.packets_processed_before_reject,
                    0,
                )?;
                return Ok(FoundryEvalResult::Rejected {
                    code: err.code.to_string(),
                    reason: err.message,
                    packets_processed: err.packets_processed_before_reject,
                });
            }
        };

        // Record consumed LMS/HSS signature digest ONLY after cryptographic verification succeeded.
        if let Some(sig_digest) = sig_digest_opt {
            if self.seen_sig_digests.len() >= MAX_FOUNDRY_SEEN_SIGS {
                return Err(FoundryDaemonError::new(
                    FoundryDaemonErrorKind::QueueFull,
                    format!("seen signature replay cache reached hard cap {MAX_FOUNDRY_SEEN_SIGS}"),
                ));
            }
            self.seen_sig_digests.insert(sig_digest);
        }

        // Extract verified executable bytes directly from the winner cached inside SuperoptMarketStore
        let (winner_cert, winner_stream) = self
            .store
            .serve_winner_bao_stream(self.spec.spec_id(), self.spec.target_isa())
            .map_err(|e| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::HotSwapFailed,
                    format!("serve_winner_bao_stream failed: {e}"),
                )
            })?;
        let mut npkg_bytes = Vec::with_capacity(winner_stream.total_len as usize);
        for pkt in &winner_stream.packets {
            npkg_bytes.extend_from_slice(&pkt.data);
        }
        let code_bound = verify_npkg_v3_and_replay_code_bound(&npkg_bytes, &v3_auth, &policy)
            .map_err(|e| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::HotSwapFailed,
                    format!("winner view extraction failed: {e}"),
                )
            })?;
        let install_payload = HandleInstallPayload {
            spec_id: self.spec.spec_id(),
            contract_id: *self.spec.contract_id(),
            abi_id: *self.spec.abi_id(),
            code_bound: &code_bound,
            artifact_blake3: receipt.artifact_blake3,
            cert_blake3: *winner_cert.cert_blake3(),
            peak_stack_bytes: winner_cert.peak_stack_bytes(),
            fuel_bound: winner_cert.fuel_bound(),
        };

        match &receipt.outcome {
            MarketTournamentOutcome::InstalledInitial {
                key: _,
                generation: _,
                cert_blake3: _,
                artifact_blake3: _,
            } => {
                let handle = FoundrySpecHandle::bind_initial(&mut self.mem, install_payload)?;
                let _exec_digest = handle.verify_executable()?;
                let logical_generation = handle.logical_generation();
                self.handle = Some(handle);
                self.admitted_count = self.admitted_count.saturating_add(1);
                self.record_audit_entry(
                    round,
                    &candidate_label,
                    FoundryAuditOutcome::InstalledInitial,
                    None,
                    Some(encode_hex(&receipt.artifact_blake3)),
                    bao_root_hex,
                    stream.packets.len(),
                    receipt.replay_latency_us,
                )?;
                Ok(FoundryEvalResult::InstalledInitial {
                    receipt,
                    logical_generation,
                    active_rx_region_count: self.mem.active_rx_region_count(),
                })
            }
            MarketTournamentOutcome::Promoted {
                key: _,
                old_generation: _,
                new_generation: _,
                old_cert_blake3: _,
                new_cert_blake3: _,
                new_artifact_blake3: _,
                upgrade_cert_blake3: _,
                evicted_oldest_artifact_blake3: _,
            } => {
                let handle = self.handle.as_mut().ok_or_else(|| {
                    FoundryDaemonError::new(
                        FoundryDaemonErrorKind::NotBound,
                        "promoted candidate arrived before initial FoundrySpecHandle bind",
                    )
                })?;
                let logical_generation =
                    handle.hotswap_verified_winner(&mut self.mem, install_payload)?;
                let _exec_digest = handle.verify_executable()?;
                self.admitted_count = self.admitted_count.saturating_add(1);
                self.swapped_count = self.swapped_count.saturating_add(1);
                self.record_audit_entry(
                    round,
                    &candidate_label,
                    FoundryAuditOutcome::PromotedHotswapped,
                    None,
                    Some(encode_hex(&receipt.artifact_blake3)),
                    bao_root_hex,
                    stream.packets.len(),
                    receipt.replay_latency_us,
                )?;
                Ok(FoundryEvalResult::PromotedAndSwapped {
                    receipt,
                    logical_generation,
                    active_rx_region_count: self.mem.active_rx_region_count(),
                    revoked_rx_region_count: self.mem.revoked_rx_region_count(),
                })
            }
        }
    }

    /// Evaluate a bounded queue of untrusted candidates deterministically in FIFO order.
    pub fn drain_bounded_queue(
        &mut self,
        checkpoint: &BaseEnvCheckpoint,
        limits: &KernelCheckLimits,
        mut queue: VecDeque<FoundryCandidatePacket<'_>>,
    ) -> Result<Vec<FoundryEvalResult>, FoundryDaemonError> {
        if queue.len() > MAX_FOUNDRY_QUEUE_CANDIDATES {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::QueueFull,
                format!(
                    "candidate queue size {} exceeds MAX_FOUNDRY_QUEUE_CANDIDATES ({MAX_FOUNDRY_QUEUE_CANDIDATES})",
                    queue.len()
                ),
            ));
        }
        let mut results = Vec::with_capacity(queue.len());
        while let Some(pkt) = queue.pop_front() {
            results.push(self.evaluate_candidate(checkpoint, limits, pkt)?);
        }
        Ok(results)
    }

    /// Atomically roll back both [`SuperoptMarketStore`] and [`FoundrySpecHandle`] with
    /// strictly monotonic `logical_generation` and zero RX leaks.
    pub fn rollback_active_slot(&mut self, round: u32) -> Result<u64, FoundryDaemonError> {
        let handle = self.handle.as_mut().ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::NotBound,
                "cannot rollback unbound FoundryDaemon",
            )
        })?;
        let _market_receipt = self
            .store
            .rollback_slot(self.spec.spec_id(), self.spec.target_isa())
            .map_err(|e| {
                FoundryDaemonError::new(
                    FoundryDaemonErrorKind::RollbackEmpty,
                    format!("market rollback failed: {e}"),
                )
            })?;
        let new_gen = handle.rollback(&mut self.mem)?;
        let _exec_digest = handle.verify_executable()?;
        let active_art_hex = encode_hex(handle.active_artifact_blake3());
        self.swapped_count = self.swapped_count.saturating_add(1);
        self.record_audit_entry(
            round,
            "atomic_rollback",
            FoundryAuditOutcome::RolledBack,
            None,
            Some(active_art_hex),
            encode_hex(&[0u8; 32]),
            0,
            0,
        )?;
        Ok(new_gen)
    }

    /// Emit the honest, commit-bound, BLAKE3 hash-chained [`FoundryCycleAuditLog`].
    pub fn build_audit_log(&self) -> FoundryCycleAuditLog {
        FoundryCycleAuditLog {
            schema: FOUNDRY_AUDIT_LOG_SCHEMA,
            git_commit: self.git_commit.clone(),
            standard_id: self.spec.standard_id().to_string(),
            spec_id_hex: self.spec.spec_id().to_hex(),
            contract_id_hex: encode_hex(self.spec.contract_id()),
            abi_id_hex: encode_hex(self.spec.abi_id()),
            lean_module: self.spec.lean_module().to_string(),
            lean_theorem_name: self.spec.lean_theorem_name().to_string(),
            standard_spec_theorem_blake3_hex: encode_hex(self.spec.standard_spec_theorem_blake3()),
            mutation_kill_rate_bps: self.spec.mutation_kill_rate_bps(),
            replay_engine: "nostd_lean_kernel_cic_nld1",
            honest_trust_disclosure: "In-process #![no_std] NoStdLeanKernel NLD1 CIC replay + Verus wx_hotswap_core simulation; external 4-kernel release certification (lean+nanoda_bin-8MiB+con-ron+leanchecker-paranoid) is verified separately.",
            admitted_count: self.admitted_count,
            swapped_count: self.swapped_count,
            rejected_count: self.rejected_count,
            active_logical_generation: self
                .handle
                .as_ref()
                .map_or(0, FoundrySpecHandle::logical_generation),
            active_rx_region_count: self.mem.active_rx_region_count(),
            revoked_rx_region_count: self.mem.revoked_rx_region_count(),
            head_blake3_hex: encode_hex(&self.audit_head),
            entries: self.audit_entries.clone(),
        }
    }
}

// ---------------------------------------------------------------------------
// Deterministic Live Closed-Loop Foundry Cycle Runner (for CLI `foundry-run` & tests)
// ---------------------------------------------------------------------------

const D_PBLC: [u8; 2] = [0x80, 0x80];
const D_MESG: [u8; 2] = [0x81, 0x81];
const D_LEAF: [u8; 2] = [0x82, 0x82];
const D_INTR: [u8; 2] = [0x83, 0x83];

fn shake256_32(input: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    shake256(input, &mut out);
    out
}

fn lmots_chain_step(
    tree_i: &[u8; 16],
    q_be: &[u8; 4],
    i: u16,
    j: u8,
    x: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 55];
    buf[0..16].copy_from_slice(tree_i);
    buf[16..20].copy_from_slice(q_be);
    buf[20..22].copy_from_slice(&i.to_be_bytes());
    buf[22] = j;
    buf[23..55].copy_from_slice(x);
    shake256_32(&buf)
}

fn lmots_q_with_cksm(q_hash: &[u8; 32]) -> [u8; LMOTS_P] {
    let mut sum: u16 = 0;
    for &b in q_hash {
        sum = sum.wrapping_add(255u16.wrapping_sub(u16::from(b)));
    }
    let mut out = [0u8; LMOTS_P];
    out[0..32].copy_from_slice(q_hash);
    out[32..34].copy_from_slice(&sum.to_be_bytes());
    out
}

/// Deterministic SP 800-208 `LMS_SHAKE_M32_H5` signer for self-contained live foundry runs.
struct FoundryH5Signer {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: Vec<[u8; 32]>,
}

impl FoundryH5Signer {
    fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn new(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let max_leaves: u32 = 32;
        let mut nodes = vec![[0u8; 32]; 64];
        for q in 0..max_leaves {
            let q_be = q.to_be_bytes();
            let mut kc_in = Vec::with_capacity(22 + LMOTS_P * 32);
            kc_in.extend_from_slice(&tree_i);
            kc_in.extend_from_slice(&q_be);
            kc_in.extend_from_slice(&D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::derive_secret(&seed, &tree_i, q, i as u16);
                for j in 0..255u8 {
                    tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc_in.extend_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_in);
            let mut leaf_in = [0u8; 54];
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&(max_leaves + q).to_be_bytes());
            leaf_in[20..22].copy_from_slice(&D_LEAF);
            leaf_in[22..54].copy_from_slice(&kc);
            nodes[(max_leaves + q) as usize] = shake256_32(&leaf_in);
        }
        for r in (1..32usize).rev() {
            let mut intr_in = [0u8; 86];
            intr_in[0..16].copy_from_slice(&tree_i);
            intr_in[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr_in[20..22].copy_from_slice(&D_INTR);
            intr_in[22..54].copy_from_slice(&nodes[2 * r]);
            intr_in[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&intr_in);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn dev_ci_forbidden_key() -> Self {
        let mut tree_i = [0u8; 16];
        for (i, b) in tree_i.iter_mut().enumerate() {
            *b = ((i * 11 + 3) & 0xff) as u8;
        }
        let mut seed = [0u8; 32];
        for (i, b) in seed.iter_mut().enumerate() {
            *b = ((i * 17 + 5) & 0xff) as u8;
        }
        Self::new(tree_i, seed)
    }

    fn production_ephemeral_key() -> Self {
        Self::new([0x5Au8; 16], [0xC3u8; 32])
    }

    fn public_key(&self) -> Result<LmsPublicKey, FoundryDaemonError> {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                format!("construct LMS pubkey: {e}"),
            )
        })
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> Result<LmsSignature, FoundryDaemonError> {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_cksm = lmots_q_with_cksm(&q_hash);

        let mut sig_bytes = Vec::with_capacity(1292);
        sig_bytes.extend_from_slice(&q_be);
        sig_bytes.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_bytes.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = lmots_chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig_bytes.extend_from_slice(&tmp);
        }
        sig_bytes.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = (32 + q) as usize;
        for _ in 0..LMS_TREE_HEIGHT {
            let sibling = if node_num % 2 == 1 {
                node_num - 1
            } else {
                node_num + 1
            };
            sig_bytes.extend_from_slice(&self.nodes[sibling]);
            node_num /= 2;
        }
        LmsSignature::from_bytes(&sig_bytes).map_err(|e| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                format!("construct LMS signature: {e}"),
            )
        })
    }
}

/// One candidate implementation and its code-bound `NLD1` proof for [`FoundryProofKit`].
#[derive(Clone, Copy, Debug)]
pub struct FoundryCandidateProof<'a> {
    /// The symbol's exact machine code (x86-64).
    pub code: &'a [u8],
    /// `NLD1` delta proving the consumer statement about exactly `code`.
    pub nld1: &'a [u8],
}

/// Code-bound proof material for [`run_live_autonomous_foundry_cycle`].
///
/// The foundry admits a candidate only when its theorem is about the candidate's exact bytes
/// under the consumer's pinned definitions (audit C1/C2), so a run needs real proofs: the base
/// checkpoint, the theorem name every candidate proves, the consumer statement and code binding
/// for the foundry symbol, and candidates ordered from the baseline (longest) to the most
/// optimized (shortest). A run of `rounds` rounds needs `rounds + 1` candidates.
pub struct FoundryProofKit<'a> {
    pub checkpoint: &'a BaseEnvCheckpoint,
    pub limits: KernelCheckLimits,
    pub target_root: &'a str,
    pub statement: OptionBNoStdExprAst,
    pub binding: DeltaCodeBinding,
    pub candidates: Vec<FoundryCandidateProof<'a>>,
}

impl FoundryProofKit<'_> {
    fn policy_maps(
        &self,
        symbol_name: &str,
    ) -> (
        BTreeMap<(String, String), OptionBNoStdExprAst>,
        BTreeMap<(String, String), DeltaCodeBinding>,
    ) {
        let key = (
            NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
            symbol_name.to_string(),
        );
        let mut statements = BTreeMap::new();
        statements.insert(key.clone(), self.statement.clone());
        let mut bindings = BTreeMap::new();
        bindings.insert(key, self.binding.clone());
        (statements, bindings)
    }

    fn candidate(&self, idx: usize) -> Result<FoundryCandidateProof<'_>, FoundryDaemonError> {
        self.candidates.get(idx).copied().ok_or_else(|| {
            FoundryDaemonError::new(
                FoundryDaemonErrorKind::SpecInvalid,
                format!(
                    "proof kit holds {} candidate proofs; candidate #{idx} is required",
                    self.candidates.len()
                ),
            )
        })
    }
}

fn build_demo_callee_contract(
    max_stack_bytes: u64,
    max_insn_bound: u64,
) -> Result<RefinementCalleeContract, FoundryDaemonError> {
    let param = parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096").map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("parse param refined type: {e}"),
        )
    })?;
    let ret = parse_canonical_refined_type(RefinePrimType::U64, "self <= 65536").map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("parse return refined type: {e}"),
        )
    })?;
    Ok(RefinementCalleeContract {
        param_types: vec![param],
        return_type: ret,
        max_stack_bytes,
        max_insn_bound,
    })
}

/// Build a W^X-compliant ET_DYN x86_64 ELF64 whose sole `PF_X` PT_LOAD segment equals `exec_text`
/// byte-for-byte, with an 8 KiB non-executable `PF_R` segment so the 4 KiB Bao tree spans >= 3 chunks.
fn build_foundry_bound_x86_64_elf64(exec_text: &[u8], payload_tag: u8) -> Vec<u8> {
    const RO_END: usize = 8192;
    let mut buf = vec![0u8; RO_END + exec_text.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    buf[24..32].copy_from_slice(&(RO_END as u64).to_le_bytes()); // e_entry
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

    // PT_LOAD #0: PF_R [0..RO_END)
    let p0 = 64usize;
    buf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes()); // PF_R
    buf[p0 + 32..p0 + 40].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[256..RO_END].fill(payload_tag);

    // PT_LOAD #1: PF_R | PF_X [RO_END..RO_END + exec_text.len())
    let p1 = p0 + 56;
    let clen = exec_text.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[p1 + 8..p1 + 16].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(RO_END as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[RO_END..RO_END + exec_text.len()].copy_from_slice(exec_text);
    buf
}

fn build_npkg_v3_and_stream(
    kit: &FoundryProofKit<'_>,
    spec: &FrozenFoundrySpec,
    symbol_name: &str,
    candidate: FoundryCandidateProof<'_>,
    stack_bound: u32,
    payload_tag: u8,
) -> Result<(Vec<u8>, BaoEncodedStream, VerifiedReplayEvidence), FoundryDaemonError> {
    let exec_text = candidate.code;
    // > 8 KiB W^X ELF64 bound to exact exec_text so 4 KiB Bao tree spans >= 3 chunks.
    let payload = build_foundry_bound_x86_64_elf64(exec_text, payload_tag);
    let syms = [NpkgV3BuildSymbol {
        name: symbol_name,
        exec_offset: 0,
        size_bytes: exec_text.len() as u32,
        stack_bound_bytes: stack_bound,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec.spec_id().as_bytes(),
        target_root: kit.target_root,
        nld1_bytes: candidate.nld1,
    }];
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec.spec_id().as_bytes(),
        contract_id: *spec.contract_id(),
        abi_id: *spec.abi_id(),
        metadata_bytes: b"{}",
        exec_text_bytes: exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("build_npkg_v3_bytes failed: {e}"),
        )
    })?;
    let stream = encode_bao_stream(&npkg).map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("encode_bao_stream failed: {e}"),
        )
    })?;
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: kit.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: spec.expected_statements(),
        symbol_bindings: spec.symbol_bindings(),
        limits: kit.limits,
    };
    let code_bound = verify_npkg_v3_and_replay_code_bound(
        &npkg,
        &NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*spec.spec_id().as_bytes()),
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        },
        &policy,
    )
    .map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("extract replay evidence failed: {e}"),
        )
    })?;
    let evidence = VerifiedReplayEvidence::from_code_bound_replay(&code_bound);
    Ok((npkg, stream, evidence))
}

/// Build a `.npkg` v3 whose symbol is `code` but whose proof is `nld1` (about other bytes), for
/// the swapped-code negative control.
fn build_swapped_npkg_v3(
    kit: &FoundryProofKit<'_>,
    spec: &FrozenFoundrySpec,
    symbol_name: &str,
    code: &[u8],
    nld1: &[u8],
    stack_bound: u32,
) -> Result<Vec<u8>, FoundryDaemonError> {
    let payload = build_foundry_bound_x86_64_elf64(code, 0x77);
    let syms = [NpkgV3BuildSymbol {
        name: symbol_name,
        exec_offset: 0,
        size_bytes: u32::try_from(code.len()).map_err(|_| {
            FoundryDaemonError::new(FoundryDaemonErrorKind::SpecInvalid, "symbol too large")
        })?,
        stack_bound_bytes: stack_bound,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: *spec.spec_id().as_bytes(),
        target_root: kit.target_root,
        nld1_bytes: nld1,
    }];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec.spec_id().as_bytes(),
        contract_id: *spec.contract_id(),
        abi_id: *spec.abi_id(),
        metadata_bytes: b"{}",
        exec_text_bytes: code,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("build_npkg_v3_bytes failed: {e}"),
        )
    })
}

/// Canonical standard dossier filename lookup for the `foundry-run` CLI.
pub fn standard_dossier_filename(standard_id: &str) -> Option<&'static str> {
    match standard_id {
        "rfc8439_chacha20_poly1305" => Some("rfc8439-chacha20-poly1305.standard.json"),
        "blake3" => Some("blake3.standard.json"),
        "fips202_sha3_shake256" => Some("fips202-sha3-shake256.standard.json"),
        "fips203_mlkem1024" => Some("fips203-mlkem1024.standard.json"),
        "fips204_mldsa87" => Some("fips204-mldsa87.standard.json"),
        "sp800_208_lms_hss" => Some("sp800-208-lms-hss.standard.json"),
        "rfc3629_utf8" => Some("rfc3629-utf8.standard.json"),
        "rfc9112_http1" => Some("rfc9112-http1.standard.json"),
        "rfc1035_dns" => Some("rfc1035-dns.standard.json"),
        "rfc8949_cbor" => Some("rfc8949-cbor.standard.json"),
        "x690_asn1_der" => Some("x690-asn1-der.standard.json"),
        _ => None,
    }
}

/// Complete ordered list of all 11 canonical RFC/FIPS/SP-800 standard identifiers.
pub const ALL_CANONICAL_STANDARD_IDS: &[&str] = &[
    "rfc8439_chacha20_poly1305",
    "blake3",
    "fips202_sha3_shake256",
    "fips203_mlkem1024",
    "fips204_mldsa87",
    "sp800_208_lms_hss",
    "rfc3629_utf8",
    "rfc9112_http1",
    "rfc1035_dns",
    "rfc8949_cbor",
    "x690_asn1_der",
];

/// Run a complete, deterministic, zero-trust multi-round autonomous foundry closed loop against
/// a real frozen standard dossier on disk (`tools/noble-spec-dossier/standards/*.standard.json`),
/// exercising:
/// - Baseline admission (`logical_generation = 1`, `active_rx_region_count = 1`),
/// - 7 fail-closed adversarial attacks (chunk-#0 1-bit Bao tamper rejected on packet #1,
///   `DEV_CI_LMS_PUBKEY_BLAKE3` rejected, unbound statement rejected, stack-widening rejected,
///   regressing non-improving candidate rejected, exact LMS signature replay rejected, and a
///   signed candidate whose bytes differ from the proved bytes rejected),
/// - `rounds` progressive Pareto-dominating superoptimized W^X hot-swaps (`1 -> 2 -> ...`),
/// - Atomic rollback verification (`active_rx_region_count == 1`, strictly monotonic generation),
/// - Full BLAKE3 hash-chain verification of the emitted [`FoundryCycleAuditLog`].
///
/// Every candidate comes from `kit` (see [`FoundryProofKit`]): the foundry admits only theorems
/// about a candidate's exact bytes under the consumer's pinned definitions.
pub fn run_live_autonomous_foundry_cycle(
    repo_root: &Path,
    standard_id: &str,
    rounds: usize,
    git_commit: impl Into<String>,
    kit: &FoundryProofKit<'_>,
) -> Result<FoundryCycleAuditLog, FoundryDaemonError> {
    if rounds == 0 || rounds > MAX_FOUNDRY_ROUNDS {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::RoundCapExceeded,
            format!("rounds ({rounds}) must be in 1..={MAX_FOUNDRY_ROUNDS}"),
        ));
    }
    if rounds >= kit.candidates.len() {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::RoundCapExceeded,
            format!(
                "proof kit holds {} candidate proofs; {rounds} rounds need {}",
                kit.candidates.len(),
                rounds + 1
            ),
        ));
    }
    let filename = standard_dossier_filename(standard_id).ok_or_else(|| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("unknown canonical standard_id `{standard_id}`"),
        )
    })?;
    let dossier_path = repo_root.join(FOUNDRY_STANDARDS_DIR_REL).join(filename);
    let symbol_name = format!("noble_{standard_id}_kernel");
    let (statements, bindings) = kit.policy_maps(&symbol_name);
    let spec = FrozenFoundrySpec::load_from_standard_dossier_file(
        &dossier_path,
        repo_root,
        TargetIsa::X86_64,
        SelectionObjective::ParetoDominates,
        statements,
        bindings,
    )?;

    let prod_signer = FoundryH5Signer::production_ephemeral_key();
    let prod_pk = prod_signer.public_key()?;
    let dev_signer = FoundryH5Signer::dev_ci_forbidden_key();
    let dev_pk = dev_signer.public_key()?;

    let mem = RevocableInMemoryExecPort::new(DEFAULT_FOUNDRY_WX_MEMORY_CAP);
    let mut daemon = FoundryDaemon::new(spec.clone(), mem, git_commit);
    let limits = kit.limits;
    let v3_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec.spec_id().as_bytes()),
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };

    // --- Baseline candidate (Round 1) ---
    let base_stack = (spec.max_stack_bytes().min(512) as u32).max(128);
    let base_fuel = 10_000u64;
    let base_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 1_000,
        peak_stack_bytes: base_stack,
    };
    let (_base_npkg, base_stream, base_ev) =
        build_npkg_v3_and_stream(kit, &spec, &symbol_name, kit.candidate(0)?, base_stack, 0x11)?;
    let base_contract = build_demo_callee_contract(u64::from(base_stack), base_fuel)?;
    let base_msg = canonical_candidate_signing_message(
        &base_ev,
        TargetIsa::X86_64,
        base_perf,
        base_fuel,
        &base_contract,
    )
    .map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("baseline canonical signing message: {e}"),
        )
    })?;
    let base_sig = prod_signer.sign(0, [0x01u8; 32], &base_msg)?;

    let res_base = daemon.evaluate_candidate(
        kit.checkpoint,
        &limits,
        FoundryCandidatePacket {
            round: 1,
            candidate_label: "baseline_v1".to_string(),
            consumer_perf: base_perf,
            fuel_bound: base_fuel,
            callee_contract: base_contract.clone(),
            expected_bao_root: base_stream.root_hash,
            stream: &base_stream,
            v3_auth: v3_auth.clone(),
            bind_consumer_statements: true,
            market_auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_pk,
                signature: &base_sig,
            },
        },
    )?;
    if !matches!(
        res_base,
        FoundryEvalResult::InstalledInitial {
            receipt: _,
            logical_generation: 1,
            active_rx_region_count: 1,
        }
    ) {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            format!("expected InstalledInitial at gen=1, got {res_base:?}"),
        ));
    }

    // --- Adversarial Suite (6 attacks, ALL MUST FAIL CLOSED) ---
    // Attack 1: 1-bit tamper in Bao chunk #0 -> rejected on packet #1!
    let mut tampered_stream = base_stream.clone();
    tampered_stream.packets[0].data[0] ^= 0x01;
    let sig_atk1 = prod_signer.sign(1, [0x02u8; 32], &base_msg)?;
    let atk1 = daemon.evaluate_candidate(
        kit.checkpoint,
        &limits,
        FoundryCandidatePacket {
            round: 1,
            candidate_label: "attack_bao_chunk0_1bit_tamper".to_string(),
            consumer_perf: base_perf,
            fuel_bound: base_fuel,
            callee_contract: base_contract.clone(),
            expected_bao_root: base_stream.root_hash,
            stream: &tampered_stream,
            v3_auth: v3_auth.clone(),
            bind_consumer_statements: true,
            market_auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_pk,
                signature: &sig_atk1,
            },
        },
    )?;
    match atk1 {
        FoundryEvalResult::Rejected {
            ref code,
            packets_processed,
            reason: _,
        } if code == crate::bao_stream_verify::E_BAO_ROOT_MISMATCH && packets_processed == 1 => {}
        other => {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("attack #1 did not fail closed on packet #1: {other:?}"),
            ));
        }
    }

    // Attack 2: DEV_CI_LMS_PUBKEY_BLAKE3 dev key -> rejected fail-closed!
    let dev_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 600,
        peak_stack_bytes: base_stack,
    };
    let (_dev_npkg, dev_stream, dev_ev) =
        build_npkg_v3_and_stream(kit, &spec, &symbol_name, kit.candidate(1)?, base_stack, 0x22)?;
    let dev_contract = build_demo_callee_contract(u64::from(base_stack), 8_000)?;
    let dev_msg = canonical_candidate_signing_message(
        &dev_ev,
        TargetIsa::X86_64,
        dev_perf,
        8_000,
        &dev_contract,
    )
    .map_err(|e| FoundryDaemonError::new(FoundryDaemonErrorKind::SpecInvalid, e.to_string()))?;
    let dev_sig = dev_signer.sign(0, [0x03u8; 32], &dev_msg)?;
    let atk2 = daemon.evaluate_candidate(
        kit.checkpoint,
        &limits,
        FoundryCandidatePacket {
            round: 1,
            candidate_label: "attack_dev_ci_lms_key".to_string(),
            consumer_perf: dev_perf,
            fuel_bound: 8_000,
            callee_contract: dev_contract,
            expected_bao_root: dev_stream.root_hash,
            stream: &dev_stream,
            v3_auth: v3_auth.clone(),
            bind_consumer_statements: true,
            market_auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &dev_pk,
                signature: &dev_sig,
            },
        },
    )?;
    match atk2 {
        FoundryEvalResult::Rejected {
            ref code,
            packets_processed: _,
            reason: _,
        } if code == noble_verify_core::npkg_v3_core::E_RELEASE_DEV_KEY_FORBIDDEN => {}
        other => {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("attack #2 (dev key) did not fail closed: {other:?}"),
            ));
        }
    }

    // Attack 3: Unbound statement replay (`bind_consumer_statements: false`) -> rejected!
    let atk3 = daemon.evaluate_candidate(
        kit.checkpoint,
        &limits,
        FoundryCandidatePacket {
            round: 1,
            candidate_label: "attack_unbound_statement".to_string(),
            consumer_perf: dev_perf,
            fuel_bound: 8_000,
            callee_contract: build_demo_callee_contract(u64::from(base_stack), 8_000)?,
            expected_bao_root: dev_stream.root_hash,
            stream: &dev_stream,
            v3_auth: v3_auth.clone(),
            bind_consumer_statements: false,
            market_auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_pk,
                signature: &sig_atk1,
            },
        },
    )?;
    match atk3 {
        FoundryEvalResult::Rejected {
            ref code,
            packets_processed: _,
            reason: _,
        } if code == E_NPKG_V3_UNBOUND_STATEMENT => {}
        other => {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("attack #3 (unbound statement) did not fail closed: {other:?}"),
            ));
        }
    }

    // Attack 4: Stack-widening candidate (`peak_stack_bytes = base_stack + 64`) -> rejected!
    let wide_stack = base_stack + 64;
    let wide_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 400,
        peak_stack_bytes: wide_stack,
    };
    let (_w_npkg, wide_stream, wide_ev) =
        build_npkg_v3_and_stream(kit, &spec, &symbol_name, kit.candidate(1)?, wide_stack, 0x33)?;
    let wide_contract = build_demo_callee_contract(u64::from(wide_stack), 7_000)?;
    let wide_msg = canonical_candidate_signing_message(
        &wide_ev,
        TargetIsa::X86_64,
        wide_perf,
        7_000,
        &wide_contract,
    )
    .map_err(|e| FoundryDaemonError::new(FoundryDaemonErrorKind::SpecInvalid, e.to_string()))?;
    let wide_sig = prod_signer.sign(2, [0x04u8; 32], &wide_msg)?;
    let atk4 = daemon.evaluate_candidate(
        kit.checkpoint,
        &limits,
        FoundryCandidatePacket {
            round: 1,
            candidate_label: "attack_stack_widening".to_string(),
            consumer_perf: wide_perf,
            fuel_bound: 7_000,
            callee_contract: wide_contract,
            expected_bao_root: wide_stream.root_hash,
            stream: &wide_stream,
            v3_auth: v3_auth.clone(),
            bind_consumer_statements: true,
            market_auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_pk,
                signature: &wide_sig,
            },
        },
    )?;
    match atk4 {
        FoundryEvalResult::Rejected {
            ref code,
            packets_processed: _,
            reason: _,
        } if code == noble_store_core::spec_market::E_MARKET_STACK_WIDENED => {}
        other => {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("attack #4 (stack widening) did not fail closed: {other:?}"),
            ));
        }
    }

    // Attack 5: Regressing non-improving candidate (slower latency = 1500 ns) -> rejected!
    let slow_perf = ConsumerMeasuredPerf {
        consumer_measured_latency_ns: 1_500,
        peak_stack_bytes: base_stack,
    };
    let (_s_npkg, slow_stream, slow_ev) =
        build_npkg_v3_and_stream(kit, &spec, &symbol_name, kit.candidate(0)?, base_stack, 0x44)?;
    let slow_contract = build_demo_callee_contract(u64::from(base_stack), base_fuel)?;
    let slow_msg = canonical_candidate_signing_message(
        &slow_ev,
        TargetIsa::X86_64,
        slow_perf,
        base_fuel,
        &slow_contract,
    )
    .map_err(|e| FoundryDaemonError::new(FoundryDaemonErrorKind::SpecInvalid, e.to_string()))?;
    let slow_sig = prod_signer.sign(3, [0x05u8; 32], &slow_msg)?;
    let atk5 = daemon.evaluate_candidate(
        kit.checkpoint,
        &limits,
        FoundryCandidatePacket {
            round: 1,
            candidate_label: "attack_regressing_candidate".to_string(),
            consumer_perf: slow_perf,
            fuel_bound: base_fuel,
            callee_contract: slow_contract,
            expected_bao_root: slow_stream.root_hash,
            stream: &slow_stream,
            v3_auth: v3_auth.clone(),
            bind_consumer_statements: true,
            market_auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_pk,
                signature: &slow_sig,
            },
        },
    )?;
    match atk5 {
        FoundryEvalResult::Rejected {
            ref code,
            packets_processed: _,
            reason: _,
        } if code == noble_store_core::spec_market::E_MARKET_NOT_STRICTLY_IMPROVING => {}
        other => {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("attack #5 (regressing candidate) did not fail closed: {other:?}"),
            ));
        }
    }

    // Attack 6: Exact LMS signature replay (re-submitting `base_sig`) -> rejected!
    let atk6 = daemon.evaluate_candidate(
        kit.checkpoint,
        &limits,
        FoundryCandidatePacket {
            round: 1,
            candidate_label: "attack_lms_signature_replay".to_string(),
            consumer_perf: base_perf,
            fuel_bound: base_fuel,
            callee_contract: base_contract,
            expected_bao_root: base_stream.root_hash,
            stream: &base_stream,
            v3_auth: v3_auth.clone(),
            bind_consumer_statements: true,
            market_auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_pk,
                signature: &base_sig,
            },
        },
    )?;
    match atk6 {
        FoundryEvalResult::Rejected {
            ref code,
            packets_processed: _,
            reason: _,
        } if code == E_FOUNDRY_SIGNATURE_REPLAY => {}
        other => {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("attack #6 (signature replay) did not fail closed: {other:?}"),
            ));
        }
    }

    // Attack 7: signed candidate whose bytes differ from the bytes its proof is about -> rejected!
    let honest = kit.candidate(1)?;
    let mut swapped_code = honest.code.to_vec();
    if let Some(first) = swapped_code.first_mut() {
        *first ^= 0x01;
    }
    let swapped_npkg = build_swapped_npkg_v3(kit, &spec, &symbol_name, &swapped_code, honest.nld1, base_stack)?;
    let swapped_stream = encode_bao_stream(&swapped_npkg).map_err(|e| {
        FoundryDaemonError::new(
            FoundryDaemonErrorKind::SpecInvalid,
            format!("encode_bao_stream failed: {e}"),
        )
    })?;
    let swapped_sig = prod_signer.sign(4, [0x06u8; 32], &base_msg)?;
    let atk7 = daemon.evaluate_candidate(
        kit.checkpoint,
        &limits,
        FoundryCandidatePacket {
            round: 1,
            candidate_label: "attack_swapped_code_bytes".to_string(),
            consumer_perf: dev_perf,
            fuel_bound: 8_000,
            callee_contract: build_demo_callee_contract(u64::from(base_stack), 8_000)?,
            expected_bao_root: swapped_stream.root_hash,
            stream: &swapped_stream,
            v3_auth: v3_auth.clone(),
            bind_consumer_statements: true,
            market_auth: CandidateAuthProof::PinnedLmsSignature {
                pubkey: &prod_pk,
                signature: &swapped_sig,
            },
        },
    )?;
    match atk7 {
        FoundryEvalResult::Rejected {
            ref code,
            packets_processed: _,
            reason: _,
        } if code == E_NPKG_V3_CODE_BINDING_MISMATCH => {}
        other => {
            return Err(FoundryDaemonError::new(
                FoundryDaemonErrorKind::HotSwapFailed,
                format!("attack #7 (swapped code bytes) did not fail closed: {other:?}"),
            ));
        }
    }

    // --- Progressive Pareto-dominating superoptimization rounds (live W^X hot-swaps) ---
    for r in 1..=rounds {
        let leaf_q = (4 + r) as u32;
        if leaf_q >= 32 {
            break;
        }
        let lat_ns = 900u64.saturating_sub((r as u64) * 20).max(100);
        let stack_b = base_stack.saturating_sub((r as u32) * 4).max(64);
        let fuel_b = base_fuel.saturating_sub((r as u64) * 200).max(500);
        let opt_candidate = kit.candidate(r)?;
        let opt_perf = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: lat_ns,
            peak_stack_bytes: stack_b,
        };
        let (_opt_npkg, opt_stream, opt_ev) = build_npkg_v3_and_stream(
            kit,
            &spec,
            &symbol_name,
            opt_candidate,
            stack_b,
            0x60u8.wrapping_add(r as u8),
        )?;
        let opt_contract = build_demo_callee_contract(u64::from(stack_b), fuel_b)?;
        let opt_msg = canonical_candidate_signing_message(
            &opt_ev,
            TargetIsa::X86_64,
            opt_perf,
            fuel_b,
            &opt_contract,
        )
        .map_err(|e| FoundryDaemonError::new(FoundryDaemonErrorKind::SpecInvalid, e.to_string()))?;
        let opt_sig = prod_signer.sign(leaf_q, [0x40u8.wrapping_add(r as u8); 32], &opt_msg)?;

        let promoted = daemon.evaluate_candidate(
            kit.checkpoint,
            &limits,
            FoundryCandidatePacket {
                round: r as u32,
                candidate_label: format!("superopt_round_{r}"),
                consumer_perf: opt_perf,
                fuel_bound: fuel_b,
                callee_contract: opt_contract,
                expected_bao_root: opt_stream.root_hash,
                stream: &opt_stream,
                v3_auth: v3_auth.clone(),
                bind_consumer_statements: true,
                market_auth: CandidateAuthProof::PinnedLmsSignature {
                    pubkey: &prod_pk,
                    signature: &opt_sig,
                },
            },
        )?;
        match promoted {
            FoundryEvalResult::PromotedAndSwapped {
                receipt: _,
                logical_generation,
                active_rx_region_count,
                revoked_rx_region_count,
            } => {
                if active_rx_region_count != 1 {
                    return Err(FoundryDaemonError::new(
                        FoundryDaemonErrorKind::HotSwapFailed,
                        format!(
                            "RX leak detected after swap gen={logical_generation}: active={active_rx_region_count}"
                        ),
                    ));
                }
                if revoked_rx_region_count != r {
                    return Err(FoundryDaemonError::new(
                        FoundryDaemonErrorKind::HotSwapFailed,
                        format!(
                            "revoked RX count {revoked_rx_region_count} != expected {r}"
                        ),
                    ));
                }
            }
            other => {
                return Err(FoundryDaemonError::new(
                    FoundryDaemonErrorKind::HotSwapFailed,
                    format!("superopt round {r} did not promote+swap: {other:?}"),
                ));
            }
        }
    }

    let audit = daemon.build_audit_log();
    audit.verify_hash_chain()?;
    if audit.active_rx_region_count != 1 {
        return Err(FoundryDaemonError::new(
            FoundryDaemonErrorKind::HotSwapFailed,
            format!(
                "final active_rx_region_count ({}) != 1",
                audit.active_rx_region_count
            ),
        ));
    }
    Ok(audit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    use noble_code_bind_fixture::{CodeBindFixture, X86_ROOT};

    /// Real Lean 4.35 code-bound proofs (toy "returns 0" semantics from
    /// `noble-code-bind-fixture`), longest candidate first.
    fn fixture_kit() -> FoundryProofKit<'static> {
        let code = CodeBindFixture::get();
        let mut proofs: Vec<_> = code.proofs.iter().collect();
        proofs.sort_by_key(|p| std::cmp::Reverse(p.x86_code.len()));
        FoundryProofKit {
            checkpoint: &code.checkpoint,
            limits: code.limits,
            target_root: X86_ROOT,
            statement: CodeBindFixture::x86_statement(),
            binding: code.x86_binding(),
            candidates: proofs
                .into_iter()
                .map(|p| FoundryCandidateProof {
                    code: &p.x86_code,
                    nld1: &p.nld1,
                })
                .collect(),
        }
    }

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
            .canonicalize()
            .expect("canonical repo root")
    }

    #[test]
    fn live_autonomous_foundry_closed_loop_blake3_multi_round_and_7_attacks() {
        let root = repo_root();
        let kit = fixture_kit();
        let audit = run_live_autonomous_foundry_cycle(&root, "blake3", 3, "test-commit", &kit)
            .expect("live autonomous foundry cycle for blake3 must pass");

        assert_eq!(audit.schema, FOUNDRY_AUDIT_LOG_SCHEMA);
        assert_eq!(audit.standard_id, "blake3");
        assert_eq!(audit.mutation_kill_rate_bps, 10_000);
        assert_eq!(audit.admitted_count, 4); // 1 baseline + 3 Pareto superopt rounds
        assert_eq!(audit.swapped_count, 3);
        assert_eq!(audit.rejected_count, 7); // all 7 attacks rejected fail-closed
        assert_eq!(audit.active_logical_generation, 4); // 1 -> 2 -> 3 -> 4
        assert_eq!(audit.active_rx_region_count, 1);
        assert_eq!(audit.revoked_rx_region_count, 3);
        assert_eq!(audit.entries.len(), 11);
        audit.verify_hash_chain().expect("hash chain valid");

        // Verify JSON serialization contains ZERO synthetic `independent_kernel_verified`
        let json_str = serde_json::to_string(&audit).expect("serialize audit log");
        assert!(
            !json_str.contains("independent_kernel_verified"),
            "audit log must never emit synthetic independent_kernel_verified"
        );

        // Verify hash-chain tamper detection fails closed!
        let mut tampered = audit.clone();
        tampered.entries[2].candidate_label = "tampered_label".to_string();
        let err = tampered
            .verify_hash_chain()
            .expect_err("tampered audit chain must fail closed");
        assert_eq!(err.kind, FoundryDaemonErrorKind::AuditChainTampered);
        assert_eq!(err.code, E_FOUNDRY_AUDIT_CHAIN_TAMPERED);
    }

    #[test]
    fn live_autonomous_foundry_all_11_canonical_rfc_fips_sp800_standards() {
        let root = repo_root();
        assert_eq!(ALL_CANONICAL_STANDARD_IDS.len(), 11);
        let kit = fixture_kit();
        for &std_id in ALL_CANONICAL_STANDARD_IDS {
            let audit = run_live_autonomous_foundry_cycle(&root, std_id, 1, "test-all-11", &kit)
                .unwrap_or_else(|e| panic!("foundry cycle failed for `{std_id}`: {e}"));
            assert_eq!(audit.standard_id, std_id);
            assert_eq!(audit.mutation_kill_rate_bps, 10_000);
            assert_eq!(audit.admitted_count, 2);
            assert_eq!(audit.swapped_count, 1);
            assert_eq!(audit.rejected_count, 7);
            assert_eq!(audit.active_logical_generation, 2);
            assert_eq!(audit.active_rx_region_count, 1);
            assert_eq!(audit.revoked_rx_region_count, 1);
            audit.verify_hash_chain().expect("hash chain valid");
        }
    }

    #[test]
    fn atomic_rollback_preserves_monotonic_generation_and_zero_rx_leaks() {
        let root = repo_root();
        let dossier_path = root
            .join(FOUNDRY_STANDARDS_DIR_REL)
            .join(standard_dossier_filename("rfc8439_chacha20_poly1305").expect("filename"));
        let symbol_name = "noble_chacha20_kernel";
        let kit = fixture_kit();
        let (statements, bindings) = kit.policy_maps(symbol_name);
        let spec = FrozenFoundrySpec::load_from_standard_dossier_file(
            &dossier_path,
            &root,
            TargetIsa::X86_64,
            SelectionObjective::ParetoDominates,
            statements,
            bindings,
        )
        .expect("load spec");

        let prod_signer = FoundryH5Signer::production_ephemeral_key();
        let prod_pk = prod_signer.public_key().expect("pk");
        let mem = RevocableInMemoryExecPort::new(DEFAULT_FOUNDRY_WX_MEMORY_CAP);
        let mut daemon = FoundryDaemon::new(spec.clone(), mem, "rollback-test");
        let limits = kit.limits;
        let v3_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(*spec.spec_id().as_bytes()),
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };

        // Install gen=1
        let p1 = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 1_000,
            peak_stack_bytes: 256,
        };
        let c1 = kit.candidate(0).unwrap();
        let (_, s1, ev1) = build_npkg_v3_and_stream(&kit, &spec, symbol_name, c1, 256, 0x01).unwrap();
        let ctr1 = build_demo_callee_contract(256, 8_000).unwrap();
        let m1 = canonical_candidate_signing_message(&ev1, TargetIsa::X86_64, p1, 8_000, &ctr1).unwrap();
        let sig1 = prod_signer.sign(0, [0x11u8; 32], &m1).unwrap();
        let r1 = daemon
            .evaluate_candidate(
                kit.checkpoint,
                &limits,
                FoundryCandidatePacket {
                    round: 1,
                    candidate_label: "gen1".to_string(),
                    consumer_perf: p1,
                    fuel_bound: 8_000,
                    callee_contract: ctr1,
                    expected_bao_root: s1.root_hash,
                    stream: &s1,
                    v3_auth: v3_auth.clone(),
                    bind_consumer_statements: true,
                    market_auth: CandidateAuthProof::PinnedLmsSignature {
                        pubkey: &prod_pk,
                        signature: &sig1,
                    },
                },
            )
            .expect("gen1");
        assert!(matches!(
            r1,
            FoundryEvalResult::InstalledInitial {
                receipt: _,
                logical_generation: 1,
                active_rx_region_count: 1,
            }
        ));
        let gen1_art = *daemon.handle().unwrap().active_artifact_blake3();

        // Swap to gen=2
        let p2 = ConsumerMeasuredPerf {
            consumer_measured_latency_ns: 500,
            peak_stack_bytes: 192,
        };
        let c2 = kit.candidate(1).unwrap();
        let (_, s2, ev2) = build_npkg_v3_and_stream(&kit, &spec, symbol_name, c2, 192, 0x02).unwrap();
        let ctr2 = build_demo_callee_contract(192, 6_000).unwrap();
        let m2 = canonical_candidate_signing_message(&ev2, TargetIsa::X86_64, p2, 6_000, &ctr2).unwrap();
        let sig2 = prod_signer.sign(1, [0x22u8; 32], &m2).unwrap();
        let r2 = daemon
            .evaluate_candidate(
                kit.checkpoint,
                &limits,
                FoundryCandidatePacket {
                    round: 2,
                    candidate_label: "gen2".to_string(),
                    consumer_perf: p2,
                    fuel_bound: 6_000,
                    callee_contract: ctr2,
                    expected_bao_root: s2.root_hash,
                    stream: &s2,
                    v3_auth,
                    bind_consumer_statements: true,
                    market_auth: CandidateAuthProof::PinnedLmsSignature {
                        pubkey: &prod_pk,
                        signature: &sig2,
                    },
                },
            )
            .expect("gen2");
        assert!(matches!(
            r2,
            FoundryEvalResult::PromotedAndSwapped {
                receipt: _,
                logical_generation: 2,
                active_rx_region_count: 1,
                revoked_rx_region_count: 1,
            }
        ));

        // Rollback -> logical_generation MUST advance monotonically to 3, active_rx == 1, artifact == gen1!
        let gen_after_rb = daemon.rollback_active_slot(3).expect("rollback succeeds");
        assert_eq!(gen_after_rb, 3);
        assert_eq!(daemon.mem().active_rx_region_count(), 1);
        assert_eq!(daemon.mem().revoked_rx_region_count(), 2);
        assert_eq!(*daemon.handle().unwrap().active_artifact_blake3(), gen1_art);

        let audit = daemon.build_audit_log();
        audit.verify_hash_chain().expect("rollback chain valid");
        assert_eq!(audit.entries.last().unwrap().outcome, FoundryAuditOutcome::RolledBack);
    }

    #[test]
    fn rejects_invalid_rounds_and_unmutated_kill_rate_less_than_100_percent() {
        let root = repo_root();
        let kit = fixture_kit();
        let err0 = run_live_autonomous_foundry_cycle(&root, "blake3", 0, "t", &kit)
            .expect_err("0 rounds must fail");
        assert_eq!(err0.kind, FoundryDaemonErrorKind::RoundCapExceeded);

        let err_big =
            run_live_autonomous_foundry_cycle(&root, "blake3", MAX_FOUNDRY_ROUNDS + 1, "t", &kit)
                .expect_err("rounds > cap must fail");
        assert_eq!(err_big.kind, FoundryDaemonErrorKind::RoundCapExceeded);

        let err_kit = run_live_autonomous_foundry_cycle(&root, "blake3", kit.candidates.len(), "t", &kit)
            .expect_err("rounds beyond the kit's candidates must fail");
        assert_eq!(err_kit.kind, FoundryDaemonErrorKind::RoundCapExceeded);

        let (statements, bindings) = kit.policy_maps("test_sym");
        let mismatched: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
        let err_bind = FrozenFoundrySpec::from_verified_parts(FrozenFoundrySpecParams {
            spec_id: FrozenSpecId::from_bytes([0x11u8; 32]),
            contract_id: [0x22u8; 32],
            abi_id: [0x33u8; 32],
            standard_id: "blake3".to_string(),
            lean_module: FOUNDRY_STANDARDS_LIB_REL.to_string(),
            lean_theorem_name: "NobleStandardsSpecLib.std_blake3_correspondence".to_string(),
            standard_spec_theorem_blake3: [0x44u8; 32],
            standards_lib_blake3: [0x55u8; 32],
            mutation_kill_rate_bps: 10_000,
            max_stack_bytes: 512,
            target_isa: TargetIsa::X86_64,
            objective: SelectionObjective::ParetoDominates,
            expected_statements: statements.clone(),
            symbol_bindings: mismatched,
        })
        .expect_err("statements without code bindings must fail closed");
        assert_eq!(err_bind.kind, FoundryDaemonErrorKind::SpecInvalid);

        let err_mut = FrozenFoundrySpec::from_verified_parts(FrozenFoundrySpecParams {
            spec_id: FrozenSpecId::from_bytes([0x11u8; 32]),
            contract_id: [0x22u8; 32],
            abi_id: [0x33u8; 32],
            standard_id: "blake3".to_string(),
            lean_module: FOUNDRY_STANDARDS_LIB_REL.to_string(),
            lean_theorem_name: "NobleStandardsSpecLib.std_blake3_correspondence".to_string(),
            standard_spec_theorem_blake3: [0x44u8; 32],
            standards_lib_blake3: [0x55u8; 32],
            mutation_kill_rate_bps: 9_999,
            max_stack_bytes: 512,
            target_isa: TargetIsa::X86_64,
            objective: SelectionObjective::ParetoDominates,
            expected_statements: statements,
            symbol_bindings: bindings,
        })
        .expect_err("mutation_kill_rate_bps < 10_000 must fail closed");
        assert_eq!(err_mut.kind, FoundryDaemonErrorKind::MutantSurvived);
        assert_eq!(err_mut.code, E_FOUNDRY_MUTANT_SURVIVED);
    }
}
