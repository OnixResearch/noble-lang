#![forbid(unsafe_code)]
//! Sub-2 ms Proof-Carrying AI `eval()` Runtime (`agent_eval`).
//!
//! Enforces unconditional `#![no_std]` `NoStdLeanKernel` CIC replay + consumer-owned
//! statement binding (`expected_statements`) + SP 800-208 LMS/HSS dev-key firewall +
//! ELF64 W^X and zero unverified RX gap invariants + hard capability grants BEFORE
//! any payload admission or execution.
//!
//! Security & Structural Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in
//!   digest, binding, cache-key, or admission functions.
//! - `VerifiedEvalHandle` has strictly private fields, ZERO `Deserialize`, ZERO `Default`,
//!   and is minted SOLELY after full `.npkg` v3 verification + statement-bound CIC replay.
//! - Content-addressed handle cache is keyed strictly by `(npkg_blake3, stmt_blake3, auth_blake3)`
//!   with a hard bounded LRU capacity (`1..=MAX_EVAL_CACHE_CAPACITY`, zero unbounded growth),
//!   binding the full authentication mode, LMS/HSS pubkey+signature+custody, and optional pins so
//!   keyless and authenticated calls can NEVER share cache entries; warm hits ALSO re-check auth
//!   pins and non-widening capability grants (`allowed_isa`, input/output/step caps, dev-key policy)
//!   on every invocation.

use std::collections::{BTreeMap, VecDeque};
use std::time::Instant;

use noble_ca_fabric::proof_memo::{
    MemoLookupResult, MemoizedProofEntry, ProofMemoCache, ProofMemoKey,
};
use noble_ca_fabric::revocation::{
    LmsRevocationFailover, PolicyRevocationPayload, ProvedImplRecord, SignedPolicyRevocation,
};
use noble_ca_fabric::rx_dedup::SharedRxDedupTable;
use noble_pcc_core::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, TargetIsa, ELF64_PHENTSIZE, ELF_MAGIC, PF_W, PF_X,
    PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_TLS,
};
use noble_pcc_core::nld1_nfat_core::{
    parse_nfat_header, parse_nfat_slice_record, verify_nfat_slice_table_and_zero_gaps,
    NfatSliceEntry, NFAT_MAGIC, NFAT_SLICE_ALIGN_8,
};
use noble_verify_core::lean_kernel_nostd::{BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::npkg_v3_core::{
    is_dev_ci_hss_pubkey, is_dev_ci_lms_pubkey, reject_legacy_v1_v2_container,
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
    NpkgV3ErrorKind, ReleaseKeyCustodyProfile,
};
use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
use noble_verify_core::pqc_lms::{verify_hss_signature, verify_lms_signature, LmsPublicKey};

/// Domain of the admission-policy digest (statements AND code bindings), keyed into the cache.
pub const AGENT_EVAL_STMT_PIN_DOMAIN: &str = "noble-agent-eval-stmt-pin/v2";
pub const AGENT_EVAL_AUTH_PIN_DOMAIN: &str = "noble-agent-eval-auth-pin/v1";
pub const AGENT_EVAL_AUTH_IDENTITY_DOMAIN: &str = "noble-agent-eval-auth-identity/v1";
pub const AGENT_EVAL_MEMO_SEM_DOMAIN: &str = "noble-agent-eval-memo-sem/v1";
pub const AGENT_EVAL_CHECKER_ID: &str = "noble-nostd-lean-kernel/v1";
pub const DEFAULT_EVAL_CACHE_CAPACITY: usize = 64;
pub const MAX_EVAL_CACHE_CAPACITY: usize = 4_096;
pub const MAX_EVAL_INPUT_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_EVAL_OUTPUT_BYTES: usize = 16 * 1024 * 1024;
pub const DEFAULT_KERNEL_MIN_STEPS: u64 = 1_024;
pub const MAX_EVAL_REVOCATIONS: usize = 256;
pub const MAX_PARETO_CANDIDATES_PER_SPEC: usize = 16;

pub const E_EVAL_INVALID_CONFIG: &str = "E_EVAL_INVALID_CONFIG";
pub const E_EVAL_DEV_KEY_FORBIDDEN: &str = "E_EVAL_DEV_KEY_FORBIDDEN";
pub const E_EVAL_UNBOUND_STATEMENT: &str = "E_EVAL_UNBOUND_STATEMENT";
pub const E_EVAL_WX_VIOLATION: &str = "E_EVAL_WX_VIOLATION";
pub const E_EVAL_UNVERIFIED_RX_GAP: &str = "E_EVAL_UNVERIFIED_RX_GAP";
pub const E_EVAL_CAP_INPUT_EXCEEDED: &str = "E_EVAL_CAP_INPUT_EXCEEDED";
pub const E_EVAL_CAP_OUTPUT_EXCEEDED: &str = "E_EVAL_CAP_OUTPUT_EXCEEDED";
pub const E_EVAL_CAP_STEPS_EXCEEDED: &str = "E_EVAL_CAP_STEPS_EXCEEDED";
pub const E_EVAL_ISA_FORBIDDEN: &str = "E_EVAL_ISA_FORBIDDEN";
pub const E_EVAL_PAYLOAD_TAMPERED: &str = "E_EVAL_PAYLOAD_TAMPERED";
pub const E_EVAL_LEGACY_UNREPLAYED: &str = "E_EVAL_LEGACY_UNREPLAYED";
pub const E_EVAL_SYMBOL_NOT_FOUND: &str = "E_EVAL_SYMBOL_NOT_FOUND";
pub const E_EVAL_REPLAY_FAILED: &str = "E_EVAL_REPLAY_FAILED";
pub const E_EVAL_LMS_INVALID: &str = "E_EVAL_LMS_INVALID";
pub const E_EVAL_REVOKED: &str = "E_EVAL_REVOKED";
pub const E_EVAL_REVOCATION_SIG_INVALID: &str = "E_EVAL_REVOCATION_SIG_INVALID";

/// Consumer-owned admission policy for `eval()`: the expected theorem statement AND the code
/// binding (exact bytes + pinned meaning) for every exported symbol (audit C1/C2). Both maps
/// come from the consumer's own specification; never from the caller submitting the package.
#[derive(Clone, Copy, Debug)]
pub struct EvalAdmissionPolicy<'a> {
    pub expected_statements: &'a BTreeMap<(String, String), OptionBNoStdExprAst>,
    pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,
}

/// Hard capability grant governing AI `eval()` admission and execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalCapGrant {
    pub max_input_bytes: usize,
    pub max_output_bytes: usize,
    pub max_steps: u64,
    pub allowed_isa: Vec<NpkgCoreIsaProfile>,
    pub reject_dev_keys: bool,
}

impl EvalCapGrant {
    /// Strict production capability grant (`reject_dev_keys: true`).
    pub fn strict(
        max_input_bytes: usize,
        max_output_bytes: usize,
        max_steps: u64,
        allowed_isa: Vec<NpkgCoreIsaProfile>,
    ) -> Self {
        Self {
            max_input_bytes,
            max_output_bytes,
            max_steps,
            allowed_isa,
            reject_dev_keys: true,
        }
    }

    pub fn validate(&self) -> Result<(), crate::error::Failure> {
        let Self {
            max_input_bytes,
            max_output_bytes,
            max_steps,
            allowed_isa,
            reject_dev_keys: _,
        } = self;
        if *max_input_bytes > MAX_EVAL_INPUT_BYTES {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!("max_input_bytes {max_input_bytes} exceeds hard limit {MAX_EVAL_INPUT_BYTES}"),
            ));
        }
        if *max_output_bytes > MAX_EVAL_OUTPUT_BYTES {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!("max_output_bytes {max_output_bytes} exceeds hard limit {MAX_EVAL_OUTPUT_BYTES}"),
            ));
        }
        if *max_steps == 0 {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "max_steps must be > 0",
            ));
        }
        if allowed_isa.is_empty() {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "allowed_isa must contain at least one ISA profile",
            ));
        }
        Ok(())
    }

    pub fn allows_isa(&self, isa: NpkgCoreIsaProfile) -> bool {
        self.allowed_isa.iter().any(|&allowed| allowed == isa)
    }

    pub fn custody_profile(&self) -> ReleaseKeyCustodyProfile {
        if self.reject_dev_keys {
            ReleaseKeyCustodyProfile::ProductionRelease
        } else {
            ReleaseKeyCustodyProfile::DevTestOnly
        }
    }
}

/// Content-addressed bounded cache key binding exact `.npkg` v3 bytes,
/// consumer-owned statement pins + base environment closure, AND the full
/// canonical digest of [`NpkgV3Auth`] (mode, LMS/HSS pubkey+signature+custody,
/// and all optional pins).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EvalCacheKey {
    npkg_blake3: [u8; 32],
    stmt_blake3: [u8; 32],
    auth_blake3: [u8; 32],
}

impl EvalCacheKey {
    pub const fn new(
        npkg_blake3: [u8; 32],
        stmt_blake3: [u8; 32],
        auth_blake3: [u8; 32],
    ) -> Self {
        Self {
            npkg_blake3,
            stmt_blake3,
            auth_blake3,
        }
    }

    pub const fn npkg_blake3(&self) -> &[u8; 32] {
        &self.npkg_blake3
    }

    pub const fn stmt_blake3(&self) -> &[u8; 32] {
        &self.stmt_blake3
    }

    pub const fn auth_blake3(&self) -> &[u8; 32] {
        &self.auth_blake3
    }
}

/// Verified exported symbol descriptor inside a sealed [`VerifiedEvalHandle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedEvalSymbol {
    name: String,
    isa: NpkgCoreIsaProfile,
    exec_offset: u32,
    size_bytes: u32,
    stack_bound_bytes: u32,
    spec_id: [u8; 32],
    artifact_blake3: [u8; 32],
    nld1_blake3: [u8; 32],
    target_root: String,
}

impl VerifiedEvalSymbol {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub const fn isa(&self) -> NpkgCoreIsaProfile {
        self.isa
    }
    pub const fn exec_offset(&self) -> u32 {
        self.exec_offset
    }
    pub const fn size_bytes(&self) -> u32 {
        self.size_bytes
    }
    pub const fn stack_bound_bytes(&self) -> u32 {
        self.stack_bound_bytes
    }
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }
    pub const fn nld1_blake3(&self) -> &[u8; 32] {
        &self.nld1_blake3
    }
    pub fn target_root(&self) -> &str {
        &self.target_root
    }
}

/// Sealed, private-constructor handle minted SOLELY by [`AgentEvalRuntime`] after
/// full `.npkg` v3 verification, W^X & zero-RX-gap checks, dev-key firewall, and
/// unconditional consumer-statement-bound `NoStdLeanKernel` CIC replay.
///
/// Intentionally has ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedEvalHandle {
    cache_key: EvalCacheKey,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    artifact_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    exec_text_bytes: Vec<u8>,
    symbols: Vec<VerifiedEvalSymbol>,
    cold_replay_us: u64,
    kernel_steps_used: u64,
    replayed_symbol_count: usize,
    dev_keys_rejected: bool,
    admitted: bool,
    independent_kernel_verified: bool,
}

impl VerifiedEvalHandle {
    pub const fn cache_key(&self) -> EvalCacheKey {
        self.cache_key
    }
    pub const fn npkg_blake3(&self) -> &[u8; 32] {
        self.cache_key.npkg_blake3()
    }
    pub const fn stmt_blake3(&self) -> &[u8; 32] {
        self.cache_key.stmt_blake3()
    }
    pub const fn auth_blake3(&self) -> &[u8; 32] {
        self.cache_key.auth_blake3()
    }
    pub const fn spec_id(&self) -> &[u8; 32] {
        &self.spec_id
    }
    pub const fn contract_id(&self) -> &[u8; 32] {
        &self.contract_id
    }
    pub const fn abi_id(&self) -> &[u8; 32] {
        &self.abi_id
    }
    pub const fn artifact_blake3(&self) -> &[u8; 32] {
        &self.artifact_blake3
    }
    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }
    pub fn exec_text_bytes(&self) -> &[u8] {
        &self.exec_text_bytes
    }
    pub fn symbols(&self) -> &[VerifiedEvalSymbol] {
        &self.symbols
    }
    pub fn symbol(&self, name: &str) -> Option<&VerifiedEvalSymbol> {
        self.symbols.iter().find(|s| s.name == name)
    }
    pub fn symbol_code_slice(&self, sym: &VerifiedEvalSymbol) -> Option<&[u8]> {
        let start = usize::try_from(sym.exec_offset).ok()?;
        let len = usize::try_from(sym.size_bytes).ok()?;
        let end = start.checked_add(len)?;
        self.exec_text_bytes.get(start..end)
    }
    pub const fn cold_replay_us(&self) -> u64 {
        self.cold_replay_us
    }
    pub const fn kernel_steps_used(&self) -> u64 {
        self.kernel_steps_used
    }
    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }
    pub const fn dev_keys_rejected(&self) -> bool {
        self.dev_keys_rejected
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }
}

/// Output produced by an [`EvalSandboxExecutor`] implementation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvalExecutionOutput {
    pub output: Vec<u8>,
    pub steps_used: u64,
}

/// Safe `#![forbid(unsafe_code)]` execution port for verified `.npkg` v3 handles.
pub trait EvalSandboxExecutor {
    /// `true` only when `execute` actually runs the symbol's machine code (in a sandbox). The
    /// receipt reports it as `code_executed` so a digest is never presented as an execution.
    const EXECUTES_CODE: bool;

    fn execute(
        &self,
        handle: &VerifiedEvalHandle,
        symbol: &VerifiedEvalSymbol,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<EvalExecutionOutput, crate::error::Failure>;
}

/// Deterministic zero-`unsafe` bounded step-metered digest over verified symbol slices.
///
/// It does NOT run the symbol (audit finding H2). It computes a domain-separated BLAKE3-256
/// digest of `(symbol.spec_id, symbol.artifact_blake3, verified_code_slice, input)` while
/// metering every 32-byte block against `grant.max_steps` and enforcing
/// `grant.max_output_bytes`; receipts carry `code_executed: false`.
#[derive(Clone, Copy, Debug, Default)]
pub struct DeterministicKernelExecutor;

impl EvalSandboxExecutor for DeterministicKernelExecutor {
    const EXECUTES_CODE: bool = false;

    fn execute(
        &self,
        handle: &VerifiedEvalHandle,
        symbol: &VerifiedEvalSymbol,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<EvalExecutionOutput, crate::error::Failure> {
        let code_slice = handle.symbol_code_slice(symbol).ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("verified symbol `{}` code slice out of exec_text bounds", symbol.name()),
            )
        })?;
        // Step budget: 1 base dispatch step + 1 step per 32-byte input block + 1 step per 16B code.
        let input_steps = u64::try_from(input.len().div_ceil(32)).unwrap_or(u64::MAX);
        let code_steps = u64::try_from(code_slice.len().div_ceil(16)).unwrap_or(u64::MAX);
        let steps_used = 1u64
            .saturating_add(input_steps)
            .saturating_add(code_steps);
        if steps_used > grant.max_steps {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_STEPS_EXCEEDED,
                format!("execution steps {steps_used} exceed EvalCapGrant.max_steps {}", grant.max_steps),
            ));
        }

        let mut hasher = blake3::Hasher::new();
        hasher.update(b"noble-agent-eval-exec/v1\0");
        hasher.update(symbol.spec_id());
        hasher.update(symbol.artifact_blake3());
        hasher.update(code_slice);
        hasher.update(&(input.len() as u64).to_le_bytes());
        hasher.update(input);
        let digest = *hasher.finalize().as_bytes();
        let out_len = digest.len();
        if out_len > grant.max_output_bytes {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_OUTPUT_EXCEEDED,
                format!("output {out_len} B exceeds EvalCapGrant.max_output_bytes {}", grant.max_output_bytes),
            ));
        }
        Ok(EvalExecutionOutput {
            output: digest.to_vec(),
            steps_used,
        })
    }
}

/// Auditable execution receipt returned by [`AgentEvalRuntime::eval`].
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct EvalReceipt {
    pub npkg_blake3: String,
    pub stmt_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub symbol: String,
    pub isa: String,
    pub cache_hit: bool,
    pub cold_replay_us: u64,
    pub warm_exec_us: u64,
    pub total_us: u64,
    pub kernel_steps_used: u64,
    pub eval_steps_used: u64,
    pub output_hex: String,
    pub output_bytes: usize,
    /// `false` when the output is a digest rather than the result of running the symbol.
    pub code_executed: bool,
    pub admitted: bool,
    pub independent_kernel_verified: bool,
}

impl EvalReceipt {
    pub fn output_bytes_vec(&self) -> Result<Vec<u8>, crate::error::Failure> {
        decode_hex_bytes(&self.output_hex)
    }
}

/// Pareto metadata paired with a verified `.npkg` v3 handle registered for LMS revocation failover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParetoCandidateMeta {
    pub label: String,
    pub latency_ns: u64,
    pub stack_bound_bytes: u32,
    pub target_sem_id: String,
    pub checker_id: String,
}

/// Auditable multi-tenant execution receipt binding the tenant to its deduplicated shared RX mapping.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct TenantEvalReceipt {
    pub tenant_id: String,
    pub rx_mapping_id: u64,
    pub unique_rx_mappings: usize,
    pub receipt: EvalReceipt,
}

/// Auditable receipt emitted by [`AgentEvalRuntime::eval_spec_with_failover`] after Pareto selection
/// and SP 800-208 LMS revocation enforcement.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct EvalFailoverReceipt {
    pub selected_label: String,
    pub selected_artifact_blake3: String,
    pub failed_over: bool,
    pub revoked_candidates_skipped: usize,
    pub receipt: EvalReceipt,
}

fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, crate::error::Failure> {
    if hex.len() % 2 != 0 {
        return Err(crate::error::Failure::new(
            E_EVAL_INVALID_CONFIG,
            "hex string must have even length",
        ));
    }
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for pair in bytes.chunks_exact(2) {
        let hi = hex_nibble(pair[0])?;
        let lo = hex_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, crate::error::Failure> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(crate::error::Failure::new(
            E_EVAL_INVALID_CONFIG,
            format!("invalid hex byte 0x{b:02x}"),
        )),
    }
}

fn hash_level_ast(
    hasher: &mut blake3::Hasher,
    lvl: &noble_verify_core::option_b_dag::OptionBNoStdLevelAst,
) {
    use noble_verify_core::option_b_dag::OptionBNoStdLevelAst;
    match lvl {
        OptionBNoStdLevelAst::Zero => {
            hasher.update(&[0x01]);
        }
        OptionBNoStdLevelAst::Succ(inner) => {
            hasher.update(&[0x02]);
            hash_level_ast(hasher, inner);
        }
        OptionBNoStdLevelAst::Max(a, b) => {
            hasher.update(&[0x03]);
            hash_level_ast(hasher, a);
            hash_level_ast(hasher, b);
        }
        OptionBNoStdLevelAst::IMax(a, b) => {
            hasher.update(&[0x04]);
            hash_level_ast(hasher, a);
            hash_level_ast(hasher, b);
        }
        OptionBNoStdLevelAst::Param(name) => {
            hasher.update(&[0x05]);
            hasher.update(&(name.len() as u64).to_le_bytes());
            hasher.update(name.as_bytes());
        }
    }
}

fn hash_expr_ast(hasher: &mut blake3::Hasher, ast: &OptionBNoStdExprAst) {
    match ast {
        OptionBNoStdExprAst::BVar(idx) => {
            hasher.update(&[0x01]);
            hasher.update(&idx.to_le_bytes());
        }
        OptionBNoStdExprAst::Sort(lvl) => {
            hasher.update(&[0x02]);
            hasher.update(&lvl.to_le_bytes());
        }
        OptionBNoStdExprAst::Const(name) => {
            hasher.update(&[0x03]);
            hasher.update(&(name.len() as u64).to_le_bytes());
            hasher.update(name.as_bytes());
        }
        OptionBNoStdExprAst::ConstLevels(name, levels) => {
            hasher.update(&[0x0b]);
            hasher.update(&(name.len() as u64).to_le_bytes());
            hasher.update(name.as_bytes());
            hasher.update(&(levels.len() as u64).to_le_bytes());
            for lvl in levels {
                hash_level_ast(hasher, lvl);
            }
        }
        OptionBNoStdExprAst::App(f, a) => {
            hasher.update(&[0x04]);
            hash_expr_ast(hasher, f);
            hash_expr_ast(hasher, a);
        }
        OptionBNoStdExprAst::Lam { ty, body } => {
            hasher.update(&[0x05]);
            hash_expr_ast(hasher, ty);
            hash_expr_ast(hasher, body);
        }
        OptionBNoStdExprAst::ForallE { ty, body } => {
            hasher.update(&[0x06]);
            hash_expr_ast(hasher, ty);
            hash_expr_ast(hasher, body);
        }
        OptionBNoStdExprAst::LetE { ty, val, body } => {
            hasher.update(&[0x07]);
            hash_expr_ast(hasher, ty);
            hash_expr_ast(hasher, val);
            hash_expr_ast(hasher, body);
        }
        OptionBNoStdExprAst::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            hasher.update(&[0x08]);
            hasher.update(&(type_name.len() as u64).to_le_bytes());
            hasher.update(type_name.as_bytes());
            hasher.update(&idx.to_le_bytes());
            hash_expr_ast(hasher, struct_expr);
        }
        OptionBNoStdExprAst::NatVal(val) => {
            hasher.update(&[0x09]);
            hasher.update(&(val.len() as u64).to_le_bytes());
            hasher.update(val.as_bytes());
        }
        OptionBNoStdExprAst::StrVal(val) => {
            hasher.update(&[0x0a]);
            hasher.update(&(val.len() as u64).to_le_bytes());
            hasher.update(val.as_bytes());
        }
    }
}

fn hash_symbol_key(hasher: &mut blake3::Hasher, isa: &str, sym: &str) {
    hasher.update(&(isa.len() as u64).to_le_bytes());
    hasher.update(isa.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(&(sym.len() as u64).to_le_bytes());
    hasher.update(sym.as_bytes());
    hasher.update(&[0u8]);
}

/// Computes canonical domain-separated BLAKE3-256 over the consumer admission policy (every
/// expected statement AND every code binding) and the pinned `base_closure_blake3`.
pub fn compute_expected_statements_blake3(
    policy: EvalAdmissionPolicy<'_>,
    base_closure_blake3: &[u8; 32],
) -> [u8; 32] {
    let EvalAdmissionPolicy {
        expected_statements,
        symbol_bindings,
    } = policy;
    let mut hasher = blake3::Hasher::new();
    hasher.update(AGENT_EVAL_STMT_PIN_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(base_closure_blake3);
    hasher.update(&(expected_statements.len() as u64).to_le_bytes());
    for ((isa, sym), ast) in expected_statements {
        hash_symbol_key(&mut hasher, isa, sym);
        hash_expr_ast(&mut hasher, ast);
    }
    hasher.update(&(symbol_bindings.len() as u64).to_le_bytes());
    for ((isa, sym), binding) in symbol_bindings {
        let DeltaCodeBinding {
            code_def,
            code_layout,
            meaning_closure_blake3,
        } = binding;
        hash_symbol_key(&mut hasher, isa, sym);
        hasher.update(&(code_def.len() as u64).to_le_bytes());
        hasher.update(code_def.as_bytes());
        hasher.update(&[match code_layout {
            noble_verify_core::option_b_dag::ByteListLayout::FlatU8 => 0u8,
            noble_verify_core::option_b_dag::ByteListLayout::ChunkedListU8 => 1u8,
        }]);
        hasher.update(meaning_closure_blake3);
    }
    *hasher.finalize().as_bytes()
}

fn hash_opt_bytes32(hasher: &mut blake3::Hasher, opt: &Option<[u8; 32]>) {
    match opt {
        None => {
            hasher.update(&[0u8]);
        }
        Some(bytes) => {
            hasher.update(&[1u8]);
            hasher.update(bytes);
        }
    }
}

fn custody_tag(custody: ReleaseKeyCustodyProfile) -> u8 {
    match custody {
        ReleaseKeyCustodyProfile::ProductionRelease => 0x01,
        ReleaseKeyCustodyProfile::DevTestOnly => 0x02,
    }
}

/// Computes canonical domain-separated BLAKE3-256 over the complete [`NpkgV3Auth`]
/// policy (mode tag, LMS/HSS public key bytes, signature bytes, custody profile,
/// and all optional pins). Zero `..` wildcards so adding any field is a compile error.
pub fn compute_auth_blake3(auth: &NpkgV3Auth<'_>) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(AGENT_EVAL_AUTH_PIN_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            hasher.update(&[0x01]);
            hash_opt_bytes32(&mut hasher, expected_spec_id);
            hash_opt_bytes32(&mut hasher, expected_exec_text_blake3);
            hash_opt_bytes32(&mut hasher, expected_artifact_blake3);
        }
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            hasher.update(&[0x02, custody_tag(*custody)]);
            let pk = pubkey.to_bytes();
            let sig = signature.to_bytes();
            hasher.update(&(pk.len() as u64).to_le_bytes());
            hasher.update(&pk);
            hasher.update(&(sig.len() as u64).to_le_bytes());
            hasher.update(&sig);
        }
        NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            hasher.update(&[0x03, custody_tag(*custody)]);
            let pk = pubkey.to_bytes();
            let sig = signature.to_bytes();
            hasher.update(&(pk.len() as u64).to_le_bytes());
            hasher.update(&pk);
            hasher.update(&(sig.len() as u64).to_le_bytes());
            hasher.update(&sig);
        }
        NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            hasher.update(&[0x04, custody_tag(*custody)]);
            let pk = pubkey.to_bytes();
            let sig = signature.to_bytes();
            hasher.update(&(pk.len() as u64).to_le_bytes());
            hasher.update(&pk);
            hasher.update(&(sig.len() as u64).to_le_bytes());
            hasher.update(&sig);
        }
    }
    *hasher.finalize().as_bytes()
}

/// Computes canonical domain-separated BLAKE3-256 over the authentication *identity*
/// (mode tag, custody profile, LMS/HSS public key, and optional pins — excluding ephemeral
/// per-container OTS signature bytes so repackaged containers signed by the SAME pinned
/// authority can hit early-cutoff AFTER live signature + structural verification).
fn compute_auth_identity_blake3(auth: &NpkgV3Auth<'_>) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(AGENT_EVAL_AUTH_IDENTITY_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            hasher.update(&[0x01]);
            hash_opt_bytes32(&mut hasher, expected_spec_id);
            hash_opt_bytes32(&mut hasher, expected_exec_text_blake3);
            hash_opt_bytes32(&mut hasher, expected_artifact_blake3);
        }
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature: _,
            custody,
        } => {
            hasher.update(&[0x02, custody_tag(*custody)]);
            let pk = pubkey.to_bytes();
            hasher.update(&(pk.len() as u64).to_le_bytes());
            hasher.update(&pk);
        }
        NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature: _,
            custody,
        } => {
            hasher.update(&[0x03, custody_tag(*custody)]);
            let pk = pubkey.to_bytes();
            hasher.update(&(pk.len() as u64).to_le_bytes());
            hasher.update(&pk);
        }
        NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature: _,
            custody,
        } => {
            hasher.update(&[0x04, custody_tag(*custody)]);
            let pk = pubkey.to_bytes();
            hasher.update(&(pk.len() as u64).to_le_bytes());
            hasher.update(&pk);
        }
    }
    *hasher.finalize().as_bytes()
}

fn compute_symbols_memo_digest(symbols: &[VerifiedEvalSymbol]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-agent-eval-syms/v1\0");
    hasher.update(&(symbols.len() as u64).to_le_bytes());
    for sym in symbols {
        let VerifiedEvalSymbol {
            name,
            isa,
            exec_offset,
            size_bytes,
            stack_bound_bytes,
            spec_id,
            artifact_blake3,
            nld1_blake3,
            target_root,
        } = sym;
        hasher.update(&(name.len() as u64).to_le_bytes());
        hasher.update(name.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(isa.as_str().as_bytes());
        hasher.update(&[0u8]);
        hasher.update(&exec_offset.to_le_bytes());
        hasher.update(&size_bytes.to_le_bytes());
        hasher.update(&stack_bound_bytes.to_le_bytes());
        hasher.update(spec_id);
        hasher.update(artifact_blake3);
        hasher.update(nld1_blake3);
        hasher.update(&(target_root.len() as u64).to_le_bytes());
        hasher.update(target_root.as_bytes());
    }
    *hasher.finalize().as_bytes()
}

fn build_proof_memo_key(
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    stmt_blake3: &[u8; 32],
    auth_identity_blake3: &[u8; 32],
    exec_text_blake3: &[u8; 32],
    symbols_digest: &[u8; 32],
) -> ProofMemoKey {
    let mut hasher = blake3::Hasher::new();
    hasher.update(AGENT_EVAL_MEMO_SEM_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(stmt_blake3);
    hasher.update(auth_identity_blake3);
    hasher.update(exec_text_blake3);
    hasher.update(symbols_digest);
    let sem_digest = *hasher.finalize().as_bytes();
    ProofMemoKey {
        spec_id: noble_verify_core::encode_hex(spec_id),
        contract_id: noble_verify_core::encode_hex(contract_id),
        abi_id: noble_verify_core::encode_hex(abi_id),
        semantics_blake3: noble_verify_core::encode_hex(&sem_digest),
    }
}

fn npkg_isa_matches_revocation_str(isa: NpkgCoreIsaProfile, rev_isa: &str) -> bool {
    if rev_isa == isa.as_str() {
        return true;
    }
    match isa {
        NpkgCoreIsaProfile::X86_64Baseline => rev_isa == "x86_64_baseline",
        NpkgCoreIsaProfile::X86_64Avx2 => rev_isa == "x86_64_avx2",
        NpkgCoreIsaProfile::X86_64Avx512Vl => {
            rev_isa == "x86_64_avx512" || rev_isa == "x86_64_avx512vl"
        }
        NpkgCoreIsaProfile::Aarch64Neon => rev_isa == "aarch64",
        NpkgCoreIsaProfile::Riscv64 => rev_isa == "riscv64",
        NpkgCoreIsaProfile::Wasm32 => rev_isa == "wasm32",
    }
}

fn canonical_revocation_isa_label(isa: NpkgCoreIsaProfile) -> &'static str {
    match isa {
        NpkgCoreIsaProfile::X86_64Baseline => "x86_64_baseline",
        NpkgCoreIsaProfile::X86_64Avx2 => "x86_64_avx2",
        NpkgCoreIsaProfile::X86_64Avx512Vl => "x86_64_avx512",
        NpkgCoreIsaProfile::Aarch64Neon => "aarch64",
        NpkgCoreIsaProfile::Riscv64 => "riscv64",
        NpkgCoreIsaProfile::Wasm32 => "wasm32",
    }
}

/// Defense-in-depth re-check of `auth` digest and optional pins on every warm cache hit.
fn check_warm_auth_pins(
    auth: &NpkgV3Auth<'_>,
    expected_auth_blake3: &[u8; 32],
    hit: &VerifiedEvalHandle,
) -> Result<(), crate::error::Failure> {
    if hit.auth_blake3() != expected_auth_blake3 {
        return Err(crate::error::Failure::new(
            E_EVAL_LMS_INVALID,
            "warm cache handle auth_blake3 disagrees with request auth policy",
        ));
    }
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id,
            expected_exec_text_blake3,
            expected_artifact_blake3,
        } => {
            if let Some(exp) = expected_spec_id {
                if hit.spec_id() != exp {
                    return Err(crate::error::Failure::new(
                        E_EVAL_PAYLOAD_TAMPERED,
                        "warm cache handle spec_id disagrees with expected_spec_id pin",
                    ));
                }
            }
            if let Some(exp) = expected_exec_text_blake3 {
                if hit.exec_text_blake3() != exp {
                    return Err(crate::error::Failure::new(
                        E_EVAL_PAYLOAD_TAMPERED,
                        "warm cache handle exec_text_blake3 disagrees with expected_exec_text_blake3 pin",
                    ));
                }
            }
            if let Some(exp) = expected_artifact_blake3 {
                if hit.artifact_blake3() != exp {
                    return Err(crate::error::Failure::new(
                        E_EVAL_PAYLOAD_TAMPERED,
                        "warm cache handle artifact_blake3 disagrees with expected_artifact_blake3 pin",
                    ));
                }
            }
            Ok(())
        }
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        }
        | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        }
        | NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey: _,
            signature: _,
            custody: _,
        } => Ok(()),
    }
}

fn check_auth_dev_key_firewall(
    auth: &NpkgV3Auth<'_>,
    grant: &EvalCapGrant,
) -> Result<(), crate::error::Failure> {
    if !grant.reject_dev_keys {
        return Ok(());
    }
    match auth {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: _,
            expected_artifact_blake3: _,
        } => Ok(()),
        NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey,
            signature: _,
            custody,
        }
        | NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature: _,
            custody,
        } => {
            if is_dev_ci_lms_pubkey(pubkey) {
                return Err(crate::error::Failure::new(
                    E_EVAL_DEV_KEY_FORBIDDEN,
                    "CI dev LMS public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden by EvalCapGrant",
                ));
            }
            if *custody != ReleaseKeyCustodyProfile::ProductionRelease {
                return Err(crate::error::Failure::new(
                    E_EVAL_DEV_KEY_FORBIDDEN,
                    "EvalCapGrant.reject_dev_keys requires ReleaseKeyCustodyProfile::ProductionRelease",
                ));
            }
            Ok(())
        }
        NpkgV3Auth::PinnedHssSignatureV3 {
            pubkey,
            signature: _,
            custody,
        } => {
            if is_dev_ci_hss_pubkey(pubkey) {
                return Err(crate::error::Failure::new(
                    E_EVAL_DEV_KEY_FORBIDDEN,
                    "CI dev HSS root public key (DEV_CI_LMS_PUBKEY_BLAKE3) is forbidden by EvalCapGrant",
                ));
            }
            if *custody != ReleaseKeyCustodyProfile::ProductionRelease {
                return Err(crate::error::Failure::new(
                    E_EVAL_DEV_KEY_FORBIDDEN,
                    "EvalCapGrant.reject_dev_keys requires ReleaseKeyCustodyProfile::ProductionRelease",
                ));
            }
            Ok(())
        }
    }
}

fn target_isa_for_profile(profile: NpkgCoreIsaProfile) -> Option<TargetIsa> {
    match profile {
        NpkgCoreIsaProfile::X86_64Baseline
        | NpkgCoreIsaProfile::X86_64Avx2
        | NpkgCoreIsaProfile::X86_64Avx512Vl => Some(TargetIsa::X86_64),
        NpkgCoreIsaProfile::Aarch64Neon => Some(TargetIsa::Aarch64),
        NpkgCoreIsaProfile::Riscv64 => Some(TargetIsa::Riscv64),
        NpkgCoreIsaProfile::Wasm32 => None,
    }
}

/// Explicitly validates ELF64 W^X invariants (`PF_W & PF_X == 0`), rejects executable
/// `PT_GNU_STACK` (`PF_X`), and rejects forbidden dynamic/TLS segments (`PT_INTERP`, `PT_TLS`)
/// on a single ELF64 payload slice.
fn check_single_elf_payload_wx(
    payload: &[u8],
    isa_profile: NpkgCoreIsaProfile,
) -> Result<(), crate::error::Failure> {
    if !payload.starts_with(&ELF_MAGIC) {
        return Ok(());
    }
    let Some(target_isa) = target_isa_for_profile(isa_profile) else {
        return Err(crate::error::Failure::new(
            E_EVAL_ISA_FORBIDDEN,
            "ELF64 payload is invalid for non-ELF ISA profile",
        ));
    };
    let ehdr = parse_elf64_header_for_isa(payload, target_isa).map_err(|e| {
        crate::error::Failure::new(
            E_EVAL_PAYLOAD_TAMPERED,
            format!("invalid ELF64 payload header: {e:?}"),
        )
    })?;
    let phoff = usize::try_from(ehdr.e_phoff).map_err(|_| {
        crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "e_phoff exceeds usize")
    })?;
    let phent = usize::from(ELF64_PHENTSIZE);
    for idx in 0..usize::from(ehdr.e_phnum) {
        let base = idx
            .checked_mul(phent)
            .and_then(|o| phoff.checked_add(o))
            .ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "phdr offset overflow")
            })?;
        let p_type = read_u32_le(payload, base).ok_or_else(|| {
            crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "phdr p_type truncated")
        })?;
        let p_flags = read_u32_le(payload, base.saturating_add(4)).ok_or_else(|| {
            crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "phdr p_flags truncated")
        })?;
        if p_type == PT_INTERP {
            return Err(crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("ELF64 phdr[{idx}] has forbidden PT_INTERP segment"),
            ));
        }
        if p_type == PT_TLS {
            return Err(crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("ELF64 phdr[{idx}] has forbidden PT_TLS segment"),
            ));
        }
        if p_type == PT_GNU_STACK && (p_flags & PF_X) != 0 {
            return Err(crate::error::Failure::new(
                E_EVAL_WX_VIOLATION,
                format!("ELF64 PT_GNU_STACK[{idx}] has forbidden executable PF_X flag 0x{p_flags:x}"),
            ));
        }
        if p_type == PT_LOAD && (p_flags & PF_W) != 0 && (p_flags & PF_X) != 0 {
            return Err(crate::error::Failure::new(
                E_EVAL_WX_VIOLATION,
                format!("ELF64 PT_LOAD[{idx}] has forbidden W+X flags 0x{p_flags:x}"),
            ));
        }
    }
    Ok(())
}

/// Explicitly validates ELF64 W^X + segment-type invariants on BOTH SingleIsa ELF64 payloads
/// AND FatMultiIsa `NFAT` multi-ISA directories (auditing EVERY embedded ISA ELF slice).
fn check_elf_payload_wx(
    payload: &[u8],
    isa_profile: NpkgCoreIsaProfile,
) -> Result<(), crate::error::Failure> {
    if payload.starts_with(&NFAT_MAGIC) {
        let nfat_hdr = parse_nfat_header(payload).map_err(|e| {
            crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("invalid NFAT FatMultiIsa header: {e:?}"),
            )
        })?;
        let slice_count = usize::try_from(nfat_hdr.slice_count).map_err(|_| {
            crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice_count overflow")
        })?;
        let payload_len_u64 = u64::try_from(payload.len()).map_err(|_| {
            crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT payload len overflow")
        })?;
        let mut entries: Vec<NfatSliceEntry> = Vec::with_capacity(slice_count);
        let mut isas: Vec<NpkgCoreIsaProfile> = Vec::with_capacity(slice_count);
        for idx in 0..slice_count {
            let entry =
                parse_nfat_slice_record(payload, idx, nfat_hdr.slice_count).map_err(|e| {
                    crate::error::Failure::new(
                        E_EVAL_PAYLOAD_TAMPERED,
                        format!("invalid NFAT slice record[{idx}]: {e:?}"),
                    )
                })?;
            let slice_isa =
                NpkgCoreIsaProfile::from_wire_id(entry.isa_wire_id).ok_or_else(|| {
                    crate::error::Failure::new(
                        E_EVAL_ISA_FORBIDDEN,
                        format!("NFAT slice record[{idx}] has unknown ISA wire_id {}", entry.isa_wire_id),
                    )
                })?;
            entries.push(entry);
            isas.push(slice_isa);
        }
        let _ = verify_nfat_slice_table_and_zero_gaps(
            payload,
            nfat_hdr.dir_end,
            &entries,
            NFAT_SLICE_ALIGN_8,
            payload_len_u64,
        )
        .map_err(|e| {
            crate::error::Failure::new(
                E_EVAL_PAYLOAD_TAMPERED,
                format!("NFAT slice table / zero-gap audit failed: {e:?}"),
            )
        })?;
        for (entry, slice_isa) in entries.iter().zip(isas.iter().copied()) {
            let start = usize::try_from(entry.offset).map_err(|_| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice offset overflow")
            })?;
            let len = usize::try_from(entry.len).map_err(|_| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice len overflow")
            })?;
            let end = start.checked_add(len).ok_or_else(|| {
                crate::error::Failure::new(E_EVAL_PAYLOAD_TAMPERED, "NFAT slice end overflow")
            })?;
            let slice_bytes = payload.get(start..end).ok_or_else(|| {
                crate::error::Failure::new(
                    E_EVAL_PAYLOAD_TAMPERED,
                    format!("NFAT slice [{start}..{end}) out of payload bounds {}", payload.len()),
                )
            })?;
            check_single_elf_payload_wx(slice_bytes, slice_isa)?;
        }
        return Ok(());
    }
    check_single_elf_payload_wx(payload, isa_profile)
}

/// Re-asserts zero unverified executable gap bytes across `exec_text` (defense in depth
/// beyond `verify_npkg_v3_and_admit`).
fn check_zero_unverified_rx_gaps(
    exec_text: &[u8],
    symbols: &[VerifiedEvalSymbol],
) -> Result<(), crate::error::Failure> {
    let mut covered = vec![false; exec_text.len()];
    for sym in symbols {
        let start = usize::try_from(sym.exec_offset).map_err(|_| {
            crate::error::Failure::new(E_EVAL_UNVERIFIED_RX_GAP, "symbol offset overflow")
        })?;
        let len = usize::try_from(sym.size_bytes).map_err(|_| {
            crate::error::Failure::new(E_EVAL_UNVERIFIED_RX_GAP, "symbol size overflow")
        })?;
        let end = start.checked_add(len).ok_or_else(|| {
            crate::error::Failure::new(E_EVAL_UNVERIFIED_RX_GAP, "symbol end overflow")
        })?;
        if end > exec_text.len() {
            return Err(crate::error::Failure::new(
                E_EVAL_UNVERIFIED_RX_GAP,
                format!("symbol `{}` span [{start}..{end}) exceeds exec_text len {}", sym.name(), exec_text.len()),
            ));
        }
        for slot in &mut covered[start..end] {
            if *slot {
                return Err(crate::error::Failure::new(
                    E_EVAL_UNVERIFIED_RX_GAP,
                    format!("overlapping verified symbol spans in exec_text near `{}`", sym.name()),
                ));
            }
            *slot = true;
        }
    }
    let is_x86 = symbols.iter().all(|s| {
        matches!(
            s.isa,
            NpkgCoreIsaProfile::X86_64Baseline
                | NpkgCoreIsaProfile::X86_64Avx2
                | NpkgCoreIsaProfile::X86_64Avx512Vl
        )
    });
    for (idx, &byte) in exec_text.iter().enumerate() {
        if !covered[idx] {
            let allowed_pad = if is_x86 {
                byte == 0x90 || byte == 0xcc || byte == 0x00
            } else {
                byte == 0x00
            };
            if !allowed_pad {
                return Err(crate::error::Failure::new(
                    E_EVAL_UNVERIFIED_RX_GAP,
                    format!("unverified executable gap byte 0x{byte:02x} at exec_text+{idx}"),
                ));
            }
        }
    }
    Ok(())
}

fn map_v3_err_to_eval(err: &noble_verify_core::npkg_v3_core::NpkgV3Error) -> crate::error::Failure {
    let code = match err.kind {
        NpkgV3ErrorKind::LegacyUnreplayedRetired => E_EVAL_LEGACY_UNREPLAYED,
        NpkgV3ErrorKind::DevKeyForbidden => E_EVAL_DEV_KEY_FORBIDDEN,
        NpkgV3ErrorKind::UnboundStatement => E_EVAL_UNBOUND_STATEMENT,
        // Code-binding, authentication and host-architecture refusals keep their precise
        // `.npkg` v3 code.
        NpkgV3ErrorKind::BindingRequired
        | NpkgV3ErrorKind::CodeBindingMismatch
        | NpkgV3ErrorKind::CodeNotReferenced
        | NpkgV3ErrorKind::MeaningClosureMismatch
        | NpkgV3ErrorKind::Unauthenticated
        | NpkgV3ErrorKind::ExecArchAbsent => err.code,
        NpkgV3ErrorKind::LmsSignatureInvalid => E_EVAL_LMS_INVALID,
        NpkgV3ErrorKind::ReplayFailed => {
            if err.message.contains("STMT_MISMATCH")
                || err.message.contains("statement")
                || err.message.contains("expected_stmt")
            {
                E_EVAL_UNBOUND_STATEMENT
            } else {
                E_EVAL_REPLAY_FAILED
            }
        }
        NpkgV3ErrorKind::ProofTampered
        | NpkgV3ErrorKind::ArtifactBindingMismatch
        | NpkgV3ErrorKind::SpecIdMismatch => E_EVAL_PAYLOAD_TAMPERED,
        NpkgV3ErrorKind::MissingEmbeddedNld1
        | NpkgV3ErrorKind::UnverifiedForbidden
        | NpkgV3ErrorKind::UnreplayedForbiddenByDefault => E_EVAL_REPLAY_FAILED,
        NpkgV3ErrorKind::StructuralInvalid => {
            if err.message.contains("W+X")
                || err.message.contains("W^X")
                || err.message.contains("PT_GNU_STACK")
                || err.message.contains("PF_W")
                || err.message.contains("WxViolation")
            {
                E_EVAL_WX_VIOLATION
            } else if err.message.contains("gap")
                || err.message.contains("unverified")
                || err.message.contains("padding")
            {
                E_EVAL_UNVERIFIED_RX_GAP
            } else {
                E_EVAL_PAYLOAD_TAMPERED
            }
        }
    };
    crate::error::Failure::new(code, err.message.clone())
}

/// Bounded content-addressed LRU cache for verified handles (`(npkg_blake3, stmt_blake3)`).
struct BoundedLruHandleCache {
    capacity: usize,
    entries: BTreeMap<EvalCacheKey, VerifiedEvalHandle>,
    order: VecDeque<EvalCacheKey>,
}

impl BoundedLruHandleCache {
    fn new(capacity: usize) -> Result<Self, crate::error::Failure> {
        if capacity == 0 || capacity > MAX_EVAL_CACHE_CAPACITY {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!("eval cache capacity {capacity} must be in 1..={MAX_EVAL_CACHE_CAPACITY}"),
            ));
        }
        Ok(Self {
            capacity,
            entries: BTreeMap::new(),
            order: VecDeque::with_capacity(capacity),
        })
    }

    fn len(&self) -> usize {
        self.entries.len()
    }

    fn capacity(&self) -> usize {
        self.capacity
    }

    fn get(&mut self, key: &EvalCacheKey) -> Option<VerifiedEvalHandle> {
        let hit = self.entries.get(key)?.clone();
        if let Some(pos) = self.order.iter().position(|k| k == key) {
            let _ = self.order.remove(pos);
        }
        self.order.push_back(*key);
        Some(hit)
    }

    fn insert(&mut self, key: EvalCacheKey, handle: VerifiedEvalHandle) {
        if self.entries.contains_key(&key) {
            if let Some(pos) = self.order.iter().position(|k| k == &key) {
                let _ = self.order.remove(pos);
            }
            self.entries.insert(key, handle);
            self.order.push_back(key);
            return;
        }
        while self.entries.len() >= self.capacity {
            if let Some(evicted) = self.order.pop_front() {
                let _ = self.entries.remove(&evicted);
            } else {
                break;
            }
        }
        self.entries.insert(key, handle);
        self.order.push_back(key);
    }
    fn remove_matching<F>(&mut self, mut predicate: F) -> usize
    where
        F: FnMut(&VerifiedEvalHandle) -> bool,
    {
        let doomed: Vec<EvalCacheKey> = self
            .entries
            .iter()
            .filter_map(|(k, h)| if predicate(h) { Some(*k) } else { None })
            .collect();
        let count = doomed.len();
        for key in doomed {
            let _ = self.entries.remove(&key);
            if let Some(pos) = self.order.iter().position(|k| k == &key) {
                let _ = self.order.remove(pos);
            }
        }
        count
    }
}

#[derive(Clone, Debug)]
struct RegisteredParetoCandidate {
    handle: VerifiedEvalHandle,
    meta: ParetoCandidateMeta,
}

/// Sub-2 ms Proof-Carrying AI `eval()` Runtime.
///
/// Replays every `.npkg` v3 payload through `#![no_std]` `NoStdLeanKernel` with strict
/// consumer-owned statement binding before admission, caches verified handles by
/// `(npkg_blake3, stmt_blake3, auth_blake3)` in a bounded LRU cache, and integrates:
/// - **Early-Cutoff Proof Memoization (`ProofMemoCache`)**: avoids redundant CIC replay for
///   unchanged verified `(spec_id, contract_id, abi_id, stmt_blake3, auth_identity, exec_text)`
///   while re-verifying structure, LMS/HSS signatures, W^X, revocation, and capability grants;
/// - **Multi-Tenant Shared RX Deduplication (`SharedRxDedupTable`)**: maps 1 shared RX entry
///   keyed by `(spec_id, exec_text_blake3)` across `N` tenants with independent capability checks;
/// - **SP 800-208 LMS-Signed Revocation & Pareto Failover (`LmsRevocationFailover`)**: enforces
///   signed revocations on every cold/warm/early-cutoff `eval()` and automatically fails over to
///   the next highest-ranked verified Pareto candidate for the same `spec_id` (or fails closed
///   with `E_EVAL_REVOKED`).
pub struct AgentEvalRuntime {
    cache: BoundedLruHandleCache,
    proof_memo: ProofMemoCache,
    memo_handles: BTreeMap<ProofMemoKey, VerifiedEvalHandle>,
    memo_order: VecDeque<ProofMemoKey>,
    rx_dedup: SharedRxDedupTable,
    revocation_authority_pk: Option<LmsPublicKey>,
    applied_revocations: Vec<PolicyRevocationPayload>,
    pareto_candidates: BTreeMap<[u8; 32], Vec<RegisteredParetoCandidate>>,
    cold_admissions: u64,
    warm_hits: u64,
    early_cutoff_hits: u64,
    revocation_failovers: u64,
}

impl AgentEvalRuntime {
    pub fn with_capacity(max_cache_entries: usize) -> Result<Self, crate::error::Failure> {
        Ok(Self {
            cache: BoundedLruHandleCache::new(max_cache_entries)?,
            proof_memo: ProofMemoCache::new(max_cache_entries),
            memo_handles: BTreeMap::new(),
            memo_order: VecDeque::with_capacity(max_cache_entries),
            rx_dedup: SharedRxDedupTable::new(),
            revocation_authority_pk: None,
            applied_revocations: Vec::new(),
            pareto_candidates: BTreeMap::new(),
            cold_admissions: 0,
            warm_hits: 0,
            early_cutoff_hits: 0,
            revocation_failovers: 0,
        })
    }

    pub fn new() -> Self {
        Self {
            cache: BoundedLruHandleCache {
                capacity: DEFAULT_EVAL_CACHE_CAPACITY,
                entries: BTreeMap::new(),
                order: VecDeque::with_capacity(DEFAULT_EVAL_CACHE_CAPACITY),
            },
            proof_memo: ProofMemoCache::new(DEFAULT_EVAL_CACHE_CAPACITY),
            memo_handles: BTreeMap::new(),
            memo_order: VecDeque::with_capacity(DEFAULT_EVAL_CACHE_CAPACITY),
            rx_dedup: SharedRxDedupTable::new(),
            revocation_authority_pk: None,
            applied_revocations: Vec::new(),
            pareto_candidates: BTreeMap::new(),
            cold_admissions: 0,
            warm_hits: 0,
            early_cutoff_hits: 0,
            revocation_failovers: 0,
        }
    }

    /// Pin the SP 800-208 LMS public key authorized to sign policy revocations.
    pub fn with_revocation_authority(mut self, authority_pk: LmsPublicKey) -> Self {
        self.revocation_authority_pk = Some(authority_pk);
        self
    }

    /// Update/set the pinned SP 800-208 LMS revocation authority public key.
    pub fn set_revocation_authority(&mut self, authority_pk: LmsPublicKey) {
        self.revocation_authority_pk = Some(authority_pk);
    }

    pub fn cache_len(&self) -> usize {
        self.cache.len()
    }

    pub fn cache_capacity(&self) -> usize {
        self.cache.capacity()
    }

    pub const fn cold_admissions(&self) -> u64 {
        self.cold_admissions
    }

    pub const fn warm_hits(&self) -> u64 {
        self.warm_hits
    }

    pub const fn early_cutoff_hits(&self) -> u64 {
        self.early_cutoff_hits
    }

    pub const fn revocation_failovers(&self) -> u64 {
        self.revocation_failovers
    }

    pub fn proof_memo_cache(&self) -> &ProofMemoCache {
        &self.proof_memo
    }

    pub fn rx_dedup_table(&self) -> &SharedRxDedupTable {
        &self.rx_dedup
    }

    pub fn applied_revocations(&self) -> &[PolicyRevocationPayload] {
        &self.applied_revocations
    }

    /// Check whether `handle` matches ANY verified LMS policy revocation (by `artifact_blake3`,
    /// `exec_text_blake3`, symbol `isa`, or `checker_id`).
    fn revocation_reason_for_handle(
        revocations: &[PolicyRevocationPayload],
        handle: &VerifiedEvalHandle,
    ) -> Option<String> {
        if revocations.is_empty() {
            return None;
        }
        let art_hex = noble_verify_core::encode_hex(handle.artifact_blake3());
        let text_hex = noble_verify_core::encode_hex(handle.exec_text_blake3());
        for rev in revocations {
            if rev
                .revoked_artifact_blake3s
                .iter()
                .any(|d| d == &art_hex || d == &text_hex)
            {
                return Some(format!(
                    "artifact/exec_text revoked by `{}` ({})",
                    rev.revocation_id, rev.reason
                ));
            }
            if rev
                .revoked_checker_ids
                .iter()
                .any(|c| c == AGENT_EVAL_CHECKER_ID)
            {
                return Some(format!(
                    "checker `{AGENT_EVAL_CHECKER_ID}` quarantined by `{}` ({})",
                    rev.revocation_id, rev.reason
                ));
            }
            for sym in handle.symbols() {
                let sym_art_hex = noble_verify_core::encode_hex(sym.artifact_blake3());
                if rev
                    .revoked_artifact_blake3s
                    .iter()
                    .any(|d| d == &sym_art_hex)
                {
                    return Some(format!(
                        "symbol `{}` artifact revoked by `{}` ({})",
                        sym.name(),
                        rev.revocation_id,
                        rev.reason
                    ));
                }
                if rev
                    .revoked_isas
                    .iter()
                    .any(|r_isa| npkg_isa_matches_revocation_str(sym.isa(), r_isa))
                {
                    return Some(format!(
                        "symbol `{}` ISA `{}` revoked by `{}` ({})",
                        sym.name(),
                        sym.isa().as_str(),
                        rev.revocation_id,
                        rev.reason
                    ));
                }
            }
        }
        None
    }

    /// Authenticate and apply an SP 800-208 LMS-signed [`SignedPolicyRevocation`].
    ///
    /// Rejects unsigned, unpinned, wrong-key, or 1-bit tampered revocations fail-closed with
    /// `E_EVAL_REVOCATION_SIG_INVALID` without modifying cache or revocation state.
    /// Immediately evicts any revoked cached handles, memo entries, and shared RX mappings.
    pub fn apply_signed_revocation(
        &mut self,
        signed: &SignedPolicyRevocation,
    ) -> Result<PolicyRevocationPayload, crate::error::Failure> {
        let Some(ref authority_pk) = self.revocation_authority_pk else {
            return Err(crate::error::Failure::new(
                E_EVAL_REVOCATION_SIG_INVALID,
                "no pinned SP 800-208 LMS revocation authority configured on AgentEvalRuntime",
            ));
        };
        if self.applied_revocations.len() >= MAX_EVAL_REVOCATIONS {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!("revocation registry reached hard cap {MAX_EVAL_REVOCATIONS}"),
            ));
        }
        let payload = signed.verify_against(authority_pk).map_err(|e| {
            crate::error::Failure::new(E_EVAL_REVOCATION_SIG_INVALID, format!("{e}"))
        })?;
        self.applied_revocations.push(payload.clone());

        let rev_snapshot = self.applied_revocations.clone();
        let _ = self
            .cache
            .remove_matching(|h| Self::revocation_reason_for_handle(&rev_snapshot, h).is_some());

        let doomed_memo_keys: Vec<ProofMemoKey> = self
            .memo_handles
            .iter()
            .filter_map(|(k, h)| {
                if Self::revocation_reason_for_handle(&rev_snapshot, h).is_some() {
                    Some(k.clone())
                } else {
                    None
                }
            })
            .collect();
        for key in doomed_memo_keys {
            let _ = self.memo_handles.remove(&key);
            let _ = self.proof_memo.remove_key(&key);
            if let Some(pos) = self.memo_order.iter().position(|k| k == &key) {
                let _ = self.memo_order.remove(pos);
            }
        }

        for art in &payload.revoked_artifact_blake3s {
            let _ = self.rx_dedup.revoke_artifact(art);
        }
        Ok(payload)
    }

    /// Attempt a fail-closed early-cutoff proof memoization hit for a container whose
    /// `(npkg_blake3)` missed the exact LRU cache (e.g., repackaged metadata) while preserving
    /// identical verified `(spec_id, contract_id, abi_id, exec_text, symbols, NLD1, policy, auth)`.
    ///
    /// Strictly verifies container structure, SP 800-208 LMS/HSS signature (or optional pins),
    /// W^X, zero RX gaps, exact symbol & NLD1 hashes, revocation state, and `EvalCapGrant`
    /// BEFORE returning a memoized handle (ZERO false hits on any tamper or auth change).
    fn try_early_cutoff_memo_hit(
        &mut self,
        npkg_bytes: &[u8],
        stmt_blake3: &[u8; 32],
        auth: &NpkgV3Auth<'_>,
        auth_blake3: &[u8; 32],
        auth_identity_blake3: &[u8; 32],
        grant: &EvalCapGrant,
    ) -> Result<Option<VerifiedEvalHandle>, crate::error::Failure> {
        if self.memo_handles.is_empty() {
            return Ok(None);
        }
        let Ok(s) = verify_npkg_v3_structural_bytes(npkg_bytes) else {
            return Ok(None);
        };
        let mut syms = Vec::with_capacity(s.symbols().len());
        for (flat_sym, proof_entry) in s.symbols().iter().zip(s.proof_entries().iter()) {
            syms.push(VerifiedEvalSymbol {
                name: flat_sym.name().to_string(),
                isa: proof_entry.isa_profile(),
                exec_offset: flat_sym.exec_offset(),
                size_bytes: flat_sym.size_bytes(),
                stack_bound_bytes: flat_sym.stack_bound_bytes(),
                spec_id: *proof_entry.spec_id(),
                artifact_blake3: *proof_entry.artifact_blake3(),
                nld1_blake3: *proof_entry.nld1_blake3(),
                target_root: proof_entry.target_root().to_string(),
            });
        }
        let syms_digest = compute_symbols_memo_digest(&syms);
        let memo_key = build_proof_memo_key(
            s.spec_id(),
            s.contract_id(),
            s.abi_id(),
            stmt_blake3,
            auth_identity_blake3,
            s.exec_text_blake3(),
            &syms_digest,
        );
        let Some(memo_handle) = self.memo_handles.get(&memo_key).cloned() else {
            return Ok(None);
        };
        if grant.reject_dev_keys && !memo_handle.dev_keys_rejected() {
            return Ok(None);
        }

        // Authenticate THIS exact container before allowing an early-cutoff hit.
        match auth {
            NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id,
                expected_exec_text_blake3,
                expected_artifact_blake3,
            } => {
                if expected_exec_text_blake3.is_none() && expected_artifact_blake3.is_none() {
                    return Ok(None);
                }
                if let Some(exp) = expected_spec_id {
                    if s.spec_id() != exp {
                        return Ok(None);
                    }
                }
                if let Some(exp) = expected_exec_text_blake3 {
                    if s.exec_text_blake3() != exp {
                        return Ok(None);
                    }
                }
                if let Some(exp) = expected_artifact_blake3 {
                    if s.artifact_blake3() != exp {
                        return Ok(None);
                    }
                }
            }
            NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey,
                signature,
                custody: _,
            } => {
                let msg = s.canonical_lms_signing_message_v3();
                if verify_lms_signature(pubkey, signature, &msg).is_err() {
                    return Ok(None);
                }
            }
            NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
                pubkey,
                signature,
                custody: _,
            } => {
                let msg = s.canonical_lms_signing_message_v3();
                if verify_lms_signature(pubkey, signature, &msg).is_err() {
                    return Ok(None);
                }
            }
            NpkgV3Auth::PinnedHssSignatureV3 {
                pubkey,
                signature,
                custody: _,
            } => {
                let msg = s.canonical_lms_signing_message_v3();
                if verify_hss_signature(pubkey, &msg, signature).is_err() {
                    return Ok(None);
                }
            }
        }

        // Verify W^X and zero RX gaps on THIS container's payload before early-cutoff reuse.
        if s.is_fat_multi_isa() {
            if !s.payload_slice().starts_with(&NFAT_MAGIC) {
                return Ok(None);
            }
            if check_elf_payload_wx(s.payload_slice(), NpkgCoreIsaProfile::X86_64Baseline).is_err()
            {
                return Ok(None);
            }
        } else if let Some(first_sym) = syms.first() {
            if check_elf_payload_wx(s.payload_slice(), first_sym.isa()).is_err() {
                return Ok(None);
            }
        }
        if check_zero_unverified_rx_gaps(s.exec_text_slice(), &syms).is_err() {
            return Ok(None);
        }

        // Exact byte-for-byte exec_text & symbol parity with the memoized verified handle.
        if memo_handle.exec_text_bytes() != s.exec_text_slice() || memo_handle.symbols() != syms {
            return Ok(None);
        }

        // Construct the container-bound handle carrying THIS container's exact digests.
        let npkg_blake3 = *blake3::hash(npkg_bytes).as_bytes();
        let reused = VerifiedEvalHandle {
            cache_key: EvalCacheKey::new(npkg_blake3, *stmt_blake3, *auth_blake3),
            spec_id: *s.spec_id(),
            contract_id: *s.contract_id(),
            abi_id: *s.abi_id(),
            artifact_blake3: *s.artifact_blake3(),
            exec_text_blake3: *s.exec_text_blake3(),
            exec_text_bytes: s.exec_text_slice().to_vec(),
            symbols: syms,
            cold_replay_us: memo_handle.cold_replay_us(),
            kernel_steps_used: memo_handle.kernel_steps_used(),
            replayed_symbol_count: memo_handle.replayed_symbol_count(),
            dev_keys_rejected: grant.reject_dev_keys,
            admitted: memo_handle.admitted(),
            independent_kernel_verified: memo_handle.independent_kernel_verified(),
        };

        // Fail-closed revocation check on BOTH the memoized handle and this container's artifact.
        if let Some(reason) = Self::revocation_reason_for_handle(&self.applied_revocations, &reused)
        {
            return Err(crate::error::Failure::new(E_EVAL_REVOKED, reason));
        }

        // Non-widening EvalCapGrant checks on every early-cutoff hit!
        for sym in reused.symbols() {
            if !grant.allows_isa(sym.isa()) {
                return Err(crate::error::Failure::new(
                    E_EVAL_ISA_FORBIDDEN,
                    format!(
                        "symbol `{}` ISA `{}` is forbidden by EvalCapGrant.allowed_isa",
                        sym.name(),
                        sym.isa().as_str()
                    ),
                ));
            }
        }
        if reused.kernel_steps_used() > grant.max_steps {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_STEPS_EXCEEDED,
                format!(
                    "replayed kernel steps {} exceed EvalCapGrant.max_steps {}",
                    reused.kernel_steps_used(),
                    grant.max_steps
                ),
            ));
        }

        match self.proof_memo.lookup_exact(&memo_key) {
            MemoLookupResult::Hit {
                entry: _,
                lookup_us: _,
                caller_reproofs: _,
            } => {
                if let Some(pos) = self.memo_order.iter().position(|k| k == &memo_key) {
                    let _ = self.memo_order.remove(pos);
                }
                self.memo_order.push_back(memo_key);
                self.cache.insert(reused.cache_key(), reused.clone());
                self.warm_hits = self.warm_hits.saturating_add(1);
                self.early_cutoff_hits = self.early_cutoff_hits.saturating_add(1);
                Ok(Some(reused))
            }
            MemoLookupResult::Miss {
                reason: _,
                lookup_us: _,
                caller_reproofs: _,
            } => Ok(None),
        }
    }

    /// Admit a `.npkg` v3 payload via unconditional `NoStdLeanKernel` CIC replay + consumer
    /// statement AND code binding + authenticated publisher, returning
    /// `(VerifiedEvalHandle, cache_hit)`.
    pub fn admit_npkg_v3(
        &mut self,
        npkg_bytes: &[u8],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        auth: &NpkgV3Auth<'_>,
        grant: &EvalCapGrant,
    ) -> Result<(VerifiedEvalHandle, bool), crate::error::Failure> {
        grant.validate()?;
        let EvalAdmissionPolicy {
            expected_statements,
            symbol_bindings,
        } = policy;
        if expected_statements.is_empty() {
            return Err(crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                "consumer-pinned expected_statements cannot be empty; unbound NLD1 replay is forbidden",
            ));
        }
        if symbol_bindings.is_empty() {
            return Err(crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                "consumer-pinned symbol_bindings cannot be empty; theorems must be bound to the exact symbol bytes",
            ));
        }
        check_auth_dev_key_firewall(auth, grant)?;
        reject_legacy_v1_v2_container(npkg_bytes).map_err(|e| map_v3_err_to_eval(&e))?;

        let npkg_blake3 = *blake3::hash(npkg_bytes).as_bytes();
        let stmt_blake3 =
            compute_expected_statements_blake3(policy, &base_checkpoint.closure_blake3());
        let auth_blake3 = compute_auth_blake3(auth);
        let auth_identity_blake3 = compute_auth_identity_blake3(auth);
        let cache_key = EvalCacheKey::new(npkg_blake3, stmt_blake3, auth_blake3);

        // Warm hit check: STILL enforces revocation + auth pin re-validation + non-widening grant
        // invariants (allowed_isa, max_steps, dev-key policy). Cache entries are NEVER shared
        // across different auth modes, pubkeys, signatures, custody profiles, or optional pins.
        if let Some(hit) = self.cache.get(&cache_key) {
            if let Some(reason) =
                Self::revocation_reason_for_handle(&self.applied_revocations, &hit)
            {
                return Err(crate::error::Failure::new(E_EVAL_REVOKED, reason));
            }
            if grant.reject_dev_keys && !hit.dev_keys_rejected() {
                // Never reuse a dev-key-admitted handle under a stricter production grant.
            } else {
                check_warm_auth_pins(auth, &auth_blake3, &hit)?;
                for sym in hit.symbols() {
                    if !grant.allows_isa(sym.isa()) {
                        return Err(crate::error::Failure::new(
                            E_EVAL_ISA_FORBIDDEN,
                            format!(
                                "symbol `{}` ISA `{}` is forbidden by EvalCapGrant.allowed_isa",
                                sym.name(),
                                sym.isa().as_str()
                            ),
                        ));
                    }
                }
                if hit.kernel_steps_used() > grant.max_steps {
                    return Err(crate::error::Failure::new(
                        E_EVAL_CAP_STEPS_EXCEEDED,
                        format!(
                            "replayed kernel steps {} exceed EvalCapGrant.max_steps {}",
                            hit.kernel_steps_used(),
                            grant.max_steps
                        ),
                    ));
                }
                self.warm_hits = self.warm_hits.saturating_add(1);
                return Ok((hit, true));
            }
        }

        // Early-cutoff proof memoization check for unchanged verified callee/spec under same
        // authenticated identity (zero redundant CIC replay while preserving full verification!).
        if let Some(memo_hit) = self.try_early_cutoff_memo_hit(
            npkg_bytes,
            &stmt_blake3,
            auth,
            &auth_blake3,
            &auth_identity_blake3,
            grant,
        )? {
            return Ok((memo_hit, true));
        }

        // Cold path: unconditional NoStdLeanKernel CIC replay + structural/W^X/RX-gap verification.
        let cold_t0 = Instant::now();
        let mut limits = KernelCheckLimits::default_nostd();
        limits.max_steps = limits.max_steps.min(grant.max_steps.max(DEFAULT_KERNEL_MIN_STEPS));
        let policy = NpkgV3AdmissionPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements,
            symbol_bindings,
            limits,
        };

        let admitted = verify_npkg_v3_and_admit(npkg_bytes, auth, &policy)
            .map_err(|e| map_v3_err_to_eval(&e))?;
        let view = admitted.view();
        // Defense in depth: `NpkgV3Admitted` already guarantees all three.
        if !view.admitted() || !view.statement_bound() || !view.code_bound() {
            return Err(crate::error::Failure::new(
                E_EVAL_UNBOUND_STATEMENT,
                "verify_npkg_v3_and_admit did not produce statement- and code-bound admission",
            ));
        }

        let s = view.structure();
        let mut symbols = Vec::with_capacity(s.symbols().len());
        let mut total_kernel_steps: u64 = 0;

        for ((flat_sym, proof_entry), replay_rec) in s
            .symbols()
            .iter()
            .zip(s.proof_entries().iter())
            .zip(view.replayed_symbols().iter())
        {
            let isa = proof_entry.isa_profile();
            if !grant.allows_isa(isa) {
                return Err(crate::error::Failure::new(
                    E_EVAL_ISA_FORBIDDEN,
                    format!(
                        "symbol `{}` ISA `{}` is forbidden by EvalCapGrant.allowed_isa",
                        flat_sym.name(),
                        isa.as_str()
                    ),
                ));
            }
            total_kernel_steps =
                total_kernel_steps.saturating_add(replay_rec.kernel_report().steps_used());
            symbols.push(VerifiedEvalSymbol {
                name: flat_sym.name().to_string(),
                isa,
                exec_offset: flat_sym.exec_offset(),
                size_bytes: flat_sym.size_bytes(),
                stack_bound_bytes: flat_sym.stack_bound_bytes(),
                spec_id: *proof_entry.spec_id(),
                artifact_blake3: *proof_entry.artifact_blake3(),
                nld1_blake3: *proof_entry.nld1_blake3(),
                target_root: proof_entry.target_root().to_string(),
            });
        }

        if total_kernel_steps > grant.max_steps {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_STEPS_EXCEEDED,
                format!(
                    "CIC replay kernel steps {total_kernel_steps} exceed EvalCapGrant.max_steps {}",
                    grant.max_steps
                ),
            ));
        }

        if s.is_fat_multi_isa() {
            if !s.payload_slice().starts_with(&NFAT_MAGIC) {
                return Err(crate::error::Failure::new(
                    E_EVAL_PAYLOAD_TAMPERED,
                    "FatMultiIsa .npkg v3 payload missing NFAT header",
                ));
            }
            check_elf_payload_wx(s.payload_slice(), NpkgCoreIsaProfile::X86_64Baseline)?;
        } else if let Some(first_sym) = symbols.first() {
            check_elf_payload_wx(s.payload_slice(), first_sym.isa())?;
        }
        check_zero_unverified_rx_gaps(s.exec_text_slice(), &symbols)?;

        let cold_replay_us = u64::try_from(cold_t0.elapsed().as_micros()).unwrap_or(u64::MAX);
        let handle = VerifiedEvalHandle {
            cache_key,
            spec_id: *s.spec_id(),
            contract_id: *s.contract_id(),
            abi_id: *s.abi_id(),
            artifact_blake3: *s.artifact_blake3(),
            exec_text_blake3: *s.exec_text_blake3(),
            exec_text_bytes: s.exec_text_slice().to_vec(),
            symbols,
            cold_replay_us,
            kernel_steps_used: total_kernel_steps,
            replayed_symbol_count: view.replayed_symbol_count(),
            dev_keys_rejected: grant.reject_dev_keys,
            admitted: view.admitted(),
            independent_kernel_verified: view.independent_kernel_verified(),
        };

        // Fail-closed revocation check BEFORE caching or returning the admitted handle!
        if let Some(reason) =
            Self::revocation_reason_for_handle(&self.applied_revocations, &handle)
        {
            return Err(crate::error::Failure::new(E_EVAL_REVOKED, reason));
        }

        let syms_digest = compute_symbols_memo_digest(handle.symbols());
        let memo_key = build_proof_memo_key(
            handle.spec_id(),
            handle.contract_id(),
            handle.abi_id(),
            &stmt_blake3,
            &auth_identity_blake3,
            handle.exec_text_blake3(),
            &syms_digest,
        );
        let max_stack = handle
            .symbols()
            .iter()
            .map(VerifiedEvalSymbol::stack_bound_bytes)
            .max()
            .unwrap_or(0);
        if self.memo_handles.contains_key(&memo_key) {
            if let Some(pos) = self.memo_order.iter().position(|k| k == &memo_key) {
                let _ = self.memo_order.remove(pos);
            }
        } else {
            while self.memo_handles.len() >= self.cache.capacity() {
                if let Some(evicted) = self.memo_order.pop_front() {
                    let _ = self.memo_handles.remove(&evicted);
                    let _ = self.proof_memo.remove_key(&evicted);
                } else {
                    break;
                }
            }
        }
        let _ = self.proof_memo.insert(MemoizedProofEntry {
            key: memo_key.clone(),
            nld1_blake3: noble_verify_core::encode_hex(&syms_digest),
            nld1_bytes_len: handle.exec_text_bytes().len(),
            callee_summary_blake3: memo_key.canonical_digest_hex(),
            proven_stack_bytes: max_stack,
        });
        self.memo_handles.insert(memo_key.clone(), handle.clone());
        self.memo_order.push_back(memo_key);

        self.cache.insert(cache_key, handle.clone());
        self.cold_admissions = self.cold_admissions.saturating_add(1);
        Ok((handle, false))
    }

    fn execute_verified_handle<E: EvalSandboxExecutor>(
        handle: &VerifiedEvalHandle,
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
        executor: &E,
        cache_hit: bool,
        total_t0: Instant,
    ) -> Result<EvalReceipt, crate::error::Failure> {
        let sym = handle.symbol(symbol_name).ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_SYMBOL_NOT_FOUND,
                format!("symbol `{symbol_name}` not found in verified .npkg v3 handle"),
            )
        })?;
        if !grant.allows_isa(sym.isa()) {
            return Err(crate::error::Failure::new(
                E_EVAL_ISA_FORBIDDEN,
                format!(
                    "symbol `{}` ISA `{}` is forbidden by EvalCapGrant.allowed_isa",
                    sym.name(),
                    sym.isa().as_str()
                ),
            ));
        }

        let exec_t0 = Instant::now();
        let exec_out = executor.execute(handle, sym, input, grant)?;
        let warm_exec_us = u64::try_from(exec_t0.elapsed().as_micros()).unwrap_or(u64::MAX);

        if exec_out.output.len() > grant.max_output_bytes {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_OUTPUT_EXCEEDED,
                format!(
                    "executor output {} B exceeds EvalCapGrant.max_output_bytes {} B",
                    exec_out.output.len(),
                    grant.max_output_bytes
                ),
            ));
        }
        if exec_out.steps_used > grant.max_steps {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_STEPS_EXCEEDED,
                format!(
                    "executor steps {} exceed EvalCapGrant.max_steps {}",
                    exec_out.steps_used, grant.max_steps
                ),
            ));
        }

        let total_us = u64::try_from(total_t0.elapsed().as_micros()).unwrap_or(u64::MAX);
        Ok(EvalReceipt {
            npkg_blake3: noble_verify_core::encode_hex(handle.npkg_blake3()),
            stmt_blake3: noble_verify_core::encode_hex(handle.stmt_blake3()),
            spec_id: noble_verify_core::encode_hex(handle.spec_id()),
            contract_id: noble_verify_core::encode_hex(handle.contract_id()),
            abi_id: noble_verify_core::encode_hex(handle.abi_id()),
            artifact_blake3: noble_verify_core::encode_hex(handle.artifact_blake3()),
            symbol: sym.name().to_string(),
            isa: sym.isa().as_str().to_string(),
            cache_hit,
            cold_replay_us: handle.cold_replay_us(),
            warm_exec_us,
            total_us,
            kernel_steps_used: handle.kernel_steps_used(),
            eval_steps_used: exec_out.steps_used,
            output_hex: noble_verify_core::encode_hex(&exec_out.output),
            output_bytes: exec_out.output.len(),
            code_executed: E::EXECUTES_CODE,
            admitted: handle.admitted(),
            independent_kernel_verified: handle.independent_kernel_verified(),
        })
    }

    /// Admit (or hit bounded LRU / early-cutoff proof memo cache) and execute a verified `.npkg`
    /// v3 symbol under hard [`EvalCapGrant`] bounds, returning a timed [`EvalReceipt`].
    pub fn eval_with_executor<E: EvalSandboxExecutor>(
        &mut self,
        npkg_bytes: &[u8],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        auth: &NpkgV3Auth<'_>,
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
        executor: &E,
    ) -> Result<EvalReceipt, crate::error::Failure> {
        let total_t0 = Instant::now();
        grant.validate()?;
        if input.len() > grant.max_input_bytes {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_INPUT_EXCEEDED,
                format!(
                    "input length {} B exceeds EvalCapGrant.max_input_bytes {} B",
                    input.len(),
                    grant.max_input_bytes
                ),
            ));
        }

        let (handle, cache_hit) =
            self.admit_npkg_v3(npkg_bytes, base_checkpoint, policy, auth, grant)?;
        Self::execute_verified_handle(
            &handle,
            symbol_name,
            input,
            grant,
            executor,
            cache_hit,
            total_t0,
        )
    }

    /// Multi-tenant `eval()` sharing ONE physical RX mapping per verified `(spec_id, exec_text_blake3)`
    /// in [`SharedRxDedupTable`] while independently enforcing each tenant's non-widening
    /// [`EvalCapGrant`] and SP 800-208 LMS revocations on every invocation.
    pub fn eval_for_tenant_with_executor<E: EvalSandboxExecutor>(
        &mut self,
        tenant_id: &str,
        npkg_bytes: &[u8],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        auth: &NpkgV3Auth<'_>,
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
        executor: &E,
    ) -> Result<TenantEvalReceipt, crate::error::Failure> {
        if tenant_id.trim().is_empty() {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                "tenant_id must be non-empty",
            ));
        }
        let total_t0 = Instant::now();
        grant.validate()?;
        if input.len() > grant.max_input_bytes {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_INPUT_EXCEEDED,
                format!(
                    "input length {} B exceeds EvalCapGrant.max_input_bytes {} B",
                    input.len(),
                    grant.max_input_bytes
                ),
            ));
        }

        let (handle, cache_hit) =
            self.admit_npkg_v3(npkg_bytes, base_checkpoint, policy, auth, grant)?;
        let receipt = Self::execute_verified_handle(
            &handle,
            symbol_name,
            input,
            grant,
            executor,
            cache_hit,
            total_t0,
        )?;
        let spec_hex = noble_verify_core::encode_hex(handle.spec_id());
        let exec_hex = noble_verify_core::encode_hex(handle.exec_text_blake3());
        let binding = self.rx_dedup.bind_tenant_idempotent(
            tenant_id.to_string(),
            symbol_name.to_string(),
            spec_hex,
            exec_hex,
            handle.exec_text_bytes().len(),
        );
        let unique_rx_mappings = self.rx_dedup.unique_rx_mappings();
        Ok(TenantEvalReceipt {
            tenant_id: tenant_id.to_string(),
            rx_mapping_id: binding.mapping_id,
            unique_rx_mappings,
            receipt,
        })
    }

    /// Convenience multi-tenant `eval()` using [`DeterministicKernelExecutor`].
    pub fn eval_for_tenant(
        &mut self,
        tenant_id: &str,
        npkg_bytes: &[u8],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        auth: &NpkgV3Auth<'_>,
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<TenantEvalReceipt, crate::error::Failure> {
        self.eval_for_tenant_with_executor(
            tenant_id,
            npkg_bytes,
            base_checkpoint,
            policy,
            auth,
            symbol_name,
            input,
            grant,
            &DeterministicKernelExecutor,
        )
    }

    /// Admit a `.npkg` v3 candidate through [`Self::admit_npkg_v3`] and register it in the
    /// per-`spec_id` Pareto failover table for automatic SP 800-208 LMS revocation failover.
    pub fn register_verified_pareto_candidate(
        &mut self,
        npkg_bytes: &[u8],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        auth: &NpkgV3Auth<'_>,
        grant: &EvalCapGrant,
        meta: ParetoCandidateMeta,
    ) -> Result<VerifiedEvalHandle, crate::error::Failure> {
        let (handle, _cache_hit) =
            self.admit_npkg_v3(npkg_bytes, base_checkpoint, policy, auth, grant)?;
        let entry = self
            .pareto_candidates
            .entry(*handle.spec_id())
            .or_default();
        if let Some(existing) = entry
            .iter_mut()
            .find(|c| c.handle.artifact_blake3() == handle.artifact_blake3())
        {
            existing.handle = handle.clone();
            existing.meta = meta;
            return Ok(handle);
        }
        if entry.len() >= MAX_PARETO_CANDIDATES_PER_SPEC {
            return Err(crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!(
                    "pareto candidate table for spec reached hard cap {MAX_PARETO_CANDIDATES_PER_SPEC}"
                ),
            ));
        }
        entry.push(RegisteredParetoCandidate {
            handle: handle.clone(),
            meta,
        });
        Ok(handle)
    }

    /// Execute the highest-ranked non-revoked verified Pareto candidate registered for `spec_id`,
    /// automatically failing over across [`LmsRevocationFailover`] when a previously cached/active
    /// candidate has been revoked via [`Self::apply_signed_revocation`].
    ///
    /// Fails closed with `E_EVAL_REVOKED` when zero non-revoked eligible candidates remain.
    pub fn eval_spec_with_failover_with_executor<E: EvalSandboxExecutor>(
        &mut self,
        spec_id: &[u8; 32],
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
        executor: &E,
    ) -> Result<EvalFailoverReceipt, crate::error::Failure> {
        let total_t0 = Instant::now();
        grant.validate()?;
        if input.len() > grant.max_input_bytes {
            return Err(crate::error::Failure::new(
                E_EVAL_CAP_INPUT_EXCEEDED,
                format!(
                    "input length {} B exceeds EvalCapGrant.max_input_bytes {} B",
                    input.len(),
                    grant.max_input_bytes
                ),
            ));
        }

        let Some(registered) = self.pareto_candidates.get(spec_id) else {
            return Err(crate::error::Failure::new(
                E_EVAL_REVOKED,
                format!(
                    "no verified Pareto candidates registered for spec_id `{}`",
                    noble_verify_core::encode_hex(spec_id)
                ),
            ));
        };

        let spec_hex = noble_verify_core::encode_hex(spec_id);
        let mut eligible: Vec<(&RegisteredParetoCandidate, ProvedImplRecord)> = Vec::new();
        for cand in registered {
            if grant.reject_dev_keys && !cand.handle.dev_keys_rejected() {
                continue;
            }
            if cand.handle.kernel_steps_used() > grant.max_steps {
                continue;
            }
            let Some(sym) = cand.handle.symbol(symbol_name) else {
                continue;
            };
            if !grant.allows_isa(sym.isa()) {
                continue;
            }
            eligible.push((
                cand,
                ProvedImplRecord {
                    label: cand.meta.label.clone(),
                    spec_id: spec_hex.clone(),
                    artifact_blake3: noble_verify_core::encode_hex(cand.handle.artifact_blake3()),
                    isa_required: canonical_revocation_isa_label(sym.isa()).to_string(),
                    target_sem_id: cand.meta.target_sem_id.clone(),
                    checker_id: cand.meta.checker_id.clone(),
                    latency_ns: cand.meta.latency_ns,
                    stack_bound_bytes: cand.meta.stack_bound_bytes,
                },
            ));
        }

        if eligible.is_empty() {
            return Err(crate::error::Failure::new(
                E_EVAL_REVOKED,
                format!("zero capability-compatible verified candidates remain for spec_id `{spec_hex}`"),
            ));
        }

        // Count how many eligible candidates are disqualified by active LMS revocations.
        let mut revoked_skipped = 0usize;
        for (cand, rec) in &eligible {
            let revoked = self.applied_revocations.iter().any(|r| rec.is_revoked_by(r))
                || Self::revocation_reason_for_handle(&self.applied_revocations, &cand.handle)
                    .is_some();
            if revoked {
                revoked_skipped = revoked_skipped.saturating_add(1);
            }
        }

        // Use `LmsRevocationFailover` (`RevocationFailoverTable`) when an authority key is pinned,
        // or deterministic Pareto filtering over `ProvedImplRecord`s.
        let chosen_art_hex = if let Some(ref authority_pk) = self.revocation_authority_pk {
            let records: Vec<ProvedImplRecord> = eligible
                .iter()
                .filter(|(cand, _)| {
                    Self::revocation_reason_for_handle(&self.applied_revocations, &cand.handle)
                        .is_none()
                })
                .map(|(_, r)| r.clone())
                .collect();
            let mut table =
                LmsRevocationFailover::new(spec_hex.clone(), authority_pk.clone(), records)
                    .map_err(|e| crate::error::Failure::new(E_EVAL_REVOKED, format!("{e}")))?;
            for rev in &self.applied_revocations {
                let _ = table
                    .apply_verified_payload(rev.clone())
                    .map_err(|e| crate::error::Failure::new(E_EVAL_REVOKED, format!("{e}")))?;
            }
            table
                .active()
                .map(|r| r.artifact_blake3.clone())
                .ok_or_else(|| {
                    crate::error::Failure::new(
                        E_EVAL_REVOKED,
                        format!("all verified implementations for spec_id `{spec_hex}` are revoked"),
                    )
                })?
        } else {
            eligible
                .iter()
                .filter(|(cand, rec)| {
                    !self.applied_revocations.iter().any(|r| rec.is_revoked_by(r))
                        && Self::revocation_reason_for_handle(
                            &self.applied_revocations,
                            &cand.handle,
                        )
                        .is_none()
                })
                .min_by_key(|(_, rec)| (rec.latency_ns, rec.stack_bound_bytes))
                .map(|(_, rec)| rec.artifact_blake3.clone())
                .ok_or_else(|| {
                    crate::error::Failure::new(
                        E_EVAL_REVOKED,
                        format!("all verified implementations for spec_id `{spec_hex}` are revoked"),
                    )
                })?
        };

        let chosen = eligible
            .iter()
            .find(|(_, rec)| rec.artifact_blake3 == chosen_art_hex)
            .map(|(cand, _)| (*cand).clone())
            .ok_or_else(|| {
                crate::error::Failure::new(
                    E_EVAL_REVOKED,
                    "selected failover candidate missing from registered set",
                )
            })?;

        let receipt = Self::execute_verified_handle(
            &chosen.handle,
            symbol_name,
            input,
            grant,
            executor,
            true,
            total_t0,
        )?;
        let failed_over = revoked_skipped > 0;
        if failed_over {
            self.revocation_failovers = self.revocation_failovers.saturating_add(1);
        }
        Ok(EvalFailoverReceipt {
            selected_label: chosen.meta.label,
            selected_artifact_blake3: chosen_art_hex,
            failed_over,
            revoked_candidates_skipped: revoked_skipped,
            receipt,
        })
    }

    /// Convenience failover `eval()` using [`DeterministicKernelExecutor`].
    pub fn eval_spec_with_failover(
        &mut self,
        spec_id: &[u8; 32],
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<EvalFailoverReceipt, crate::error::Failure> {
        self.eval_spec_with_failover_with_executor(
            spec_id,
            symbol_name,
            input,
            grant,
            &DeterministicKernelExecutor,
        )
    }

    /// Convenience `eval()` entry point using [`DeterministicKernelExecutor`], which returns a
    /// digest and never runs the symbol (`EvalReceipt::code_executed == false`).
    pub fn eval(
        &mut self,
        npkg_bytes: &[u8],
        base_checkpoint: &BaseEnvCheckpoint,
        policy: EvalAdmissionPolicy<'_>,
        auth: &NpkgV3Auth<'_>,
        symbol_name: &str,
        input: &[u8],
        grant: &EvalCapGrant,
    ) -> Result<EvalReceipt, crate::error::Failure> {
        self.eval_with_executor(
            npkg_bytes,
            base_checkpoint,
            policy,
            auth,
            symbol_name,
            input,
            grant,
            &DeterministicKernelExecutor,
        )
    }
}

impl Default for AgentEvalRuntime {
    fn default() -> Self {
        Self::new()
    }
}

/// Parses comma-separated ISA profile strings (e.g. `x86_64-avx2,aarch64-neon`).
pub fn parse_allowed_isa_csv(raw: &str) -> Result<Vec<NpkgCoreIsaProfile>, crate::error::Failure> {
    let mut out = Vec::new();
    for part in raw.split(',') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let isa = NpkgCoreIsaProfile::parse_strict(trimmed).ok_or_else(|| {
            crate::error::Failure::new(
                E_EVAL_INVALID_CONFIG,
                format!("unknown ISA profile `{trimmed}` in --allowed-isa"),
            )
        })?;
        if !out.contains(&isa) {
            out.push(isa);
        }
    }
    if out.is_empty() {
        return Err(crate::error::Failure::new(
            E_EVAL_INVALID_CONFIG,
            "at least one valid ISA profile must be specified",
        ));
    }
    Ok(out)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use noble_code_bind_fixture::{x86_code_variants, CodeBindFixture, X86_ROOT};

    use noble_pcc::pqc_lms::{
        shake256_32, LmsPublicKey as PccLmsPk, LmsSignature as PccLmsSig, LMOTS_P,
        LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
    };
    use noble_pcc_core::elf64_loader::{
        ELF64_EHDR_SIZE, ELFCLASS64, ELFDATA2LSB, EM_X86_64, ET_DYN, EV_CURRENT, PF_R,
    };
    use noble_verify_core::npkg_core::{NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, verify_npkg_v3_structural_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
    };
    use noble_verify_core::pqc_lms::{LmsPublicKey as CoreLmsPk, LmsSignature as CoreLmsSig};

    const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
    const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
    const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
    const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

    pub(crate) struct TestSigner {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: [[u8; 32]; 64],
    }

    impl TestSigner {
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

        pub(crate) fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
            let mut nodes = [[0u8; 32]; 64];
            for q in 0..LMS_MAX_LEAVES {
                let q_be = q.to_be_bytes();
                let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
                kc_buf[0..16].copy_from_slice(&tree_i);
                kc_buf[16..20].copy_from_slice(&q_be);
                kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
                for i in 0..LMOTS_P {
                    let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                    for j in 0u8..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    let off = 22 + i * 32;
                    kc_buf[off..off + 32].copy_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_buf);
                let mut leaf_buf = [0u8; 54];
                leaf_buf[0..16].copy_from_slice(&tree_i);
                leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
                leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
                leaf_buf[22..54].copy_from_slice(&kc);
                nodes[(LMS_MAX_LEAVES + q) as usize] = shake256_32(&leaf_buf);
            }
            for r in (1..LMS_MAX_LEAVES as usize).rev() {
                let mut intr_buf = [0u8; 86];
                intr_buf[0..16].copy_from_slice(&tree_i);
                intr_buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
                intr_buf[20..22].copy_from_slice(&LMS_D_INTR);
                intr_buf[22..54].copy_from_slice(&nodes[2 * r]);
                intr_buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&intr_buf);
            }
            Self { tree_i, seed, nodes }
        }

        fn dev_ci_default() -> Self {
            let tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
            let seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
            Self::from_seed(tree_i, seed)
        }

        pub(crate) fn public_key_core(&self) -> CoreLmsPk {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            let _ = PccLmsPk::from_bytes(&raw).expect("pcc pk");
            CoreLmsPk::from_bytes(&raw).expect("core pk")
        }

        pub(crate) fn sign_core(&self, q: u32, c: [u8; 32], msg: &[u8]) -> CoreLmsSig {
            let q_be = q.to_be_bytes();
            let mut q_buf = Vec::with_capacity(54 + msg.len());
            q_buf.extend_from_slice(&self.tree_i);
            q_buf.extend_from_slice(&q_be);
            q_buf.extend_from_slice(&LMS_D_MESG);
            q_buf.extend_from_slice(&c);
            q_buf.extend_from_slice(msg);
            let q_hash = shake256_32(&q_buf);

            let mut cksum: u16 = 0;
            for &b in &q_hash {
                cksum = cksum.wrapping_add(255u16 - u16::from(b));
            }
            let mut digits = [0u8; LMOTS_P];
            digits[0..32].copy_from_slice(&q_hash);
            digits[32] = (cksum >> 8) as u8;
            digits[33] = (cksum & 0xff) as u8;

            let mut raw = Vec::with_capacity(1292);
            raw.extend_from_slice(&q_be);
            raw.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw.extend_from_slice(&c);
            for (i, &a) in digits.iter().enumerate() {
                let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                raw.extend_from_slice(&tmp);
            }
            raw.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_idx = (LMS_MAX_LEAVES + q) as usize;
            for _ in 0..LMS_TREE_HEIGHT {
                raw.extend_from_slice(&self.nodes[node_idx ^ 1]);
                node_idx /= 2;
            }
            let _ = PccLmsSig::from_bytes(&raw).expect("pcc sig");
            CoreLmsSig::from_bytes(&raw).expect("core sig")
        }
    }

    fn build_minimal_elf_carrier(wx_violation: bool, code: &[u8]) -> Vec<u8> {
        let text_off = 4096usize;
        let mut elf = vec![0u8; text_off + code.len()];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&1u16.to_le_bytes());

        // Single PT_LOAD covering `code` at page 0x1000
        let ph = ELF64_EHDR_SIZE;
        let flags = if wx_violation { PF_R | PF_W | PF_X } else { PF_R | PF_X };
        let clen = code.len() as u64;
        elf[ph..ph + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph + 4..ph + 8].copy_from_slice(&flags.to_le_bytes());
        elf[ph + 8..ph + 16].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_offset
        elf[ph + 16..ph + 24].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_vaddr
        elf[ph + 24..ph + 32].copy_from_slice(&(text_off as u64).to_le_bytes()); // p_paddr
        elf[ph + 32..ph + 40].copy_from_slice(&clen.to_le_bytes()); // p_filesz
        elf[ph + 40..ph + 48].copy_from_slice(&clen.to_le_bytes()); // p_memsz
        elf[ph + 48..ph + 56].copy_from_slice(&4096u64.to_le_bytes()); // p_align
        elf[text_off..text_off + code.len()].copy_from_slice(code);
        elf
    }

    /// Real Lean 4.35 code-bound fixture (audit C1/C2): every package's symbol is a fixture
    /// code variant with a theorem about exactly those bytes.
    struct EvalFixture {
        checkpoint: &'static BaseEnvCheckpoint,
        code: &'static CodeBindFixture,
        expected_stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
        bindings: BTreeMap<(String, String), DeltaCodeBinding>,
        prod_signer: TestSigner,
        prod_pk: CoreLmsPk,
        dev_signer: TestSigner,
        dev_pk: CoreLmsPk,
    }

    impl EvalFixture {
        fn policy(&self) -> EvalAdmissionPolicy<'_> {
            EvalAdmissionPolicy {
                expected_statements: &self.expected_stmts,
                symbol_bindings: &self.bindings,
            }
        }
    }

    fn build_eval_fixture() -> EvalFixture {
        let code = CodeBindFixture::get();
        let (expected_stmts, bindings) = code
            .x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), "ai_eval_kernel")]);
        let prod_signer = TestSigner::from_seed([0x77; 16], [0x88; 32]);
        let prod_pk = prod_signer.public_key_core();
        let dev_signer = TestSigner::dev_ci_default();
        let dev_pk = dev_signer.public_key_core();
        EvalFixture {
            checkpoint: &code.checkpoint,
            code,
            expected_stmts,
            bindings,
            prod_signer,
            prod_pk,
            dev_signer,
            dev_pk,
        }
    }

    /// Fixture code variant for a package salt, so distinct salts give distinct artifacts.
    fn eval_code_for_salt(spec_salt: u8) -> Vec<u8> {
        let variants = x86_code_variants();
        variants[usize::from(spec_salt) % variants.len()].clone()
    }

    fn build_signed_v3_pkg(
        fx: &EvalFixture,
        spec_salt: u8,
        isa: NpkgCoreIsaProfile,
        _unused_payload: &[u8],
        signer: &TestSigner,
    ) -> (Vec<u8>, CoreLmsSig) {
        let code = eval_code_for_salt(spec_salt);
        let mut exec_text = code.clone();
        exec_text.resize(code.len().max(32), 0x90u8);
        let payload = build_minimal_elf_carrier(false, &exec_text);
        let syms = [NpkgV3BuildSymbol {
            name: "ai_eval_kernel",
            exec_offset: 0,
            size_bytes: code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: isa,
            spec_id: [spec_salt; 32],
            target_root: X86_ROOT,
            nld1_bytes: &fx.code.proof_for(&code).nld1,
        }];
        let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id: [spec_salt; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &exec_text,
            payload_bytes: &payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("build npkg v3");
        let msg = verify_npkg_v3_structural_bytes(&npkg)
            .expect("structural v3")
            .canonical_lms_signing_message_v3();
        let sig = signer.sign_core(0, [spec_salt; 32], &msg);
        (npkg, sig)
    }

    #[test]
    fn agent_eval_cold_replay_and_sub_2ms_warm_digest() {
        let fx = build_eval_fixture();
        let clean_elf = build_minimal_elf_carrier(false, &[0x90u8; 32]);
        let (npkg, sig) = build_signed_v3_pkg(
            &fx,
            0x42,
            NpkgCoreIsaProfile::X86_64Avx2,
            &clean_elf,
            &fx.prod_signer,
        );
        let grant = EvalCapGrant::strict(
            4096,
            256,
            2_000_000,
            vec![NpkgCoreIsaProfile::X86_64Avx2],
        );
        let auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.prod_pk,
            signature: &sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };

        let mut rt = AgentEvalRuntime::new();
        let cold = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &auth,
                "ai_eval_kernel",
                b"hello-verified-ai-agent",
                &grant,
            )
            .expect("cold statement-bound eval must succeed");
        assert!(!cold.cache_hit);
        assert!(cold.admitted);
        assert!(!cold.independent_kernel_verified);
        assert_eq!(cold.output_bytes, 32);
        assert_eq!(rt.cold_admissions(), 1);
        assert_eq!(rt.warm_hits(), 0);

        let warm = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &auth,
                "ai_eval_kernel",
                b"hello-verified-ai-agent",
                &grant,
            )
            .expect("warm cached eval must succeed");
        assert!(warm.cache_hit);
        assert_eq!(warm.output_hex, cold.output_hex);
        assert_eq!(rt.warm_hits(), 1);
        assert!(
            warm.total_us < 2_000,
            "warm proof-carrying eval latency {} us exceeded < 2,000 us target",
            warm.total_us
        );
        eprintln!(
            "[AGENT_EVAL_LATENCY] cold_replay_us={} warm_exec_us={} warm_total_us={} kernel_steps={}",
            cold.cold_replay_us, warm.warm_exec_us, warm.total_us, cold.kernel_steps_used
        );
    }

    #[test]
    fn adversarial_rejects_tampered_elf_unbound_nld1_dev_key_caps_isa_wx_and_rx_gaps() {
        let fx = build_eval_fixture();
        let clean_elf = build_minimal_elf_carrier(false, &[0x90u8; 32]);
        let (npkg, sig) = build_signed_v3_pkg(
            &fx,
            0x55,
            NpkgCoreIsaProfile::X86_64Avx2,
            &clean_elf,
            &fx.prod_signer,
        );
        let grant = EvalCapGrant::strict(
            64,
            64,
            2_000_000,
            vec![NpkgCoreIsaProfile::X86_64Avx2],
        );
        let auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.prod_pk,
            signature: &sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let mut rt = AgentEvalRuntime::new();

        // 1. Tampered ELF byte inside .npkg v3 payload -> fail closed
        let mut tampered = npkg.clone();
        let last_payload_idx = tampered.len() / 2;
        tampered[last_payload_idx] ^= 0xff;
        let err_tamper = rt
            .eval(
                &tampered,
                &fx.checkpoint,
                fx.policy(),
                &auth,
                "ai_eval_kernel",
                b"ok",
                &grant,
            )
            .expect_err("tampered .npkg byte MUST fail closed");
        assert_eq!(err_tamper.code(), E_EVAL_PAYLOAD_TAMPERED);

        // 2. Unbound NLD1 (empty expected_statements OR wrong theorem AST) -> fail closed
        let empty_stmts: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
        let err_unbound = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                EvalAdmissionPolicy {
                    expected_statements: &empty_stmts,
                    symbol_bindings: &fx.bindings,
                },
                &auth,
                "ai_eval_kernel",
                b"ok",
                &grant,
            )
            .expect_err("empty expected_statements MUST fail closed");
        assert_eq!(err_unbound.code(), E_EVAL_UNBOUND_STATEMENT);

        let mut wrong_stmts = BTreeMap::new();
        wrong_stmts.insert(
            (
                NpkgCoreIsaProfile::X86_64Avx2.as_str().to_string(),
                "ai_eval_kernel".to_string(),
            ),
            OptionBNoStdExprAst::Sort(0),
        );
        let err_wrong_stmt = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                EvalAdmissionPolicy {
                    expected_statements: &wrong_stmts,
                    symbol_bindings: &fx.bindings,
                },
                &auth,
                "ai_eval_kernel",
                b"ok",
                &grant,
            )
            .expect_err("mismatched expected statement AST MUST fail closed");
        assert_eq!(err_wrong_stmt.code(), E_EVAL_UNBOUND_STATEMENT);

        // 3. Dev-key signature (DEV_CI_LMS_PUBKEY_BLAKE3) -> fail closed
        let (dev_npkg, dev_sig) = build_signed_v3_pkg(
            &fx,
            0x56,
            NpkgCoreIsaProfile::X86_64Avx2,
            &clean_elf,
            &fx.dev_signer,
        );
        let dev_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.dev_pk,
            signature: &dev_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let err_dev = rt
            .eval(
                &dev_npkg,
                &fx.checkpoint,
                fx.policy(),
                &dev_auth,
                "ai_eval_kernel",
                b"ok",
                &grant,
            )
            .expect_err("DEV_CI_LMS_PUBKEY_BLAKE3 MUST be rejected fail-closed");
        assert_eq!(err_dev.code(), E_EVAL_DEV_KEY_FORBIDDEN);

        // 4. Input exceeding EvalCapGrant.max_input_bytes -> fail closed
        let oversized = vec![0xabu8; 65];
        let err_in = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &auth,
                "ai_eval_kernel",
                &oversized,
                &grant,
            )
            .expect_err("input exceeding grant.max_input_bytes MUST fail closed");
        assert_eq!(err_in.code(), E_EVAL_CAP_INPUT_EXCEEDED);

        // 5. Output exceeding EvalCapGrant.max_output_bytes -> fail closed
        let tiny_out_grant = EvalCapGrant::strict(
            64,
            16,
            2_000_000,
            vec![NpkgCoreIsaProfile::X86_64Avx2],
        );
        let err_out = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &auth,
                "ai_eval_kernel",
                b"ok",
                &tiny_out_grant,
            )
            .expect_err("output exceeding grant.max_output_bytes MUST fail closed");
        assert_eq!(err_out.code(), E_EVAL_CAP_OUTPUT_EXCEEDED);

        // 6. Wrong ISA -> fail closed
        let arm_only_grant = EvalCapGrant::strict(
            64,
            64,
            2_000_000,
            vec![NpkgCoreIsaProfile::Aarch64Neon],
        );
        let err_isa = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &auth,
                "ai_eval_kernel",
                b"ok",
                &arm_only_grant,
            )
            .expect_err("disallowed ISA MUST fail closed");
        assert_eq!(err_isa.code(), E_EVAL_ISA_FORBIDDEN);

        // 7. ELF64 W+X segment (PF_W | PF_X) -> fail closed
        let wx_elf = build_minimal_elf_carrier(true, &[0x90u8; 32]);
        let wx_err = check_elf_payload_wx(&wx_elf, NpkgCoreIsaProfile::X86_64Avx2)
            .expect_err("W+X ELF64 PT_LOAD MUST fail closed");
        assert_eq!(wx_err.code(), E_EVAL_WX_VIOLATION);

        // 8. Unverified RX gap byte outside verified symbol span -> fail closed
        let sym = VerifiedEvalSymbol {
            name: "ai_eval_kernel".to_string(),
            isa: NpkgCoreIsaProfile::X86_64Avx2,
            exec_offset: 0,
            size_bytes: 16,
            stack_bound_bytes: 0,
            spec_id: [0x55; 32],
            artifact_blake3: [0x11; 32],
            nld1_blake3: [0x22; 32],
            target_root: "AgentEvalThm".to_string(),
        };
        let mut dirty_rx = [0x90u8; 32];
        dirty_rx[24] = 0xc3; // unverified `ret` gadget in gap
        let gap_err = check_zero_unverified_rx_gaps(&dirty_rx, &[sym])
            .expect_err("unverified RX gap byte MUST fail closed");
        assert_eq!(gap_err.code(), E_EVAL_UNVERIFIED_RX_GAP);

        // 9. Steps budget overshoot -> fail closed
        let tiny_steps_grant = EvalCapGrant::strict(
            64,
            64,
            1,
            vec![NpkgCoreIsaProfile::X86_64Avx2],
        );
        let err_steps = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &auth,
                "ai_eval_kernel",
                b"ok",
                &tiny_steps_grant,
            )
            .expect_err("steps exceeding max_steps MUST fail closed");
        assert_eq!(err_steps.code(), E_EVAL_CAP_STEPS_EXCEEDED);
    }

    #[test]
    fn bounded_lru_cache_evicts_oldest_without_unbounded_growth() {
        let fx = build_eval_fixture();
        let clean_elf = build_minimal_elf_carrier(false, &[0x90u8; 32]);
        let grant = EvalCapGrant::strict(
            128,
            64,
            2_000_000,
            vec![NpkgCoreIsaProfile::X86_64Avx2],
        );
        let mut rt = AgentEvalRuntime::with_capacity(3).expect("cap=3");
        assert_eq!(rt.cache_capacity(), 3);

        let mut pkgs = Vec::new();
        for salt in 1u8..=6u8 {
            pkgs.push(build_signed_v3_pkg(
                &fx,
                salt,
                NpkgCoreIsaProfile::X86_64Avx2,
                &clean_elf,
                &fx.prod_signer,
            ));
        }

        for (npkg, sig) in &pkgs {
            let auth = NpkgV3Auth::PinnedLmsSignatureV3 {
                pubkey: &fx.prod_pk,
                signature: sig,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            };
            let rec = rt
                .eval(
                    npkg,
                    &fx.checkpoint,
                    fx.policy(),
                    &auth,
                    "ai_eval_kernel",
                    b"lru",
                    &grant,
                )
                .expect("admit pkg");
            assert!(!rec.cache_hit);
            assert!(rt.cache_len() <= 3, "LRU cache exceeded hard cap");
        }
        assert_eq!(rt.cache_len(), 3);

        // Most recent package (index 5) MUST be a warm hit; oldest (index 0) was evicted.
        let auth_newest = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.prod_pk,
            signature: &pkgs[5].1,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let hit = rt
            .eval(
                &pkgs[5].0,
                &fx.checkpoint,
                fx.policy(),
                &auth_newest,
                "ai_eval_kernel",
                b"lru",
                &grant,
            )
            .expect("newest warm hit");
        assert!(hit.cache_hit);

        let auth_oldest = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.prod_pk,
            signature: &pkgs[0].1,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let miss = rt
            .eval(
                &pkgs[0].0,
                &fx.checkpoint,
                fx.policy(),
                &auth_oldest,
                "ai_eval_kernel",
                b"lru",
                &grant,
            )
            .expect("oldest re-admit after eviction");
        assert!(!miss.cache_hit);
        assert_eq!(rt.cache_len(), 3);
    }

    fn build_forged_zero_lms_sig() -> CoreLmsSig {
        let mut raw = vec![0u8; 1292];
        // Valid wire header (q=0, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5), all-zero c/y/path.
        raw[0..4].copy_from_slice(&0u32.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[1128..1132].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        CoreLmsSig::from_bytes(&raw).expect("parse structurally valid forged zero LMS sig")
    }

    fn build_elf_carrier_with_extra_phdr(
        e_machine: u16,
        wx_violation: bool,
        extra_phdr: Option<(u32, u32)>,
    ) -> Vec<u8> {
        let mut elf = vec![0u8; 4096];
        let phnum: u16 = if extra_phdr.is_some() { 2 } else { 1 };
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&phnum.to_le_bytes());

        let ph0 = ELF64_EHDR_SIZE;
        let flags = if wx_violation { PF_R | PF_W | PF_X } else { PF_R | PF_X };
        elf[ph0..ph0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[ph0 + 4..ph0 + 8].copy_from_slice(&flags.to_le_bytes());
        elf[ph0 + 8..ph0 + 16].copy_from_slice(&0u64.to_le_bytes());
        elf[ph0 + 16..ph0 + 24].copy_from_slice(&0u64.to_le_bytes());
        elf[ph0 + 24..ph0 + 32].copy_from_slice(&0u64.to_le_bytes());
        elf[ph0 + 32..ph0 + 40].copy_from_slice(&4096u64.to_le_bytes());
        elf[ph0 + 40..ph0 + 48].copy_from_slice(&4096u64.to_le_bytes());
        elf[ph0 + 48..ph0 + 56].copy_from_slice(&4096u64.to_le_bytes());

        if let Some((p_type, p_flags)) = extra_phdr {
            let ph1 = ph0 + usize::from(ELF64_PHENTSIZE);
            elf[ph1..ph1 + 4].copy_from_slice(&p_type.to_le_bytes());
            elf[ph1 + 4..ph1 + 8].copy_from_slice(&p_flags.to_le_bytes());
        }
        elf
    }

    fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, Vec<u8>)]) -> Vec<u8> {
        use noble_pcc_core::nld1_nfat_core::{NFAT_HEADER_BYTES, NFAT_RECORD_BYTES};
        let dir_end = NFAT_HEADER_BYTES + slices.len() * NFAT_RECORD_BYTES;
        let mut out = vec![0u8; dir_end];
        out[0..8].copy_from_slice(&NFAT_MAGIC);
        out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
        out[12..16].copy_from_slice(&0u32.to_le_bytes());
        for (idx, (isa, bytes)) in slices.iter().enumerate() {
            while out.len() % 8 != 0 {
                out.push(0);
            }
            let off = out.len() as u64;
            out.extend_from_slice(bytes);
            let rec = NFAT_HEADER_BYTES + idx * NFAT_RECORD_BYTES;
            out[rec..rec + 4].copy_from_slice(&isa.wire_id().to_le_bytes());
            out[rec + 4..rec + 8].copy_from_slice(&0u32.to_le_bytes());
            out[rec + 8..rec + 16].copy_from_slice(&off.to_le_bytes());
            out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
            out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
        }
        out
    }

    #[test]
    fn p0_warm_cache_hit_never_bypasses_lms_signature_or_optional_pins() {
        let fx = build_eval_fixture();
        let clean_elf = build_minimal_elf_carrier(false, &[0x90u8; 32]);
        let (npkg, valid_sig) = build_signed_v3_pkg(
            &fx,
            0x71,
            NpkgCoreIsaProfile::X86_64Avx2,
            &clean_elf,
            &fx.prod_signer,
        );
        let grant = EvalCapGrant::strict(
            4096,
            256,
            2_000_000,
            vec![NpkgCoreIsaProfile::X86_64Avx2],
        );
        let mut rt = AgentEvalRuntime::new();

        // 0. H1: keyless replay without an exec-text or artifact pin authenticates nothing.
        let unpinned_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: None,
            expected_artifact_blake3: None,
        };
        let unpinned_err = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &unpinned_auth,
                "ai_eval_kernel",
                b"unpinned",
                &grant,
            )
            .expect_err("unpinned keyless replay MUST fail closed");
        assert_eq!(
            unpinned_err.code(),
            noble_verify_core::npkg_v3_core::E_NPKG_V3_UNAUTHENTICATED
        );
        let spec_only_err = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &NpkgV3Auth::ProofReplayWithOptionalPins {
                    expected_spec_id: Some([0x71; 32]),
                    expected_exec_text_blake3: None,
                    expected_artifact_blake3: None,
                },
                "ai_eval_kernel",
                b"spec-only",
                &grant,
            )
            .expect_err("a spec_id pin alone does not authenticate bytes");
        assert_eq!(
            spec_only_err.code(),
            noble_verify_core::npkg_v3_core::E_NPKG_V3_UNAUTHENTICATED
        );
        assert_eq!(rt.cold_admissions(), 0);

        // 1. Warm the cache with a valid keyless call pinned to both exec-text and artifact bytes.
        let st = verify_npkg_v3_structural_bytes(&npkg).expect("structural");
        let exec_text_pin = *st.exec_text_blake3();
        let artifact_pin = *st.artifact_blake3();
        let keyless_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(exec_text_pin),
            expected_artifact_blake3: Some(artifact_pin),
        };
        let cold = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &keyless_auth,
                "ai_eval_kernel",
                b"warm-keyless",
                &grant,
            )
            .expect("keyless cold replay must succeed");
        assert!(!cold.cache_hit);
        assert_eq!(rt.cold_admissions(), 1);
        assert_eq!(rt.warm_hits(), 0);

        let warm_keyless = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &keyless_auth,
                "ai_eval_kernel",
                b"warm-keyless",
                &grant,
            )
            .expect("identical keyless auth hits cache");
        assert!(warm_keyless.cache_hit);
        assert_eq!(rt.warm_hits(), 1);

        // 2. EXPLOIT 1: PinnedLmsSignatureV3 with an all-zero forged signature MUST fail closed!
        let forged_sig = build_forged_zero_lms_sig();
        let forged_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.prod_pk,
            signature: &forged_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let forged_err = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &forged_auth,
                "ai_eval_kernel",
                b"exploit-forged-lms",
                &grant,
            )
            .expect_err("forged LMS signature MUST NEVER hit keyless warm cache");
        assert_eq!(forged_err.code(), E_EVAL_LMS_INVALID);
        assert_eq!(rt.warm_hits(), 1);

        // 3. EXPLOIT 2: ProofReplayWithOptionalPins with mismatched expected_spec_id MUST fail closed!
        let wrong_spec_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some([0xee; 32]),
            expected_exec_text_blake3: Some(exec_text_pin),
            expected_artifact_blake3: Some(artifact_pin),
        };
        let pin_err = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &wrong_spec_auth,
                "ai_eval_kernel",
                b"exploit-wrong-spec-pin",
                &grant,
            )
            .expect_err("mismatched expected_spec_id pin MUST fail closed even on warm cache");
        assert_eq!(pin_err.code(), E_EVAL_PAYLOAD_TAMPERED);

        let wrong_exec_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some([0xdd; 32]),
            expected_artifact_blake3: Some(artifact_pin),
        };
        assert_eq!(
            rt.eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &wrong_exec_auth,
                "ai_eval_kernel",
                b"exploit-wrong-exec-pin",
                &grant,
            )
            .expect_err("mismatched expected_exec_text_blake3 MUST fail closed")
            .code(),
            E_EVAL_PAYLOAD_TAMPERED
        );

        let wrong_art_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: Some(exec_text_pin),
            expected_artifact_blake3: Some([0xcc; 32]),
        };
        assert_eq!(
            rt.eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &wrong_art_auth,
                "ai_eval_kernel",
                b"exploit-wrong-artifact-pin",
                &grant,
            )
            .expect_err("mismatched expected_artifact_blake3 MUST fail closed")
            .code(),
            E_EVAL_PAYLOAD_TAMPERED
        );

        // 4. Valid PinnedLmsSignatureV3 MUST NOT reuse keyless entry (must cold-verify LMS first).
        let valid_lms_auth = NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: &fx.prod_pk,
            signature: &valid_sig,
            custody: ReleaseKeyCustodyProfile::ProductionRelease,
        };
        let lms_cold = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &valid_lms_auth,
                "ai_eval_kernel",
                b"valid-lms",
                &grant,
            )
            .expect("valid LMS signature succeeds via cold verification");
        assert!(!lms_cold.cache_hit);
        assert_eq!(rt.cold_admissions(), 2);

        let lms_warm = rt
            .eval(
                &npkg,
                &fx.checkpoint,
                fx.policy(),
                &valid_lms_auth,
                "ai_eval_kernel",
                b"valid-lms",
                &grant,
            )
            .expect("identical valid LMS auth hits its own cache entry");
        assert!(lms_warm.cache_hit);
        assert_eq!(rt.warm_hits(), 2);
    }

    #[test]
    fn p1_elf_wx_audit_covers_nfat_fat_multi_isa_and_rejects_exec_gnu_stack_interp_tls() {
        const EM_AARCH64: u16 = 183;

        // Single-ISA ELF64 checks:
        let non_exec_stack = build_elf_carrier_with_extra_phdr(
            EM_X86_64,
            false,
            Some((PT_GNU_STACK, PF_R | PF_W)),
        );
        check_elf_payload_wx(&non_exec_stack, NpkgCoreIsaProfile::X86_64Avx2)
            .expect("non-executable PT_GNU_STACK (RW) must pass");

        let exec_stack = build_elf_carrier_with_extra_phdr(
            EM_X86_64,
            false,
            Some((PT_GNU_STACK, PF_R | PF_W | PF_X)),
        );
        assert_eq!(
            check_elf_payload_wx(&exec_stack, NpkgCoreIsaProfile::X86_64Avx2)
                .expect_err("executable PT_GNU_STACK MUST fail closed")
                .code(),
            E_EVAL_WX_VIOLATION
        );

        let interp_elf = build_elf_carrier_with_extra_phdr(EM_X86_64, false, Some((PT_INTERP, PF_R)));
        assert_eq!(
            check_elf_payload_wx(&interp_elf, NpkgCoreIsaProfile::X86_64Avx2)
                .expect_err("PT_INTERP MUST fail closed")
                .code(),
            E_EVAL_PAYLOAD_TAMPERED
        );

        let tls_elf = build_elf_carrier_with_extra_phdr(EM_X86_64, false, Some((PT_TLS, PF_R)));
        assert_eq!(
            check_elf_payload_wx(&tls_elf, NpkgCoreIsaProfile::X86_64Avx2)
                .expect_err("PT_TLS MUST fail closed")
                .code(),
            E_EVAL_PAYLOAD_TAMPERED
        );

        // FatMultiIsa NFAT checks: clean slice 0 + clean or malicious slice 1!
        let clean_x86 = build_elf_carrier_with_extra_phdr(EM_X86_64, false, None);
        let clean_arm = build_elf_carrier_with_extra_phdr(EM_AARCH64, false, None);
        let clean_nfat = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Avx2, clean_x86.clone()),
            (NpkgCoreIsaProfile::Aarch64Neon, clean_arm),
        ]);
        check_elf_payload_wx(&clean_nfat, NpkgCoreIsaProfile::X86_64Avx2)
            .expect("clean FatMultiIsa NFAT must pass");

        let wx_arm = build_elf_carrier_with_extra_phdr(EM_AARCH64, true, None);
        let wx_nfat = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Avx2, clean_x86.clone()),
            (NpkgCoreIsaProfile::Aarch64Neon, wx_arm),
        ]);
        assert_eq!(
            check_elf_payload_wx(&wx_nfat, NpkgCoreIsaProfile::X86_64Avx2)
                .expect_err("NFAT with W+X in second ISA slice MUST fail closed")
                .code(),
            E_EVAL_WX_VIOLATION
        );

        let exec_stack_arm = build_elf_carrier_with_extra_phdr(
            EM_AARCH64,
            false,
            Some((PT_GNU_STACK, PF_R | PF_W | PF_X)),
        );
        let exec_stack_nfat = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Avx2, clean_x86.clone()),
            (NpkgCoreIsaProfile::Aarch64Neon, exec_stack_arm),
        ]);
        assert_eq!(
            check_elf_payload_wx(&exec_stack_nfat, NpkgCoreIsaProfile::X86_64Avx2)
                .expect_err("NFAT with executable PT_GNU_STACK in second slice MUST fail closed")
                .code(),
            E_EVAL_WX_VIOLATION
        );

        let interp_arm = build_elf_carrier_with_extra_phdr(EM_AARCH64, false, Some((PT_INTERP, PF_R)));
        let interp_nfat = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Avx2, clean_x86.clone()),
            (NpkgCoreIsaProfile::Aarch64Neon, interp_arm),
        ]);
        assert_eq!(
            check_elf_payload_wx(&interp_nfat, NpkgCoreIsaProfile::X86_64Avx2)
                .expect_err("NFAT with PT_INTERP in second slice MUST fail closed")
                .code(),
            E_EVAL_PAYLOAD_TAMPERED
        );

        let tls_arm = build_elf_carrier_with_extra_phdr(EM_AARCH64, false, Some((PT_TLS, PF_R)));
        let tls_nfat = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Avx2, clean_x86),
            (NpkgCoreIsaProfile::Aarch64Neon, tls_arm),
        ]);
        assert_eq!(
            check_elf_payload_wx(&tls_nfat, NpkgCoreIsaProfile::X86_64Avx2)
                .expect_err("NFAT with PT_TLS in second slice MUST fail closed")
                .code(),
            E_EVAL_PAYLOAD_TAMPERED
        );
    }
}
