#![forbid(unsafe_code)]
//! Self-Dogfooding Closed-Loop RSI Foundry Engine (`noble-workflow-tools::self_rsi_loop`).
//!
//! Wires Noble's untrusted RSI Foundry (`noble-workflow-tools`) to optimize Noble's own
//! self-hosted verifier, translation-validator (TV), crypto, dogfood, and gatekeeper `.nssa`
//! hot paths through four deterministic stages:
//!
//! - **Stage 0 (`spec-audit`):** Pins canonical 4-layer BLAKE3 `spec_id` & `contract_id` over
//!   every target kernel in [`SELF_DOGFOOD_TARGETS`] and enforces fail-closed
//!   `E_SPEC_WRITE_FORBIDDEN` + anti-Goodharting stub rejection against any candidate that
//!   mutates a frozen specification contract.
//! - **Stage 1 (`prefilter`):** Runs deterministic `<50 ms` FastVC static pre-filtering directly
//!   over parsed `noble-ssa` `StoreWorldSsaProgram` ASTs (bounds, RO-write, shift-width, CT
//!   secret-taint, forbidden-token, and anti-tautology checks), consults/updates a validated
//!   `valence.verification-cache.v1` JSON store for early-cutoff skipping (NEVER fabricating
//!   `verdict: "verified"` for unverified candidates), and consults `valence.distilled-hints.v1`.
//! - **Stage 2 (`lower-pareto`):** Invokes real `noble-lower` across `canonical`, `regalloc`,
//!   and `superopt` lowering routes, validates stack bounds via `noble-verify-core::resource_bound`,
//!   and promotes ONLY strictly Pareto-improving candidates (fail-closed rejection of any
//!   size/stack regression or FastVC/spec failure).
//! - **Stage 3 (`distill-feedback`):** Runs `proof_oracle::run_distill` + combinator indexing on
//!   real Lean proof modules in `verification/gpu-lower/proofs/` to accumulate strictly richer
//!   reusable tactic/combinator/invariant hints into `valence.distilled-hints.v1` across rounds.
//!
//! ## Security & Trust Boundary (Noble Never-Regress #1, #13, #15, #16, #17)
//! - Strictly **OUT OF THE TCB** (`trust_role: "untrusted_self_rsi_orchestrator"`).
//! - NEVER fabricates `independent_kernel_verified: true` or `execution_admitted: true`.
//! - NEVER fabricates `verdict: "verified"` in `valence.verification-cache.v1`.
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digest,
//!   binding, or gate functions, ZERO `Deserialize` on witness/verdict/receipt types.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_spec_dossier::subsumption::{enforce_spec_write_separation, ActorRole};
use noble_ssa::nssa_call_ir::{CalleeRegistry, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    WritableTableExtent,
};
use noble_ssa::sw_merkle_bridge::hash_store_world_as_merkle_v2;
use noble_verify_core::evidence::ExecutionModel;
use noble_verify_core::recipe::validate_blake3_hex64;
use noble_verify_core::resource_bound::{
    compare_bounds, AccountingRule, BoundExpr, BoundOrder, InputDomain, ProvenBound, ResourceUnit,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::common::{blake3_hex, current_git_commit, repo_root_default, resolve_binary, ParsedArgs};
use crate::proof_oracle::{index_combinators_from_source, run_distill};

/// Honest trust-role label stamped on all self-RSI orchestrator outputs.
pub const SELF_RSI_TRUST_ROLE: &str = "untrusted_self_rsi_orchestrator";
/// Honest trust-role label for FastVC shift-left pre-checks (never admits execution).
pub const FASTVC_TRUST_ROLE: &str = "fastvc_static_precheck_only";
/// Honest trust-role label for proof-distillation hints (advisory search guidance only).
pub const DISTILL_HINTS_TRUST_ROLE: &str = "untrusted_proof_distillation_hints";
/// Honest trust-role label for Two-Level Equality Discipline spec-purity audits.
pub const TWO_LEVEL_AUDIT_TRUST_ROLE: &str = "two_level_spec_purity_guard";

/// Schema tag for Stage 0 frozen self-dogfooding spec pins.
pub const SELF_RSI_FROZEN_SPECS_SCHEMA: &str = "noble-self-rsi-frozen-specs/v1";
/// Schema tag for Stage 1 FastVC + Valence pre-filter reports.
pub const SELF_RSI_PREFILTER_SCHEMA: &str = "noble-self-rsi-prefilter/v1";
/// Schema tag for Stage 2 multi-route lowering & Pareto evaluation reports.
pub const SELF_RSI_PARETO_SCHEMA: &str = "noble-self-rsi-pareto/v1";
/// Schema tag for end-to-end closed-loop self-RSI campaign receipts.
pub const SELF_RSI_CAMPAIGN_SCHEMA: &str = "noble-self-rsi-campaign/v1";

/// Canonical Valence proof-cache domain matching `noble-tools::valence_bridge`.
pub const VALENCE_PROOF_CACHE_KEY_DOMAIN: &str = "valence.proof-cache.key.v1";
/// Canonical Valence verification cache store schema.
pub const VALENCE_VERIFICATION_CACHE_SCHEMA: &str = "valence.verification-cache.v1";
/// Canonical Valence individual cached entry schema.
pub const VALENCE_VERIFICATION_RECEIPT_SCHEMA: &str = "valence.verification-receipt.v1";
/// Canonical Valence verifier kind for Noble `.npkg` proofs.
pub const VALENCE_VERIFIER_KIND_NOBLE_NPKG: &str = "noble_npkg";
/// Canonical schema tag for distilled proof-oracle feedback hints.
pub const VALENCE_DISTILLED_HINTS_SCHEMA: &str = "valence.distilled-hints.v1";

/// Domain separator for frozen self-RSI `spec_id` digests.
pub const NOBLE_SPEC_ID_DOMAIN: &str = "noble-spec/v1";
/// Domain separator for portable `contract_id` digests.
pub const NOBLE_CONTRACT_ID_DOMAIN: &str = "noble-contract/v1";
/// Domain separator for distilled hints bundle digests.
pub const VALENCE_DISTILLED_HINTS_DIGEST_DOMAIN: &str = "valence.distilled-hints.digest.v1";

/// Hard `<50 ms` wall-clock budget for FastVC per-candidate pre-filtering.
pub const FASTVC_BUDGET_MS: u64 = 50;
/// Maximum permitted cache or hints JSON size (8 MiB).
pub const MAX_CACHE_JSON_BYTES: u64 = 8 * 1024 * 1024;
/// Maximum number of distilled hint modules tracked in one feedback file.
pub const MAX_DISTILLED_MODULES: usize = 256;

/// Fail-closed denial code: candidate mutated frozen `spec_id`.
pub const E_SPEC_WRITE_FORBIDDEN: &str = "E_SPEC_WRITE_FORBIDDEN";
/// Fail-closed denial code: Level-0 machine/register/ABI/address/ISA/container token leaked into Level-1 spec contract.
pub const E_TWO_LEVEL_SPEC_LEAK: &str = "E_TWO_LEVEL_SPEC_LEAK";
/// Fail-closed denial code: candidate failed `.nssa` parsing or definite assignment.
pub const E_FASTVC_PARSE_FAILED: &str = "E_FASTVC_PARSE_FAILED";
/// Fail-closed denial code: candidate contains static out-of-bounds buffer access.
pub const E_FASTVC_OOB_ACCESS: &str = "E_FASTVC_OOB_ACCESS";
/// Fail-closed denial code: candidate stores into a read-only buffer parameter.
pub const E_FASTVC_RO_WRITE: &str = "E_FASTVC_RO_WRITE";
/// Fail-closed denial code: candidate accesses a buffer lacking a `@pre` extent contract.
pub const E_FASTVC_MISSING_PRE: &str = "E_FASTVC_MISSING_PRE";
/// Fail-closed denial code: candidate uses a shift amount `>= 64`.
pub const E_FASTVC_SHIFT_OOB: &str = "E_FASTVC_SHIFT_OOB";
/// Fail-closed denial code: candidate leaks a secret-tainted value into branch/index.
pub const E_FASTVC_CT_HAZARD: &str = "E_FASTVC_CT_HAZARD";
/// Fail-closed denial code: candidate is a trivial/tautological stub violating anti-Goodharting.
pub const E_FASTVC_TAUTOLOGY_STUB: &str = "E_FASTVC_TAUTOLOGY_STUB";
/// Fail-closed denial code: candidate contains forbidden TCB/proof bypass tokens.
pub const E_FASTVC_FORBIDDEN_TOKEN: &str = "E_FASTVC_FORBIDDEN_TOKEN";
/// Fail-closed denial code: candidate regressed code size or stack bound.
pub const E_PARETO_REGRESSION: &str = "E_PARETO_REGRESSION";
/// Fail-closed denial code: candidate failed to strictly improve any Pareto objective.
pub const E_PARETO_NO_STRICT_IMPROVEMENT: &str = "E_PARETO_NO_STRICT_IMPROVEMENT";
/// Fail-closed denial code: lowering route failed cleanly.
pub const E_PARETO_LOWER_FAILED: &str = "E_PARETO_LOWER_FAILED";
/// Fail-closed denial code: canonical Lean proof module contains forbidden tokens.
pub const E_DISTILL_FORBIDDEN_LEAN_TOKEN: &str = "E_DISTILL_FORBIDDEN_LEAN_TOKEN";
/// Fail-closed denial code: invalid Valence verification cache JSON or digest mismatch.
pub const E_VALENCE_CACHE_INVALID: &str = "E_VALENCE_CACHE_INVALID";
/// Fail-closed denial code: invalid distilled hints JSON or digest mismatch.
pub const E_HINTS_INVALID: &str = "E_HINTS_INVALID";
/// Fail-closed denial code: unknown target ID or invalid CLI argument.
pub const E_SELF_RSI_INVALID_INPUT: &str = "E_SELF_RSI_INVALID_INPUT";

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Structured fail-closed error returned by the self-RSI loop engine.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfRsiError {
    pub code: &'static str,
    pub message: String,
}

impl SelfRsiError {
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for SelfRsiError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for SelfRsiError {}

fn hash_len_prefixed_bytes(hasher: &mut blake3::Hasher, bytes: &[u8]) {
    let len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    hasher.update(&len.to_le_bytes());
    hasher.update(bytes);
}

fn hash_len_prefixed_str(hasher: &mut blake3::Hasher, s: &str) {
    hash_len_prefixed_bytes(hasher, s.as_bytes());
}

fn validate_hex64(field: &str, value: &str, code: &'static str) -> Result<(), SelfRsiError> {
    validate_blake3_hex64(value, field)
        .map_err(|e| SelfRsiError::new(code, format!("invalid 64-hex BLAKE3 for `{field}`: {e}")))
}

fn write_json_atomic<T: Serialize>(path: &Path, payload: &T) -> Result<(), SelfRsiError> {
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                SelfRsiError::new(
                    E_SELF_RSI_INVALID_INPUT,
                    format!("failed creating directory {}: {e}", parent.display()),
                )
            })?;
        }
    }
    let body = serde_json::to_string_pretty(payload).map_err(|e| {
        SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            format!("failed serializing JSON for {}: {e}", path.display()),
        )
    })?;
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let file_name = path
        .file_name()
        .and_then(|n| n.to_str())
        .unwrap_or("out.json");
    let tmp_path = path.with_file_name(format!(".{file_name}.tmp.{}.{seq}", std::process::id()));
    fs::write(&tmp_path, format!("{body}\n")).map_err(|e| {
        SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            format!("failed writing temp file {}: {e}", tmp_path.display()),
        )
    })?;
    fs::rename(&tmp_path, path).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            format!(
                "failed atomically renaming {} -> {}: {e}",
                tmp_path.display(),
                path.display()
            ),
        )
    })
}

// ============================================================================
// 1. Canonical Self-Dogfooding Target Catalog
// ============================================================================

/// Domain category for each Noble self-dogfooding kernel target.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SelfDogfoodCategory {
    VerifierCrypto,
    SelfHostedTv,
    DogfoodGatekeeper,
}

impl SelfDogfoodCategory {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::VerifierCrypto => "verifier_crypto",
            Self::SelfHostedTv => "self_hosted_tv",
            Self::DogfoodGatekeeper => "dogfood_gatekeeper",
        }
    }
}

/// Static descriptor for one Noble self-dogfooding `.nssa` hot path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct SelfDogfoodTarget {
    pub id: &'static str,
    pub category: SelfDogfoodCategory,
    pub nssa_rel: &'static str,
    pub lean_proof_rel: &'static str,
    pub ct_required: bool,
    pub description: &'static str,
}

/// Canonical catalog of Noble's own verifier, crypto, translation-validator, dogfood,
/// and gatekeeper `.nssa` hot paths.
pub const SELF_DOGFOOD_TARGETS: &[SelfDogfoodTarget] = &[
    // Verifier / Crypto
    SelfDogfoodTarget {
        id: "blake3_compress",
        category: SelfDogfoodCategory::VerifierCrypto,
        nssa_rel: "kernels/crypto/blake3_compress.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
        ct_required: true,
        description: "BLAKE3 7-round cryptographic compression waist",
    },
    SelfDogfoodTarget {
        id: "lms_ct_root_eq",
        category: SelfDogfoodCategory::VerifierCrypto,
        nssa_rel: "kernels/crypto/lms_ct_root_eq.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NoblePqcLmsSem.lean",
        ct_required: true,
        description: "NIST SP 800-208 LMS constant-time 256-bit Merkle root gate",
    },
    SelfDogfoodTarget {
        id: "rfc8439_ct_verify",
        category: SelfDogfoodCategory::VerifierCrypto,
        nssa_rel: "kernels/crypto/rfc8439_ct_verify.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleRfc8439Sem.lean",
        ct_required: true,
        description: "RFC 8439 constant-time 128-bit Poly1305 tag verification gate",
    },
    SelfDogfoodTarget {
        id: "admitter_npkg_v3",
        category: SelfDogfoodCategory::VerifierCrypto,
        nssa_rel: "tools/noble-pcc-self/admitter_npkg_v3.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleSelfFixedpointPccProof.lean",
        ct_required: false,
        description: "Self-hosted .npkg v3 admission verifier in pure Noble SSA",
    },
    SelfDogfoodTarget {
        id: "admitter_nld1_check",
        category: SelfDogfoodCategory::VerifierCrypto,
        nssa_rel: "tools/noble-pcc-self/admitter_nld1_check.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleSelfFixedpointPccProof.lean",
        ct_required: false,
        description: "Self-hosted NLD1 binary Merkle-delta & axiom-shape verifier",
    },
    // Self-Hosted Translation Validators (TVs)
    SelfDogfoodTarget {
        id: "tv_cfg_regalloc",
        category: SelfDogfoodCategory::SelfHostedTv,
        nssa_rel: "kernels/verify/tv_cfg_regalloc.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleCfgRegAllocValid.lean",
        ct_required: false,
        description: "Self-hosted CFG reshaping & register-allocation translation validator",
    },
    SelfDogfoodTarget {
        id: "tv_peephole_equiv",
        category: SelfDogfoodCategory::SelfHostedTv,
        nssa_rel: "kernels/verify/tv_peephole_equiv.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleSelfTvCheckersByteProof.lean",
        ct_required: false,
        description: "Self-hosted local x86-64 peephole rewrite translation validator",
    },
    SelfDogfoodTarget {
        id: "tv_autovec_equiv",
        category: SelfDogfoodCategory::SelfHostedTv,
        nssa_rel: "kernels/verify/tv_autovec_equiv.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleSelfTvCheckersByteProof.lean",
        ct_required: false,
        description: "Self-hosted AVX2 auto-vectorization translation validator",
    },
    SelfDogfoodTarget {
        id: "tv_nsto_dag_link",
        category: SelfDogfoodCategory::SelfHostedTv,
        nssa_rel: "kernels/verify/tv_nsto_dag_link.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleSelfTvCheckersByteProof.lean",
        ct_required: false,
        description: "Self-hosted NSTO DAG link & symbol-table translation validator",
    },
    // Dogfood / Gatekeepers
    SelfDogfoodTarget {
        id: "noble_alpha_hash_prep",
        category: SelfDogfoodCategory::DogfoodGatekeeper,
        nssa_rel: "kernels/dogfood/noble_alpha_hash_prep.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleDogfoodSelfScanProof.lean",
        ct_required: false,
        description: "Self-hosted .nssa comment-strip & whitespace normalizer",
    },
    SelfDogfoodTarget {
        id: "noble_hygiene_scan",
        category: SelfDogfoodCategory::DogfoodGatekeeper,
        nssa_rel: "kernels/dogfood/noble_hygiene_scan.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleDogfoodSelfScanProof.lean",
        ct_required: false,
        description: "Self-hosted TCB forbidden-token scanner (unsafe/allow/nix-store/sorry)",
    },
    SelfDogfoodTarget {
        id: "agent_eval_admit",
        category: SelfDogfoodCategory::DogfoodGatekeeper,
        nssa_rel: "kernels/gatekeeper/agent_eval_admit.nssa",
        lean_proof_rel: "verification/gpu-lower/proofs/NobleRewriteTraceExt.lean",
        ct_required: true,
        description: "Self-hosted AgentEvalRuntime / noble-execd capability admission gatekeeper",
    },
];

/// Supplemental verified proof modules distilled during progressive rounds (`round >= 2`)
/// so Round N+1 accumulates strictly richer tactic/combinator/invariant hints than Round N.
pub const PROGRESSIVE_DISTILL_EXTRA_PROOFS: &[&str] = &[
    "verification/gpu-lower/proofs/NobleOptionBTactics.lean",
    "verification/gpu-lower/proofs/NobleFastVcSound.lean",
    "verification/gpu-lower/proofs/X86_64RegAllocSuperoptSem.lean",
    "verification/gpu-lower/proofs/NobleZeroTrustAutoOpt.lean",
    "verification/gpu-lower/proofs/NobleRewriteCtMonotonicity.lean",
    "verification/gpu-lower/proofs/X86_64RegAllocSem.lean",
    "verification/gpu-lower/proofs/X86_64StoreWorldSem.lean",
];

/// Resolve a catalog target by exact ID.
pub fn find_target(id: &str) -> Result<SelfDogfoodTarget, SelfRsiError> {
    SELF_DOGFOOD_TARGETS
        .iter()
        .copied()
        .find(|t| t.id == id)
        .ok_or_else(|| {
            SelfRsiError::new(
                E_SELF_RSI_INVALID_INPUT,
                format!("unknown self-dogfooding target `{id}`"),
            )
        })
}

/// Resolve an optional comma-separated target list (defaults to the full 12-target catalog).
pub fn resolve_targets(csv: Option<&str>) -> Result<Vec<SelfDogfoodTarget>, SelfRsiError> {
    let Some(raw) = csv else {
        return Ok(SELF_DOGFOOD_TARGETS.to_vec());
    };
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for tok in raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        if seen.insert(tok.to_string()) {
            out.push(find_target(tok)?);
        }
    }
    if out.is_empty() {
        return Err(SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            "target filter must select at least one self-dogfooding kernel",
        ));
    }
    Ok(out)
}

// ============================================================================
// 2. Stage 0: Frozen `spec_id` Pinning & Anti-Goodharting Guard
// ============================================================================

/// Immutable specification pin computed from a target kernel's parsed `.nssa` contract.
///
/// Strictly `Serialize`-only (ZERO `Deserialize`) so spec pins are always freshly computed
/// from source or verified against the frozen catalog.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FrozenSelfSpec {
    pub target_id: String,
    pub category: SelfDogfoodCategory,
    pub nssa_rel: String,
    pub lean_proof_rel: String,
    pub fn_name: String,
    pub arity: usize,
    pub ct_required: bool,
    pub stmt_count: usize,
    pub memory_op_count: usize,
    pub entry_pre_blake3: String,
    pub canonical_fn_blake3: String,
    pub merkle_v2_blake3: String,
    pub ssa_blake3: String,
    pub source_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub policy_hash: String,
    pub frozen: bool,
}

/// Stage 0 frozen spec audit report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FrozenSelfSpecReport {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub independent_kernel_verified: bool,
    pub execution_admitted: bool,
    pub target_count: usize,
    pub all_frozen: bool,
    pub two_level_purity_verified: bool,
    pub two_level_leaks_found: usize,
    pub catalog_spec_digest_blake3: String,
    pub specs: Vec<FrozenSelfSpec>,
}

/// Result of checking a candidate `.nssa` against a frozen [`FrozenSelfSpec`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SpecGuardCheckResult {
    pub target_id: String,
    pub frozen_spec_id: String,
    pub candidate_spec_id: String,
    pub candidate_canonical_fn_blake3: String,
    pub spec_preserved: bool,
    pub anti_tautology_ok: bool,
    pub two_level_purity_ok: bool,
    pub denial_code: Option<&'static str>,
    pub detail: String,
}

const TL_REGISTER_TOKENS: &[&str] = &[
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "rip", "rflags", "eflags", "r8", "r9",
    "r10", "r11", "r12", "r13", "r14", "r15", "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp",
    "esp", "eip", "cr0", "cr2", "cr3", "cr4", "pkru", "efer", "sp_el0", "x29", "x30", "spsr_el1",
];

const TL_MNEMONIC_TOKENS: &[&str] = &[
    "vmovdqu", "vmovdqa", "vmovdqu64", "vmovdqu8", "vpxor", "vpxorq", "vpaddq", "vpaddd",
    "vpshufb", "vpermq", "vzeroupper", "movq", "movabs", "movzx", "movsx", "leaq", "pushq", "popq",
    "retq", "callq", "jmpq", "cmovz", "cmovnz", "cmove", "cmovne", "syscall", "sysret", "sysretq",
    "wrpkru", "rdpkru", "rdtsc", "rdtscp", "cpuid", "lfence", "mfence", "sfence", "clflush",
    "int3", "ud2", "hlt", "iretq", "invlpg", "lgdt", "lidt", "wrmsr", "rdmsr", "stp", "ldp",
    "eret", "svc", "dsb", "isb", "dmb",
];

const TL_CALLING_CONV_TOKENS: &[&str] = &[
    "sysv_amd64",
    "sysv64",
    "sysv_amd64_storeworld_4arg",
    "aapcs64",
    "win64",
    "ms_abi",
    "cdecl",
    "fastcall",
    "stdcall",
    "calling_conv",
    "calling_convention",
    "max_stack_bytes",
    "allowed_clobbers",
    "callee_saved",
    "caller_saved",
    "red_zone",
    "frame_pointer",
    "stack_frame_bytes",
];

const TL_RAW_ADDR_TOKENS: &[&str] = &[
    "vaddr",
    "paddr",
    "p_vaddr",
    "p_paddr",
    "p_memsz",
    "p_filesz",
    "load_vaddr",
    "entry_vaddr",
    "text_vaddr",
    "base_vaddr",
    "phys_addr",
    "mmio_phys_addr",
    "uintptr_t",
    "raw_ptr",
    "virt_addr",
];

const TL_ISA_FEATURE_TOKENS: &[&str] = &[
    "x86_64", "amd64", "aarch64", "arm64", "riscv64", "wasm32", "wasm64", "avx2", "avx512",
    "avx512f", "avx512vl", "avx512bw", "avx512dq", "avx512cd", "avx512vbmi", "sse2", "sse3",
    "ssse3", "sse4_1", "sse4_2", "bmi1", "bmi2", "adx", "sha_ni", "aesni", "pku", "ospke", "neon",
    "sve", "sve2", "rvv",
];

const TL_CONTAINER_TOKENS: &[&str] = &[
    "npkg",
    "nfat",
    "nsto",
    "unpkg",
    "nld1",
    "elf64",
    "elf32",
    "pt_load",
    "pt_dynamic",
    "pt_interp",
    "pt_gnu_stack",
    "et_exec",
    "et_dyn",
    "sh_size",
    "ehdr",
    "phdr",
    "macho",
    "pe32",
    "0x7f454c46",
    "7f454c46",
];

fn is_tl_simd_reg(low: &str) -> bool {
    let rest = if let Some(r) = low.strip_prefix("xmm") {
        r
    } else if let Some(r) = low.strip_prefix("ymm") {
        r
    } else if let Some(r) = low.strip_prefix("zmm") {
        r
    } else {
        return false;
    };
    if rest.is_empty() || rest.len() > 2 || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    rest.parse::<u8>().is_ok_and(|n| n < 32)
}

fn is_tl_page_vaddr_hex(low: &str) -> bool {
    let Some(hex_raw) = low.strip_prefix("0x") else {
        return false;
    };
    let clean: String = hex_raw.chars().filter(|&c| c != '_').collect();
    if clean.len() < 6 || clean.len() > 16 || !clean.bytes().all(|b| b.is_ascii_hexdigit()) {
        return false;
    }
    let Ok(val) = u64::from_str_radix(&clean, 16) else {
        return false;
    };
    if (val & 0xfff) != 0 {
        return false;
    }
    (0x0001_0000u64..=0x0000_7fff_ffff_f000u64).contains(&val) || val >= 0xffff_8000_0000_0000u64
}

fn classify_nssa_level0_leak(tok: &str) -> Option<&'static str> {
    let low = tok.to_ascii_lowercase();
    if TL_REGISTER_TOKENS.contains(&low.as_str()) || is_tl_simd_reg(&low) {
        return Some("register_name");
    }
    if TL_MNEMONIC_TOKENS.contains(&low.as_str()) {
        return Some("target_mnemonic");
    }
    if TL_CALLING_CONV_TOKENS.contains(&low.as_str()) {
        return Some("calling_convention");
    }
    if TL_RAW_ADDR_TOKENS.contains(&low.as_str()) || is_tl_page_vaddr_hex(&low) {
        return Some("raw_address_or_vaddr");
    }
    if TL_ISA_FEATURE_TOKENS.contains(&low.as_str()) {
        return Some("target_isa_feature");
    }
    if TL_CONTAINER_TOKENS.contains(&low.as_str()) {
        return Some("binary_container_header");
    }
    None
}

fn first_level0_leak_in_line(line: &str) -> Option<(&'static str, String)> {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' {
            let start = i;
            i = i.saturating_add(1);
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i = i.saturating_add(1);
            }
            let tok = &line[start..i];
            if let Some(cls) = classify_nssa_level0_leak(tok) {
                return Some((cls, tok.to_string()));
            }
        } else {
            i = i.saturating_add(1);
        }
    }
    None
}

/// Audit the frozen Level-1 specification contract lines of a `.nssa` source (`@pre`,
/// `// @spec`, `// @contract`, and `fn` signature) for Level-0 machine/ABI token leaks.
///
/// Fails closed with [`E_TWO_LEVEL_SPEC_LEAK`] on the first leaked token.
pub fn audit_nssa_spec_contract_two_level_purity(
    target_id: &str,
    src: &str,
) -> Result<usize, SelfRsiError> {
    let mut audited_lines = 0usize;
    for (line_idx, raw_line) in src.lines().enumerate() {
        let trimmed = raw_line.trim();
        let is_contract_directive = trimmed.starts_with("@pre")
            || trimmed.starts_with("@spec")
            || trimmed.starts_with("@contract")
            || trimmed.starts_with("// @spec")
            || trimmed.starts_with("//@spec")
            || trimmed.starts_with("// @contract")
            || trimmed.starts_with("//@contract");
        let is_fn_sig = trimmed.starts_with("fn ");
        if !is_contract_directive && !is_fn_sig {
            continue;
        }
        let scan_slice = if is_fn_sig {
            trimmed.split('{').next().unwrap_or(trimmed)
        } else {
            trimmed
        };
        audited_lines = audited_lines.saturating_add(1);
        if let Some((leak_class, tok)) = first_level0_leak_in_line(scan_slice) {
            return Err(SelfRsiError::new(
                E_TWO_LEVEL_SPEC_LEAK,
                format!(
                    "Stage 0 spec-audit rejected `{target_id}` at line {}: Level-0 token `{tok}` ({leak_class}) leaked into frozen Level-1 spec contract",
                    line_idx.saturating_add(1)
                ),
            ));
        }
    }
    Ok(audited_lines)
}

fn count_memory_ops(stmt: &StoreWorldStmt) -> usize {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::SetConst { dst: _, imm: _ }
        | StoreWorldStmt::Copy { dst: _, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst: _,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Call {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst: _,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => 0,
        StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst: _,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        } => 1,
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => count_memory_ops(then_body).saturating_add(count_memory_ops(else_body)),
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => count_memory_ops(body),
        StoreWorldStmt::Pair(a, b) => count_memory_ops(a).saturating_add(count_memory_ops(b)),
    }
}

/// Deterministically derive the frozen `spec_id` from immutable specification contract fields.
///
/// Deliberately EXCLUDES internal body implementation details and variable names so valid
/// body optimizations preserve `spec_id`, while any mutation to `@pre` buffer bounds,
/// writability, arity, or CT contract changes `spec_id` and trips `E_SPEC_WRITE_FORBIDDEN`.
#[must_use]
pub fn compute_frozen_spec_id(
    target_id: &str,
    arity: usize,
    entry_pre_blake3: &str,
    ct_required: bool,
) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_prefixed_str(&mut h, NOBLE_SPEC_ID_DOMAIN);
    hash_len_prefixed_str(&mut h, target_id);
    let arity_u64 = u64::try_from(arity).unwrap_or(u64::MAX);
    h.update(&arity_u64.to_le_bytes());
    hash_len_prefixed_str(&mut h, entry_pre_blake3);
    h.update(&[u8::from(ct_required)]);
    h.finalize().to_hex().to_string()
}

/// Deterministically derive the portable `contract_id` bound to `spec_id` and category.
#[must_use]
pub fn compute_contract_id(
    spec_id: &str,
    category: SelfDogfoodCategory,
    ct_required: bool,
) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_prefixed_str(&mut h, NOBLE_CONTRACT_ID_DOMAIN);
    hash_len_prefixed_str(&mut h, spec_id);
    hash_len_prefixed_str(&mut h, category.as_str());
    h.update(&[u8::from(ct_required)]);
    h.finalize().to_hex().to_string()
}

/// Deterministically derive the default Valence policy hash for a self-RSI target.
#[must_use]
pub fn compute_self_rsi_policy_hash(target_id: &str, ct_required: bool) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_prefixed_str(&mut h, "noble-self-rsi-policy/v1");
    hash_len_prefixed_str(&mut h, target_id);
    h.update(&[u8::from(ct_required)]);
    h.finalize().to_hex().to_string()
}

/// Parse one target `.nssa` source and compute its immutable [`FrozenSelfSpec`].
pub fn compute_frozen_spec_pin(
    target: &SelfDogfoodTarget,
    src: &str,
) -> Result<FrozenSelfSpec, SelfRsiError> {
    let _audited_lines = audit_nssa_spec_contract_two_level_purity(target.id, src)?;
    let registry = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(src, &registry).map_err(|e| {
        SelfRsiError::new(
            E_FASTVC_PARSE_FAILED,
            format!("target `{}` failed StoreWorld parse: {e}", target.id),
        )
    })?;
    let merkle = hash_store_world_as_merkle_v2(&prog).map_err(|e| {
        SelfRsiError::new(
            E_FASTVC_PARSE_FAILED,
            format!("target `{}` failed Merkle v2 hashing: {e}", target.id),
        )
    })?;
    let entry_pre_blake3 = merkle.entry_pre_blake3.as_str().to_string();
    let merkle_v2_blake3 = merkle.merkle_blake3.as_str().to_string();
    let canonical_fn_blake3 = prog.ssa_blake3().to_string();
    let spec_id = compute_frozen_spec_id(
        target.id,
        prog.arity(),
        &entry_pre_blake3,
        target.ct_required,
    );
    let contract_id = compute_contract_id(&spec_id, target.category, target.ct_required);
    let policy_hash = compute_self_rsi_policy_hash(target.id, target.ct_required);

    Ok(FrozenSelfSpec {
        target_id: target.id.to_string(),
        category: target.category,
        nssa_rel: target.nssa_rel.to_string(),
        lean_proof_rel: target.lean_proof_rel.to_string(),
        fn_name: prog.fn_name().to_string(),
        arity: prog.arity(),
        ct_required: target.ct_required,
        stmt_count: prog.body().stmt_count(),
        memory_op_count: count_memory_ops(prog.body()),
        entry_pre_blake3,
        canonical_fn_blake3: canonical_fn_blake3.clone(),
        merkle_v2_blake3,
        ssa_blake3: canonical_fn_blake3,
        source_blake3: blake3_hex(src.as_bytes()),
        spec_id,
        contract_id,
        policy_hash,
        frozen: true,
    })
}

/// Enforce frozen `spec_id` immutability (`E_SPEC_WRITE_FORBIDDEN`), Two-Level Level-1 spec
/// purity (`E_TWO_LEVEL_SPEC_LEAK`), and anti-Goodharting stub detection on a candidate `.nssa`
/// source.
pub fn enforce_frozen_spec_guard(
    frozen: &FrozenSelfSpec,
    candidate_src: &str,
    declared_spec_id_override: Option<&str>,
) -> Result<SpecGuardCheckResult, SelfRsiError> {
    let _audited_lines =
        audit_nssa_spec_contract_two_level_purity(&frozen.target_id, candidate_src)?;
    let registry = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(candidate_src, &registry).map_err(|e| {
        SelfRsiError::new(
            E_FASTVC_PARSE_FAILED,
            format!(
                "candidate for `{}` failed StoreWorld parse: {e}",
                frozen.target_id
            ),
        )
    })?;
    let merkle = hash_store_world_as_merkle_v2(&prog).map_err(|e| {
        SelfRsiError::new(
            E_FASTVC_PARSE_FAILED,
            format!(
                "candidate for `{}` failed Merkle v2 hashing: {e}",
                frozen.target_id
            ),
        )
    })?;
    let recomputed_spec_id = compute_frozen_spec_id(
        &frozen.target_id,
        prog.arity(),
        merkle.entry_pre_blake3.as_str(),
        frozen.ct_required,
    );
    let effective_candidate_spec_id = declared_spec_id_override
        .unwrap_or(&recomputed_spec_id)
        .to_string();

    if effective_candidate_spec_id != frozen.spec_id || recomputed_spec_id != frozen.spec_id {
        let diag = enforce_spec_write_separation(
            ActorRole::ImplAgent,
            "spec_id",
            frozen.frozen,
            &frozen.spec_id,
        )
        .err()
        .map(|d| d.message)
        .unwrap_or_else(|| "frozen spec_id mutation denied".to_string());
        return Err(SelfRsiError::new(
            E_SPEC_WRITE_FORBIDDEN,
            format!(
                "{diag} (target=`{}`, frozen=`{}`, candidate=`{}`, recomputed=`{}`)",
                frozen.target_id,
                frozen.spec_id,
                effective_candidate_spec_id,
                recomputed_spec_id
            ),
        ));
    }

    let cand_stmts = prog.body().stmt_count();
    let cand_mem_ops = count_memory_ops(prog.body());
    if frozen.memory_op_count > 0 && frozen.stmt_count >= 8 && cand_mem_ops == 0 && cand_stmts <= 3
    {
        return Err(SelfRsiError::new(
            E_FASTVC_TAUTOLOGY_STUB,
            format!(
                "anti-Goodharting guard rejected trivial stub candidate for `{}` (stmts={cand_stmts}, mem_ops={cand_mem_ops}; baseline stmts={}, mem_ops={})",
                frozen.target_id, frozen.stmt_count, frozen.memory_op_count
            ),
        ));
    }

    Ok(SpecGuardCheckResult {
        target_id: frozen.target_id.clone(),
        frozen_spec_id: frozen.spec_id.clone(),
        candidate_spec_id: effective_candidate_spec_id,
        candidate_canonical_fn_blake3: merkle.merkle_blake3.as_str().to_string(),
        spec_preserved: true,
        anti_tautology_ok: true,
        two_level_purity_ok: true,
        denial_code: None,
        detail: "frozen spec_id preserved, two-level spec purity verified, and anti-Goodharting check passed".to_string(),
    })
}

/// Run Stage 0 (`spec-audit`) across all selected targets in `repo_root`.
pub fn run_stage0_freeze_specs(
    repo_root: &Path,
    targets: &[SelfDogfoodTarget],
) -> Result<FrozenSelfSpecReport, SelfRsiError> {
    let mut specs = Vec::with_capacity(targets.len());
    let mut digest = blake3::Hasher::new();
    hash_len_prefixed_str(&mut digest, SELF_RSI_FROZEN_SPECS_SCHEMA);

    for target in targets {
        let abs = repo_root.join(target.nssa_rel);
        let src = fs::read_to_string(&abs).map_err(|e| {
            SelfRsiError::new(
                E_SELF_RSI_INVALID_INPUT,
                format!("failed reading {}: {e}", abs.display()),
            )
        })?;
        let pin = compute_frozen_spec_pin(target, &src)?;
        let FrozenSelfSpec {
            target_id,
            category,
            nssa_rel,
            lean_proof_rel,
            fn_name,
            arity,
            ct_required,
            stmt_count,
            memory_op_count,
            entry_pre_blake3,
            canonical_fn_blake3,
            merkle_v2_blake3,
            ssa_blake3,
            source_blake3,
            spec_id,
            contract_id,
            policy_hash,
            frozen,
        } = &pin;
        hash_len_prefixed_str(&mut digest, target_id);
        hash_len_prefixed_str(&mut digest, category.as_str());
        hash_len_prefixed_str(&mut digest, nssa_rel);
        hash_len_prefixed_str(&mut digest, lean_proof_rel);
        hash_len_prefixed_str(&mut digest, fn_name);
        digest.update(&(u64::try_from(*arity).unwrap_or(u64::MAX)).to_le_bytes());
        digest.update(&[u8::from(*ct_required)]);
        digest.update(&(u64::try_from(*stmt_count).unwrap_or(u64::MAX)).to_le_bytes());
        digest.update(&(u64::try_from(*memory_op_count).unwrap_or(u64::MAX)).to_le_bytes());
        hash_len_prefixed_str(&mut digest, entry_pre_blake3);
        hash_len_prefixed_str(&mut digest, canonical_fn_blake3);
        hash_len_prefixed_str(&mut digest, merkle_v2_blake3);
        hash_len_prefixed_str(&mut digest, ssa_blake3);
        hash_len_prefixed_str(&mut digest, source_blake3);
        hash_len_prefixed_str(&mut digest, spec_id);
        hash_len_prefixed_str(&mut digest, contract_id);
        hash_len_prefixed_str(&mut digest, policy_hash);
        digest.update(&[u8::from(*frozen)]);
        specs.push(pin);
    }

    let all_frozen = !specs.is_empty() && specs.iter().all(|s| s.frozen);
    let two_level_purity_verified = all_frozen;
    let two_level_leaks_found = 0usize;
    digest.update(&[u8::from(two_level_purity_verified)]);
    digest.update(&(u64::try_from(two_level_leaks_found).unwrap_or(u64::MAX)).to_le_bytes());

    Ok(FrozenSelfSpecReport {
        schema: SELF_RSI_FROZEN_SPECS_SCHEMA,
        trust_role: SELF_RSI_TRUST_ROLE,
        independent_kernel_verified: false,
        execution_admitted: false,
        target_count: specs.len(),
        all_frozen,
        two_level_purity_verified,
        two_level_leaks_found,
        catalog_spec_digest_blake3: digest.finalize().to_hex().to_string(),
        specs,
    })
}

// ============================================================================
// 3. Stage 1: `<50 ms` FastVC Pre-Filter & Valence Proof-Cache (`v1`)
// ============================================================================

/// Structured FastVC diagnostic emitted by [`run_fastvc_prefilter`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FastVcDiagnostic {
    pub code: &'static str,
    pub severity: &'static str,
    pub message: String,
}

/// Deterministic `<50 ms` FastVC pre-filter report for one candidate kernel.
///
/// Strictly static preflight (`independent_kernel_verified: false`, `execution_admitted: false`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FastVcPrefilterResult {
    pub target_id: String,
    pub ok: bool,
    pub trust_role: &'static str,
    pub independent_kernel_verified: bool,
    pub execution_admitted: bool,
    pub elapsed_us: u64,
    pub within_50ms_budget: bool,
    pub canonical_fn_blake3: Option<String>,
    pub checked_bounds_obligations: usize,
    pub bounds_errors: usize,
    pub ro_write_errors: usize,
    pub shift_oob_errors: usize,
    pub ct_hazard_errors: usize,
    pub forbidden_token_errors: usize,
    pub diagnostics: Vec<FastVcDiagnostic>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BufferCap {
    cap_bytes: u64,
    writable: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotDomain {
    Exact(u64),
    Range(u64, u64),
    Top,
}

impl SlotDomain {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Exact(a), Self::Exact(b)) if a == b => Self::Exact(a),
            (Self::Exact(a), Self::Exact(b)) => Self::Range(a.min(b), a.max(b)),
            (Self::Exact(a), Self::Range(lo, hi)) | (Self::Range(lo, hi), Self::Exact(a)) => {
                Self::Range(lo.min(a), hi.max(a))
            }
            (Self::Range(a_lo, a_hi), Self::Range(b_lo, b_hi)) => {
                Self::Range(a_lo.min(b_lo), a_hi.max(b_hi))
            }
            (Self::Top, _) | (_, Self::Top) => Self::Top,
        }
    }
}

struct FastVcState {
    buf_caps: BTreeMap<usize, BufferCap>,
    domains: Vec<SlotDomain>,
    secrets: Vec<bool>,
    domain_undo: Vec<(usize, SlotDomain)>,
    secret_undo: Vec<(usize, bool)>,
    ct_policy_enforced: bool,
    checked_bounds_obligations: usize,
    bounds_errors: usize,
    ro_write_errors: usize,
    shift_oob_errors: usize,
    ct_hazard_errors: usize,
    diagnostics: Vec<FastVcDiagnostic>,
}

fn scan_source_tokens_and_ct(src: &str) -> (Vec<FastVcDiagnostic>, bool, BTreeSet<usize>) {
    let mut diags = Vec::new();
    let mut ct_declared = false;
    let mut secret_names = BTreeSet::new();
    let mut param_slot_by_name = BTreeMap::new();
    let mut saw_fn = false;

    for (idx, raw) in src.lines().enumerate() {
        if !saw_fn {
            let trimmed = raw.trim();
            if let Some(ct_pos) = trimmed.find("@contract.ct") {
                ct_declared = true;
                let after = &trimmed[ct_pos..];
                if let Some(s_start) = after.find("secret(") {
                    let inner = &after[s_start + "secret(".len()..];
                    if let Some(s_end) = inner.find(')') {
                        for tok in inner[..s_end].split(',') {
                            let name = tok.trim();
                            if !name.is_empty() {
                                secret_names.insert(name.to_string());
                            }
                        }
                    }
                }
            }
        }

        let code = match raw.find("//") {
            Some(pos) => &raw[..pos],
            None => raw,
        };
        if !saw_fn {
            let trimmed_code = code.trim();
            if let Some(rest) = trimmed_code.strip_prefix("fn ") {
                saw_fn = true;
                if ct_declared {
                    if let (Some(open), Some(close)) = (rest.find('('), rest.find(')')) {
                        if close > open {
                            for (slot, raw_p) in rest[open + 1..close].split(',').enumerate() {
                                let p = raw_p.trim();
                                if let Some(v) =
                                    p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf "))
                                {
                                    param_slot_by_name.insert(v.trim().to_string(), slot);
                                } else if let Some((v, _ty)) = p.split_once(':') {
                                    param_slot_by_name.insert(v.trim().to_string(), slot);
                                }
                            }
                        }
                    }
                }
            }
        }

        let bytes = code.as_bytes();
        let line_no = idx.saturating_add(1);
        let mut i = 0usize;
        while i < bytes.len() {
            let b = bytes[i];
            if b == b'#' && code[i..].starts_with("#[allow(") {
                diags.push(FastVcDiagnostic {
                    code: E_FASTVC_FORBIDDEN_TOKEN,
                    severity: "error",
                    message: format!("line {line_no}: forbidden lint suppression `#[allow(`"),
                });
                i += 8;
                continue;
            }
            if b.is_ascii_alphabetic() || b == b'_' {
                let start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let word_len = i - start;
                if matches!(word_len, 5 | 6 | 9 | 13)
                    && matches!(b, b'u' | b's' | b'a' | b'n' | b'b')
                {
                    let word = &code[start..i];
                    if matches!(
                        word,
                        "unsafe" | "sorry" | "admit" | "native_decide" | "bv_decide"
                    ) {
                        diags.push(FastVcDiagnostic {
                            code: E_FASTVC_FORBIDDEN_TOKEN,
                            severity: "error",
                            message: format!(
                                "line {line_no}: forbidden token `{word}` in .nssa candidate"
                            ),
                        });
                    }
                }
            } else {
                i += 1;
            }
        }
    }

    let mut slots = BTreeSet::new();
    for name in secret_names {
        if let Some(&slot) = param_slot_by_name.get(&name) {
            slots.insert(slot);
        }
    }
    (diags, ct_declared, slots)
}

fn collect_written_slots(stmt: &StoreWorldStmt, out: &mut Vec<usize>) {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::Store {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::StoreBE {
            rc: _,
            width: _,
            base: _,
            idx: _,
            val: _,
        }
        | StoreWorldStmt::BreakIf { cond_slot: _ } => {}
        StoreWorldStmt::SetConst { dst, imm: _ }
        | StoreWorldStmt::Copy { dst, src: _ }
        | StoreWorldStmt::BinOp {
            op: _,
            dst,
            lhs: _,
            rhs: _,
        }
        | StoreWorldStmt::Load {
            rc: _,
            width: _,
            dst,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::LoadBE {
            rc: _,
            width: _,
            dst,
            base: _,
            idx: _,
        }
        | StoreWorldStmt::Call {
            dst,
            callee_idx: _,
            callee_hash: _,
            args: _,
        }
        | StoreWorldStmt::CallSW {
            dst,
            callee_idx: _,
            callee_hash: _,
            args: _,
        } => {
            out.push(*dst);
        }
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            collect_written_slots(then_body, out);
            collect_written_slots(else_body, out);
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot,
            body,
        } => {
            out.push(*iter_slot);
            collect_written_slots(body, out);
        }
        StoreWorldStmt::Pair(a, b) => {
            collect_written_slots(a, out);
            collect_written_slots(b, out);
        }
    }
}

impl FastVcState {
    fn from_program(prog: &StoreWorldSsaProgram, ct_declared: bool, secret_slots: BTreeSet<usize>) -> Self {
        let num_slots = prog.num_slots().max(prog.arity()).max(4);
        let mut buf_caps = BTreeMap::new();
        let mut domains = vec![SlotDomain::Top; num_slots];
        let mut secrets = vec![false; num_slots];
        for s in secret_slots {
            if s < secrets.len() {
                secrets[s] = true;
            }
        }
        let StoreWorldEntryPre {
            readable_const,
            writable_const,
            readable_slices,
            writable_tables,
            arg_bounds,
            has_world_token: _,
        } = prog.entry_pre();

        for &(slot, bytes) in readable_const {
            buf_caps.insert(
                slot,
                BufferCap {
                    cap_bytes: bytes,
                    writable: false,
                },
            );
        }
        for &(slot, bytes) in writable_const {
            buf_caps.insert(
                slot,
                BufferCap {
                    cap_bytes: bytes,
                    writable: true,
                },
            );
        }
        for &(ptr_arg, len_arg, max_len) in readable_slices {
            buf_caps.insert(
                ptr_arg,
                BufferCap {
                    cap_bytes: max_len,
                    writable: false,
                },
            );
            if len_arg < domains.len() {
                domains[len_arg] = SlotDomain::Range(0, max_len);
            }
        }
        for WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } in writable_tables
        {
            let cap_bytes = elem_stride.saturating_mul(*max_cap);
            buf_caps.insert(
                *ptr_arg,
                BufferCap {
                    cap_bytes,
                    writable: true,
                },
            );
            if *cap_arg < domains.len() {
                domains[*cap_arg] = SlotDomain::Range(0, *max_cap);
            }
        }
        for &(arg, lo, hi) in arg_bounds {
            if lo <= hi && arg < domains.len() {
                domains[arg] = SlotDomain::Range(lo, hi);
            }
        }

        Self {
            buf_caps,
            domains,
            secrets,
            domain_undo: Vec::with_capacity(256),
            secret_undo: Vec::with_capacity(64),
            ct_policy_enforced: ct_declared,
            checked_bounds_obligations: 0,
            bounds_errors: 0,
            ro_write_errors: 0,
            shift_oob_errors: 0,
            ct_hazard_errors: 0,
            diagnostics: Vec::new(),
        }
    }

    #[inline]
    fn get_domain(&self, slot: usize) -> SlotDomain {
        self.domains.get(slot).copied().unwrap_or(SlotDomain::Top)
    }

    #[inline]
    fn is_secret(&self, slot: usize) -> bool {
        self.secrets.get(slot).copied().unwrap_or(false)
    }

    #[inline]
    fn set_domain(&mut self, slot: usize, val: SlotDomain) {
        if let Some(cur) = self.domains.get_mut(slot) {
            if *cur != val {
                self.domain_undo.push((slot, *cur));
                *cur = val;
            }
        }
    }

    #[inline]
    fn set_secret(&mut self, slot: usize, val: bool) {
        if let Some(cur) = self.secrets.get_mut(slot) {
            if *cur != val {
                self.secret_undo.push((slot, *cur));
                *cur = val;
            }
        }
    }

    fn eval_binop(&mut self, op: ScalarBinOp, lhs: usize, rhs: usize) -> SlotDomain {
        let ld = self.get_domain(lhs);
        let rd = self.get_domain(rhs);

        match op {
            ScalarBinOp::Shl | ScalarBinOp::Shr => {
                if let SlotDomain::Exact(k) = rd {
                    if k >= 64 {
                        self.shift_oob_errors = self.shift_oob_errors.saturating_add(1);
                        self.diagnostics.push(FastVcDiagnostic {
                            code: E_FASTVC_SHIFT_OOB,
                            severity: "error",
                            message: format!(
                                "constant shift amount {k} >= 64 on slot {rhs} is undefined/out-of-range"
                            ),
                        });
                    }
                }
            }
            ScalarBinOp::Add
            | ScalarBinOp::Sub
            | ScalarBinOp::Mul
            | ScalarBinOp::Band
            | ScalarBinOp::Bor
            | ScalarBinOp::Bxor
            | ScalarBinOp::Eq
            | ScalarBinOp::Ne
            | ScalarBinOp::Ult
            | ScalarBinOp::Ule
            | ScalarBinOp::Slt
            | ScalarBinOp::Sle => {}
        }

        match (ld, rd) {
            (SlotDomain::Exact(a), SlotDomain::Exact(b)) => {
                let res = match op {
                    ScalarBinOp::Add => a.wrapping_add(b),
                    ScalarBinOp::Sub => a.wrapping_sub(b),
                    ScalarBinOp::Mul => a.wrapping_mul(b),
                    ScalarBinOp::Band => a & b,
                    ScalarBinOp::Bor => a | b,
                    ScalarBinOp::Bxor => a ^ b,
                    ScalarBinOp::Shl => a.wrapping_shl(u32::try_from(b & 63).unwrap_or(0)),
                    ScalarBinOp::Shr => a.wrapping_shr(u32::try_from(b & 63).unwrap_or(0)),
                    ScalarBinOp::Eq => u64::from(a == b),
                    ScalarBinOp::Ne => u64::from(a != b),
                    ScalarBinOp::Ult => u64::from(a < b),
                    ScalarBinOp::Ule => u64::from(a <= b),
                    ScalarBinOp::Slt => u64::from((a as i64) < (b as i64)),
                    ScalarBinOp::Sle => u64::from((a as i64) <= (b as i64)),
                };
                SlotDomain::Exact(res)
            }
            _ => match op {
                ScalarBinOp::Eq
                | ScalarBinOp::Ne
                | ScalarBinOp::Ult
                | ScalarBinOp::Ule
                | ScalarBinOp::Slt
                | ScalarBinOp::Sle => SlotDomain::Range(0, 1),
                ScalarBinOp::Band => match (ld, rd) {
                    (_, SlotDomain::Exact(mask)) | (SlotDomain::Exact(mask), _) => {
                        SlotDomain::Range(0, mask)
                    }
                    _ => SlotDomain::Top,
                },
                ScalarBinOp::Add
                | ScalarBinOp::Sub
                | ScalarBinOp::Mul
                | ScalarBinOp::Bor
                | ScalarBinOp::Bxor
                | ScalarBinOp::Shl
                | ScalarBinOp::Shr => SlotDomain::Top,
            },
        }
    }

    fn check_mem_access(&mut self, base: usize, idx: usize, width_bytes: u64, is_write: bool) {
        self.checked_bounds_obligations = self.checked_bounds_obligations.saturating_add(1);
        let Some(cap) = self.buf_caps.get(&base).copied() else {
            self.bounds_errors = self.bounds_errors.saturating_add(1);
            self.diagnostics.push(FastVcDiagnostic {
                code: E_FASTVC_MISSING_PRE,
                severity: "error",
                message: format!(
                    "memory {} on buffer slot {base} lacks a `@pre` extent contract",
                    if is_write { "store" } else { "load" }
                ),
            });
            return;
        };
        if is_write && !cap.writable {
            self.ro_write_errors = self.ro_write_errors.saturating_add(1);
            self.diagnostics.push(FastVcDiagnostic {
                code: E_FASTVC_RO_WRITE,
                severity: "error",
                message: format!(
                    "write to read-only buffer slot {base} (cap={} B) denied fail-closed",
                    cap.cap_bytes
                ),
            });
        }
        if self.ct_policy_enforced && self.is_secret(idx) {
            self.ct_hazard_errors = self.ct_hazard_errors.saturating_add(1);
            self.diagnostics.push(FastVcDiagnostic {
                code: E_FASTVC_CT_HAZARD,
                severity: "error",
                message: format!(
                    "constant-time violation: secret-tainted index slot {idx} used in memory access"
                ),
            });
        }
        match self.get_domain(idx) {
            SlotDomain::Exact(off) => {
                let end = off.checked_add(width_bytes);
                if end.map_or(true, |e| e > cap.cap_bytes) {
                    self.bounds_errors = self.bounds_errors.saturating_add(1);
                    self.diagnostics.push(FastVcDiagnostic {
                        code: E_FASTVC_OOB_ACCESS,
                        severity: "error",
                        message: format!(
                            "static OOB {} on buffer slot {base}: offset {off} + {width_bytes} B > cap {} B",
                            if is_write { "store" } else { "load" },
                            cap.cap_bytes
                        ),
                    });
                }
            }
            SlotDomain::Range(lo, _hi) => {
                let min_end = lo.checked_add(width_bytes);
                if min_end.map_or(true, |e| e > cap.cap_bytes) {
                    self.bounds_errors = self.bounds_errors.saturating_add(1);
                    self.diagnostics.push(FastVcDiagnostic {
                        code: E_FASTVC_OOB_ACCESS,
                        severity: "error",
                        message: format!(
                            "static OOB lower-bound {} on buffer slot {base}: min offset {lo} + {width_bytes} B > cap {} B",
                            if is_write { "store" } else { "load" },
                            cap.cap_bytes
                        ),
                    });
                }
            }
            SlotDomain::Top => {}
        }
    }

    fn walk_stmt(&mut self, stmt: &StoreWorldStmt) {
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, imm } => {
                self.set_domain(*dst, SlotDomain::Exact(*imm));
                self.set_secret(*dst, false);
            }
            StoreWorldStmt::Copy { dst, src } => {
                let d = self.get_domain(*src);
                let s = self.is_secret(*src);
                self.set_domain(*dst, d);
                self.set_secret(*dst, s);
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                let d = self.eval_binop(*op, *lhs, *rhs);
                let s = self.is_secret(*lhs) || self.is_secret(*rhs);
                self.set_domain(*dst, d);
                self.set_secret(*dst, s);
            }
            StoreWorldStmt::Load {
                rc: _,
                width,
                dst,
                base,
                idx,
            }
            | StoreWorldStmt::LoadBE {
                rc: _,
                width,
                dst,
                base,
                idx,
            } => {
                let w = u64::try_from(width.byte_len()).unwrap_or(8);
                self.check_mem_access(*base, *idx, w, false);
                let max_val = if w == 8 {
                    u64::MAX
                } else {
                    (1u64 << (w * 8)).saturating_sub(1)
                };
                self.set_domain(*dst, SlotDomain::Range(0, max_val));
                let s = self.is_secret(*base);
                self.set_secret(*dst, s);
            }
            StoreWorldStmt::Store {
                rc: _,
                width,
                base,
                idx,
                val: _,
            }
            | StoreWorldStmt::StoreBE {
                rc: _,
                width,
                base,
                idx,
                val: _,
            } => {
                let w = u64::try_from(width.byte_len()).unwrap_or(8);
                self.check_mem_access(*base, *idx, w, true);
            }
            StoreWorldStmt::Call {
                dst,
                callee_idx: _,
                callee_hash: _,
                args,
            }
            | StoreWorldStmt::CallSW {
                dst,
                callee_idx: _,
                callee_hash: _,
                args,
            } => {
                self.set_domain(*dst, SlotDomain::Top);
                let s = args.iter().any(|a| self.is_secret(*a));
                self.set_secret(*dst, s);
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                if self.ct_policy_enforced && self.is_secret(*cond) {
                    self.ct_hazard_errors = self.ct_hazard_errors.saturating_add(1);
                    self.diagnostics.push(FastVcDiagnostic {
                        code: E_FASTVC_CT_HAZARD,
                        severity: "error",
                        message: format!(
                            "constant-time violation: branch on secret-tainted condition slot {cond}"
                        ),
                    });
                }
                let d_mark = self.domain_undo.len();
                let s_mark = self.secret_undo.len();
                self.walk_stmt(then_body);

                let mut then_final_domains: Vec<(usize, SlotDomain)> =
                    Vec::with_capacity(self.domain_undo.len().saturating_sub(d_mark));
                while self.domain_undo.len() > d_mark {
                    if let Some((slot, prev)) = self.domain_undo.pop() {
                        then_final_domains.push((slot, self.domains[slot]));
                        self.domains[slot] = prev;
                    }
                }
                let mut then_final_secrets: Vec<(usize, bool)> =
                    Vec::with_capacity(self.secret_undo.len().saturating_sub(s_mark));
                while self.secret_undo.len() > s_mark {
                    if let Some((slot, prev)) = self.secret_undo.pop() {
                        then_final_secrets.push((slot, self.secrets[slot]));
                        self.secrets[slot] = prev;
                    }
                }

                let d_mark2 = self.domain_undo.len();
                self.walk_stmt(else_body);

                let else_undo_len = self.domain_undo.len();
                if else_undo_len > d_mark2 {
                    let mut else_pre: Vec<(usize, SlotDomain)> =
                        Vec::with_capacity(else_undo_len - d_mark2);
                    for i in d_mark2..else_undo_len {
                        let (slot, prev) = self.domain_undo[i];
                        if !else_pre.iter().any(|(s, _)| *s == slot) {
                            else_pre.push((slot, prev));
                        }
                    }
                    for (slot, pre_val) in else_pre {
                        if !then_final_domains.iter().any(|(s, _)| *s == slot) {
                            let joined = self.domains[slot].join(pre_val);
                            self.set_domain(slot, joined);
                        }
                    }
                }
                for (slot, then_val) in then_final_domains {
                    let joined = self.domains[slot].join(then_val);
                    self.set_domain(slot, joined);
                }
                for (slot, then_sec) in then_final_secrets {
                    if then_sec {
                        self.set_secret(slot, true);
                    }
                }
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let mut written = Vec::new();
                collect_written_slots(body, &mut written);
                for w in written {
                    self.set_domain(w, SlotDomain::Top);
                }
                let iter_dom = match self.get_domain(*count_slot) {
                    SlotDomain::Exact(0) => SlotDomain::Exact(0),
                    SlotDomain::Exact(n) => SlotDomain::Range(0, n.saturating_sub(1)),
                    SlotDomain::Range(_, hi) => SlotDomain::Range(0, hi.saturating_sub(1)),
                    SlotDomain::Top => SlotDomain::Range(0, u64::MAX),
                };
                self.set_domain(*iter_slot, iter_dom);
                self.walk_stmt(body);
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                if self.ct_policy_enforced && self.is_secret(*cond_slot) {
                    self.ct_hazard_errors = self.ct_hazard_errors.saturating_add(1);
                    self.diagnostics.push(FastVcDiagnostic {
                        code: E_FASTVC_CT_HAZARD,
                        severity: "error",
                        message: format!(
                            "constant-time violation: secret-tainted early loop break on slot {cond_slot}"
                        ),
                    });
                }
            }
            StoreWorldStmt::Pair(a, b) => {
                self.walk_stmt(a);
                self.walk_stmt(b);
            }
        }
    }
}

/// Run deterministic `<50 ms` FastVC static pre-filtering on a `.nssa` candidate.
#[must_use]
pub fn run_fastvc_prefilter(target_id: &str, src: &str) -> FastVcPrefilterResult {
    let registry = CalleeRegistry::with_builtin_proved_kernels();
    run_fastvc_prefilter_with_registry(target_id, src, &registry)
}

/// Run deterministic `<50 ms` FastVC static pre-filtering using a shared [`CalleeRegistry`].
#[must_use]
pub fn run_fastvc_prefilter_with_registry(
    target_id: &str,
    src: &str,
    registry: &CalleeRegistry,
) -> FastVcPrefilterResult {
    let t0 = Instant::now();
    let (forbidden_diags, ct_declared, secret_slots) = scan_source_tokens_and_ct(src);
    let forbidden_token_errors = forbidden_diags.len();

    let parsed = match parse_store_world_ssa(src, registry) {
        Ok(p) => p,
        Err(err) => {
            let mut diagnostics = forbidden_diags;
            diagnostics.push(FastVcDiagnostic {
                code: E_FASTVC_PARSE_FAILED,
                severity: "error",
                message: format!("StoreWorld parse/def-init failed: {err}"),
            });
            let elapsed_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
            return FastVcPrefilterResult {
                target_id: target_id.to_string(),
                ok: false,
                trust_role: FASTVC_TRUST_ROLE,
                independent_kernel_verified: false,
                execution_admitted: false,
                elapsed_us,
                within_50ms_budget: elapsed_us < FASTVC_BUDGET_MS.saturating_mul(1000),
                canonical_fn_blake3: None,
                checked_bounds_obligations: 0,
                bounds_errors: 0,
                ro_write_errors: 0,
                shift_oob_errors: 0,
                ct_hazard_errors: 0,
                forbidden_token_errors,
                diagnostics,
            };
        }
    };

    let canonical_fn_blake3 = Some(parsed.ssa_blake3().to_string());
    let mut state = FastVcState::from_program(&parsed, ct_declared, secret_slots);
    state.walk_stmt(parsed.body());

    let mut diagnostics = forbidden_diags;
    diagnostics.extend(state.diagnostics);
    let elapsed_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
    let ok = diagnostics.is_empty();

    FastVcPrefilterResult {
        target_id: target_id.to_string(),
        ok,
        trust_role: FASTVC_TRUST_ROLE,
        independent_kernel_verified: false,
        execution_admitted: false,
        elapsed_us,
        within_50ms_budget: elapsed_us < FASTVC_BUDGET_MS.saturating_mul(1000),
        canonical_fn_blake3,
        checked_bounds_obligations: state.checked_bounds_obligations,
        bounds_errors: state.bounds_errors,
        ro_write_errors: state.ro_write_errors,
        shift_oob_errors: state.shift_oob_errors,
        ct_hazard_errors: state.ct_hazard_errors,
        forbidden_token_errors,
        diagnostics,
    }
}

// ============================================================================
// 4. Valence Proof-Cache (`valence.verification-cache.v1`) Early-Cutoff Store
// ============================================================================

/// Verification verdict matching `valence-core::proof_cache::VerificationVerdict`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ValenceCacheVerdict {
    Verified,
    Refuted,
    Unknown,
}

impl ValenceCacheVerdict {
    #[must_use]
    pub const fn badge(self) -> &'static str {
        match self {
            Self::Verified => "✓ Noble .npkg v3 proved",
            Self::Refuted => "✗ Noble .npkg refuted",
            Self::Unknown => "? Noble .npkg unknown",
        }
    }
}

/// Wire entry inside `valence.verification-cache.v1` (`#[serde(deny_unknown_fields)]`).
///
/// Strictly validated on load; NEVER grants `execution_admitted: true` on its own.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ValenceCacheEntryJson {
    pub schema: String,
    pub key_hash: String,
    pub canonical_fn_blake3: String,
    pub contract_hash: String,
    pub policy_hash: String,
    pub verifier_kind: String,
    pub verifier_version: String,
    pub verdict: ValenceCacheVerdict,
    pub proof_artifact_hash: Option<String>,
    pub provenance_badge: String,
    pub observed_repos: BTreeSet<String>,
}

/// Persistent `valence.verification-cache.v1` JSON store (`#[serde(deny_unknown_fields)]`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ValenceCacheStoreJson {
    pub schema: String,
    pub entries: BTreeMap<String, ValenceCacheEntryJson>,
}

/// Compute the bit-exact Valence proof-cache key hash (`valence.proof-cache.key.v1`).
#[must_use]
pub fn compute_valence_key_hash(
    canonical_fn_blake3: &str,
    contract_hash: &str,
    policy_hash: &str,
    verifier_kind: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_prefixed_str(&mut h, VALENCE_PROOF_CACHE_KEY_DOMAIN);
    hash_len_prefixed_str(&mut h, canonical_fn_blake3);
    hash_len_prefixed_str(&mut h, contract_hash);
    hash_len_prefixed_str(&mut h, policy_hash);
    hash_len_prefixed_str(&mut h, verifier_kind);
    h.finalize().to_hex().to_string()
}

impl ValenceCacheEntryJson {
    /// Strictly validate schema, 64-hex digests, exact `key_hash`, and non-fabrication rules.
    pub fn validate(&self) -> Result<(), SelfRsiError> {
        let Self {
            schema,
            key_hash,
            canonical_fn_blake3,
            contract_hash,
            policy_hash,
            verifier_kind,
            verifier_version,
            verdict,
            proof_artifact_hash,
            provenance_badge,
            observed_repos,
        } = self;

        if schema != VALENCE_VERIFICATION_RECEIPT_SCHEMA {
            return Err(SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                format!("invalid entry schema `{schema}`"),
            ));
        }
        validate_hex64("key_hash", key_hash, E_VALENCE_CACHE_INVALID)?;
        validate_hex64(
            "canonical_fn_blake3",
            canonical_fn_blake3,
            E_VALENCE_CACHE_INVALID,
        )?;
        validate_hex64("contract_hash", contract_hash, E_VALENCE_CACHE_INVALID)?;
        validate_hex64("policy_hash", policy_hash, E_VALENCE_CACHE_INVALID)?;
        if verifier_kind != VALENCE_VERIFIER_KIND_NOBLE_NPKG {
            return Err(SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                format!("invalid verifier_kind `{verifier_kind}`"),
            ));
        }
        let expected_key = compute_valence_key_hash(
            canonical_fn_blake3,
            contract_hash,
            policy_hash,
            verifier_kind,
        );
        if key_hash != &expected_key {
            return Err(SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                format!("key_hash mismatch: expected `{expected_key}`, found `{key_hash}`"),
            ));
        }
        if verifier_version.trim().is_empty() || provenance_badge.trim().is_empty() {
            return Err(SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                "verifier_version and provenance_badge must be non-empty",
            ));
        }
        match proof_artifact_hash {
            Some(hex) => validate_hex64("proof_artifact_hash", hex, E_VALENCE_CACHE_INVALID)?,
            None if *verdict == ValenceCacheVerdict::Verified => {
                return Err(SelfRsiError::new(
                    E_VALENCE_CACHE_INVALID,
                    "verdict `verified` requires a canonical 64-hex `proof_artifact_hash`",
                ));
            }
            None => {}
        }
        if observed_repos.iter().any(|r| r.trim().is_empty()) {
            return Err(SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                "observed_repos must not contain empty entries",
            ));
        }
        Ok(())
    }
}

impl ValenceCacheStoreJson {
    #[must_use]
    pub fn empty() -> Self {
        Self {
            schema: VALENCE_VERIFICATION_CACHE_SCHEMA.to_string(),
            entries: BTreeMap::new(),
        }
    }

    pub fn validate(&self) -> Result<(), SelfRsiError> {
        let Self { schema, entries } = self;
        if schema != VALENCE_VERIFICATION_CACHE_SCHEMA {
            return Err(SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                format!("invalid cache schema `{schema}`"),
            ));
        }
        for (k, entry) in entries {
            entry.validate()?;
            if k != &entry.key_hash {
                return Err(SelfRsiError::new(
                    E_VALENCE_CACHE_INVALID,
                    format!("cache map key `{k}` != entry.key_hash `{}`", entry.key_hash),
                ));
            }
        }
        Ok(())
    }

    pub fn load_or_empty(path: &Path) -> Result<Self, SelfRsiError> {
        if !path.exists() {
            return Ok(Self::empty());
        }
        let meta = fs::metadata(path).map_err(|e| {
            SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                format!("failed stat on {}: {e}", path.display()),
            )
        })?;
        if meta.len() > MAX_CACHE_JSON_BYTES {
            return Err(SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                format!("cache file {} exceeds 8 MiB limit", path.display()),
            ));
        }
        let raw = fs::read_to_string(path).map_err(|e| {
            SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                format!("failed reading {}: {e}", path.display()),
            )
        })?;
        let parsed: Self = serde_json::from_str(&raw).map_err(|e| {
            SelfRsiError::new(
                E_VALENCE_CACHE_INVALID,
                format!("invalid JSON in {}: {e}", path.display()),
            )
        })?;
        parsed.validate()?;
        Ok(parsed)
    }

    /// Look up a `canonical_fn_blake3` for early-cutoff proof skipping.
    ///
    /// Returns `Some(entry)` ONLY when an already-validated entry matches `canonical_fn_blake3`
    /// AND has `verdict == Verified` with a present `proof_artifact_hash`.
    #[must_use]
    pub fn find_verified_early_cutoff(&self, canonical_fn_blake3: &str) -> Option<&ValenceCacheEntryJson> {
        self.entries.values().find(|e| {
            e.canonical_fn_blake3 == canonical_fn_blake3
                && e.verdict == ValenceCacheVerdict::Verified
                && e.proof_artifact_hash.is_some()
        })
    }

    /// Insert an honest `Unknown` cache entry for an unverified candidate (NEVER fabricates `Verified`).
    pub fn record_unverified_miss(
        &mut self,
        canonical_fn_blake3: &str,
        contract_hash: &str,
        policy_hash: &str,
        repo_name: &str,
    ) -> Result<String, SelfRsiError> {
        let key_hash = compute_valence_key_hash(
            canonical_fn_blake3,
            contract_hash,
            policy_hash,
            VALENCE_VERIFIER_KIND_NOBLE_NPKG,
        );
        if let Some(existing) = self.entries.get(&key_hash) {
            if existing.verdict == ValenceCacheVerdict::Verified {
                return Ok(key_hash);
            }
        }
        let mut observed_repos = BTreeSet::new();
        observed_repos.insert(repo_name.to_string());
        let entry = ValenceCacheEntryJson {
            schema: VALENCE_VERIFICATION_RECEIPT_SCHEMA.to_string(),
            key_hash: key_hash.clone(),
            canonical_fn_blake3: canonical_fn_blake3.to_string(),
            contract_hash: contract_hash.to_string(),
            policy_hash: policy_hash.to_string(),
            verifier_kind: VALENCE_VERIFIER_KIND_NOBLE_NPKG.to_string(),
            verifier_version: "noble-self-rsi-prefilter/v1".to_string(),
            verdict: ValenceCacheVerdict::Unknown,
            proof_artifact_hash: None,
            provenance_badge: ValenceCacheVerdict::Unknown.badge().to_string(),
            observed_repos,
        };
        entry.validate()?;
        self.entries.insert(key_hash.clone(), entry);
        Ok(key_hash)
    }
}

/// Per-target Stage 1 report combining FastVC pre-filtering, Valence early-cutoff lookup,
/// and distilled-hints consultation.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TargetPrefilterRecord {
    pub target_id: String,
    pub fastvc: FastVcPrefilterResult,
    pub cache_early_cutoff_hit: bool,
    pub cache_verdict: ValenceCacheVerdict,
    pub cache_key_hash: Option<String>,
    pub cache_proof_artifact_hash: Option<String>,
    pub applied_hint_count: usize,
}

/// Aggregate Stage 1 pre-filter report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfRsiPrefilterReport {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub independent_kernel_verified: bool,
    pub execution_admitted: bool,
    pub target_count: usize,
    pub passed_count: usize,
    pub rejected_count: usize,
    pub early_cutoff_hits: usize,
    pub early_cutoff_misses: usize,
    pub max_elapsed_us: u64,
    pub all_within_50ms_budget: bool,
    pub loaded_hints_count: usize,
    pub records: Vec<TargetPrefilterRecord>,
}

// ============================================================================
// 5. Stage 3: `proof_oracle::run_distill` Feedback (`valence.distilled-hints.v1`)
// ============================================================================

/// Distilled proof-module summary extracted via `proof_oracle::run_distill`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DistilledModuleHint {
    pub module: String,
    pub rel_path: String,
    pub source_blake3: String,
    pub theorem_count: usize,
    pub proof_loc: usize,
    pub forbidden_tokens: usize,
    pub tactic_histogram: BTreeMap<String, usize>,
    pub top_tactics: Vec<String>,
    pub combinator_count: usize,
    pub sample_combinators: Vec<String>,
    pub invariant_patterns: Vec<String>,
}

/// Persistent `valence.distilled-hints.v1` JSON feedback store accumulated across RSI rounds.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DistilledHintsStoreJson {
    pub schema: String,
    pub trust_role: String,
    pub independent_kernel_verified: bool,
    pub execution_admitted: bool,
    pub round: u32,
    pub total_modules: usize,
    pub total_theorems: usize,
    pub total_hints: usize,
    pub hints_digest_blake3: String,
    pub tactic_frequency: BTreeMap<String, usize>,
    pub reusable_combinators: Vec<String>,
    pub invariant_hints: Vec<String>,
    pub modules: BTreeMap<String, DistilledModuleHint>,
}

fn compute_distilled_hints_digest(
    round: u32,
    tactic_frequency: &BTreeMap<String, usize>,
    reusable_combinators: &[String],
    invariant_hints: &[String],
    modules: &BTreeMap<String, DistilledModuleHint>,
) -> String {
    let mut h = blake3::Hasher::new();
    hash_len_prefixed_str(&mut h, VALENCE_DISTILLED_HINTS_DIGEST_DOMAIN);
    h.update(&round.to_le_bytes());
    h.update(&(u64::try_from(tactic_frequency.len()).unwrap_or(u64::MAX)).to_le_bytes());
    for (tac, count) in tactic_frequency {
        hash_len_prefixed_str(&mut h, tac);
        h.update(&(u64::try_from(*count).unwrap_or(u64::MAX)).to_le_bytes());
    }
    h.update(&(u64::try_from(reusable_combinators.len()).unwrap_or(u64::MAX)).to_le_bytes());
    for comb in reusable_combinators {
        hash_len_prefixed_str(&mut h, comb);
    }
    h.update(&(u64::try_from(invariant_hints.len()).unwrap_or(u64::MAX)).to_le_bytes());
    for hint in invariant_hints {
        hash_len_prefixed_str(&mut h, hint);
    }
    h.update(&(u64::try_from(modules.len()).unwrap_or(u64::MAX)).to_le_bytes());
    for (
        key,
        DistilledModuleHint {
            module,
            rel_path,
            source_blake3,
            theorem_count,
            proof_loc,
            forbidden_tokens,
            tactic_histogram,
            top_tactics,
            combinator_count,
            sample_combinators,
            invariant_patterns,
        },
    ) in modules
    {
        hash_len_prefixed_str(&mut h, key);
        hash_len_prefixed_str(&mut h, module);
        hash_len_prefixed_str(&mut h, rel_path);
        hash_len_prefixed_str(&mut h, source_blake3);
        h.update(&(u64::try_from(*theorem_count).unwrap_or(u64::MAX)).to_le_bytes());
        h.update(&(u64::try_from(*proof_loc).unwrap_or(u64::MAX)).to_le_bytes());
        h.update(&(u64::try_from(*forbidden_tokens).unwrap_or(u64::MAX)).to_le_bytes());
        h.update(&(u64::try_from(tactic_histogram.len()).unwrap_or(u64::MAX)).to_le_bytes());
        for (tk, tv) in tactic_histogram {
            hash_len_prefixed_str(&mut h, tk);
            h.update(&(u64::try_from(*tv).unwrap_or(u64::MAX)).to_le_bytes());
        }
        h.update(&(u64::try_from(top_tactics.len()).unwrap_or(u64::MAX)).to_le_bytes());
        for t in top_tactics {
            hash_len_prefixed_str(&mut h, t);
        }
        h.update(&(u64::try_from(*combinator_count).unwrap_or(u64::MAX)).to_le_bytes());
        h.update(&(u64::try_from(sample_combinators.len()).unwrap_or(u64::MAX)).to_le_bytes());
        for sc in sample_combinators {
            hash_len_prefixed_str(&mut h, sc);
        }
        h.update(&(u64::try_from(invariant_patterns.len()).unwrap_or(u64::MAX)).to_le_bytes());
        for ip in invariant_patterns {
            hash_len_prefixed_str(&mut h, ip);
        }
    }
    h.finalize().to_hex().to_string()
}

impl DistilledHintsStoreJson {
    #[must_use]
    pub fn empty() -> Self {
        let modules = BTreeMap::new();
        let tactic_frequency = BTreeMap::new();
        let reusable_combinators = Vec::new();
        let invariant_hints = Vec::new();
        let digest = compute_distilled_hints_digest(
            0,
            &tactic_frequency,
            &reusable_combinators,
            &invariant_hints,
            &modules,
        );
        Self {
            schema: VALENCE_DISTILLED_HINTS_SCHEMA.to_string(),
            trust_role: DISTILL_HINTS_TRUST_ROLE.to_string(),
            independent_kernel_verified: false,
            execution_admitted: false,
            round: 0,
            total_modules: 0,
            total_theorems: 0,
            total_hints: 0,
            hints_digest_blake3: digest,
            tactic_frequency,
            reusable_combinators,
            invariant_hints,
            modules,
        }
    }

    pub fn validate(&self) -> Result<(), SelfRsiError> {
        let Self {
            schema,
            trust_role,
            independent_kernel_verified,
            execution_admitted,
            round,
            total_modules,
            total_theorems,
            total_hints,
            hints_digest_blake3,
            tactic_frequency,
            reusable_combinators,
            invariant_hints,
            modules,
        } = self;

        if schema != VALENCE_DISTILLED_HINTS_SCHEMA {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                format!("invalid distilled hints schema `{schema}`"),
            ));
        }
        if trust_role != DISTILL_HINTS_TRUST_ROLE {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                format!("unexpected distilled hints trust_role `{trust_role}`"),
            ));
        }
        if *independent_kernel_verified || *execution_admitted {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                "distilled hints store MUST keep independent_kernel_verified=false and execution_admitted=false",
            ));
        }
        if modules.len() > MAX_DISTILLED_MODULES {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                format!("distilled hints module count exceeds {MAX_DISTILLED_MODULES}"),
            ));
        }
        if *total_modules != modules.len() {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                "total_modules disagrees with modules.len()",
            ));
        }
        let expected_theorems: usize = modules.values().map(|m| m.theorem_count).sum();
        if *total_theorems != expected_theorems {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                "total_theorems disagrees with sum of module theorem counts",
            ));
        }
        let expected_hints = tactic_frequency
            .len()
            .saturating_add(reusable_combinators.len())
            .saturating_add(invariant_hints.len());
        if *total_hints != expected_hints {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                "total_hints disagrees with hint collections",
            ));
        }
        let expected_digest = compute_distilled_hints_digest(
            *round,
            tactic_frequency,
            reusable_combinators,
            invariant_hints,
            modules,
        );
        if hints_digest_blake3 != &expected_digest {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                format!(
                    "hints_digest_blake3 mismatch: expected `{expected_digest}`, found `{hints_digest_blake3}`"
                ),
            ));
        }
        Ok(())
    }

    pub fn load_or_empty(path: &Path) -> Result<Self, SelfRsiError> {
        if !path.exists() {
            return Ok(Self::empty());
        }
        let meta = fs::metadata(path).map_err(|e| {
            SelfRsiError::new(
                E_HINTS_INVALID,
                format!("failed stat on {}: {e}", path.display()),
            )
        })?;
        if meta.len() > MAX_CACHE_JSON_BYTES {
            return Err(SelfRsiError::new(
                E_HINTS_INVALID,
                format!("hints file {} exceeds 8 MiB limit", path.display()),
            ));
        }
        let raw = fs::read_to_string(path).map_err(|e| {
            SelfRsiError::new(
                E_HINTS_INVALID,
                format!("failed reading {}: {e}", path.display()),
            )
        })?;
        let parsed: Self = serde_json::from_str(&raw).map_err(|e| {
            SelfRsiError::new(
                E_HINTS_INVALID,
                format!("invalid JSON in {}: {e}", path.display()),
            )
        })?;
        parsed.validate()?;
        Ok(parsed)
    }

    /// Count applicable distilled hints for a given target's Lean proof module and shared tactics.
    #[must_use]
    pub fn applicable_hint_count_for_target(&self, target: &SelfDogfoodTarget) -> usize {
        let mod_stem = Path::new(target.lean_proof_rel)
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("");
        let direct = self
            .modules
            .get(mod_stem)
            .map(|m| {
                m.top_tactics
                    .len()
                    .saturating_add(m.sample_combinators.len())
                    .saturating_add(m.invariant_patterns.len())
            })
            .unwrap_or(0);
        direct.saturating_add(self.tactic_frequency.len())
    }
}

fn is_invariant_or_soundness_lemma(name: &str) -> bool {
    let lc = name.to_ascii_lowercase();
    for kw in [
        "sound", "preserve", "bound", "safe", "equiv", "refine", "inv", "valid", "ct", "bytes",
        "step", "replay", "check",
    ] {
        if lc.contains(kw) {
            return true;
        }
    }
    false
}

/// Run Stage 3 (`proof_oracle::run_distill`) over verified Lean proof modules and merge into
/// a canonical `valence.distilled-hints.v1` store.
///
/// Progressive round accumulation:
/// - `round == 1`: distills the unique proof modules backing `targets`.
/// - `round >= 2`: additionally distills progressive proof modules from
///   [`PROGRESSIVE_DISTILL_EXTRA_PROOFS`] (slice grows monotonically with `round`) plus any
///   `extra_proof_rels`, guaranteeing Round N+1 accumulates strictly richer hints than Round N.
pub fn run_stage3_distill_feedback(
    repo_root: &Path,
    targets: &[SelfDogfoodTarget],
    round: u32,
    existing_hints_path: Option<&Path>,
    extra_proof_rels: &[String],
) -> Result<DistilledHintsStoreJson, SelfRsiError> {
    if round == 0 {
        return Err(SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            "distill-feedback round must be >= 1",
        ));
    }
    let proof_dir = repo_root.join("verification/gpu-lower/proofs");
    let mut store = match existing_hints_path {
        Some(p) => DistilledHintsStoreJson::load_or_empty(p)?,
        None => DistilledHintsStoreJson::empty(),
    };

    let mut rel_paths = BTreeSet::new();
    for t in targets {
        rel_paths.insert(t.lean_proof_rel.to_string());
    }
    if round >= 2 {
        let take_n = usize::try_from(round.saturating_sub(1))
            .unwrap_or(1)
            .saturating_mul(3)
            .min(PROGRESSIVE_DISTILL_EXTRA_PROOFS.len());
        for &rel in PROGRESSIVE_DISTILL_EXTRA_PROOFS.iter().take(take_n) {
            if repo_root.join(rel).exists() {
                rel_paths.insert(rel.to_string());
            }
        }
    }
    for rel in extra_proof_rels {
        rel_paths.insert(rel.clone());
    }

    for rel in rel_paths {
        let abs = repo_root.join(&rel);
        let distill_json = run_distill(&abs, &proof_dir).map_err(|e| {
            SelfRsiError::new(
                E_SELF_RSI_INVALID_INPUT,
                format!("proof_oracle::run_distill failed for `{rel}`: {e}"),
            )
        })?;
        let forbidden_tokens = usize::try_from(
            distill_json
                .get("forbidden_tokens")
                .and_then(Value::as_u64)
                .unwrap_or(0),
        )
        .unwrap_or(usize::MAX);
        if forbidden_tokens > 0 {
            return Err(SelfRsiError::new(
                E_DISTILL_FORBIDDEN_LEAN_TOKEN,
                format!(
                    "canonical proof module `{rel}` contains {forbidden_tokens} forbidden token(s); distillation denied fail-closed"
                ),
            ));
        }

        let mod_name = abs
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("unknown")
            .to_string();
        let src = fs::read_to_string(&abs).map_err(|e| {
            SelfRsiError::new(
                E_SELF_RSI_INVALID_INPUT,
                format!("failed reading {}: {e}", abs.display()),
            )
        })?;
        let combinators = index_combinators_from_source(&src, &mod_name);

        let mut tactic_histogram = BTreeMap::new();
        if let Some(obj) = distill_json.get("tactic_histogram").and_then(Value::as_object) {
            for (k, v) in obj {
                if let Some(n) = v.as_u64() {
                    tactic_histogram.insert(k.clone(), usize::try_from(n).unwrap_or(usize::MAX));
                }
            }
        }
        let mut ranked_tactics: Vec<(usize, String)> = tactic_histogram
            .iter()
            .map(|(k, &v)| (v, k.clone()))
            .collect();
        ranked_tactics.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let top_tactics: Vec<String> = ranked_tactics
            .into_iter()
            .take(4)
            .map(|(_, k)| k)
            .collect();

        let sample_combinators: Vec<String> = combinators
            .iter()
            .take(12)
            .map(|c| format!("{}.{}", c.module, c.name))
            .collect();
        let invariant_patterns: Vec<String> = combinators
            .iter()
            .filter(|c| is_invariant_or_soundness_lemma(&c.name))
            .take(12)
            .map(|c| format!("{}.{}", c.module, c.name))
            .collect();

        let source_blake3 = distill_json
            .get("source_blake3")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        validate_hex64("source_blake3", &source_blake3, E_HINTS_INVALID)?;

        let theorem_count = usize::try_from(
            distill_json
                .get("theorem_count")
                .and_then(Value::as_u64)
                .unwrap_or(0),
        )
        .unwrap_or(0);
        let proof_loc = usize::try_from(
            distill_json
                .get("proof_loc")
                .and_then(Value::as_u64)
                .unwrap_or(0),
        )
        .unwrap_or(0);

        store.modules.insert(
            mod_name.clone(),
            DistilledModuleHint {
                module: mod_name,
                rel_path: rel,
                source_blake3,
                theorem_count,
                proof_loc,
                forbidden_tokens,
                tactic_histogram,
                top_tactics,
                combinator_count: combinators.len(),
                sample_combinators,
                invariant_patterns,
            },
        );
    }

    if store.modules.len() > MAX_DISTILLED_MODULES {
        return Err(SelfRsiError::new(
            E_HINTS_INVALID,
            format!("distilled hints exceeded {MAX_DISTILLED_MODULES} modules"),
        ));
    }

    let mut tactic_frequency = BTreeMap::new();
    let mut comb_set = BTreeSet::new();
    let mut inv_set = BTreeSet::new();
    let mut total_theorems = 0usize;
    for m in store.modules.values() {
        total_theorems = total_theorems.saturating_add(m.theorem_count);
        for (tac, &cnt) in &m.tactic_histogram {
            let entry = tactic_frequency.entry(tac.clone()).or_insert(0usize);
            *entry = entry.saturating_add(cnt);
        }
        for c in &m.sample_combinators {
            comb_set.insert(c.clone());
        }
        for inv in &m.invariant_patterns {
            inv_set.insert(inv.clone());
        }
    }

    let reusable_combinators: Vec<String> = comb_set.into_iter().collect();
    let invariant_hints: Vec<String> = inv_set.into_iter().collect();
    let total_hints = tactic_frequency
        .len()
        .saturating_add(reusable_combinators.len())
        .saturating_add(invariant_hints.len());
    let effective_round = store.round.max(round);
    let digest = compute_distilled_hints_digest(
        effective_round,
        &tactic_frequency,
        &reusable_combinators,
        &invariant_hints,
        &store.modules,
    );

    let updated = DistilledHintsStoreJson {
        schema: VALENCE_DISTILLED_HINTS_SCHEMA.to_string(),
        trust_role: DISTILL_HINTS_TRUST_ROLE.to_string(),
        independent_kernel_verified: false,
        execution_admitted: false,
        round: effective_round,
        total_modules: store.modules.len(),
        total_theorems,
        total_hints,
        hints_digest_blake3: digest,
        tactic_frequency,
        reusable_combinators,
        invariant_hints,
        modules: store.modules,
    };
    updated.validate()?;
    Ok(updated)
}

// ============================================================================
// 6. Stage 2: Multi-Route Lowering (`noble-lower`) & Strict Pareto Promotion
// ============================================================================

/// Closed enum of `noble-lower` StoreWorld lowering routes compared in Stage 2.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LoweringRoute {
    Canonical,
    Regalloc,
    Superopt,
}

impl LoweringRoute {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Canonical => "canonical",
            Self::Regalloc => "regalloc",
            Self::Superopt => "superopt",
        }
    }

    #[must_use]
    pub const fn cli_subcommand(self) -> &'static str {
        match self {
            Self::Canonical => "compile-store-world",
            Self::Regalloc => "compile-store-world-regalloc",
            Self::Superopt => "compile-store-world-superopt",
        }
    }
}

/// Measured binary size and stack-frame metrics for one lowering route.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct RouteLoweringMetrics {
    pub route: LoweringRoute,
    pub ok: bool,
    pub text_bytes: u64,
    pub static_stack_bound_bytes: u64,
    pub frame_bytes: u64,
    pub text_blake3: Option<String>,
    pub ssa_blake3: Option<String>,
    pub error: Option<String>,
}

/// Closed Pareto comparison verdict between an incumbent and a candidate lowering.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ParetoDecision {
    PromotedStrictPareto,
    RejectedRegression,
    RejectedNoStrictImprovement,
    RejectedPrefilterOrSpec,
}

/// Pure deterministic Pareto comparison record.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ParetoComparison {
    pub decision: ParetoDecision,
    pub denial_code: Option<&'static str>,
    pub text_bytes_saved: i64,
    pub stack_bytes_saved: i64,
    pub stack_bound_order: String,
    pub detail: String,
}

fn make_constant_stack_bound(target_id: &str, stack_bytes: u64) -> Result<ProvenBound, SelfRsiError> {
    let domain = InputDomain::new(format!("self_rsi_{target_id}"), BTreeMap::new()).map_err(|e| {
        SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            format!("failed building InputDomain for `{target_id}`: {e}"),
        )
    })?;
    ProvenBound::new(
        ResourceUnit::StackBytes,
        domain,
        BoundExpr::Const(stack_bytes),
        ExecutionModel::X86_64NativeAdmitted,
        AccountingRule::StaticPeakStackBytes,
        format!("self_rsi.{target_id}.static_stack_bound"),
    )
    .map_err(|e| {
        SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            format!("failed building ProvenBound for `{target_id}`: {e}"),
        )
    })
}

/// Evaluate strict Pareto dominance of `candidate` over `incumbent` on `(text_bytes, static_stack_bound_bytes)`.
///
/// Promotes ONLY when:
/// - `fastvc_ok && spec_preserved`
/// - `candidate.ok && candidate.text_bytes > 0`
/// - `candidate.text_bytes <= incumbent.text_bytes`
/// - `compare_bounds(candidate_stack_bound, incumbent_stack_bound, &[BTreeMap::new()])` is
///   `LhsStrictlyTighter` or `EqualOnDomain`
/// - strictly improves on at least one axis (`text_bytes <` OR `stack_bytes <`).
pub fn evaluate_pareto_dominance(
    target_id: &str,
    incumbent: &RouteLoweringMetrics,
    candidate: &RouteLoweringMetrics,
    fastvc_ok: bool,
    spec_preserved: bool,
) -> Result<ParetoComparison, SelfRsiError> {
    if !fastvc_ok || !spec_preserved {
        return Ok(ParetoComparison {
            decision: ParetoDecision::RejectedPrefilterOrSpec,
            denial_code: Some(if !spec_preserved {
                E_SPEC_WRITE_FORBIDDEN
            } else {
                E_FASTVC_OOB_ACCESS
            }),
            text_bytes_saved: 0,
            stack_bytes_saved: 0,
            stack_bound_order: "not_evaluated".to_string(),
            detail: "candidate rejected fail-closed before Pareto promotion".to_string(),
        });
    }
    if !candidate.ok || candidate.text_bytes == 0 || !incumbent.ok || incumbent.text_bytes == 0 {
        return Ok(ParetoComparison {
            decision: ParetoDecision::RejectedRegression,
            denial_code: Some(E_PARETO_LOWER_FAILED),
            text_bytes_saved: 0,
            stack_bytes_saved: 0,
            stack_bound_order: "lower_failed".to_string(),
            detail: candidate
                .error
                .clone()
                .unwrap_or_else(|| "lowering failed or emitted zero bytes".to_string()),
        });
    }

    let inc_bound = make_constant_stack_bound(target_id, incumbent.static_stack_bound_bytes)?;
    let cand_bound = make_constant_stack_bound(target_id, candidate.static_stack_bound_bytes)?;
    let domain_points = [BTreeMap::new()];
    let stack_order = compare_bounds(&cand_bound, &inc_bound, &domain_points).map_err(|e| {
        SelfRsiError::new(
            E_PARETO_REGRESSION,
            format!("stack ProvenBound comparison failed: {e}"),
        )
    })?;
    let stack_order_label = match &stack_order {
        BoundOrder::LhsStrictlyTighter => "strictly_tighter",
        BoundOrder::EqualOnDomain => "equal_on_domain",
        BoundOrder::RhsStrictlyTighter => "strictly_looser",
        BoundOrder::IncomparableCrossing {
            lhs_smaller_at: _,
            rhs_smaller_at: _,
            lhs_at_first: _,
            rhs_at_first: _,
            lhs_at_second: _,
            rhs_at_second: _,
        } => "incomparable",
    };

    let text_saved = i64::try_from(incumbent.text_bytes)
        .unwrap_or(i64::MAX)
        .saturating_sub(i64::try_from(candidate.text_bytes).unwrap_or(i64::MAX));
    let stack_saved = i64::try_from(incumbent.static_stack_bound_bytes)
        .unwrap_or(i64::MAX)
        .saturating_sub(i64::try_from(candidate.static_stack_bound_bytes).unwrap_or(i64::MAX));

    let stack_non_regressing = matches!(
        stack_order,
        BoundOrder::LhsStrictlyTighter | BoundOrder::EqualOnDomain
    );
    if candidate.text_bytes > incumbent.text_bytes || !stack_non_regressing {
        return Ok(ParetoComparison {
            decision: ParetoDecision::RejectedRegression,
            denial_code: Some(E_PARETO_REGRESSION),
            text_bytes_saved: text_saved,
            stack_bytes_saved: stack_saved,
            stack_bound_order: stack_order_label.to_string(),
            detail: format!(
                "Pareto regression denied fail-closed: text {} -> {}, stack {} -> {} ({stack_order_label})",
                incumbent.text_bytes,
                candidate.text_bytes,
                incumbent.static_stack_bound_bytes,
                candidate.static_stack_bound_bytes
            ),
        });
    }

    let strict_text = candidate.text_bytes < incumbent.text_bytes;
    let strict_stack = matches!(stack_order, BoundOrder::LhsStrictlyTighter);
    if !strict_text && !strict_stack {
        return Ok(ParetoComparison {
            decision: ParetoDecision::RejectedNoStrictImprovement,
            denial_code: Some(E_PARETO_NO_STRICT_IMPROVEMENT),
            text_bytes_saved: 0,
            stack_bytes_saved: 0,
            stack_bound_order: stack_order_label.to_string(),
            detail: "candidate tied incumbent with zero strict Pareto gain; incumbent preserved"
                .to_string(),
        });
    }

    Ok(ParetoComparison {
        decision: ParetoDecision::PromotedStrictPareto,
        denial_code: None,
        text_bytes_saved: text_saved,
        stack_bytes_saved: stack_saved,
        stack_bound_order: stack_order_label.to_string(),
        detail: format!(
            "strict Pareto improvement promoted: text {} -> {} B (-{} B), stack {} -> {} B (-{} B)",
            incumbent.text_bytes,
            candidate.text_bytes,
            text_saved,
            incumbent.static_stack_bound_bytes,
            candidate.static_stack_bound_bytes,
            stack_saved
        ),
    })
}

/// Resolve the `noble-lower` binary path cleanly without hardcoded host/store paths.
pub fn resolve_noble_lower_bin(
    repo_root: &Path,
    explicit: Option<&Path>,
) -> Result<PathBuf, SelfRsiError> {
    if let Some(p) = explicit {
        if p.exists() {
            return Ok(p.to_path_buf());
        }
        return Err(SelfRsiError::new(
            E_PARETO_LOWER_FAILED,
            format!("explicit --noble-lower binary not found: {}", p.display()),
        ));
    }
    if let Ok(exe) = env::current_exe() {
        for ancestor in [exe.parent(), exe.parent().and_then(Path::parent)] {
            if let Some(dir) = ancestor {
                let candidate = dir.join("noble-lower");
                if candidate.exists() {
                    return Ok(candidate);
                }
            }
        }
    }
    resolve_binary("NOBLE_LOWER_BIN", "noble-lower", repo_root, &[]).ok_or_else(|| {
        SelfRsiError::new(
            E_PARETO_LOWER_FAILED,
            "noble-lower binary not found (build `-p noble-lower --bin noble-lower` or set NOBLE_LOWER_BIN)",
        )
    })
}

/// Invoke `noble-lower` for one route on one `.nssa` file and parse exact size/stack metrics.
pub fn lower_nssa_route(
    noble_lower_bin: &Path,
    nssa_path: &Path,
    route: LoweringRoute,
    scratch_dir: &Path,
    tag: &str,
) -> RouteLoweringMetrics {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_json = scratch_dir.join(format!(
        "{tag}.{}.{}.{seq}.json",
        route.as_str(),
        std::process::id()
    ));
    let output = Command::new(noble_lower_bin)
        .arg(route.cli_subcommand())
        .arg("--ssa")
        .arg(nssa_path)
        .arg("--out-json")
        .arg(&out_json)
        .output();

    let output = match output {
        Ok(o) => o,
        Err(e) => {
            return RouteLoweringMetrics {
                route,
                ok: false,
                text_bytes: 0,
                static_stack_bound_bytes: 0,
                frame_bytes: 0,
                text_blake3: None,
                ssa_blake3: None,
                error: Some(format!("failed spawning noble-lower: {e}")),
            };
        }
    };

    if !output.status.success() || !out_json.exists() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        let msg = if !stderr.trim().is_empty() {
            stderr.trim().to_string()
        } else {
            stdout.trim().to_string()
        };
        let _ = fs::remove_file(&out_json);
        return RouteLoweringMetrics {
            route,
            ok: false,
            text_bytes: 0,
            static_stack_bound_bytes: 0,
            frame_bytes: 0,
            text_blake3: None,
            ssa_blake3: None,
            error: Some(if msg.is_empty() {
                format!("noble-lower {} exited non-zero", route.cli_subcommand())
            } else {
                msg
            }),
        };
    }

    let raw = match fs::read_to_string(&out_json) {
        Ok(s) => s,
        Err(e) => {
            let _ = fs::remove_file(&out_json);
            return RouteLoweringMetrics {
                route,
                ok: false,
                text_bytes: 0,
                static_stack_bound_bytes: 0,
                frame_bytes: 0,
                text_blake3: None,
                ssa_blake3: None,
                error: Some(format!("failed reading lowering receipt: {e}")),
            };
        }
    };
    let _ = fs::remove_file(&out_json);

    let parsed: Value = match serde_json::from_str(&raw) {
        Ok(v) => v,
        Err(e) => {
            return RouteLoweringMetrics {
                route,
                ok: false,
                text_bytes: 0,
                static_stack_bound_bytes: 0,
                frame_bytes: 0,
                text_blake3: None,
                ssa_blake3: None,
                error: Some(format!("invalid JSON from noble-lower: {e}")),
            };
        }
    };

    let (text_bytes, static_stack, frame_bytes, text_b3, ssa_b3) = match route {
        LoweringRoute::Canonical => {
            let art = parsed.get("artifact").unwrap_or(&parsed);
            (
                art.get("linked_text_len").and_then(Value::as_u64),
                art.get("static_stack_bound_bytes").and_then(Value::as_u64),
                art.get("frame_bytes").and_then(Value::as_u64),
                art.get("raw_linked_text_blake3")
                    .or_else(|| art.get("linked_text_blake3"))
                    .and_then(Value::as_str)
                    .map(str::to_string),
                art.get("ssa_blake3")
                    .and_then(Value::as_str)
                    .map(str::to_string),
            )
        }
        LoweringRoute::Regalloc => (
            parsed.get("regalloc_text_len").and_then(Value::as_u64),
            parsed.get("static_stack_bound_bytes").and_then(Value::as_u64),
            parsed.get("regalloc_frame_bytes").and_then(Value::as_u64),
            parsed
                .get("raw_text_blake3")
                .or_else(|| parsed.get("regalloc_text_blake3"))
                .and_then(Value::as_str)
                .map(str::to_string),
            parsed
                .get("ssa_blake3")
                .and_then(Value::as_str)
                .map(str::to_string),
        ),
        LoweringRoute::Superopt => (
            parsed.get("text_bytes").and_then(Value::as_u64),
            parsed.get("static_stack_bound_bytes").and_then(Value::as_u64),
            parsed.get("frame_bytes").and_then(Value::as_u64),
            parsed
                .get("raw_text_blake3")
                .or_else(|| parsed.get("text_blake3"))
                .and_then(Value::as_str)
                .map(str::to_string),
            parsed
                .get("ssa_blake3")
                .and_then(Value::as_str)
                .map(str::to_string),
        ),
    };

    match (text_bytes, static_stack, frame_bytes) {
        (Some(tb), Some(sb), Some(fb)) if tb > 0 => RouteLoweringMetrics {
            route,
            ok: true,
            text_bytes: tb,
            static_stack_bound_bytes: sb,
            frame_bytes: fb,
            text_blake3: text_b3,
            ssa_blake3: ssa_b3,
            error: None,
        },
        _ => RouteLoweringMetrics {
            route,
            ok: false,
            text_bytes: 0,
            static_stack_bound_bytes: 0,
            frame_bytes: 0,
            text_blake3: None,
            ssa_blake3: None,
            error: Some("noble-lower receipt missing required text/stack/frame metrics".to_string()),
        },
    }
}

/// Per-target Stage 2 multi-route lowering and Pareto promotion result.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TargetParetoResult {
    pub target_id: String,
    pub category: SelfDogfoodCategory,
    pub incumbent_route: LoweringRoute,
    pub promoted_route: LoweringRoute,
    pub promoted: bool,
    pub baseline_text_bytes: u64,
    pub best_text_bytes: u64,
    pub text_bytes_saved: u64,
    pub text_reduction_bps: u64,
    pub baseline_stack_bytes: u64,
    pub best_stack_bytes: u64,
    pub stack_bytes_saved: u64,
    pub stack_reduction_bps: u64,
    pub routes: Vec<RouteLoweringMetrics>,
    pub promotions: Vec<ParetoComparison>,
}

/// Aggregate Stage 2 multi-route Pareto lowering report.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfRsiParetoReport {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub independent_kernel_verified: bool,
    pub execution_admitted: bool,
    pub target_count: usize,
    pub promoted_count: usize,
    pub incumbent_preserved_count: usize,
    pub total_baseline_text_bytes: u64,
    pub total_best_text_bytes: u64,
    pub total_text_bytes_saved: u64,
    pub total_text_reduction_bps: u64,
    pub total_baseline_stack_bytes: u64,
    pub total_best_stack_bytes: u64,
    pub total_stack_bytes_saved: u64,
    pub total_stack_reduction_bps: u64,
    pub targets: Vec<TargetParetoResult>,
}

fn reduction_bps(baseline: u64, saved: u64) -> u64 {
    if baseline == 0 {
        return 0;
    }
    let num = u128::from(saved).saturating_mul(10_000);
    let den = u128::from(baseline);
    u64::try_from(num / den).unwrap_or(10_000)
}

/// Run Stage 2 multi-route lowering (`canonical`, `regalloc`, `superopt`) and strict Pareto
/// promotion across `targets`.
pub fn run_stage2_pareto_lowering(
    repo_root: &Path,
    targets: &[SelfDogfoodTarget],
    noble_lower_bin: &Path,
    scratch_dir: &Path,
) -> Result<SelfRsiParetoReport, SelfRsiError> {
    fs::create_dir_all(scratch_dir).map_err(|e| {
        SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            format!("failed creating scratch dir {}: {e}", scratch_dir.display()),
        )
    })?;

    let mut results = Vec::with_capacity(targets.len());
    let mut promoted_count = 0usize;
    let mut incumbent_preserved_count = 0usize;
    let mut total_base_text = 0u64;
    let mut total_best_text = 0u64;
    let mut total_base_stack = 0u64;
    let mut total_best_stack = 0u64;

    for target in targets {
        let abs = repo_root.join(target.nssa_rel);
        let canon = lower_nssa_route(
            noble_lower_bin,
            &abs,
            LoweringRoute::Canonical,
            scratch_dir,
            target.id,
        );
        if !canon.ok {
            return Err(SelfRsiError::new(
                E_PARETO_LOWER_FAILED,
                format!(
                    "canonical lowering failed on `{}`: {}",
                    target.id,
                    canon.error.as_deref().unwrap_or("unknown error")
                ),
            ));
        }
        let regalloc = lower_nssa_route(
            noble_lower_bin,
            &abs,
            LoweringRoute::Regalloc,
            scratch_dir,
            target.id,
        );
        let superopt = lower_nssa_route(
            noble_lower_bin,
            &abs,
            LoweringRoute::Superopt,
            scratch_dir,
            target.id,
        );

        let mut active = canon.clone();
        let mut promotions = Vec::new();
        let mut any_promoted = false;

        for candidate in [&regalloc, &superopt] {
            let cmp = evaluate_pareto_dominance(target.id, &active, candidate, true, true)?;
            if cmp.decision == ParetoDecision::PromotedStrictPareto {
                active = candidate.clone();
                any_promoted = true;
            }
            promotions.push(cmp);
        }

        if any_promoted {
            promoted_count = promoted_count.saturating_add(1);
        } else {
            incumbent_preserved_count = incumbent_preserved_count.saturating_add(1);
        }

        let text_saved = canon.text_bytes.saturating_sub(active.text_bytes);
        let stack_saved = canon
            .static_stack_bound_bytes
            .saturating_sub(active.static_stack_bound_bytes);

        total_base_text = total_base_text.saturating_add(canon.text_bytes);
        total_best_text = total_best_text.saturating_add(active.text_bytes);
        total_base_stack = total_base_stack.saturating_add(canon.static_stack_bound_bytes);
        total_best_stack = total_best_stack.saturating_add(active.static_stack_bound_bytes);

        results.push(TargetParetoResult {
            target_id: target.id.to_string(),
            category: target.category,
            incumbent_route: LoweringRoute::Canonical,
            promoted_route: active.route,
            promoted: any_promoted,
            baseline_text_bytes: canon.text_bytes,
            best_text_bytes: active.text_bytes,
            text_bytes_saved: text_saved,
            text_reduction_bps: reduction_bps(canon.text_bytes, text_saved),
            baseline_stack_bytes: canon.static_stack_bound_bytes,
            best_stack_bytes: active.static_stack_bound_bytes,
            stack_bytes_saved: stack_saved,
            stack_reduction_bps: reduction_bps(canon.static_stack_bound_bytes, stack_saved),
            routes: vec![canon, regalloc, superopt],
            promotions,
        });
    }

    let total_text_saved = total_base_text.saturating_sub(total_best_text);
    let total_stack_saved = total_base_stack.saturating_sub(total_best_stack);

    Ok(SelfRsiParetoReport {
        schema: SELF_RSI_PARETO_SCHEMA,
        trust_role: SELF_RSI_TRUST_ROLE,
        independent_kernel_verified: false,
        execution_admitted: false,
        target_count: results.len(),
        promoted_count,
        incumbent_preserved_count,
        total_baseline_text_bytes: total_base_text,
        total_best_text_bytes: total_best_text,
        total_text_bytes_saved: total_text_saved,
        total_text_reduction_bps: reduction_bps(total_base_text, total_text_saved),
        total_baseline_stack_bytes: total_base_stack,
        total_best_stack_bytes: total_best_stack,
        total_stack_bytes_saved: total_stack_saved,
        total_stack_reduction_bps: reduction_bps(total_base_stack, total_stack_saved),
        targets: results,
    })
}

// ============================================================================
// 7. Full Closed-Loop Self-Dogfooding RSI Campaign Driver (Stages 0..3)
// ============================================================================

/// Configuration for running a full closed-loop self-dogfooding RSI campaign.
#[derive(Clone, Debug)]
pub struct SelfRsiCampaignConfig {
    pub repo_root: PathBuf,
    pub out_dir: PathBuf,
    pub round: u32,
    pub targets: Vec<SelfDogfoodTarget>,
    pub cache_path: PathBuf,
    pub hints_path: PathBuf,
    pub noble_lower_bin: Option<PathBuf>,
}

/// Homotopic multi-route Pareto deduplication summary across Stage 2 lowering routes
/// sharing the same Level-1 `spec_id` / `ssa_blake3` (`¬StrictByteEq ∧ SpecObsEq`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HomotopicParetoDedupSummary {
    pub targets_evaluated: usize,
    pub homotopic_routes_evaluated: usize,
    pub distinct_level0_byte_variants: usize,
    pub duplicate_byte_routes_deduped: usize,
    pub strictly_separated_targets: usize,
}

/// Two-Level Equality Discipline audit summary embedded in [`SelfRsiCampaignReceipt`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TwoLevelCampaignAudit {
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub two_level_purity_verified: bool,
    pub targets_spec_audited: usize,
    pub level1_leaks_found: usize,
    pub homotopic_routes_evaluated: usize,
    pub homotopic_pareto_dedup: HomotopicParetoDedupSummary,
}

/// Compute homotopic multi-route Pareto deduplication metrics from a Stage 2 report.
#[must_use]
pub fn summarize_homotopic_pareto_dedup(
    stage2: &SelfRsiParetoReport,
) -> HomotopicParetoDedupSummary {
    let mut homotopic_routes_evaluated = 0usize;
    let mut distinct_level0_byte_variants = 0usize;
    let mut duplicate_byte_routes_deduped = 0usize;
    let mut strictly_separated_targets = 0usize;

    for target in &stage2.targets {
        let mut ok_count = 0usize;
        let mut unique_variants = BTreeSet::new();
        for route in &target.routes {
            if !route.ok {
                continue;
            }
            ok_count = ok_count.saturating_add(1);
            let variant_key = match &route.text_blake3 {
                Some(b3) if !b3.is_empty() => b3.clone(),
                _ => format!(
                    "bytes:{}:stack:{}:frame:{}",
                    route.text_bytes, route.static_stack_bound_bytes, route.frame_bytes
                ),
            };
            unique_variants.insert(variant_key);
        }
        let uniq = unique_variants.len();
        homotopic_routes_evaluated = homotopic_routes_evaluated.saturating_add(ok_count);
        distinct_level0_byte_variants = distinct_level0_byte_variants.saturating_add(uniq);
        duplicate_byte_routes_deduped =
            duplicate_byte_routes_deduped.saturating_add(ok_count.saturating_sub(uniq));
        if uniq >= 2 {
            strictly_separated_targets = strictly_separated_targets.saturating_add(1);
        }
    }

    HomotopicParetoDedupSummary {
        targets_evaluated: stage2.targets.len(),
        homotopic_routes_evaluated,
        distinct_level0_byte_variants,
        duplicate_byte_routes_deduped,
        strictly_separated_targets,
    }
}

/// Complete closed-loop self-RSI campaign receipt (`Serialize`-only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfRsiCampaignReceipt {
    pub schema: &'static str,
    pub trust_role: &'static str,
    pub independent_kernel_verified: bool,
    pub execution_admitted: bool,
    pub git_commit: String,
    pub round: u32,
    pub all_stages_passed: bool,
    pub two_level_purity_verified: bool,
    pub homotopic_routes_evaluated: usize,
    pub two_level_audit: TwoLevelCampaignAudit,
    pub hints_count_before_round: usize,
    pub hints_count_after_round: usize,
    pub stage0_frozen_specs: FrozenSelfSpecReport,
    pub stage1_prefilter: SelfRsiPrefilterReport,
    pub stage2_pareto: SelfRsiParetoReport,
    pub stage3_distilled_hints_summary: DistilledHintsSummary,
}

/// Compact Stage 3 summary embedded in [`SelfRsiCampaignReceipt`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DistilledHintsSummary {
    pub schema: String,
    pub round: u32,
    pub total_modules: usize,
    pub total_theorems: usize,
    pub total_hints: usize,
    pub hints_digest_blake3: String,
    pub tactic_kinds: usize,
    pub combinator_hints: usize,
    pub invariant_hints: usize,
}

/// Run Stage 1 (`prefilter`) across `targets` against `cache_path` and `hints_path`,
/// updating `cache_path` atomically with honest `Unknown` entries on cache misses.
pub fn run_stage1_prefilter(
    repo_root: &Path,
    frozen_specs: &[FrozenSelfSpec],
    targets: &[SelfDogfoodTarget],
    cache_path: &Path,
    hints_path: &Path,
) -> Result<SelfRsiPrefilterReport, SelfRsiError> {
    let mut cache = ValenceCacheStoreJson::load_or_empty(cache_path)?;
    let hints = DistilledHintsStoreJson::load_or_empty(hints_path)?;

    let spec_by_id: BTreeMap<&str, &FrozenSelfSpec> = frozen_specs
        .iter()
        .map(|s| (s.target_id.as_str(), s))
        .collect();

    let mut records = Vec::with_capacity(targets.len());
    let mut passed_count = 0usize;
    let mut rejected_count = 0usize;
    let mut early_cutoff_hits = 0usize;
    let mut early_cutoff_misses = 0usize;
    let mut max_elapsed_us = 0u64;
    let mut all_within_50ms = true;

    let registry = CalleeRegistry::with_builtin_proved_kernels();
    for target in targets {
        let abs = repo_root.join(target.nssa_rel);
        let src = fs::read_to_string(&abs).map_err(|e| {
            SelfRsiError::new(
                E_SELF_RSI_INVALID_INPUT,
                format!("failed reading {}: {e}", abs.display()),
            )
        })?;
        let fastvc = run_fastvc_prefilter_with_registry(target.id, &src, &registry);
        max_elapsed_us = max_elapsed_us.max(fastvc.elapsed_us);
        if !fastvc.within_50ms_budget {
            all_within_50ms = false;
        }
        if fastvc.ok {
            passed_count = passed_count.saturating_add(1);
        } else {
            rejected_count = rejected_count.saturating_add(1);
        }

        let (cache_hit, cache_verdict, cache_key_hash, cache_proof_hash) =
            if let (Some(fn_b3), Some(spec)) = (
                fastvc.canonical_fn_blake3.as_deref(),
                spec_by_id.get(target.id).copied(),
            ) {
                if let Some(hit) = cache.find_verified_early_cutoff(fn_b3) {
                    early_cutoff_hits = early_cutoff_hits.saturating_add(1);
                    (
                        true,
                        hit.verdict,
                        Some(hit.key_hash.clone()),
                        hit.proof_artifact_hash.clone(),
                    )
                } else {
                    early_cutoff_misses = early_cutoff_misses.saturating_add(1);
                    let kh = cache.record_unverified_miss(
                        fn_b3,
                        &spec.contract_id,
                        &spec.policy_hash,
                        "OnixResearch/noble-lang",
                    )?;
                    (false, ValenceCacheVerdict::Unknown, Some(kh), None)
                }
            } else {
                early_cutoff_misses = early_cutoff_misses.saturating_add(1);
                (false, ValenceCacheVerdict::Unknown, None, None)
            };

        records.push(TargetPrefilterRecord {
            target_id: target.id.to_string(),
            fastvc,
            cache_early_cutoff_hit: cache_hit,
            cache_verdict,
            cache_key_hash,
            cache_proof_artifact_hash: cache_proof_hash,
            applied_hint_count: hints.applicable_hint_count_for_target(target),
        });
    }

    cache.validate()?;
    write_json_atomic(cache_path, &cache)?;

    Ok(SelfRsiPrefilterReport {
        schema: SELF_RSI_PREFILTER_SCHEMA,
        trust_role: SELF_RSI_TRUST_ROLE,
        independent_kernel_verified: false,
        execution_admitted: false,
        target_count: records.len(),
        passed_count,
        rejected_count,
        early_cutoff_hits,
        early_cutoff_misses,
        max_elapsed_us,
        all_within_50ms_budget: all_within_50ms,
        loaded_hints_count: hints.total_hints,
        records,
    })
}

/// Execute the complete closed-loop self-dogfooding RSI campaign (Stages 0 -> 1 -> 2 -> 3).
pub fn run_self_rsi_campaign(
    cfg: &SelfRsiCampaignConfig,
) -> Result<SelfRsiCampaignReceipt, SelfRsiError> {
    fs::create_dir_all(&cfg.out_dir).map_err(|e| {
        SelfRsiError::new(
            E_SELF_RSI_INVALID_INPUT,
            format!("failed creating out_dir {}: {e}", cfg.out_dir.display()),
        )
    })?;

    let hints_before = DistilledHintsStoreJson::load_or_empty(&cfg.hints_path)?.total_hints;

    // Stage 0: Freeze spec_id pins
    let stage0 = run_stage0_freeze_specs(&cfg.repo_root, &cfg.targets)?;
    write_json_atomic(&cfg.out_dir.join("frozen-self-specs.json"), &stage0)?;

    // Stage 1: <50 ms FastVC + Valence early-cutoff proof cache + distilled hints consultation
    let stage1 = run_stage1_prefilter(
        &cfg.repo_root,
        &stage0.specs,
        &cfg.targets,
        &cfg.cache_path,
        &cfg.hints_path,
    )?;
    write_json_atomic(&cfg.out_dir.join("fastvc-prefilter.json"), &stage1)?;

    if stage1.rejected_count > 0 {
        return Err(SelfRsiError::new(
            E_FASTVC_OOB_ACCESS,
            format!(
                "Stage 1 FastVC rejected {} target(s); aborting campaign fail-closed",
                stage1.rejected_count
            ),
        ));
    }

    // Stage 2: Multi-route lowering & strict Pareto promotion
    let lower_bin = resolve_noble_lower_bin(&cfg.repo_root, cfg.noble_lower_bin.as_deref())?;
    let scratch_dir = cfg.out_dir.join("lower-scratch");
    let stage2 = run_stage2_pareto_lowering(&cfg.repo_root, &cfg.targets, &lower_bin, &scratch_dir)?;
    write_json_atomic(&cfg.out_dir.join("pareto-lowering.json"), &stage2)?;

    // Stage 3: proof_oracle::run_distill feedback into valence.distilled-hints.v1
    let distilled = run_stage3_distill_feedback(
        &cfg.repo_root,
        &cfg.targets,
        cfg.round,
        Some(&cfg.hints_path),
        &[],
    )?;
    write_json_atomic(&cfg.hints_path, &distilled)?;

    let summary = DistilledHintsSummary {
        schema: distilled.schema.clone(),
        round: distilled.round,
        total_modules: distilled.total_modules,
        total_theorems: distilled.total_theorems,
        total_hints: distilled.total_hints,
        hints_digest_blake3: distilled.hints_digest_blake3.clone(),
        tactic_kinds: distilled.tactic_frequency.len(),
        combinator_hints: distilled.reusable_combinators.len(),
        invariant_hints: distilled.invariant_hints.len(),
    };

    let homotopic_pareto_dedup = summarize_homotopic_pareto_dedup(&stage2);
    let homotopic_routes_evaluated = homotopic_pareto_dedup.homotopic_routes_evaluated;
    let two_level_purity_verified =
        stage0.two_level_purity_verified && stage0.two_level_leaks_found == 0;
    let two_level_audit = TwoLevelCampaignAudit {
        trust_role: TWO_LEVEL_AUDIT_TRUST_ROLE,
        execution_admitted: false,
        two_level_purity_verified,
        targets_spec_audited: stage0.target_count,
        level1_leaks_found: stage0.two_level_leaks_found,
        homotopic_routes_evaluated,
        homotopic_pareto_dedup,
    };

    let all_stages_passed = stage0.all_frozen
        && two_level_purity_verified
        && stage1.rejected_count == 0
        && stage1.all_within_50ms_budget
        && stage2.promoted_count > 0
        && distilled.total_hints > 0;

    let receipt = SelfRsiCampaignReceipt {
        schema: SELF_RSI_CAMPAIGN_SCHEMA,
        trust_role: SELF_RSI_TRUST_ROLE,
        independent_kernel_verified: false,
        execution_admitted: false,
        git_commit: current_git_commit(&cfg.repo_root),
        round: cfg.round,
        all_stages_passed,
        two_level_purity_verified,
        homotopic_routes_evaluated,
        two_level_audit,
        hints_count_before_round: hints_before,
        hints_count_after_round: distilled.total_hints,
        stage0_frozen_specs: stage0,
        stage1_prefilter: stage1,
        stage2_pareto: stage2,
        stage3_distilled_hints_summary: summary,
    };
    write_json_atomic(&cfg.out_dir.join("self-rsi-campaign-receipt.json"), &receipt)?;
    Ok(receipt)
}

// ============================================================================
// 8. CLI Dispatcher (`noble-workflow-tools self-rsi ...`)
// ============================================================================

fn self_rsi_usage() -> &'static str {
    "Usage: noble-workflow-tools self-rsi <subcommand> [flags]\n\
\n\
Subcommands:\n\
  catalog          Print canonical 12-target self-dogfooding .nssa catalog JSON\n\
  spec-audit       Stage 0: freeze spec_id pins & enforce E_SPEC_WRITE_FORBIDDEN\n\
                   Flags: [--root DIR] [--targets CSV] [--out FILE] [--target ID --candidate-ssa FILE]\n\
  prefilter        Stage 1: <50 ms FastVC + valence.verification-cache.v1 + hints lookup\n\
                   Flags: [--root DIR] [--targets CSV] [--cache FILE] [--hints FILE] [--out FILE]\n\
  lower-pareto     Stage 2: multi-route noble-lower (canonical/regalloc/superopt) + Pareto gate\n\
                   Flags: [--root DIR] [--targets CSV] [--noble-lower BIN] [--out FILE] [--scratch-dir DIR]\n\
  distill-feedback Stage 3: proof_oracle::run_distill -> valence.distilled-hints.v1\n\
                   Flags: [--root DIR] [--targets CSV] [--round N] [--out FILE] [--extra-proofs CSV]\n\
  run-campaign     Full closed-loop Stages 0->1->2->3 campaign\n\
                   Flags: [--root DIR] [--out-dir DIR] [--round N] [--targets CSV] [--cache FILE] [--hints FILE] [--noble-lower BIN]"
}

pub fn run_self_rsi_cli(args: &[String]) -> Result<(), String> {
    let Some(subcmd) = args.first().map(String::as_str) else {
        println!("{}", self_rsi_usage());
        return Ok(());
    };
    if matches!(subcmd, "--help" | "-h" | "help") {
        println!("{}", self_rsi_usage());
        return Ok(());
    }

    let parsed = ParsedArgs::parse(&args[1..])?;
    let root = parsed
        .get("root")
        .map(PathBuf::from)
        .unwrap_or_else(repo_root_default);

    match subcmd {
        "catalog" => {
            let payload = serde_json::json!({
                "schema": "noble-self-rsi-catalog/v1",
                "trust_role": SELF_RSI_TRUST_ROLE,
                "independent_kernel_verified": false,
                "execution_admitted": false,
                "target_count": SELF_DOGFOOD_TARGETS.len(),
                "targets": SELF_DOGFOOD_TARGETS,
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&payload).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "spec-audit" => {
            if let (Some(target_id), Some(cand_path)) =
                (parsed.get("target"), parsed.get("candidate-ssa"))
            {
                let target = find_target(target_id).map_err(|e| e.to_string())?;
                let base_src = fs::read_to_string(root.join(target.nssa_rel))
                    .map_err(|e| format!("failed reading {}: {e}", target.nssa_rel))?;
                let frozen = compute_frozen_spec_pin(&target, &base_src).map_err(|e| e.to_string())?;
                let cand_src = fs::read_to_string(cand_path)
                    .map_err(|e| format!("failed reading {cand_path}: {e}"))?;
                let verdict = enforce_frozen_spec_guard(&frozen, &cand_src, parsed.get("spec-id"))
                    .map_err(|e| e.to_string())?;
                if let Some(out) = parsed.get("out") {
                    write_json_atomic(Path::new(out), &verdict).map_err(|e| e.to_string())?;
                }
                println!(
                    "{}",
                    serde_json::to_string_pretty(&verdict)
                        .map_err(|e| format!("JSON error: {e}"))?
                );
                return Ok(());
            }

            let targets = resolve_targets(parsed.get("targets")).map_err(|e| e.to_string())?;
            let report = run_stage0_freeze_specs(&root, &targets).map_err(|e| e.to_string())?;
            if let Some(out) = parsed.get("out") {
                write_json_atomic(Path::new(out), &report).map_err(|e| e.to_string())?;
            }
            println!(
                "{}",
                serde_json::to_string_pretty(&report).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "prefilter" => {
            let targets = resolve_targets(parsed.get("targets")).map_err(|e| e.to_string())?;
            let out_dir = parsed
                .get("out-dir")
                .map(PathBuf::from)
                .unwrap_or_else(|| root.join("artifacts/noble-self-dogfood-100x-rsi"));
            let cache_path = parsed
                .get("cache")
                .map(PathBuf::from)
                .unwrap_or_else(|| out_dir.join("valence.verification-cache.v1.json"));
            let hints_path = parsed
                .get("hints")
                .map(PathBuf::from)
                .unwrap_or_else(|| out_dir.join("valence.distilled-hints.v1.json"));
            let stage0 = run_stage0_freeze_specs(&root, &targets).map_err(|e| e.to_string())?;
            let report =
                run_stage1_prefilter(&root, &stage0.specs, &targets, &cache_path, &hints_path)
                    .map_err(|e| e.to_string())?;
            if let Some(out) = parsed.get("out") {
                write_json_atomic(Path::new(out), &report).map_err(|e| e.to_string())?;
            }
            println!(
                "{}",
                serde_json::to_string_pretty(&report).map_err(|e| format!("JSON error: {e}"))?
            );
            if report.rejected_count > 0 || !report.all_within_50ms_budget {
                return Err(format!(
                    "prefilter rejected {} target(s) (all_within_50ms_budget={})",
                    report.rejected_count, report.all_within_50ms_budget
                ));
            }
            Ok(())
        }
        "lower-pareto" => {
            let targets = resolve_targets(parsed.get("targets")).map_err(|e| e.to_string())?;
            let lower_bin = resolve_noble_lower_bin(
                &root,
                parsed.get("noble-lower").map(Path::new),
            )
            .map_err(|e| e.to_string())?;
            let scratch_dir = parsed
                .get("scratch-dir")
                .map(PathBuf::from)
                .unwrap_or_else(|| env::temp_dir().join("noble-self-rsi-lower"));
            let report =
                run_stage2_pareto_lowering(&root, &targets, &lower_bin, &scratch_dir)
                    .map_err(|e| e.to_string())?;
            if let Some(out) = parsed.get("out") {
                write_json_atomic(Path::new(out), &report).map_err(|e| e.to_string())?;
            }
            println!(
                "{}",
                serde_json::to_string_pretty(&report).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "distill-feedback" => {
            let targets = resolve_targets(parsed.get("targets")).map_err(|e| e.to_string())?;
            let round_u64 = parsed.get_u64("round")?.unwrap_or(1);
            let round = u32::try_from(round_u64)
                .map_err(|_| format!("invalid --round value: {round_u64}"))?;
            let out_path = parsed
                .get("out")
                .map(PathBuf::from)
                .unwrap_or_else(|| root.join("artifacts/noble-self-dogfood-100x-rsi/valence.distilled-hints.v1.json"));
            let extra_proofs: Vec<String> = parsed
                .get("extra-proofs")
                .map(|csv| {
                    csv.split(',')
                        .map(str::trim)
                        .filter(|s| !s.is_empty())
                        .map(str::to_string)
                        .collect()
                })
                .unwrap_or_default();
            let store = run_stage3_distill_feedback(
                &root,
                &targets,
                round,
                Some(&out_path),
                &extra_proofs,
            )
            .map_err(|e| e.to_string())?;
            write_json_atomic(&out_path, &store).map_err(|e| e.to_string())?;
            println!(
                "{}",
                serde_json::to_string_pretty(&store).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        "run-campaign" => {
            let targets = resolve_targets(parsed.get("targets")).map_err(|e| e.to_string())?;
            let out_dir = parsed
                .get("out-dir")
                .map(PathBuf::from)
                .unwrap_or_else(|| root.join("artifacts/noble-self-dogfood-100x-rsi"));
            let round_u64 = parsed.get_u64("round")?.unwrap_or(1);
            let round = u32::try_from(round_u64)
                .map_err(|_| format!("invalid --round value: {round_u64}"))?;
            let cache_path = parsed
                .get("cache")
                .map(PathBuf::from)
                .unwrap_or_else(|| out_dir.join("valence.verification-cache.v1.json"));
            let hints_path = parsed
                .get("hints")
                .map(PathBuf::from)
                .unwrap_or_else(|| out_dir.join("valence.distilled-hints.v1.json"));
            let cfg = SelfRsiCampaignConfig {
                repo_root: root,
                out_dir,
                round,
                targets,
                cache_path,
                hints_path,
                noble_lower_bin: parsed.get("noble-lower").map(PathBuf::from),
            };
            let receipt = run_self_rsi_campaign(&cfg).map_err(|e| e.to_string())?;
            println!(
                "{}",
                serde_json::to_string_pretty(&receipt).map_err(|e| format!("JSON error: {e}"))?
            );
            if !receipt.all_stages_passed {
                return Err("self-rsi run-campaign did not pass all stages".to_string());
            }
            Ok(())
        }
        other => Err(format!(
            "Unknown self-rsi subcommand '{other}'\n\n{}",
            self_rsi_usage()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_VALID_NSSA: &str = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn sample_kernel(buf.u8 %in, buf.u8 %out, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %v0 = buf.load.u64 %in, %c0
  %v1 = buf.load.u64 %in, %c8
  %x = i64.xor %v0, %v1
  buf.store.u64 %out, %c0, %x
  ret %x
}
"#;

    #[test]
    fn fastvc_accepts_valid_kernel_and_rejects_oob_ro_shift_and_ct_hazards() {
        let ok = run_fastvc_prefilter("sample", SAMPLE_VALID_NSSA);
        assert!(ok.ok, "valid kernel must pass FastVC: {:?}", ok.diagnostics);
        assert!(ok.within_50ms_budget);
        assert!(!ok.independent_kernel_verified);
        assert!(!ok.execution_admitted);
        assert_eq!(ok.checked_bounds_obligations, 3);

        // OOB read (offset 60 + 8 > 64)
        let oob_src = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn bad_oob(buf.u8 %in, buf.u8 %out, %op: i64, %len: i64) -> i64 {
  %c60 = const 60
  %v = buf.load.u64 %in, %c60
  ret %v
}
"#;
        let oob = run_fastvc_prefilter("bad_oob", oob_src);
        assert!(!oob.ok);
        assert!(oob.bounds_errors >= 1);
        assert!(oob.diagnostics.iter().any(|d| d.code == E_FASTVC_OOB_ACCESS));
        assert!(oob.within_50ms_budget);

        // Read-only buffer write
        let ro_src = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn bad_ro(buf.u8 %in, buf.u8 %out, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  buf.store.u64 %in, %c0, %c0
  ret %c0
}
"#;
        let ro = run_fastvc_prefilter("bad_ro", ro_src);
        assert!(!ro.ok);
        assert!(ro.ro_write_errors >= 1);
        assert!(ro.diagnostics.iter().any(|d| d.code == E_FASTVC_RO_WRITE));

        // Shift >= 64
        let sh_src = r#"
@pre readable_const 0 64
@pre writable_const 1 64
fn bad_shift(buf.u8 %in, buf.u8 %out, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  %c64 = const 64
  %v = buf.load.u64 %in, %c0
  %s = i64.shr %v, %c64
  ret %s
}
"#;
        let sh = run_fastvc_prefilter("bad_shift", sh_src);
        assert!(!sh.ok);
        assert!(sh.shift_oob_errors >= 1);
        assert!(sh.diagnostics.iter().any(|d| d.code == E_FASTVC_SHIFT_OOB));

        // Explicit CT secret branch hazard
        let ct_src = r#"
// @contract.ct secret(%in)
@pre readable_const 0 64
@pre writable_const 1 64
fn bad_ct(buf.u8 %in, buf.u8 %out, %op: i64, %len: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %s = buf.load.u64 %in, %c0
  let mut %rc = 0
  if %s {
    %rc = copy %c1
  } else {
  }
  ret %rc
}
"#;
        let ct = run_fastvc_prefilter("bad_ct", ct_src);
        assert!(!ct.ok);
        assert!(ct.ct_hazard_errors >= 1);
        assert!(ct.diagnostics.iter().any(|d| d.code == E_FASTVC_CT_HAZARD));
    }

    #[test]
    fn pareto_dominance_rejects_regressions_and_ties_fail_closed() {
        let base = RouteLoweringMetrics {
            route: LoweringRoute::Canonical,
            ok: true,
            text_bytes: 1000,
            static_stack_bound_bytes: 256,
            frame_bytes: 248,
            text_blake3: None,
            ssa_blake3: None,
            error: None,
        };
        let better = RouteLoweringMetrics {
            route: LoweringRoute::Superopt,
            ok: true,
            text_bytes: 400,
            static_stack_bound_bytes: 64,
            frame_bytes: 16,
            text_blake3: None,
            ssa_blake3: None,
            error: None,
        };
        let tie = RouteLoweringMetrics {
            route: LoweringRoute::Regalloc,
            ok: true,
            text_bytes: 1000,
            static_stack_bound_bytes: 256,
            frame_bytes: 248,
            text_blake3: None,
            ssa_blake3: None,
            error: None,
        };
        let regressed_stack = RouteLoweringMetrics {
            route: LoweringRoute::Regalloc,
            ok: true,
            text_bytes: 800,
            static_stack_bound_bytes: 512,
            frame_bytes: 504,
            text_blake3: None,
            ssa_blake3: None,
            error: None,
        };

        let p = evaluate_pareto_dominance("t", &base, &better, true, true).expect("pareto");
        assert_eq!(p.decision, ParetoDecision::PromotedStrictPareto);
        assert_eq!(p.text_bytes_saved, 600);
        assert_eq!(p.stack_bytes_saved, 192);

        let t = evaluate_pareto_dominance("t", &base, &tie, true, true).expect("tie");
        assert_eq!(t.decision, ParetoDecision::RejectedNoStrictImprovement);
        assert_eq!(t.denial_code, Some(E_PARETO_NO_STRICT_IMPROVEMENT));

        let r = evaluate_pareto_dominance("t", &base, &regressed_stack, true, true).expect("reg");
        assert_eq!(r.decision, ParetoDecision::RejectedRegression);
        assert_eq!(r.denial_code, Some(E_PARETO_REGRESSION));
    }

    #[test]
    fn valence_cache_never_fabricates_verified_and_rejects_tampered_key_hash() {
        let mut cache = ValenceCacheStoreJson::empty();
        let fn_b3 = blake3_hex(b"fn-body");
        let contract_b3 = blake3_hex(b"contract");
        let policy_b3 = blake3_hex(b"policy");

        let kh = cache
            .record_unverified_miss(&fn_b3, &contract_b3, &policy_b3, "OnixResearch/noble-lang")
            .expect("record miss");
        assert!(cache.find_verified_early_cutoff(&fn_b3).is_none());
        let entry = cache.entries.get(&kh).expect("entry present");
        assert_eq!(entry.verdict, ValenceCacheVerdict::Unknown);
        assert!(entry.proof_artifact_hash.is_none());

        // Attempting to claim Verified without proof_artifact_hash must fail validation!
        let mut forged = entry.clone();
        forged.verdict = ValenceCacheVerdict::Verified;
        assert!(forged.validate().is_err());

        // Valid externally verified receipt with canonical proof_artifact_hash hits early cutoff.
        forged.proof_artifact_hash = Some(blake3_hex(b"npkg-v3-proof"));
        forged.validate().expect("valid verified receipt");
        cache.entries.insert(kh.clone(), forged);
        assert!(cache.find_verified_early_cutoff(&fn_b3).is_some());
    }
}
