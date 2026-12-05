//! Directed Signed Refinement Store (`#H_fast ⊑ #H_ref`), Reproducible Build Pinning,
//! and Mutable Namespace Table + Hash Propagation Tool (`GPU-HW-39`).
//!
//! Pure safe Rust (`#![forbid(unsafe_code)]`) with zero new crate dependencies:
//! - `register-refinement`: lowers `<REF.nssa>` and `<FAST.nssa>`, runs LLVM 21
//!   `opt -passes=default<O3>`, proves strict directional refinement (`fast ⊑ ref`) via
//!   pinned Alive2 v21.0 (`alive-tv --disable-poison-input --disable-undef-input ref.o3.ll fast.o3.ll`),
//!   and records a signed `RefinementRecord` without ever mutating `#H_ref`.
//!   Fails closed with `E_REFINEMENT_REFUTED` on unsound candidates without touching the store.
//! - `resolve-pinned`: verifies store & record BLAKE3 integrity (`E_STORE_TAMPERED`), strict
//!   directionality `direction == "refines"` (`E_REFINEMENT_DIRECTION`), target (`E_TARGET_MISMATCH`),
//!   and preconditions (`E_PRECONDITION_MISMATCH`) before resolving a pinned implementation.
//! - `propagate-hash`: updates mutable `noble-ns.json` bindings (`name -> H_new`, preserving
//!   old hashes in append-only `history[]`) and `call #<H_old>` / `|> #<H_old>` / `slice.map #<H_old>`
//!   sites across `.nssa` files with deterministic dry-run/apply diffs and a `propagation_blake3` receipt.

use std::collections::BTreeMap;
use std::ffi::OsString;
use std::io::{Read as _, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use serde::{Deserialize, Serialize};
use serde_json::{json, Value};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_module::lower_nssa_module_to_llvm;
use noble_ssa::pcc_ssa::{
    hash_pcc_text_bytes, PccMemAccessOrigin, PccMemAccessSummary, PccMemLoopBound, PccMemParam,
    PccMemParamKind,
};
use noble_ssa::ssa_surface::{
    alpha_normalize_ssa, lower_noble_ssa_to_native_llvm, OrderedSsaParam, OrderedSsaParamKind,
};

use crate::linkset::{PCC_TRUST_MODEL_DUAL_KERNEL, PCC_TRUST_MODEL_LEAN_ONLY};
use crate::pcc_elf::{
    hash_pcc_ssa_source, PINNED_LEANCHECKER_PARANOID_435_SHA256, PINNED_LEANEXPORT_435_SHA256,
    PINNED_LEAN_435_BINARY_SHA256, PINNED_NANODA_435_SHA256,
};
use crate::pcc_leaf::{ExpectedManifestPin, ManifestFileLock};
use crate::pcc_mem::{
    derive_scalar_stack_bound_bytes, derive_unbounded_loop_spec, derive_vector_stack_bound_bytes,
    parse_pcc_mem_ssa_function, recompute_mem_stmt_blake3, IndependentKernelRecheckReport,
    ProofMode, ProofModeIsaRequirements, VerifyMemPccReceipt, ANCHORED_AVX2_SOURCE_CLOSURE,
    ANCHORED_AVX512_SOURCE_CLOSURE, ANCHORED_SOURCE_CLOSURE, PCC_MEM_PROOF_SCHEMA,
    PCC_MEM_PROOF_SCHEMA_V3,
};
use crate::pcc_report::{
    validate_non_placeholder_digest, PinnedMemProofEntry, PinnedMemProofManifest,
    REQUIRED_NANODA_STACK_BYTES,
};

pub const REFINEMENT_STORE_SCHEMA: &str = "noble-refinement-store/v1";
pub const REFINEMENT_RECORD_DOMAIN: &str = "noble-refinement-record/v1";
pub const REFINEMENT_PROOF_DOMAIN: &str = "noble-refinement-proof/v1";
pub const REFINEMENT_STORE_DOMAIN: &str = "noble-refinement-store/v1";
pub const FN_ENTRY_IDENTITY_DOMAIN: &str = "noble-fn-entry/v1";
pub const MODULE_ENTRY_IR_IDENTITY_DOMAIN: &str = "noble-module-entry-ir/v1";
pub const REFINEMENT_DIRECTION_REFINES: &str = "refines";

pub const NAMESPACE_MANIFEST_SCHEMA: &str = "noble-namespace/v1";
pub const PROPAGATION_RECEIPT_SCHEMA: &str = "noble-hash-propagation/v1";
pub const PROPAGATION_RECEIPT_DOMAIN: &str = "noble-hash-propagation/v1";

pub const DEFAULT_PROVER: &str = "alive2";
pub const DEFAULT_PROVER_VERSION: &str = "21.0";
pub const DEFAULT_PRECONDITIONS: [&str; 2] = ["--disable-poison-input", "--disable-undef-input"];
pub const DEFAULT_TARGET_CPU: &str = "native";
pub const UNBOUNDED_MAX_N_EXCLUSIVE: u64 = 1u64 << 62;
pub const DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN: u64 = UNBOUNDED_MAX_N_EXCLUSIVE - 1;
pub const DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN_STR: &str = "4611686018427387903";
pub const PROPAGATE_CONFINEMENT_MODEL: &str = "safe-rust-canonical-no-symlink-atomic-replace";
pub const PROPAGATE_WRITER_SERIALIZATION: &str = "advisory-workspace-lock+dekker-overlap-check+pre-stage-content-digest+pre-rename-inode-and-mode-check (requires cooperating writers; safe-Rust fs::rename is not kernel atomic CAS)";
pub const PROPAGATE_DEST_BYTES_DOMAIN: &str = "noble-propagate-dest-bytes/v1";
/// Sentinel filename passed to `ManifestFileLock::acquire` inside `root_canon` (`R50-P1-1`).
/// `canonical_store_lock_path` maps `<root_canon>/.noble-propagate-workspace` to
/// `<root_canon>/.noble-propagate-workspace.noble-store.lock`.
pub const PROPAGATE_WORKSPACE_LOCK_SENTINEL: &str = ".noble-propagate-workspace";
pub const PROPAGATE_WORKSPACE_LOCK_FILENAME: &str = ".noble-propagate-workspace.noble-store.lock";
/// Default caller-side `--stack-bytes` CLI headroom for `resolve-and-check-call` (NEVER used to
/// fabricate a callee's `required_stack_bytes` on `RefinementRecord`!).
pub const DEFAULT_CALL_STACK_BYTES: u64 = 4096;

// ---------------------------------------------------------------------------
// First-Class Proof Scope (`GPU-HW-48B` + `GPU-HW-49B` exact-u64 string serialization)
// ---------------------------------------------------------------------------

/// Machine-checked domain of validity for a proved refinement or PCC certificate.
///
/// Backwards-compatible with legacy records (`proof_scope: None`). When present,
/// `resolve-pinned --call-len <N>` and `resolve-and-check-call` enforce `admits_call_len(N)`
/// fail-closed with `E_REFINEMENT_SCOPE_EXCEEDED`.
///
/// `ProofScope::Unbounded` ALWAYS serializes exact decimal `max_admissible_len_str` alongside
/// `max_admissible_len` to eliminate JS Float64 rounding (`2^62 - 1 -> 2^62`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofScope {
    /// Arbitrary-`n` inductive loop-invariant proof valid for every `0 <= n <= max_admissible_len`.
    Unbounded { max_admissible_len: u64 },
    /// Bounded-length proof valid ONLY for lengths explicitly listed in `lengths`.
    Bounded { lengths: Vec<u64> },
    /// Straight-line / loop-free kernel valid for all inputs.
    LoopFree,
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum ProofScopeWire {
    Unbounded {
        #[serde(default)]
        max_admissible_len: Option<u64>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        max_admissible_len_str: Option<String>,
    },
    Bounded {
        lengths: Vec<u64>,
    },
    LoopFree,
}

impl Serialize for ProofScope {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let wire = match self {
            ProofScope::Unbounded { max_admissible_len } => ProofScopeWire::Unbounded {
                max_admissible_len: Some(*max_admissible_len),
                max_admissible_len_str: Some(max_admissible_len.to_string()),
            },
            ProofScope::Bounded { lengths } => ProofScopeWire::Bounded {
                lengths: lengths.clone(),
            },
            ProofScope::LoopFree => ProofScopeWire::LoopFree,
        };
        wire.serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for ProofScope {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        let wire = ProofScopeWire::deserialize(deserializer)?;
        match wire {
            ProofScopeWire::Unbounded {
                max_admissible_len,
                max_admissible_len_str,
            } => match (max_admissible_len, max_admissible_len_str) {
                (Some(n), Some(s)) => {
                    let parsed = s.parse::<u64>().map_err(serde::de::Error::custom)?;
                    if parsed != n {
                        return Err(serde::de::Error::custom(format!(
                            "ProofScope::Unbounded max_admissible_len ({n}) != max_admissible_len_str (`{s}`)"
                        )));
                    }
                    Ok(ProofScope::Unbounded {
                        max_admissible_len: n,
                    })
                }
                (Some(n), None) => Ok(ProofScope::Unbounded {
                    max_admissible_len: n,
                }),
                (None, Some(s)) => {
                    let parsed = s.parse::<u64>().map_err(serde::de::Error::custom)?;
                    Ok(ProofScope::Unbounded {
                        max_admissible_len: parsed,
                    })
                }
                (None, None) => Err(serde::de::Error::custom(
                    "ProofScope::Unbounded requires max_admissible_len or max_admissible_len_str",
                )),
            },
            ProofScopeWire::Bounded { lengths } => Ok(ProofScope::Bounded { lengths }),
            ProofScopeWire::LoopFree => Ok(ProofScope::LoopFree),
        }
    }
}

impl ProofScope {
    pub fn default_unbounded() -> Self {
        Self::Unbounded {
            max_admissible_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
        }
    }

    pub fn max_admissible_len_str(&self) -> Option<String> {
        match self {
            ProofScope::Unbounded { max_admissible_len } => Some(max_admissible_len.to_string()),
            _ => None,
        }
    }

    pub fn parse_cli(raw: &str) -> Result<Self, RefinementError> {
        let trimmed = raw.trim();
        if trimmed.eq_ignore_ascii_case("unbounded") {
            return Ok(Self::default_unbounded());
        }
        if let Some(rest) = trimmed
            .strip_prefix("unbounded:")
            .or_else(|| trimmed.strip_prefix("UNBOUNDED:"))
        {
            let max_admissible_len = rest.trim().parse::<u64>().map_err(|_| {
                RefinementError::new(
                    "E_USAGE",
                    format!("invalid unbounded max length `{rest}` in --proof-scope"),
                )
            })?;
            return Ok(Self::Unbounded { max_admissible_len });
        }
        if trimmed.eq_ignore_ascii_case("loop-free") || trimmed.eq_ignore_ascii_case("loop_free") {
            return Ok(Self::LoopFree);
        }
        if let Some(rest) = trimmed
            .strip_prefix("bounded:")
            .or_else(|| trimmed.strip_prefix("BOUNDED:"))
        {
            let mut lengths = Vec::new();
            for part in rest.split(',') {
                let p = part.trim();
                if p.is_empty() {
                    continue;
                }
                let v = p.parse::<u64>().map_err(|_| {
                    RefinementError::new(
                        "E_USAGE",
                        format!("invalid bounded length `{p}` in --proof-scope"),
                    )
                })?;
                if !lengths.contains(&v) {
                    lengths.push(v);
                }
            }
            if lengths.is_empty() {
                return Err(RefinementError::new(
                    "E_USAGE",
                    "--proof-scope bounded:<csv> requires at least one length (e.g. bounded:0,1,2,4)",
                ));
            }
            return Ok(Self::Bounded { lengths });
        }
        Err(RefinementError::new(
            "E_USAGE",
            format!(
                "invalid --proof-scope `{raw}` (expected `unbounded`, `unbounded:<MAX>`, `bounded:<0,1,2,4>`, or `loop-free`)"
            ),
        ))
    }

    pub fn admits_call_len(&self, call_len: u64) -> bool {
        match self {
            ProofScope::Unbounded { max_admissible_len } => call_len <= *max_admissible_len,
            ProofScope::Bounded { lengths } => lengths.contains(&call_len),
            ProofScope::LoopFree => true,
        }
    }

    pub fn format_relation_op(&self) -> String {
        match self {
            ProofScope::Unbounded { max_admissible_len } => {
                format!("⊑[∀n≤{max_admissible_len}]")
            }
            ProofScope::Bounded { lengths } => {
                let items = lengths
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(",");
                format!("⊑[n∈{{{items}}}]")
            }
            ProofScope::LoopFree => "⊑[loop-free]".to_string(),
        }
    }
}

pub const DEFAULT_LLVM21_BIN_DIR: &str =
    "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin";
pub const DEFAULT_ALIVE2_BIN: &str = "/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv";

/// Immutable Nix store prefix anchoring the pinned LLVM 21.1.8 release toolchain.
pub const PINNED_LLVM21_STORE_PREFIX: &str =
    "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/";
/// Compiled-in SHA-256 of the pinned LLVM 21.1.8 `opt` executable.
pub const PINNED_LLVM21_OPT_SHA256: Option<&str> =
    Some("30767a7252a91bd7010649bedceed6460ef706a21aba43e1c9758d2876f36022");
/// Immutable Nix store prefix anchoring the pinned Alive2 LLVM-21 release toolchain.
pub const PINNED_ALIVE2_STORE_PREFIX: &str =
    "/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/";
/// Compiled-in SHA-256 of the pinned Alive2 `alive-tv` release executable.
/// `None` until populated from an installed pinned release binary; when `None`:
/// - `register-refinement` fails closed with `E_REFINEMENT_UNPINNED_PROVER` unless
///   `allow_unpinned_prover: true` is explicitly opted in (which downgrades `prover_pinned = false`,
///   `trust_model = "unpinned-dev"`), AND
/// - default `run_resolve_pinned` / `resolve_and_check_call` fail closed with
///   `E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED` (`verified: false`, `call_admitted: false`) unless
///   an explicit consumer-trusted `TrustedRefinementStorePolicy` authenticates both the store
///   snapshot and prover/opt SHA-256 pins.
pub const PINNED_ALIVE2_BINARY_SHA256: Option<&str> = None;

pub const E_REFINEMENT_UNPINNED_PROVER: &str = "E_REFINEMENT_UNPINNED_PROVER";
pub const E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED: &str = "E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED";
pub const E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE: &str = "E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE";
pub const E_REFINEMENT_UNSUPPORTED_TARGET: &str = "E_REFINEMENT_UNSUPPORTED_TARGET";
pub const E_REFINEMENT_ENTRY_MISMATCH: &str = "E_REFINEMENT_ENTRY_MISMATCH";
pub const E_CALL_NOT_NATIVE_PCC_ADMISSIBLE: &str = "E_CALL_NOT_NATIVE_PCC_ADMISSIBLE";
pub const E_CALL_CONTRACT_MODE_UNSUPPORTED: &str = "E_CALL_CONTRACT_MODE_UNSUPPORTED";
pub const E_CALL_NATIVE_PROOF_UNPINNED: &str = "E_CALL_NATIVE_PROOF_UNPINNED";
pub const E_CALL_NATIVE_EXPORT_MISMATCH: &str = "E_CALL_NATIVE_EXPORT_MISMATCH";
pub const E_CALL_NATIVE_STMT_MISMATCH: &str = "E_CALL_NATIVE_STMT_MISMATCH";
pub const E_CALL_NATIVE_IMPL_MISMATCH: &str = "E_CALL_NATIVE_IMPL_MISMATCH";
pub const E_CALL_PRECOND_LEN_OUT_OF_NATIVE_SCOPE: &str = "E_CALL_PRECOND_LEN_OUT_OF_NATIVE_SCOPE";
pub const E_CALL_PRECOND_ISA_UNSUPPORTED: &str = "E_CALL_PRECOND_ISA_UNSUPPORTED";
pub const E_CALL_STORE_PIN_REQUIRED: &str = "E_CALL_STORE_PIN_REQUIRED";
pub const E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED: &str = "E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED";
pub const E_CALL_ABI_SIGNATURE_MISMATCH: &str = "E_CALL_ABI_SIGNATURE_MISMATCH";
pub const E_CALL_PRECOND_ALIGNMENT: &str = "E_CALL_PRECOND_ALIGNMENT";
pub const E_CALL_PRECOND_NULL_POINTER: &str = "E_CALL_PRECOND_NULL_POINTER";
pub const E_CALL_REF_DEFINEDNESS_UNPROVED: &str = "E_CALL_REF_DEFINEDNESS_UNPROVED";
pub const E_REFINEMENT_STORE_UNEXPECTED_EXISTING: &str = "E_REFINEMENT_STORE_UNEXPECTED_EXISTING";
pub const E_REFINEMENT_STORE_PRIOR_PIN_MISMATCH: &str = "E_REFINEMENT_STORE_PRIOR_PIN_MISMATCH";
pub const E_PROPAGATE_SYMLINK_FORBIDDEN: &str = "E_PROPAGATE_SYMLINK_FORBIDDEN";
pub const E_PROPAGATE_UNSAFE_PARENT_DIR: &str = "E_PROPAGATE_UNSAFE_PARENT_DIR";
pub const E_PROPAGATE_GROUP_ACCESS_WIDENING: &str = "E_PROPAGATE_GROUP_ACCESS_WIDENING";
pub const E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN: &str = "E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN";
pub const E_PROPAGATE_DEST_IDENTITY_CHANGED: &str = "E_PROPAGATE_DEST_IDENTITY_CHANGED";
pub const E_PROPAGATE_DEST_PERMS_CHANGED: &str = "E_PROPAGATE_DEST_PERMS_CHANGED";
pub const E_PROPAGATE_DEST_CONTENT_CHANGED: &str = "E_PROPAGATE_DEST_CONTENT_CHANGED";
pub const E_PROPAGATE_NOFOLLOW_UNSUPPORTED: &str = "E_PROPAGATE_NOFOLLOW_UNSUPPORTED";
pub const E_PROPAGATE_AMBIGUOUS_PATH: &str = "E_PROPAGATE_AMBIGUOUS_PATH";
pub const E_PROPAGATE_ABBREVIATED_HASH: &str = "E_PROPAGATE_ABBREVIATED_HASH";
pub const E_PROPAGATE_UNSUPPORTED_PLATFORM: &str = "E_PROPAGATE_UNSUPPORTED_PLATFORM";
pub const E_PROPAGATE_NS_OUTSIDE_WORKSPACE: &str = "E_PROPAGATE_NS_OUTSIDE_WORKSPACE";
pub const E_PROPAGATE_OVERLAPPING_WORKSPACE: &str = "E_PROPAGATE_OVERLAPPING_WORKSPACE";
pub const E_NS_SCHEMA_UNSUPPORTED: &str = "E_NS_SCHEMA_UNSUPPORTED";
pub const TRUST_MODEL_PINNED_PROVER: &str = "pinned-prover";
pub const TRUST_MODEL_UNPINNED_DEV: &str = "unpinned-dev";

/// Exact target triple emitted by `.nssa` lowering (`ssa_surface` and `nssa_module` both emit
/// `target triple = "x86_64-unknown-linux-gnu"`). Any other triple (including
/// `x86_64-unknown-none-elf`, `x86_64-pc-linux-gnu`, `aarch64-unknown-linux-gnu`,
/// `wasm32-unknown-unknown`) is rejected fail-closed with `E_REFINEMENT_UNSUPPORTED_TARGET`
/// BEFORE lowering or proving so requested and proved target triples can NEVER diverge.
pub const SUPPORTED_REFINEMENT_TARGET_TRIPLES: &[&str] = &[noble_ssa::ir::X86_64_TRIPLE];

fn is_valid_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Validates that `target_triple` is in `SUPPORTED_REFINEMENT_TARGET_TRIPLES` (matching the
/// exact `target triple` emitted in `llvm_x86_64_ir`), failing closed with
/// `E_REFINEMENT_UNSUPPORTED_TARGET` otherwise.
pub fn validate_supported_refinement_target_triple(
    target_triple: &str,
) -> Result<(), RefinementError> {
    if SUPPORTED_REFINEMENT_TARGET_TRIPLES.contains(&target_triple) {
        return Ok(());
    }
    Err(RefinementError::new(
        E_REFINEMENT_UNSUPPORTED_TARGET,
        format!(
            "unsupported refinement target triple `{target_triple}`: lowering emits `{}` LLVM IR only (supported: {})",
            noble_ssa::ir::X86_64_TRIPLE,
            SUPPORTED_REFINEMENT_TARGET_TRIPLES.join(", ")
        ),
    )
    .with_details(json!({
        "requested_target_triple": target_triple,
        "supported_target_triples": SUPPORTED_REFINEMENT_TARGET_TRIPLES,
        "verified": false,
        "call_admitted": false,
        "store_modified": false,
    })))
}

static TMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

// ---------------------------------------------------------------------------
// Structured Fail-Closed Errors
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RefinementError {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub details: Option<Value>,
}

impl RefinementError {
    pub fn new(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            code: code.into(),
            message: message.into(),
            details: None,
        }
    }

    pub fn with_details(mut self, details: Value) -> Self {
        self.details = Some(details);
        self
    }

    pub fn to_json(&self) -> Value {
        let mut obj = json!({
            "status": "rejected",
            "admission_status": "rejected",
            "verified": false,
            "numeric_preflight_ok": false,
            "call_admitted": false,
            "unconditional_call_admitted": false,
            "code": self.code,
            "error": self.message,
        });
        if let Some(d) = &self.details {
            obj["details"] = d.clone();
        }
        obj
    }
}

impl std::fmt::Display for RefinementError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

// ---------------------------------------------------------------------------
// Directed Signed Refinement Store Data Structures
// ---------------------------------------------------------------------------

/// Canonical alpha-normalized BLAKE3 digest of a single-function `ssa_surface` `.nssa` source
/// snapshot (`noble-ssa-alpha/v1`), matching `ssa_surface::lower_noble_ssa_to_native_llvm`.
pub fn canonical_nssa_source_hash(src: &str) -> String {
    let alpha_src = alpha_normalize_ssa(src);
    blake3_domain("noble-ssa-alpha/v1", alpha_src.as_bytes())
}

/// Canonicalizes a pre-opt lowered multi-function `.nssa` module's LLVM IR for content-addressed
/// entry identity hashing, stripping only file-path/source-filename header lines while retaining
/// ALL resolved `#hex` callees, types, constants, and function bodies (`R41-P1-1`).
pub fn canonicalize_module_llvm_ir_for_entry_hash(llvm_x86_64_ir: &str) -> String {
    llvm_x86_64_ir
        .lines()
        .filter(|line| {
            let trimmed = line.trim_start();
            !trimmed.starts_with("; Noble multi-function .nssa module ")
                && !trimmed.starts_with("; ModuleID =")
                && !trimmed.starts_with("source_filename =")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Cryptographically binds a selected entry function name AND its exact parsed AST source-order
/// parameter kinds into a lowered multi-function `.nssa` module's pre-opt LLVM IR
/// (`BLAKE3("noble-module-entry-ir/v1", canon_ir || "\0" || fn_name || "\0" || param_kind_tags)`),
/// preserving ALL resolved `#hex` callee identities AND exact source parameter declaration order
/// even after LLVM IR buffer/scalar partitioning (`R41-P1-1`, `R42-P1-D`).
pub fn compute_module_entry_ir_hash(
    llvm_x86_64_ir: &str,
    fn_name: &str,
    ordered_params: &[OrderedSsaParam],
) -> String {
    let canon_ir = canonicalize_module_llvm_ir_for_entry_hash(llvm_x86_64_ir);
    let mut payload =
        Vec::with_capacity(canon_ir.len() + 2 + fn_name.len() + ordered_params.len() * 12);
    payload.extend_from_slice(canon_ir.as_bytes());
    payload.push(0u8);
    payload.extend_from_slice(fn_name.as_bytes());
    payload.push(0u8);
    for param in ordered_params {
        match &param.kind {
            OrderedSsaParamKind::BufWord64 => payload.extend_from_slice(b"buf.u64"),
            OrderedSsaParamKind::BufU8 => payload.extend_from_slice(b"buf.u8"),
            OrderedSsaParamKind::I64 => payload.extend_from_slice(b"i64"),
            OrderedSsaParamKind::F64 => payload.extend_from_slice(b"f64"),
            OrderedSsaParamKind::Other(ty) => {
                payload.extend_from_slice(b"other:");
                payload.extend_from_slice(ty.as_bytes());
            }
        }
        payload.push(0u8);
    }
    blake3_domain(MODULE_ENTRY_IR_IDENTITY_DOMAIN, &payload)
}

/// Detects any inline `#<hex>` callee token outside `//` line comments and line-initial `#`
/// whole-line comments (matching `nssa_module.rs` comment syntax) so the single-function
/// `ssa_surface` path can NEVER silently strip `#hex` via `alpha_normalize_ssa` while remaining
/// immune to `# ...` comments (`R41-P1-1`, `R43-P2-2`).
fn contains_inline_hash_callee_token(src: &str) -> bool {
    for line in src.lines() {
        if line.trim_start().starts_with('#') {
            continue;
        }
        let code = line.split("//").next().unwrap_or(line);
        let bytes = code.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            if bytes[i] == b'#' {
                let mut j = i + 1;
                while j < bytes.len() && bytes[j].is_ascii_hexdigit() {
                    j += 1;
                }
                let hex_len = j - (i + 1);
                let trailing_boundary = j == bytes.len()
                    || !(bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_');
                if hex_len >= 4 && trailing_boundary {
                    return true;
                }
                i = j;
            } else {
                i += 1;
            }
        }
    }
    false
}

/// Cryptographically binds a selected entry function name into a lowered module's content hash
/// (`BLAKE3("noble-fn-entry/v1", module_content_hash || "\0" || fn_name)`), ensuring two distinct
/// entry points `fn_a` and `fn_b` in the same multi-function `.nssa` module ALWAYS receive
/// distinct entry-bound identities (`R39-P1-2`).
pub fn compute_entry_bound_fn_hash(module_content_hash: &str, fn_name: &str) -> String {
    let mut payload = Vec::with_capacity(module_content_hash.len() + 1 + fn_name.len());
    payload.extend_from_slice(module_content_hash.as_bytes());
    payload.push(0u8);
    payload.extend_from_slice(fn_name.as_bytes());
    blake3_domain(FN_ENTRY_IDENTITY_DOMAIN, &payload)
}

/// Closed CFG coverage classification committed exhaustively into every [`RefinementRecord`] and
/// `record_blake3` (`R41-P1-3`).
///
/// Alive2's `--src-unroll`/`--tgt-unroll` is a CFG back-edge unrolling operation with a sink —
/// NEVER induction over Noble's `rdx_len`. Therefore:
/// - [`Alive2CfgCoverage::LoopFreeBothSides`]: BOTH optimized LLVM IR functions for `@<fn_name>`
///   contain zero CFG cycles -> Alive2 certifies 100% of the domain unconditionally.
/// - [`Alive2CfgCoverage::IdenticalOptimizedIr`]: post-opt reference and implementation IR are
///   canonical-identical -> reflexive equivalence holds across 100% of the domain unconditionally.
/// - [`Alive2CfgCoverage::UnrolledDiagnosticOnly`]: at least one side contains a residual LLVM
///   CFG loop and optimized IR differs -> diagnostic ONLY; `resolve_and_check_call` ALWAYS fails
///   closed with `E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED` for every `rdx_len`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Alive2CfgCoverage {
    LoopFreeBothSides,
    IdenticalOptimizedIr,
    UnrolledDiagnosticOnly {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        unroll_factor: Option<u32>,
    },
}

impl Alive2CfgCoverage {
    pub fn is_call_admissible(&self) -> bool {
        match self {
            Alive2CfgCoverage::LoopFreeBothSides | Alive2CfgCoverage::IdenticalOptimizedIr => true,
            Alive2CfgCoverage::UnrolledDiagnosticOnly { unroll_factor: _ } => false,
        }
    }
}

/// Verified non-interleaved fixed 3-argument ABI alignment profile (`rdi`, `rsi`, `rdx`) matching
/// `X86_64LoopInv.unboundedPrecond` (`R41-P1-4`, `R41-P1-5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedFixedAbiProfile {
    pub rdi_align_bytes: u64,
    pub rsi_align_bytes: u64,
}

/// Validates that `ssa_src` for `fn_name` has the exact non-interleaved fixed 3-argument ABI
/// matching `X86_64LoopInv.unboundedPrecond` (param 0 `rdi`: `BufU8`/`BufWord64`, param 1 `rsi`:
/// `BufWord64`/`BufU8`, param 2 `rdx`: `I64`), returning required per-pointer alignments
/// (`BufU8 => 1`, `BufWord64 => 8`) or failing closed with `E_CALL_ABI_SIGNATURE_MISMATCH`
/// (`R41-P1-4`, `R41-P1-5`).
pub fn validate_fixed_unbounded_abi_and_alignments(
    ssa_src: &str,
    fn_name: &str,
) -> Result<VerifiedFixedAbiProfile, RefinementError> {
    let ssa_fn = parse_pcc_mem_ssa_function(ssa_src, fn_name).map_err(|e| {
        RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "function `{fn_name}` failed fixed unbounded ABI parse (expected exact 3-arg `(buf/buf.u8, buf/buf.u8, i64)`): {}",
                e.message
            ),
        )
    })?;
    if ssa_fn.params.len() != 3 {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "function `{fn_name}` has {} parameters (expected exact 3-argument fixed ABI `(buf/buf.u8, buf/buf.u8, i64)`)",
                ssa_fn.params.len()
            ),
        ));
    }
    let rdi_align_bytes = match ssa_fn.params[0].kind {
        PccMemParamKind::BufU8 => 1,
        PccMemParamKind::BufWord64 => 8,
        PccMemParamKind::I64 => {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "function `{fn_name}` param 0 (`{}`) is scalar `i64` (interleaved scalar-before-buffer ABI forbidden; expected `buf.u8` or `buf` in rdi)",
                    ssa_fn.params[0].name
                ),
            ));
        }
    };
    let rsi_align_bytes = match ssa_fn.params[1].kind {
        PccMemParamKind::BufWord64 => 8,
        PccMemParamKind::BufU8 => 1,
        PccMemParamKind::I64 => {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "function `{fn_name}` param 1 (`{}`) is scalar `i64` (interleaved scalar-before-buffer ABI forbidden; expected `buf` or `buf.u8` in rsi)",
                    ssa_fn.params[1].name
                ),
            ));
        }
    };
    match ssa_fn.params[2].kind {
        PccMemParamKind::I64 => {}
        other => {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "function `{fn_name}` param 2 (`{}`) has kind `{other:?}` (expected scalar `i64` in rdx)",
                    ssa_fn.params[2].name
                ),
            ));
        }
    }
    Ok(VerifiedFixedAbiProfile {
        rdi_align_bytes,
        rsi_align_bytes,
    })
}

/// Validates exact non-interleaved fixed 3-argument ABI directly from the parsed `noble-ssa` AST
/// `ordered_params` (`[BufU8|BufWord64, BufWord64|BufU8, I64]` in declaration order, ZERO ad-hoc
/// text scanning and ZERO buffer/scalar interleaving), returning required per-pointer alignments
/// (`BufU8 => 1`, `BufWord64 => 8`) or failing closed with `E_CALL_ABI_SIGNATURE_MISMATCH`
/// (`R42-P1-D`, `R42-P2-B`).
pub fn validate_ordered_params_fixed_unbounded_abi(
    ordered_params: &[OrderedSsaParam],
    fn_name: &str,
) -> Result<VerifiedFixedAbiProfile, RefinementError> {
    if ordered_params.len() != 3 {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "function `{fn_name}` has {} AST parameters (expected exact 3-arg `(buf/buf.u8, buf/buf.u8, i64)`)",
                ordered_params.len()
            ),
        ));
    }
    let rdi_align_bytes = match &ordered_params[0].kind {
        OrderedSsaParamKind::BufU8 => 1,
        OrderedSsaParamKind::BufWord64 => 8,
        other => {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "function `{fn_name}` param 0 (`{}`) has kind `{other:?}` (interleaved non-buffer ABI forbidden; expected `buf.u8` or `buf` in rdi)",
                    ordered_params[0].name
                ),
            ));
        }
    };
    let rsi_align_bytes = match &ordered_params[1].kind {
        OrderedSsaParamKind::BufWord64 => 8,
        OrderedSsaParamKind::BufU8 => 1,
        other => {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "function `{fn_name}` param 1 (`{}`) has kind `{other:?}` (interleaved non-buffer ABI forbidden; expected `buf` or `buf.u8` in rsi)",
                    ordered_params[1].name
                ),
            ));
        }
    };
    match &ordered_params[2].kind {
        OrderedSsaParamKind::I64 => {}
        other => {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "function `{fn_name}` param 2 (`{}`) has kind `{other:?}` (expected scalar `i64` in rdx)",
                    ordered_params[2].name
                ),
            ));
        }
    }
    Ok(VerifiedFixedAbiProfile {
        rdi_align_bytes,
        rsi_align_bytes,
    })
}

/// Validates strict ASCII function identifier grammar (`^[A-Za-z_][A-Za-z0-9_]*$`, `R43-P1-1`).
fn is_strict_ascii_fn_ident(name: &str) -> bool {
    let bytes = name.as_bytes();
    let Some((&first, rest)) = bytes.split_first() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_')
        && rest.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Quote-aware LLVM IR `;` line-comment stripper (`R42-P1-B`, `R43-P1-1`).
///
/// Never treats `;` inside `"..."` quoted identifiers/strings (handling `\"` and `\\` escapes)
/// as a comment start; returns `Err(())` if a line has an unclosed `"` quote so callers fail closed.
fn strip_llvm_line_comment_quote_aware(line: &str) -> Result<&str, ()> {
    let bytes = line.as_bytes();
    let mut in_quotes = false;
    let mut i = 0usize;
    while i < bytes.len() {
        if in_quotes {
            if bytes[i] == b'\\' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'\\' | b'"') {
                i += 2;
                continue;
            }
            if bytes[i] == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        match bytes[i] {
            b'"' => in_quotes = true,
            b';' => return Ok(&line[..i]),
            _ => {}
        }
        i += 1;
    }
    if in_quotes {
        Err(())
    } else {
        Ok(line)
    }
}

/// Quote-aware, token-level parser for the global symbol name and parameter-list `(` index of an
/// LLVM IR `define` header (`R43-P1-1`).
///
/// Requires `stripped_define_line` (after leading whitespace) to begin with the keyword `define`
/// followed by whitespace, tracks quote state (`"..."` with `\"`/`\\` escapes) and nesting depth
/// of `(...)`, `{...}`, `[...]`, `<...>`, finds the function parameter list's top-level `(`, and
/// returns `(sym_start, sym_end, lparen_idx)` for the single token immediately preceding it (with
/// quotes intact if `@"..."` so an unquoted ASCII `fn_name` ONLY matches exact `@{fn_name}`).
fn parse_llvm_define_global_span(stripped_define_line: &str) -> Option<(usize, usize, usize)> {
    let bytes = stripped_define_line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if !stripped_define_line[i..].starts_with("define")
        || !bytes.get(i + 6).is_some_and(u8::is_ascii_whitespace)
    {
        return None;
    }
    i += 6;

    let mut in_quotes = false;
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;
    let mut angle = 0usize;
    let mut last_top_token: Option<(usize, usize)> = None;
    let mut first_non_at_fallback: Option<(usize, usize, usize)> = None;

    while i < bytes.len() {
        let b = bytes[i];
        if in_quotes {
            if b == b'\\' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'\\' | b'"') {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        if paren > 0 || brace > 0 || bracket > 0 || angle > 0 {
            match b {
                b'"' => in_quotes = true,
                b'(' => paren += 1,
                b')' => paren = paren.checked_sub(1)?,
                b'{' => brace += 1,
                b'}' => brace = brace.checked_sub(1)?,
                b'[' => bracket += 1,
                b']' => bracket = bracket.checked_sub(1)?,
                b'<' => angle += 1,
                b'>' => angle = angle.checked_sub(1)?,
                _ => {}
            }
            i += 1;
            continue;
        }

        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'(' => {
                if let Some((ts, te)) = last_top_token {
                    if bytes[ts] == b'@' {
                        return Some((ts, te, i));
                    }
                    if first_non_at_fallback.is_none() {
                        first_non_at_fallback = Some((ts, te, i));
                    }
                }
                paren = 1;
                last_top_token = None;
                i += 1;
                continue;
            }
            b'{' => {
                brace = 1;
                last_top_token = None;
                i += 1;
                continue;
            }
            b'[' => {
                bracket = 1;
                last_top_token = None;
                i += 1;
                continue;
            }
            b'<' => {
                angle = 1;
                last_top_token = None;
                i += 1;
                continue;
            }
            b')' | b'}' | b']' | b'>' => return None,
            b'@' => {
                let start = i;
                i += 1;
                if i < bytes.len() && bytes[i] == b'"' {
                    i += 1;
                    while i < bytes.len() {
                        if bytes[i] == b'\\'
                            && i + 1 < bytes.len()
                            && matches!(bytes[i + 1], b'\\' | b'"')
                        {
                            i += 2;
                            continue;
                        }
                        if bytes[i] == b'"' {
                            break;
                        }
                        i += 1;
                    }
                    if i >= bytes.len() {
                        return None;
                    }
                    i += 1;
                    last_top_token = Some((start, i));
                } else {
                    let id_start = i;
                    while i < bytes.len()
                        && (bytes[i].is_ascii_alphanumeric()
                            || matches!(bytes[i], b'_' | b'.' | b'$' | b'-'))
                    {
                        i += 1;
                    }
                    if i == id_start {
                        return None;
                    }
                    last_top_token = Some((start, i));
                }
                continue;
            }
            b'"' => {
                let start = i;
                i += 1;
                while i < bytes.len() {
                    if bytes[i] == b'\\'
                        && i + 1 < bytes.len()
                        && matches!(bytes[i + 1], b'\\' | b'"')
                    {
                        i += 2;
                        continue;
                    }
                    if bytes[i] == b'"' {
                        break;
                    }
                    i += 1;
                }
                if i >= bytes.len() {
                    return None;
                }
                i += 1;
                last_top_token = Some((start, i));
                continue;
            }
            b',' => {
                last_top_token = None;
                i += 1;
                continue;
            }
            _ => {
                let start = i;
                while i < bytes.len()
                    && !bytes[i].is_ascii_whitespace()
                    && !matches!(
                        bytes[i],
                        b'(' | b')' | b'{' | b'}' | b'[' | b']' | b'<' | b'>' | b'"' | b',' | b'@'
                    )
                {
                    i += 1;
                }
                last_top_token = Some((start, i));
                continue;
            }
        }
    }
    if in_quotes || paren != 0 || brace != 0 || bracket != 0 || angle != 0 {
        return None;
    }
    first_non_at_fallback
}

/// Extracts the exact single global symbol token immediately preceding the function parameter list
/// `(` in a quote-stripped LLVM `define` header (`R43-P1-1`). Returns quoted globals `@"..."`
/// verbatim with quotes intact so unquoted ASCII `fn_name` can NEVER match a spoofed quoted name.
fn parse_llvm_define_global_name(stripped_define_line: &str) -> Option<String> {
    parse_llvm_define_global_span(stripped_define_line)
        .map(|(s, e, _)| stripped_define_line[s..e].to_string())
}

/// Finds the matching closing `)` for `(` at `lparen_idx` (quote-aware, handling `\"`/`\\`).
fn find_matching_rparen_quote_aware(s: &str, lparen_idx: usize) -> Option<usize> {
    let bytes = s.as_bytes();
    if bytes.get(lparen_idx) != Some(&b'(') {
        return None;
    }
    let mut depth = 1usize;
    let mut in_quotes = false;
    let mut i = lparen_idx + 1;
    while i < bytes.len() {
        let b = bytes[i];
        if in_quotes {
            if b == b'\\' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'\\' | b'"') {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_quotes = true,
            b'(' => depth += 1,
            b')' => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Finds the body-opening `{` of an LLVM `define` header AFTER its top-level parameter list `(...)`
/// (never mistaking a struct return type `{ i64, i64 }` or a `{` inside quotes for the body start).
fn find_define_body_open_brace(header: &str) -> Option<usize> {
    let (_sym_start, _sym_end, lparen_idx) = parse_llvm_define_global_span(header)?;
    let rparen_idx = find_matching_rparen_quote_aware(header, lparen_idx)?;
    let bytes = header.as_bytes();
    let mut in_quotes = false;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut angle = 0usize;
    let mut i = rparen_idx + 1;
    while i < bytes.len() {
        let b = bytes[i];
        if in_quotes {
            if b == b'\\' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'\\' | b'"') {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_quotes = true,
            b'(' => paren += 1,
            b')' => paren = paren.checked_sub(1)?,
            b'[' => bracket += 1,
            b']' => bracket = bracket.checked_sub(1)?,
            b'<' => angle += 1,
            b'>' => angle = angle.checked_sub(1)?,
            b'{' if paren == 0 && bracket == 0 && angle == 0 => return Some(i),
            _ => {}
        }
        i += 1;
    }
    None
}

/// Updates `brace_depth` across a quote-stripped LLVM IR line (ignoring `{`/`}` inside `"..."`
/// with `\"`/`\\` escapes). Returns `Ok(Some(idx))` if `brace_depth` reaches `0` at byte `idx`,
/// `Ok(None)` if `brace_depth > 0`, or `Err(())` on underflow / unclosed quote.
fn scan_llvm_braces_quote_aware(stripped: &str, brace_depth: &mut usize) -> Result<Option<usize>, ()> {
    let bytes = stripped.as_bytes();
    let mut in_quotes = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_quotes {
            if b == b'\\' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'\\' | b'"') {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        match b {
            b'"' => in_quotes = true,
            b'{' => *brace_depth += 1,
            b'}' => {
                *brace_depth = brace_depth.checked_sub(1).ok_or(())?;
                if *brace_depth == 0 {
                    return Ok(Some(i));
                }
            }
            _ => {}
        }
        i += 1;
    }
    if in_quotes {
        return Err(());
    }
    Ok(None)
}

/// Extracts the `define ...` header and raw body lines for `@<fn_name>` from pinned LLVM 21
/// `opt -S` canonical printer output (one instruction per physical line except multi-line `switch`
/// tables; `R43-P1-1`, `R44-P2-1`).
///
/// Fails closed (`Err`) on non-canonical bare `define` lines, unclosed quotes, malformed braces,
/// trailing tokens after `}`, missing definitions, or duplicate definitions.
fn extract_llvm_fn_header_and_body(
    ir: &str,
    fn_name: &str,
    err_code: &str,
) -> Result<(String, Vec<String>), RefinementError> {
    if !is_strict_ascii_fn_ident(fn_name) {
        return Err(RefinementError::new(
            err_code,
            format!(
                "invalid function name `{fn_name}` for LLVM IR extraction (must match ^[A-Za-z_][A-Za-z0-9_]*$)"
            ),
        ));
    }
    let expected_global = format!("@{fn_name}");
    let lines: Vec<&str> = ir.lines().collect();
    let mut matches: Vec<(String, Vec<String>)> = Vec::new();
    let mut idx = 0usize;

    while idx < lines.len() {
        let Ok(uncommented) = strip_llvm_line_comment_quote_aware(lines[idx]) else {
            return Err(RefinementError::new(
                err_code,
                format!("unclosed quote in LLVM IR line {} while scanning for `@{fn_name}`", idx + 1),
            ));
        };
        let stripped = uncommented.trim();
        if stripped == "define" {
            return Err(RefinementError::new(
                err_code,
                format!(
                    "non-canonical bare `define` line at LLVM IR line {} while scanning for `@{fn_name}` (expected pinned LLVM 21 `opt -S` canonical printer output)",
                    idx + 1
                ),
            ));
        }
        let is_define_start = stripped.starts_with("define")
            && stripped.as_bytes().get(6).is_some_and(u8::is_ascii_whitespace);
        if !is_define_start {
            idx += 1;
            continue;
        }

        let mut header = stripped.to_string();
        let mut cur = idx;
        let open_brace_pos = loop {
            if let Some(pos) = find_define_body_open_brace(&header) {
                break pos;
            }
            cur += 1;
            if cur >= lines.len() {
                return Err(RefinementError::new(
                    err_code,
                    format!("unterminated LLVM IR `define` header while scanning for `@{fn_name}`"),
                ));
            }
            let Ok(next_u) = strip_llvm_line_comment_quote_aware(lines[cur]) else {
                return Err(RefinementError::new(
                    err_code,
                    format!(
                        "unclosed quote in LLVM IR `define` header line {} while scanning for `@{fn_name}`",
                        cur + 1
                    ),
                ));
            };
            let next_s = next_u.trim();
            if !next_s.is_empty() {
                header.push(' ');
                header.push_str(next_s);
            }
        };

        let header_only = header[..open_brace_pos].trim().to_string();
        let trailing_after_open = &header[open_brace_pos + 1..];
        let mut body: Vec<String> = Vec::new();
        let mut brace_depth = 1usize;

        match scan_llvm_braces_quote_aware(trailing_after_open, &mut brace_depth) {
            Err(()) => {
                return Err(RefinementError::new(
                    err_code,
                    format!("malformed braces or quote on `define` opening line while scanning for `@{fn_name}`"),
                ));
            }
            Ok(Some(close_pos)) => {
                let before_close = trailing_after_open[..close_pos].trim();
                if !before_close.is_empty() {
                    body.push(before_close.to_string());
                }
                let after_close = trailing_after_open[close_pos + 1..].trim();
                if !after_close.is_empty() {
                    return Err(RefinementError::new(
                        err_code,
                        format!("unexpected trailing tokens after closing `}}` on `define` line while scanning for `@{fn_name}`"),
                    ));
                }
            }
            Ok(None) => {
                let trailing_trimmed = trailing_after_open.trim();
                if !trailing_trimmed.is_empty() {
                    body.push(trailing_trimmed.to_string());
                }
                loop {
                    cur += 1;
                    if cur >= lines.len() {
                        return Err(RefinementError::new(
                            err_code,
                            format!("unterminated LLVM IR `define` body (missing closing `}}`) while scanning for `@{fn_name}`"),
                        ));
                    }
                    let Ok(b_uncommented) = strip_llvm_line_comment_quote_aware(lines[cur]) else {
                        return Err(RefinementError::new(
                            err_code,
                            format!(
                                "unclosed quote in LLVM IR body line {} while scanning for `@{fn_name}`",
                                cur + 1
                            ),
                        ));
                    };
                    match scan_llvm_braces_quote_aware(b_uncommented, &mut brace_depth) {
                        Err(()) => {
                            return Err(RefinementError::new(
                                err_code,
                                format!(
                                    "malformed braces or quote in LLVM IR body line {} while scanning for `@{fn_name}`",
                                    cur + 1
                                ),
                            ));
                        }
                        Ok(Some(close_pos)) => {
                            let before_close = b_uncommented[..close_pos].trim();
                            if !before_close.is_empty() {
                                body.push(before_close.to_string());
                            }
                            let after_close = b_uncommented[close_pos + 1..].trim();
                            if !after_close.is_empty() {
                                return Err(RefinementError::new(
                                    err_code,
                                    format!(
                                        "unexpected trailing tokens after closing `}}` at line {} while scanning for `@{fn_name}`",
                                        cur + 1
                                    ),
                                ));
                            }
                            break;
                        }
                        Ok(None) => {
                            body.push(lines[cur].to_string());
                        }
                    }
                }
            }
        }

        if parse_llvm_define_global_name(&header_only).as_deref() == Some(expected_global.as_str()) {
            matches.push((header_only, body));
        }
        idx = cur + 1;
    }

    match matches.len() {
        1 => Ok(matches.into_iter().next().unwrap()),
        0 => Err(RefinementError::new(
            err_code,
            format!("function `@{fn_name}` definition not found in LLVM IR"),
        )),
        n => Err(RefinementError::new(
            err_code,
            format!("duplicate LLVM IR definition for `@{fn_name}` ({n} definitions found)"),
        )),
    }
}

fn split_top_level_commas(s: &str) -> Result<Vec<String>, RefinementError> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut paren = 0usize;
    let mut brace = 0usize;
    let mut bracket = 0usize;
    let mut angle = 0usize;
    for ch in s.chars() {
        match ch {
            '(' => {
                paren += 1;
                cur.push(ch);
            }
            ')' => {
                paren = paren.checked_sub(1).ok_or_else(|| {
                    RefinementError::new(E_CALL_ABI_SIGNATURE_MISMATCH, "unbalanced `)` in LLVM IR signature")
                })?;
                cur.push(ch);
            }
            '{' => {
                brace += 1;
                cur.push(ch);
            }
            '}' => {
                brace = brace.checked_sub(1).ok_or_else(|| {
                    RefinementError::new(E_CALL_ABI_SIGNATURE_MISMATCH, "unbalanced `}` in LLVM IR signature")
                })?;
                cur.push(ch);
            }
            '[' => {
                bracket += 1;
                cur.push(ch);
            }
            ']' => {
                bracket = bracket.checked_sub(1).ok_or_else(|| {
                    RefinementError::new(E_CALL_ABI_SIGNATURE_MISMATCH, "unbalanced `]` in LLVM IR signature")
                })?;
                cur.push(ch);
            }
            '<' => {
                angle += 1;
                cur.push(ch);
            }
            '>' => {
                angle = angle.checked_sub(1).ok_or_else(|| {
                    RefinementError::new(E_CALL_ABI_SIGNATURE_MISMATCH, "unbalanced `>` in LLVM IR signature")
                })?;
                cur.push(ch);
            }
            ',' if paren == 0 && brace == 0 && bracket == 0 && angle == 0 => {
                let item = cur.trim().to_string();
                if !item.is_empty() {
                    out.push(item);
                }
                cur.clear();
            }
            _ => cur.push(ch),
        }
    }
    if paren != 0 || brace != 0 || bracket != 0 || angle != 0 {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            "unbalanced delimiter in LLVM IR parameter list",
        ));
    }
    let tail = cur.trim().to_string();
    if !tail.is_empty() {
        out.push(tail);
    }
    Ok(out)
}

fn parse_llvm_ptr_param_align(
    param: &str,
    fn_name: &str,
    pos: usize,
    role: &str,
) -> Result<u64, RefinementError> {
    let toks: Vec<&str> = param.split_whitespace().collect();
    if toks.first().copied() != Some("ptr") {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "{role} LLVM IR `@{fn_name}` param {pos} `{param}` is not `ptr` (required `(ptr, ptr, i64)`)"
            ),
        ));
    }
    let mut max_align = 1u64;
    let mut idx = 1usize;
    while idx < toks.len() {
        if toks[idx] == "align" {
            let Some(val_str) = toks.get(idx + 1) else {
                return Err(RefinementError::new(
                    E_CALL_ABI_SIGNATURE_MISMATCH,
                    format!("{role} LLVM IR `@{fn_name}` param {pos} has trailing `align` without integer"),
                ));
            };
            let align = val_str.parse::<u64>().map_err(|_| {
                RefinementError::new(
                    E_CALL_ABI_SIGNATURE_MISMATCH,
                    format!("{role} LLVM IR `@{fn_name}` param {pos} has invalid align `{val_str}`"),
                )
            })?;
            if !align.is_power_of_two() {
                return Err(RefinementError::new(
                    E_CALL_ABI_SIGNATURE_MISMATCH,
                    format!("{role} LLVM IR `@{fn_name}` param {pos} has non-power-of-two align `{align}`"),
                ));
            }
            max_align = max_align.max(align);
            idx += 2;
            continue;
        }
        if let Some(inner) = toks[idx]
            .strip_prefix("align(")
            .and_then(|s| s.strip_suffix(')'))
        {
            let align = inner.parse::<u64>().map_err(|_| {
                RefinementError::new(
                    E_CALL_ABI_SIGNATURE_MISMATCH,
                    format!("{role} LLVM IR `@{fn_name}` param {pos} has invalid `align({inner})`"),
                )
            })?;
            if !align.is_power_of_two() {
                return Err(RefinementError::new(
                    E_CALL_ABI_SIGNATURE_MISMATCH,
                    format!("{role} LLVM IR `@{fn_name}` param {pos} has non-power-of-two `align({align})`"),
                ));
            }
            max_align = max_align.max(align);
        }
        idx += 1;
    }
    Ok(max_align)
}

/// Verifies that the lowered LLVM IR signature for `@<fn_name>` has exact parameter types
/// `(ptr, ptr, i64)` returning `i64`, AND that any `align N` attribute on param 0 is
/// `<= expected.rdi_align_bytes` and on param 1 is `<= expected.rsi_align_bytes` -> else FAILS
/// CLOSED with `E_CALL_ABI_SIGNATURE_MISMATCH` (`R41-P1-4`, `R41-P1-5`).
pub fn verify_llvm_ir_fixed_unbounded_abi(
    ir: &str,
    fn_name: &str,
    expected: VerifiedFixedAbiProfile,
    role: &str,
) -> Result<(), RefinementError> {
    let (header, _body) =
        extract_llvm_fn_header_and_body(ir, fn_name, E_CALL_ABI_SIGNATURE_MISMATCH)?;
    let (sym_start, sym_end, lparen_idx) =
        parse_llvm_define_global_span(&header).ok_or_else(|| {
            RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!("{role} LLVM IR missing `@{fn_name}(...)` definition header"),
            )
        })?;
    let expected_global = format!("@{fn_name}");
    if header[sym_start..sym_end] != expected_global {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "{role} LLVM IR extracted header symbol `{}` != expected `{expected_global}`",
                &header[sym_start..sym_end]
            ),
        ));
    }
    let ret_prefix = header[..sym_start].trim();
    if ret_prefix.split_whitespace().last() != Some("i64") {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!("{role} LLVM IR `@{fn_name}` return type must be `i64` (got `{ret_prefix}`)"),
        ));
    }
    let rparen_idx = find_matching_rparen_quote_aware(&header, lparen_idx).ok_or_else(|| {
        RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!("{role} LLVM IR `@{fn_name}` has unclosed parameter list"),
        )
    })?;
    let params = split_top_level_commas(&header[lparen_idx + 1..rparen_idx])?;
    if params.len() != 3 {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "{role} LLVM IR `@{fn_name}` has {} parameters (expected exact `(ptr, ptr, i64)`)",
                params.len()
            ),
        ));
    }
    let p0_align = parse_llvm_ptr_param_align(&params[0], fn_name, 0, role)?;
    let p1_align = parse_llvm_ptr_param_align(&params[1], fn_name, 1, role)?;
    if params[2].split_whitespace().next() != Some("i64") {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "{role} LLVM IR `@{fn_name}` param 2 `{}` is not `i64` (expected `(ptr, ptr, i64)`)",
                params[2]
            ),
        ));
    }
    if p0_align > expected.rdi_align_bytes {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "{role} LLVM IR `@{fn_name}` param 0 assumes align {p0_align} > committed rdi_align_bytes {}",
                expected.rdi_align_bytes
            ),
        ));
    }
    if p1_align > expected.rsi_align_bytes {
        return Err(RefinementError::new(
            E_CALL_ABI_SIGNATURE_MISMATCH,
            format!(
                "{role} LLVM IR `@{fn_name}` param 1 assumes align {p1_align} > committed rsi_align_bytes {}",
                expected.rsi_align_bytes
            ),
        ));
    }
    Ok(())
}

fn normalize_llvm_bb_label(raw: &str) -> String {
    let trimmed = raw.trim();
    if let Some(inner) = trimmed.strip_prefix('"').and_then(|s| s.strip_suffix('"')) {
        inner.to_string()
    } else {
        trimmed.to_string()
    }
}

fn parse_llvm_block_label_def(stripped_line: &str) -> Option<String> {
    let before_colon = stripped_line.strip_suffix(':')?;
    if before_colon.is_empty() {
        return None;
    }
    if before_colon.starts_with('"') && before_colon.ends_with('"') && before_colon.len() >= 2 {
        let inner = &before_colon[1..before_colon.len() - 1];
        if inner.contains('"') {
            return None;
        }
        return Some(inner.to_string());
    }
    if before_colon.contains('=') {
        return None;
    }
    if before_colon
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'$' | b'-'))
    {
        return Some(before_colon.to_string());
    }
    None
}

fn line_has_llvm_word_outside_quotes(line: &str, word: &str) -> bool {
    let bytes = line.as_bytes();
    let word_bytes = word.as_bytes();
    if word_bytes.is_empty() {
        return false;
    }
    let mut in_quotes = false;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            in_quotes = !in_quotes;
            i += 1;
            continue;
        }
        if !in_quotes
            && i + word_bytes.len() <= bytes.len()
            && &bytes[i..i + word_bytes.len()] == word_bytes
        {
            let left_ok =
                i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let end = i + word_bytes.len();
            let right_ok =
                end == bytes.len() || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Closed allowlist of pure, total, non-looping single-type-parameter LLVM scalar/vector
/// intrinsics (`<family>.<ty>`) permitted inside a `LoopFreeBothSides` function body
/// (`R42-P1-B`, `R43-P2-1`). ALL user helper calls, indirect calls, inline `asm`, and
/// non-allowlisted or suffix-mangled intrinsics fail closed!
const ALLOWED_PURE_LLVM_INTRINSIC_SINGLE_TY_FAMILIES: &[&str] = &[
    "@llvm.ctpop.",
    "@llvm.ctlz.",
    "@llvm.cttz.",
    "@llvm.bswap.",
    "@llvm.bitreverse.",
    "@llvm.fshl.",
    "@llvm.fshr.",
    "@llvm.umin.",
    "@llvm.umax.",
    "@llvm.smin.",
    "@llvm.smax.",
    "@llvm.abs.",
    "@llvm.expect.",
    "@llvm.usub.sat.",
    "@llvm.uadd.sat.",
    "@llvm.ssub.sat.",
    "@llvm.sadd.sat.",
];
/// Closed two-type-parameter pure LLVM integer comparison intrinsics (`<family>.<ty1>.<ty2>`).
const ALLOWED_PURE_LLVM_INTRINSIC_TWO_TY_FAMILIES: &[&str] = &["@llvm.scmp.", "@llvm.ucmp."];
/// Closed vector reduction sub-opcodes for `@llvm.vector.reduce.<op>.<vty>`.
const ALLOWED_LLVM_VECTOR_REDUCE_OPS: &[&str] = &[
    "add", "mul", "and", "or", "xor", "smax", "smin", "umax", "umin",
];
const ALLOWED_PURE_LLVM_INTRINSIC_EXACT: &[&str] = &["@llvm.assume"];

/// Closed set of LLVM fixed integer vector types (`v2i1`..`v64i64`, `R43-P2-1`).
fn is_closed_llvm_vec_int_ty(ty: &str) -> bool {
    let Some(rest) = ty.strip_prefix('v') else {
        return false;
    };
    let Some(i_pos) = rest.find('i') else {
        return false;
    };
    let lanes = &rest[..i_pos];
    let elem = &rest[i_pos..];
    matches!(lanes, "2" | "4" | "8" | "16" | "32" | "64")
        && matches!(elem, "i1" | "i8" | "i16" | "i32" | "i64")
}

/// Closed set of LLVM scalar or fixed vector integer types (`i1`, `i8`, `i16`, `i32`, `i64`,
/// `v2i8`..`v64i64`, `R43-P2-1`). Rejects arbitrary trailing suffix characters like `i64_evil`.
fn is_closed_llvm_int_or_vec_ty(ty: &str) -> bool {
    matches!(ty, "i1" | "i8" | "i16" | "i32" | "i64") || is_closed_llvm_vec_int_ty(ty)
}

fn is_allowed_pure_llvm_intrinsic(callee: &str) -> bool {
    if ALLOWED_PURE_LLVM_INTRINSIC_EXACT.contains(&callee) {
        return true;
    }
    if ALLOWED_PURE_LLVM_INTRINSIC_SINGLE_TY_FAMILIES
        .iter()
        .any(|prefix| {
            callee
                .strip_prefix(prefix)
                .is_some_and(is_closed_llvm_int_or_vec_ty)
        })
    {
        return true;
    }
    if ALLOWED_PURE_LLVM_INTRINSIC_TWO_TY_FAMILIES
        .iter()
        .any(|prefix| {
            callee.strip_prefix(prefix).is_some_and(|rest| {
                rest.split_once('.')
                    .is_some_and(|(t1, t2)| {
                        is_closed_llvm_int_or_vec_ty(t1) && is_closed_llvm_int_or_vec_ty(t2)
                    })
            })
        })
    {
        return true;
    }
    if let Some(rest) = callee.strip_prefix("@llvm.vector.reduce.") {
        return rest.split_once('.').is_some_and(|(op, vty)| {
            ALLOWED_LLVM_VECTOR_REDUCE_OPS.contains(&op) && is_closed_llvm_vec_int_ty(vty)
        });
    }
    false
}

/// Closed allowlist of pure non-control-flow LLVM SSA/memory opcodes permitted inside a
/// `LoopFreeBothSides` function body (`R43-P2-1`). Any unrecognized opcode fails closed!
const ALLOWED_PURE_NON_CONTROL_FLOW_LLVM_OPCODES: &[&str] = &[
    "add",
    "sub",
    "mul",
    "udiv",
    "sdiv",
    "urem",
    "srem",
    "shl",
    "lshr",
    "ashr",
    "and",
    "or",
    "xor",
    "icmp",
    "fcmp",
    "select",
    "phi",
    "getelementptr",
    "load",
    "store",
    "alloca",
    "trunc",
    "zext",
    "sext",
    "bitcast",
    "ptrtoint",
    "inttoptr",
    "extractelement",
    "insertelement",
    "shufflevector",
    "extractvalue",
    "insertvalue",
    "freeze",
    "fence",
    "fadd",
    "fsub",
    "fmul",
    "fdiv",
    "frem",
    "fneg",
    "uitofp",
    "sitofp",
    "fptoui",
    "fptosi",
    "fptrunc",
    "fpext",
    "atomicrmw",
    "cmpxchg",
];

/// Strips an optional `%<ssa_id> = ` LHS assignment from a trimmed LLVM IR instruction,
/// returning `Some((had_lhs, rhs))` or `None` if malformed.
fn strip_llvm_optional_lhs(stmt: &str) -> Option<(bool, &str)> {
    let trimmed = stmt.trim();
    if trimmed.is_empty() {
        return None;
    }
    if !trimmed.starts_with('%') {
        return Some((false, trimmed));
    }
    let bytes = trimmed.as_bytes();
    let mut pos = 1usize;
    if pos < bytes.len() && bytes[pos] == b'"' {
        pos += 1;
        while pos < bytes.len() && bytes[pos] != b'"' {
            pos += 1;
        }
        if pos >= bytes.len() {
            return None;
        }
        pos += 1;
    } else {
        let id_start = pos;
        while pos < bytes.len()
            && (bytes[pos].is_ascii_alphanumeric()
                || matches!(bytes[pos], b'_' | b'.' | b'$' | b'-'))
        {
            pos += 1;
        }
        if pos == id_start {
            return None;
        }
    }
    while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
        pos += 1;
    }
    if pos >= bytes.len() || bytes[pos] != b'=' {
        return None;
    }
    pos += 1;
    let rhs = trimmed[pos..].trim_start();
    if rhs.is_empty() {
        return None;
    }
    Some((true, rhs))
}

/// Validates that the operand tail of an LLVM `call` instruction (everything after `[tail|musttail|notail] call `)
/// invokes ONLY a direct allowlisted pure LLVM intrinsic (`@llvm.<allowed>(...)`), rejecting
/// ALL user helper calls `@helper(...)`, ALL indirect calls `%fp(...)`, ALL inline `asm`, and
/// ALL constant-expression callees (`R42-P1-B`).
fn llvm_call_tail_is_allowed_pure_intrinsic(after_call: &str) -> bool {
    let bytes = after_call.as_bytes();
    let mut i = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut angle = 0usize;
    let mut in_quotes = false;
    let mut found_allowed_callee = false;

    while i < bytes.len() {
        let b = bytes[i];
        if in_quotes {
            if b == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_quotes = true;
            i += 1;
            continue;
        }
        if paren > 0 || bracket > 0 || brace > 0 || angle > 0 {
            match b {
                b'(' => paren += 1,
                b')' => {
                    let Some(next) = paren.checked_sub(1) else {
                        return false;
                    };
                    paren = next;
                }
                b'[' => bracket += 1,
                b']' => {
                    let Some(next) = bracket.checked_sub(1) else {
                        return false;
                    };
                    bracket = next;
                }
                b'{' => brace += 1,
                b'}' => {
                    let Some(next) = brace.checked_sub(1) else {
                        return false;
                    };
                    brace = next;
                }
                b'<' => angle += 1,
                b'>' => {
                    let Some(next) = angle.checked_sub(1) else {
                        return false;
                    };
                    angle = next;
                }
                _ => {}
            }
            i += 1;
            continue;
        }

        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        match b {
            b'(' => {
                paren += 1;
                i += 1;
                continue;
            }
            b'[' => {
                bracket += 1;
                i += 1;
                continue;
            }
            b'{' => {
                brace += 1;
                i += 1;
                continue;
            }
            b'<' => {
                angle += 1;
                i += 1;
                continue;
            }
            b')' | b']' | b'}' | b'>' => return false,
            _ => {}
        }

        if !found_allowed_callee {
            if b == b'%' {
                // Indirect call `%fp(...)` or named aggregate return type — fail closed!
                return false;
            }
            if b == b'@' {
                let start = i;
                i += 1;
                if i < bytes.len() && bytes[i] == b'"' {
                    return false;
                }
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric()
                        || matches!(bytes[i], b'_' | b'.' | b'$' | b'-'))
                {
                    i += 1;
                }
                let callee = &after_call[start..i];
                let mut look = i;
                while look < bytes.len() && bytes[look].is_ascii_whitespace() {
                    look += 1;
                }
                if look >= bytes.len() || bytes[look] != b'(' {
                    return false;
                }
                if !is_allowed_pure_llvm_intrinsic(callee) {
                    return false;
                }
                found_allowed_callee = true;
                i = look;
                continue;
            }
            if b.is_ascii_alphabetic() || b == b'_' {
                let start = i;
                while i < bytes.len()
                    && (bytes[i].is_ascii_alphanumeric() || matches!(bytes[i], b'_' | b'.' | b'-'))
                {
                    i += 1;
                }
                let word = &after_call[start..i];
                if matches!(
                    word,
                    "asm"
                        | "inttoptr"
                        | "bitcast"
                        | "ptrtoint"
                        | "select"
                        | "getelementptr"
                        | "null"
                        | "undef"
                        | "poison"
                ) {
                    return false;
                }
                continue;
            }
        }
        i += 1;
    }

    found_allowed_callee
        && !in_quotes
        && paren == 0
        && bracket == 0
        && brace == 0
        && angle == 0
}

fn extract_llvm_label_targets_quote_aware(stripped_line: &str) -> Result<Vec<String>, ()> {
    let mut targets = Vec::new();
    let bytes = stripped_line.as_bytes();
    let mut in_quotes = false;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            in_quotes = !in_quotes;
            i += 1;
            continue;
        }
        if !in_quotes && i + 5 <= bytes.len() && &bytes[i..i + 5] == b"label" {
            let left_ok = i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let end = i + 5;
            if left_ok && end < bytes.len() && bytes[end].is_ascii_whitespace() {
                let mut pos = end;
                while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                    pos += 1;
                }
                if pos >= bytes.len() || bytes[pos] != b'%' {
                    return Err(());
                }
                pos += 1;
                if pos < bytes.len() && bytes[pos] == b'"' {
                    let q_start = pos;
                    pos += 1;
                    while pos < bytes.len() && bytes[pos] != b'"' {
                        pos += 1;
                    }
                    if pos >= bytes.len() {
                        return Err(());
                    }
                    pos += 1;
                    targets.push(normalize_llvm_bb_label(&stripped_line[q_start..pos]));
                } else {
                    let id_start = pos;
                    while pos < bytes.len()
                        && (bytes[pos].is_ascii_alphanumeric()
                            || matches!(bytes[pos], b'_' | b'.' | b'$' | b'-'))
                    {
                        pos += 1;
                    }
                    if pos == id_start {
                        return Err(());
                    }
                    targets.push(stripped_line[id_start..pos].to_string());
                }
                i = pos;
                continue;
            }
        }
        i += 1;
    }
    if in_quotes {
        return Err(());
    }
    Ok(targets)
}

fn find_matching_brackets_outside_quotes(s: &str) -> Option<(usize, usize)> {
    let mut in_quotes = false;
    let mut depth = 0usize;
    let mut open_idx = None;
    for (idx, ch) in s.char_indices() {
        match ch {
            '"' => in_quotes = !in_quotes,
            '[' if !in_quotes => {
                if depth == 0 {
                    open_idx = Some(idx);
                }
                depth += 1;
            }
            ']' if !in_quotes => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return open_idx.map(|o| (o, idx));
                }
            }
            _ => {}
        }
    }
    None
}

fn count_commas_outside_quotes(s: &str) -> usize {
    let mut in_quotes = false;
    let mut count = 0usize;
    for ch in s.chars() {
        match ch {
            '"' => in_quotes = !in_quotes,
            ',' if !in_quotes => count += 1,
            _ => {}
        }
    }
    count
}

fn update_bracket_depth_outside_quotes(
    line: &str,
    depth: &mut usize,
    saw_open: &mut bool,
) -> Result<(), ()> {
    let mut in_quotes = false;
    for ch in line.chars() {
        match ch {
            '"' => in_quotes = !in_quotes,
            '[' if !in_quotes => {
                *saw_open = true;
                *depth += 1;
            }
            ']' if !in_quotes => {
                *depth = depth.checked_sub(1).ok_or(())?;
            }
            _ => {}
        }
    }
    if in_quotes {
        return Err(());
    }
    Ok(())
}

/// Scans the operand tail of a non-switch physical LLVM IR instruction line (after the leading
/// optional `%lhs = ` and opcode token) outside `"..."` quotes, returning `true` (fail-closed)
/// if a second SSA assignment (`=`) or an embedded terminator/control-flow/resultless instruction
/// keyword (`ret`, `br`, `switch`, `unreachable`, `resume`, `invoke`, `indirectbr`, `callbr`,
/// `catchswitch`, `catchret`, `cleanupret`, `call`, `store`, `fence`) appears later on the same
/// physical line (`R44-P2-1`, `R45-P2-1`).
fn llvm_rhs_tail_has_second_instruction_outside_quotes(rhs_tail: &str) -> bool {
    const EMBEDDED_KEYWORDS: &[&str] = &[
        "ret",
        "br",
        "switch",
        "unreachable",
        "resume",
        "invoke",
        "indirectbr",
        "callbr",
        "catchswitch",
        "catchret",
        "cleanupret",
        "call",
        "store",
        "fence",
    ];
    let bytes = rhs_tail.as_bytes();
    let mut in_quotes = false;
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if in_quotes {
            if b == b'\\' && i + 1 < bytes.len() && matches!(bytes[i + 1], b'\\' | b'"') {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_quotes = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_quotes = true;
            i += 1;
            continue;
        }
        if b == b'=' {
            return true;
        }
        if b.is_ascii_alphabetic() {
            let left_ok = i == 0
                || !(bytes[i - 1].is_ascii_alphanumeric()
                    || matches!(bytes[i - 1], b'_' | b'%' | b'@' | b'!' | b'.' | b'-' | b'$'));
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric()
                    || matches!(bytes[i], b'_' | b'.' | b'-' | b'$'))
            {
                i += 1;
            }
            if left_ok {
                let word = &rhs_tail[start..i];
                if EMBEDDED_KEYWORDS.contains(&word) {
                    return true;
                }
            }
            continue;
        }
        i += 1;
    }
    in_quotes
}

/// Deterministic LLVM IR CFG cycle/back-edge & interprocedural call checker for `@<fn_name>`
/// operating strictly on pinned LLVM 21 `opt -S` canonical printer output (one instruction per
/// physical line except multi-line `switch` tables; `R41-P1-3`, `R42-P1-B`, `R44-P2-1`).
///
/// Parses basic block labels (quote-aware `;` comment stripping), multi-line `switch` tables,
/// explicit block terminators (`ret`, `br`, `switch`, `unreachable`, `resume`), and `call`
/// instructions inside `define ... @<fn_name>(...)`, then runs 3-color DFS cycle detection.
/// Returns `Ok(false)` (fail-closed) on ANY:
/// - CFG cycle or self-loop,
/// - residual non-intrinsic `call` / `tail call` / `musttail call` / `notail call` (only a closed
///   allowlist of pure, total, non-looping LLVM scalar/vector intrinsics is permitted!),
/// - indirect call (`call ... %fp(...)`), inline `asm`, `invoke`, `indirectbr`, `callbr`,
///   `blockaddress`, `catchswitch`, `catchret`, `cleanupret`,
/// - multi-instruction physical lines (a second `=` assignment or embedded terminator/call
///   keyword outside quotes on a single physical line),
/// - missing/malformed basic block terminator, trailing instructions after a terminator,
///   duplicate block label, unclosed quote/switch table, or unresolved branch target.
fn llvm_ir_function_is_loop_free(ir: &str, fn_name: &str) -> Result<bool, RefinementError> {
    let (_header, body_lines) = extract_llvm_fn_header_and_body(ir, fn_name, "E_LOWER_FAILED")?;

    // Assemble quote-aware stripped logical lines (joining multi-line `switch ... [ ... ]` tables).
    let mut logical_items: Vec<String> = Vec::new();
    let mut pending_switch: Option<(String, usize, bool)> = None;
    for raw_line in &body_lines {
        let Ok(uncommented) = strip_llvm_line_comment_quote_aware(raw_line) else {
            return Ok(false);
        };
        let stripped = uncommented.trim();
        if stripped.is_empty() {
            continue;
        }
        if let Some((mut acc, mut depth, mut saw_open)) = pending_switch.take() {
            if parse_llvm_block_label_def(stripped).is_some() {
                return Ok(false);
            }
            acc.push(' ');
            acc.push_str(stripped);
            if update_bracket_depth_outside_quotes(stripped, &mut depth, &mut saw_open).is_err() {
                return Ok(false);
            }
            if saw_open && depth == 0 {
                logical_items.push(acc);
            } else {
                pending_switch = Some((acc, depth, saw_open));
            }
            continue;
        }
        if stripped.starts_with("switch")
            && stripped.as_bytes().get(6).is_some_and(u8::is_ascii_whitespace)
        {
            let mut depth = 0usize;
            let mut saw_open = false;
            if update_bracket_depth_outside_quotes(stripped, &mut depth, &mut saw_open).is_err() {
                return Ok(false);
            }
            if saw_open && depth == 0 {
                logical_items.push(stripped.to_string());
            } else {
                pending_switch = Some((stripped.to_string(), depth, saw_open));
            }
            continue;
        }
        logical_items.push(stripped.to_string());
    }
    if pending_switch.is_some() {
        // Unterminated `switch [ ...` block -> fail closed!
        return Ok(false);
    }

    struct CfgBlock {
        edges: Vec<String>,
        terminated: bool,
    }

    let mut blocks: BTreeMap<String, CfgBlock> = BTreeMap::new();
    let mut block_order: Vec<String> = Vec::new();
    let mut current_block: Option<String> = None;

    for item in &logical_items {
        if let Some(label) = parse_llvm_block_label_def(item) {
            // Prior block MUST have ended with an explicit recognized terminator!
            if let Some(prev_label) = &current_block {
                if !blocks.get(prev_label).is_some_and(|b| b.terminated) {
                    return Ok(false);
                }
            }
            // Duplicate basic block labels in the same function are invalid -> fail closed!
            if blocks.contains_key(&label) {
                return Ok(false);
            }
            blocks.insert(
                label.clone(),
                CfgBlock {
                    edges: Vec::new(),
                    terminated: false,
                },
            );
            block_order.push(label.clone());
            current_block = Some(label);
            continue;
        }

        let cur_label = match &current_block {
            Some(l) => l.clone(),
            None => {
                let implicit = "__entry__".to_string();
                blocks.insert(
                    implicit.clone(),
                    CfgBlock {
                        edges: Vec::new(),
                        terminated: false,
                    },
                );
                block_order.push(implicit.clone());
                current_block = Some(implicit.clone());
                implicit
            }
        };

        // Instructions after a terminator inside the same basic block are invalid -> fail closed!
        if blocks.get(&cur_label).is_some_and(|b| b.terminated) {
            return Ok(false);
        }

        if line_has_llvm_word_outside_quotes(item, "blockaddress") {
            return Ok(false);
        }

        let Some((had_lhs, rhs)) = strip_llvm_optional_lhs(item) else {
            return Ok(false);
        };
        let mut ws = rhs.split_whitespace();
        let Some(op1) = ws.next() else {
            return Ok(false);
        };
        let op2 = ws.next();

        // R44-P2-1: Enforce canonical `opt -S` one-instruction-per-physical-line invariant for
        // every non-switch instruction (reject any second `=` SSA assignment or embedded
        // terminator/control-flow/call keyword outside quotes later on the same physical line).
        if op1 != "switch" {
            let rhs_tail = if matches!(op1, "tail" | "musttail" | "notail") && op2 == Some("call")
            {
                let after_mod = rhs[op1.len()..].trim_start();
                after_mod.strip_prefix("call").unwrap_or("")
            } else {
                &rhs[op1.len()..]
            };
            if llvm_rhs_tail_has_second_instruction_outside_quotes(rhs_tail) {
                return Ok(false);
            }
        }

        match (had_lhs, op1, op2) {
            (false, "ret", Some(ty_tok)) => {
                let rest_after_ret = rhs["ret".len()..].trim();
                let valid_ret = if ty_tok == "void" || ty_tok == "void," {
                    let after_void = rest_after_ret["void".len()..].trim();
                    after_void.is_empty() || after_void.starts_with(", !")
                } else {
                    // `ret <ty> <val>` requires at least a second token after `<ty>`
                    ws.next().is_some()
                };
                if !valid_ret {
                    return Ok(false);
                }
                if let Some(b) = blocks.get_mut(&cur_label) {
                    b.terminated = true;
                }
            }
            (false, "ret", None) => {
                return Ok(false);
            }
            (false, "unreachable", _) => {
                let rest_after = rhs["unreachable".len()..].trim();
                if !(rest_after.is_empty() || rest_after.starts_with(", !")) {
                    return Ok(false);
                }
                if let Some(b) = blocks.get_mut(&cur_label) {
                    b.terminated = true;
                }
            }
            (false, "resume", Some(_)) => {
                // `resume <ty> <val>` requires at least `<ty>` and `<val>`
                if ws.next().is_none() {
                    return Ok(false);
                }
                if let Some(b) = blocks.get_mut(&cur_label) {
                    b.terminated = true;
                }
            }
            (false, "resume", None) => {
                return Ok(false);
            }
            (true, "ret" | "br" | "switch" | "unreachable" | "resume", _) => {
                // Terminators cannot carry an SSA `%x =` assignment -> fail closed!
                return Ok(false);
            }
            (false, "br", _) => {
                let rest = rhs["br".len()..].trim_start();
                let Ok(targets) = extract_llvm_label_targets_quote_aware(rest) else {
                    return Ok(false);
                };
                let valid_br = if rest.starts_with("label")
                    && rest.as_bytes().get(5).is_some_and(u8::is_ascii_whitespace)
                {
                    targets.len() == 1
                } else if rest.starts_with("i1")
                    && rest.as_bytes().get(2).is_some_and(u8::is_ascii_whitespace)
                {
                    targets.len() == 2
                } else {
                    false
                };
                if !valid_br {
                    return Ok(false);
                }
                if let Some(b) = blocks.get_mut(&cur_label) {
                    b.edges.extend(targets);
                    b.terminated = true;
                }
            }
            (false, "switch", _) => {
                let Some((lbracket, rbracket)) = find_matching_brackets_outside_quotes(rhs) else {
                    return Ok(false);
                };
                let after_switch = rhs[rbracket + 1..].trim();
                if !(after_switch.is_empty() || after_switch.starts_with(", !"))
                    || llvm_rhs_tail_has_second_instruction_outside_quotes(after_switch)
                {
                    return Ok(false);
                }
                let head = &rhs["switch".len()..lbracket];
                let table = &rhs[lbracket + 1..rbracket];
                let Ok(default_targets) = extract_llvm_label_targets_quote_aware(head) else {
                    return Ok(false);
                };
                if default_targets.len() != 1 {
                    return Ok(false);
                }
                let Ok(case_targets) = extract_llvm_label_targets_quote_aware(table) else {
                    return Ok(false);
                };
                if !table.trim().is_empty()
                    && (case_targets.is_empty()
                        || count_commas_outside_quotes(table) != case_targets.len())
                {
                    return Ok(false);
                }
                if let Some(b) = blocks.get_mut(&cur_label) {
                    b.edges.extend(default_targets);
                    b.edges.extend(case_targets);
                    b.terminated = true;
                }
            }
            (_, "indirectbr" | "callbr" | "invoke" | "catchswitch" | "catchret" | "cleanupret", _) => {
                return Ok(false);
            }
            (_, "call", _) => {
                let after_call = rhs["call".len()..].trim_start();
                if !llvm_call_tail_is_allowed_pure_intrinsic(after_call) {
                    return Ok(false);
                }
            }
            (_, "tail" | "musttail" | "notail", Some("call")) => {
                let after_mod = rhs[op1.len()..].trim_start();
                let Some(after_call) = after_mod.strip_prefix("call") else {
                    return Ok(false);
                };
                if !llvm_call_tail_is_allowed_pure_intrinsic(after_call.trim_start()) {
                    return Ok(false);
                }
            }
            (_, "tail" | "musttail" | "notail", _) => {
                return Ok(false);
            }
            (true, "store" | "fence", _) => {
                return Ok(false);
            }
            (_, opcode, _) => {
                if !ALLOWED_PURE_NON_CONTROL_FLOW_LLVM_OPCODES.contains(&opcode) {
                    return Ok(false);
                }
            }
        }
    }

    if block_order.is_empty() {
        return Ok(false);
    }

    // Every basic block MUST end with a recognized explicit terminator and every target MUST exist.
    for node in &block_order {
        let Some(block) = blocks.get(node) else {
            return Ok(false);
        };
        if !block.terminated {
            return Ok(false);
        }
        for target in &block.edges {
            if !blocks.contains_key(target) {
                return Ok(false);
            }
        }
    }

    // Standard 3-color DFS cycle detection: 0 = White, 1 = Gray, 2 = Black.
    let mut color: BTreeMap<&str, u8> = BTreeMap::new();
    fn dfs<'a>(
        node: &'a str,
        blocks: &'a BTreeMap<String, CfgBlock>,
        color: &mut BTreeMap<&'a str, u8>,
    ) -> bool {
        color.insert(node, 1);
        if let Some(block) = blocks.get(node) {
            for next in &block.edges {
                match color.get(next.as_str()).copied().unwrap_or(0) {
                    1 => return false, // Back-edge or self-loop!
                    0 if !dfs(next.as_str(), blocks, color) => return false,
                    _ => {}
                }
            }
        }
        color.insert(node, 2);
        true
    }

    for node in &block_order {
        if color.get(node.as_str()).copied().unwrap_or(0) == 0
            && !dfs(node.as_str(), &blocks, &mut color)
        {
            return Ok(false);
        }
    }
    Ok(true)
}

fn validate_fn_name(fn_name: &str, err_code: &str) -> Result<(), RefinementError> {
    if fn_name.trim().is_empty() || fn_name.contains('\0') {
        return Err(RefinementError::new(
            err_code,
            format!("invalid entry function name `{fn_name}` (must be non-empty and NUL-free)"),
        ));
    }
    Ok(())
}

fn is_pinned_fixed_out_mem_semantics(semantics_blake3: &str) -> bool {
    [
        ANCHORED_SOURCE_CLOSURE,
        ANCHORED_AVX2_SOURCE_CLOSURE,
        ANCHORED_AVX512_SOURCE_CLOSURE,
    ]
    .into_iter()
    .flatten()
    .any(|pin| semantics_blake3 == pin)
}

fn decode_hex_bytes(hex: &str) -> Result<Vec<u8>, String> {
    if !hex.len().is_multiple_of(2) {
        return Err(format!("odd hex length ({})", hex.len()));
    }
    let mut out = Vec::with_capacity(hex.len() / 2);
    let bytes = hex.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let hi = (bytes[i] as char)
            .to_digit(16)
            .ok_or_else(|| format!("invalid hex byte at offset {i}"))?;
        let lo = (bytes[i + 1] as char)
            .to_digit(16)
            .ok_or_else(|| format!("invalid hex byte at offset {}", i + 1))?;
        out.push(((hi << 4) | lo) as u8);
        i += 2;
    }
    Ok(out)
}

fn validate_native_contract_digest(val: &str, field_name: &str) -> Result<(), RefinementError> {
    validate_non_placeholder_digest(val, field_name).map_err(|e| {
        RefinementError::new(
            E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
            format!("invalid native PCC contract digest `{field_name}`: {}", e.message),
        )
    })
}

/// Verified reference LLVM definedness bounds over the admitted native PCC call domain
/// (`R43-P1-4`).
///
/// Guarantees that `ref_src` uses ONLY total `NobleMemSem` constructs (zero `f64`/`fptosi`,
/// zero `sdiv`/`srem`, zero unprovable dynamic buffer accesses) and that every
/// `getelementptr inbounds` + load/store stays strictly within `[rdi, rdi + rdx_len)` and
/// `[rsi, rsi + out_bytes)` with zero signed/unsigned 64-bit scaling overflow whenever
/// `ref_required_in_bytes <= rdx_len <= ref_max_n` and `out_bytes >= ref_required_out_bytes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefDefinednessBounds {
    pub ref_required_in_bytes: u64,
    pub ref_required_out_bytes: u64,
    pub ref_max_n: u64,
}

/// Proves reference LLVM definedness over the admitted native PCC call domain (`R43-P1-4`):
/// - Parses `ref_src` through total `parse_pcc_mem_ssa_function` (failing closed with
///   `E_CALL_REF_DEFINEDNESS_UNPROVED` on `f64`, `fptosi`, `sdiv`, `srem`, pointer casts,
///   unsupported calls, or unprovable dynamic indices).
/// - Verifies exact 3-argument parameter kinds `[BufU8|BufWord64, BufWord64|BufU8, I64]` matching
///   `expected_binding`'s committed `rdi_align_bytes` / `rsi_align_bytes`.
/// - Exhaustively inspects every `PccMemParam` and `PccMemAccessSummary` (`PccMemAccessOrigin` &
///   `PccMemLoopBound` with ZERO wildcards) to derive exact non-overflowing
///   `(ref_required_in_bytes, ref_required_out_bytes, ref_max_n)` strictly `< 2^62`.
pub fn verify_and_derive_ref_definedness_bounds(
    ref_src: &str,
    fn_name: &str,
    expected_binding: &NativePccContractBinding,
) -> Result<RefDefinednessBounds, RefinementError> {
    let ref_pcc_fn = parse_pcc_mem_ssa_function(ref_src, fn_name).map_err(|e| {
        RefinementError::new(
            E_CALL_REF_DEFINEDNESS_UNPROVED,
            format!(
                "reference `{fn_name}` failed total NobleMemSem definedness parse (rejects f64/fptosi/sdiv/srem/unprovable accesses): {}",
                e.message
            ),
        )
        .with_details(json!({
            "fn_name": fn_name,
            "verified": false,
            "call_admitted": false,
            "store_modified": false,
        }))
    })?;

    if ref_pcc_fn.params.len() != 3 {
        return Err(RefinementError::new(
            E_CALL_REF_DEFINEDNESS_UNPROVED,
            format!(
                "reference `{fn_name}` has {} parameters (expected exact 3-arg `(buf/buf.u8, buf/buf.u8, i64)`)",
                ref_pcc_fn.params.len()
            ),
        ));
    }

    let rdi_stride: u64 = match ref_pcc_fn.params[0].kind {
        PccMemParamKind::BufU8 => 1,
        PccMemParamKind::BufWord64 => 8,
        PccMemParamKind::I64 => {
            return Err(RefinementError::new(
                E_CALL_REF_DEFINEDNESS_UNPROVED,
                format!("reference `{fn_name}` param 0 is scalar `i64` (expected buffer in rdi)"),
            ));
        }
    };
    let rsi_stride: u64 = match ref_pcc_fn.params[1].kind {
        PccMemParamKind::BufU8 => 1,
        PccMemParamKind::BufWord64 => 8,
        PccMemParamKind::I64 => {
            return Err(RefinementError::new(
                E_CALL_REF_DEFINEDNESS_UNPROVED,
                format!("reference `{fn_name}` param 1 is scalar `i64` (expected buffer in rsi)"),
            ));
        }
    };
    match ref_pcc_fn.params[2].kind {
        PccMemParamKind::I64 => {}
        other => {
            return Err(RefinementError::new(
                E_CALL_REF_DEFINEDNESS_UNPROVED,
                format!("reference `{fn_name}` param 2 has kind `{other:?}` (expected `i64` in rdx)"),
            ));
        }
    }

    if rdi_stride != expected_binding.rdi_align_bytes()
        || rsi_stride != expected_binding.rsi_align_bytes()
    {
        return Err(RefinementError::new(
            E_CALL_REF_DEFINEDNESS_UNPROVED,
            format!(
                "reference `{fn_name}` buffer parameter strides (rdi={rdi_stride}, rsi={rsi_stride}) disagree with native PCC binding alignments (rdi={}, rsi={})",
                expected_binding.rdi_align_bytes(),
                expected_binding.rsi_align_bytes()
            ),
        ));
    }

    for param in &ref_pcc_fn.params {
        let PccMemParam {
            id: _,
            name,
            kind: _,
            read: _,
            written: _,
            max_const_elem_idx: _,
            has_dynamic_idx: _,
            max_const_slice_base_elems: _,
            const_idx_overflow,
        } = param;
        if *const_idx_overflow {
            return Err(RefinementError::new(
                E_CALL_REF_DEFINEDNESS_UNPROVED,
                format!(
                    "reference `{fn_name}` buffer parameter `{name}` has constant index/slice offset overflow"
                ),
            ));
        }
    }

    let mut ref_required_in_bytes: u64 = 0;
    let mut ref_required_out_bytes: u64 = 0;
    let mut uses_rdx_input_loop = false;

    for access in &ref_pcc_fn.accesses {
        let PccMemAccessSummary {
            buf_param_id,
            is_write,
            elem_stride,
            origin,
        } = access;

        match *buf_param_id {
            0 => {
                if *is_write {
                    return Err(RefinementError::new(
                        E_CALL_REF_DEFINEDNESS_UNPROVED,
                        format!(
                            "reference `{fn_name}` writes to read-only input buffer param 0 (rdi)"
                        ),
                    ));
                }
                if *elem_stride != rdi_stride {
                    return Err(RefinementError::new(
                        E_CALL_REF_DEFINEDNESS_UNPROVED,
                        format!(
                            "reference `{fn_name}` param 0 access stride ({elem_stride}) disagrees with declared stride ({rdi_stride})"
                        ),
                    ));
                }
                match origin {
                    PccMemAccessOrigin::Const { elem_idx } => {
                        if (*elem_idx as i64) < 0 {
                            return Err(RefinementError::new(
                                E_CALL_REF_DEFINEDNESS_UNPROVED,
                                format!(
                                    "reference `{fn_name}` param 0 has negative constant element index ({})",
                                    *elem_idx as i64
                                ),
                            ));
                        }
                        let end_bytes_u128 =
                            (u128::from(*elem_idx) + 1u128) * u128::from(rdi_stride);
                        if end_bytes_u128 >= u128::from(UNBOUNDED_MAX_N_EXCLUSIVE) {
                            return Err(RefinementError::new(
                                E_CALL_REF_DEFINEDNESS_UNPROVED,
                                format!(
                                    "reference `{fn_name}` param 0 constant access end ({end_bytes_u128} bytes) >= UNBOUNDED_MAX_N_EXCLUSIVE ({UNBOUNDED_MAX_N_EXCLUSIVE}) — potential GEP inbounds overflow"
                                ),
                            ));
                        }
                        ref_required_in_bytes = ref_required_in_bytes.max(end_bytes_u128 as u64);
                    }
                    PccMemAccessOrigin::LoopIv {
                        bound,
                        offset_elems,
                    } => match bound {
                        PccMemLoopBound::Literal(k) => {
                            if (*k as i64) < 0 || (*offset_elems as i64) < 0 {
                                return Err(RefinementError::new(
                                    E_CALL_REF_DEFINEDNESS_UNPROVED,
                                    format!(
                                        "reference `{fn_name}` param 0 literal loop access has negative bound/offset (k={}, off={})",
                                        *k as i64, *offset_elems as i64
                                    ),
                                ));
                            }
                            if *k > 0 {
                                let end_elems_u128 = u128::from(*k) + u128::from(*offset_elems);
                                let end_bytes_u128 = end_elems_u128 * u128::from(rdi_stride);
                                if end_bytes_u128 >= u128::from(UNBOUNDED_MAX_N_EXCLUSIVE) {
                                    return Err(RefinementError::new(
                                        E_CALL_REF_DEFINEDNESS_UNPROVED,
                                        format!(
                                            "reference `{fn_name}` param 0 literal loop access end ({end_bytes_u128} bytes) >= UNBOUNDED_MAX_N_EXCLUSIVE ({UNBOUNDED_MAX_N_EXCLUSIVE})"
                                        ),
                                    ));
                                }
                                ref_required_in_bytes =
                                    ref_required_in_bytes.max(end_bytes_u128 as u64);
                            }
                        }
                        PccMemLoopBound::Param(pid) => {
                            if *pid != 2 || *offset_elems != 0 {
                                return Err(RefinementError::new(
                                    E_CALL_REF_DEFINEDNESS_UNPROVED,
                                    format!(
                                        "reference `{fn_name}` param 0 dynamic loop access requires bound=param[2] (%rdx) with offset_elems=0 (got pid={pid}, offset_elems={offset_elems})"
                                    ),
                                ));
                            }
                            // Call admission enforces byte range `[rdi, rdi + rdx_len)`. A loop
                            // `0..rdx_len` indexing 8-byte `BufWord64` elements would touch
                            // `8 * rdx_len > rdx_len` bytes -> FAIL CLOSED unless stride == 1!
                            if rdi_stride != 1 {
                                return Err(RefinementError::new(
                                    E_CALL_REF_DEFINEDNESS_UNPROVED,
                                    format!(
                                        "reference `{fn_name}` param 0 is BufWord64 (stride 8) indexed by %rdx loop IV, exceeding byte-length range [rdi, rdi + rdx_len)"
                                    ),
                                ));
                            }
                            uses_rdx_input_loop = true;
                        }
                    },
                    PccMemAccessOrigin::ScalarParam {
                        param_id: _,
                        offset_elems: _,
                    }
                    | PccMemAccessOrigin::LoopBoundParam {
                        param_id: _,
                        offset_elems: _,
                    }
                    | PccMemAccessOrigin::MonotoneLoopAcc {
                        bound: _,
                        offset_elems: _,
                    } => {
                        return Err(RefinementError::new(
                            E_CALL_REF_DEFINEDNESS_UNPROVED,
                            format!(
                                "reference `{fn_name}` param 0 uses unproved dynamic access origin `{origin:?}`"
                            ),
                        ));
                    }
                }
            }
            1 => {
                if *elem_stride != rsi_stride {
                    return Err(RefinementError::new(
                        E_CALL_REF_DEFINEDNESS_UNPROVED,
                        format!(
                            "reference `{fn_name}` param 1 access stride ({elem_stride}) disagrees with declared stride ({rsi_stride})"
                        ),
                    ));
                }
                match origin {
                    PccMemAccessOrigin::Const { elem_idx } => {
                        if (*elem_idx as i64) < 0 {
                            return Err(RefinementError::new(
                                E_CALL_REF_DEFINEDNESS_UNPROVED,
                                format!(
                                    "reference `{fn_name}` param 1 has negative constant element index ({})",
                                    *elem_idx as i64
                                ),
                            ));
                        }
                        let end_bytes_u128 =
                            (u128::from(*elem_idx) + 1u128) * u128::from(rsi_stride);
                        if end_bytes_u128 >= u128::from(UNBOUNDED_MAX_N_EXCLUSIVE) {
                            return Err(RefinementError::new(
                                E_CALL_REF_DEFINEDNESS_UNPROVED,
                                format!(
                                    "reference `{fn_name}` param 1 constant access end ({end_bytes_u128} bytes) >= UNBOUNDED_MAX_N_EXCLUSIVE ({UNBOUNDED_MAX_N_EXCLUSIVE})"
                                ),
                            ));
                        }
                        ref_required_out_bytes = ref_required_out_bytes.max(end_bytes_u128 as u64);
                    }
                    PccMemAccessOrigin::LoopIv {
                        bound: PccMemLoopBound::Literal(k),
                        offset_elems,
                    } => {
                        if (*k as i64) < 0 || (*offset_elems as i64) < 0 {
                            return Err(RefinementError::new(
                                E_CALL_REF_DEFINEDNESS_UNPROVED,
                                format!(
                                    "reference `{fn_name}` param 1 literal loop access has negative bound/offset (k={}, off={})",
                                    *k as i64, *offset_elems as i64
                                ),
                            ));
                        }
                        if *k > 0 {
                            let end_elems_u128 = u128::from(*k) + u128::from(*offset_elems);
                            let end_bytes_u128 = end_elems_u128 * u128::from(rsi_stride);
                            if end_bytes_u128 >= u128::from(UNBOUNDED_MAX_N_EXCLUSIVE) {
                                return Err(RefinementError::new(
                                    E_CALL_REF_DEFINEDNESS_UNPROVED,
                                    format!(
                                        "reference `{fn_name}` param 1 literal loop access end ({end_bytes_u128} bytes) >= UNBOUNDED_MAX_N_EXCLUSIVE ({UNBOUNDED_MAX_N_EXCLUSIVE})"
                                    ),
                                ));
                            }
                            ref_required_out_bytes =
                                ref_required_out_bytes.max(end_bytes_u128 as u64);
                        }
                    }
                    PccMemAccessOrigin::LoopIv {
                        bound: PccMemLoopBound::Param(_),
                        offset_elems: _,
                    }
                    | PccMemAccessOrigin::ScalarParam {
                        param_id: _,
                        offset_elems: _,
                    }
                    | PccMemAccessOrigin::LoopBoundParam {
                        param_id: _,
                        offset_elems: _,
                    }
                    | PccMemAccessOrigin::MonotoneLoopAcc {
                        bound: _,
                        offset_elems: _,
                    } => {
                        return Err(RefinementError::new(
                            E_CALL_REF_DEFINEDNESS_UNPROVED,
                            format!(
                                "reference `{fn_name}` param 1 (rsi output buffer) requires statically bounded accesses only (rejected `{origin:?}`)"
                            ),
                        ));
                    }
                }
            }
            other_id => {
                return Err(RefinementError::new(
                    E_CALL_REF_DEFINEDNESS_UNPROVED,
                    format!(
                        "reference `{fn_name}` accesses unexpected buffer param id {other_id}"
                    ),
                ));
            }
        }
    }

    if ref_required_out_bytes > expected_binding.required_out_bytes() {
        return Err(RefinementError::new(
            E_CALL_REF_DEFINEDNESS_UNPROVED,
            format!(
                "reference `{fn_name}` output footprint ({ref_required_out_bytes} bytes) exceeds native PCC binding required_out_bytes ({})",
                expected_binding.required_out_bytes()
            ),
        ));
    }

    let ref_max_n = if rdi_stride == 8 && uses_rdx_input_loop {
        expected_binding
            .native_max_admissible_len()
            .min((UNBOUNDED_MAX_N_EXCLUSIVE - 1) / 8)
    } else {
        expected_binding
            .native_max_admissible_len()
            .min(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN)
    };
    if ref_max_n == 0 || ref_required_in_bytes > ref_max_n {
        return Err(RefinementError::new(
            E_CALL_REF_DEFINEDNESS_UNPROVED,
            format!(
                "reference `{fn_name}` derived invalid definedness length domain [{ref_required_in_bytes}, {ref_max_n}]"
            ),
        ));
    }

    Ok(RefDefinednessBounds {
        ref_required_in_bytes,
        ref_required_out_bytes,
        ref_max_n,
    })
}

/// Closed call-admission contract enum committed exhaustively into every [`RefinementRecord`]
/// and `record_blake3` -> `store_blake3` (`R39-P1-1`).
///
/// Makes invalid states unrepresentable at compile time:
/// - [`RefinementCallAdmissionContract::RefinementOnly`] is produced by Alive2 LLVM-IR refinement
///   registration whenever NO authenticated native PCC receipt is supplied — NEVER fabricating
///   `4096` stack bytes or guessing contract shape from `fn_name`. `resolve_and_check_call`
///   ALWAYS fails closed on `RefinementOnly` with `E_CALL_NOT_NATIVE_PCC_ADMISSIBLE`.
/// - [`RefinementCallAdmissionContract::NativePccFixedOut`] carries an authenticated native
///   machine-code PCC fixed-output-footprint contract derived directly from a verified
///   `VerifyMemPccReceipt` (`Unbounded | Avx2Unbounded | Avx512Unbounded`), rejecting dynamic
///   `rcx`/`maxOff` RESP proof modes with `E_CALL_CONTRACT_MODE_UNSUPPORTED`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum RefinementCallAdmissionContract {
    /// Alive2 LLVM-IR refinement record carrying NO native machine-code PCC call contract.
    /// `resolve_and_check_call` ALWAYS fails closed with `E_CALL_NOT_NATIVE_PCC_ADMISSIBLE`.
    RefinementOnly,
    /// Native machine-code PCC fixed-output-footprint contract authenticated from a verified
    /// `VerifyMemPccReceipt` (`ProofMode::Unbounded | Avx2Unbounded | Avx512Unbounded`) AND a
    /// hash-pinned `PinnedMemProofManifest` (`R40-P1-1`, `R40-P1-2`, `R40-P1-3`, `R41-P1-1`,
    /// `R41-P1-4`, `R41-P1-5`, `R43-P1-4`).
    NativePccFixedOut {
        code_blake3: Box<str>,
        stmt_blake3: Box<str>,
        semantics_blake3: Box<str>,
        export_blake3: Box<str>,
        certified_impl_entry_hash: Box<str>,
        certified_raw_ssa_blake3: Box<str>,
        native_max_admissible_len: u64,
        required_out_bytes: u64,
        required_stack_bytes: u64,
        rdi_align_bytes: u64,
        rsi_align_bytes: u64,
        ref_required_in_bytes: u64,
        ref_required_out_bytes: u64,
        ref_max_n: u64,
        independent_kernel_verified: bool,
    },
}

impl RefinementCallAdmissionContract {
    /// Returns `true` ONLY for a `NativePccFixedOut` contract with
    /// `independent_kernel_verified == true`, valid `native_max_admissible_len`, valid
    /// `ref_required_in_bytes`/`ref_required_out_bytes`/`ref_max_n`, valid power-of-two
    /// alignments, and non-placeholder 64-hex pinned digests.
    pub fn is_native_pcc_call_admissible(&self) -> bool {
        match self {
            RefinementCallAdmissionContract::RefinementOnly => false,
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3,
                stmt_blake3,
                semantics_blake3,
                export_blake3,
                certified_impl_entry_hash,
                certified_raw_ssa_blake3,
                native_max_admissible_len,
                required_out_bytes,
                required_stack_bytes: _,
                rdi_align_bytes,
                rsi_align_bytes,
                ref_required_in_bytes,
                ref_required_out_bytes,
                ref_max_n,
                independent_kernel_verified,
            } => {
                *independent_kernel_verified
                    && *native_max_admissible_len <= DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN
                    && *ref_required_out_bytes <= *required_out_bytes
                    && *ref_max_n > 0
                    && *ref_max_n <= *native_max_admissible_len
                    && *ref_required_in_bytes <= *ref_max_n
                    && rdi_align_bytes.is_power_of_two()
                    && rsi_align_bytes.is_power_of_two()
                    && validate_non_placeholder_digest(code_blake3, "code_blake3").is_ok()
                    && validate_non_placeholder_digest(stmt_blake3, "stmt_blake3").is_ok()
                    && validate_non_placeholder_digest(semantics_blake3, "semantics_blake3").is_ok()
                    && validate_non_placeholder_digest(export_blake3, "export_blake3").is_ok()
                    && validate_non_placeholder_digest(
                        certified_impl_entry_hash,
                        "certified_impl_entry_hash",
                    )
                    .is_ok()
                    && validate_non_placeholder_digest(
                        certified_raw_ssa_blake3,
                        "certified_raw_ssa_blake3",
                    )
                    .is_ok()
                    && is_pinned_fixed_out_mem_semantics(semantics_blake3)
            }
        }
    }
}

/// Verifier-authenticated native PCC call-contract binding derived strictly from a verified
/// [`VerifyMemPccReceipt`], its matching `.nssa` source, AND a hash-pinned
/// [`PinnedMemProofManifest`] (`R39-P1-1`, `R40-P1-1`, `R40-P1-2`, `R40-P1-3`, `R41-P1-1`,
/// `R41-P1-4`, `R41-P1-5`).
///
/// Private fields prevent callers from fabricating a `NativePccFixedOut` binding without passing
/// through [`NativePccContractBinding::from_verified_mem_receipt`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativePccContractBinding {
    fn_name: String,
    certified_impl_entry_hash: String,
    certified_raw_ssa_blake3: String,
    proof_scope: ProofScope,
    requires_avx2_popcnt: bool,
    requires_avx512bw: bool,
    contract: RefinementCallAdmissionContract,
}

impl NativePccContractBinding {
    /// Authenticate a native fixed-output call-admission contract directly from a verified
    /// [`VerifyMemPccReceipt`], its exact `.nssa` source, AND an independent hash-pinned
    /// [`PinnedMemProofManifest`] (`R40-P1-1`, `R40-P1-2`, `R40-P1-3`):
    /// - Rejects `ProofMode::RespIndexAvx512` (dynamic `rcx`/`maxOff` output footprint) and
    ///   `ProofMode::Bounded` fail-closed with `E_CALL_CONTRACT_MODE_UNSUPPORTED`.
    /// - Looks up a matching entry in `pinned_mem_manifest` matching `(fn_name, proof_mode,
    ///   text_blake3, stmt_blake3, semantics_blake3, fuel)` + `ssa_source` -> else fails closed
    ///   with `E_CALL_NATIVE_PROOF_UNPINNED`.
    /// - Requires `entry.independent_kernel_verified == true` and `Some(pinned_export)` on the
    ///   pinned manifest entry -> else fails closed with `E_CALL_NATIVE_PROOF_UNPINNED`.
    /// - Requires `receipt.independent_kernel_recheck.export_blake3 == pinned_export` -> else
    ///   fails closed with `E_CALL_NATIVE_EXPORT_MISMATCH`.
    /// - Recomputes consumer-owned Lean `stmt_blake3` from `(expected_ssa_src, code_bytes,
    ///   proof_mode, fuel)` and requires `recomputed_stmt == entry.stmt_blake3 ==
    ///   receipt.stmt_blake3` -> else fails closed with `E_CALL_NATIVE_STMT_MISMATCH`.
    /// - Binds `certified_impl_entry_hash` (`compute_entry_bound_fn_hash(&canonical_nssa_source_hash(expected_ssa_src), fn_name)`)
    ///   and `native_max_admissible_len` (`<= 2^62 - 1`) directly into `NativePccFixedOut`.
    pub fn from_verified_mem_receipt(
        receipt: &VerifyMemPccReceipt,
        expected_ssa_src: &str,
        pinned_mem_manifest: &PinnedMemProofManifest,
    ) -> Result<Self, RefinementError> {
        let VerifyMemPccReceipt {
            status,
            verified,
            schema,
            proof_mode,
            proof_scope,
            max_admissible_len_str: _,
            error_code: _,
            error: _,
            fn_name,
            elf_path: _,
            text_section: _,
            text_file_offset: _,
            text_size_bytes,
            text_bytes_hex: _,
            verified_text_bytes_hex,
            text_blake3,
            ssa_blake3,
            semantics_blake3,
            proof_cache_key: _,
            assurance_tier: _,
            bounded_lengths,
            max_unroll,
            fuel,
            symbolic_step_bound: _,
            writable_buf_params: _,
            frame_condition_proved,
            requires_avx2_popcnt,
            requires_avx512bw,
            lean_version: _,
            lean_binary_sha256,
            libleanshared_sha256: _,
            libinit_shared_sha256: _,
            nix_store_anchored,
            source_closure_anchored,
            olean_manifest_pinned,
            olean_module_blake3: _,
            lean_ms: _,
            axioms,
            standard_axioms_count: _,
            consumer_native_axioms_count,
            library_native_axioms_count,
            total_axioms_count: _,
            audit_nonce: _,
            stmt_blake3,
            olean_cache_mode: _,
            independent_kernel_recheck,
            tcb_disclosure: _,
            trust_model,
        } = receipt;

        validate_fn_name(fn_name, E_CALL_NOT_NATIVE_PCC_ADMISSIBLE)?;

        let expected_semantics_pin = match proof_mode {
            ProofMode::Unbounded => ANCHORED_SOURCE_CLOSURE,
            ProofMode::Avx2Unbounded => ANCHORED_AVX2_SOURCE_CLOSURE,
            ProofMode::Avx512Unbounded => ANCHORED_AVX512_SOURCE_CLOSURE,
            ProofMode::RespIndexAvx512 => {
                return Err(RefinementError::new(
                    E_CALL_CONTRACT_MODE_UNSUPPORTED,
                    format!(
                        "native PCC receipt for `{fn_name}` uses proof_mode `resp-index-avx512` (dynamic rcx/maxOff output footprint `maxOff <<< 3` bytes) which cannot register as NativePccFixedOut"
                    ),
                )
                .with_details(json!({
                    "fn_name": fn_name,
                    "proof_mode": proof_mode,
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            ProofMode::Bounded => {
                return Err(RefinementError::new(
                    E_CALL_CONTRACT_MODE_UNSUPPORTED,
                    format!(
                        "native PCC receipt for `{fn_name}` uses proof_mode `bounded` which cannot register as unbounded NativePccFixedOut"
                    ),
                )
                .with_details(json!({
                    "fn_name": fn_name,
                    "proof_mode": proof_mode,
                    "verified": false,
                    "call_admitted": false,
                })));
            }
        };

        // R45-P2-2: Share the exact `pcc_report::verify_mem_receipt_isa_consistency` check so
        // contradictory `requires_avx2_popcnt` / `requires_avx512bw` disclosures fail closed with
        // `E_PCC_REPORT_ISA_MISMATCH` rather than being silently ORed with `proof_mode`.
        crate::pcc_report::verify_mem_receipt_isa_consistency(receipt)
            .map_err(|e| RefinementError::new(&e.code, &e.message))?;

        let native_max_admissible_len = match proof_scope {
            ProofScope::Unbounded { max_admissible_len }
                if *max_admissible_len <= DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN =>
            {
                *max_admissible_len
            }
            ProofScope::Unbounded { max_admissible_len } => {
                return Err(RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!(
                        "native PCC receipt for `{fn_name}` claims max_admissible_len ({max_admissible_len}) > DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN ({DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN})"
                    ),
                ));
            }
            ProofScope::Bounded { lengths: _ } | ProofScope::LoopFree => {
                return Err(RefinementError::new(
                    E_CALL_CONTRACT_MODE_UNSUPPORTED,
                    format!(
                        "native PCC receipt for `{fn_name}` must carry ProofScope::Unbounded for NativePccFixedOut"
                    ),
                ));
            }
        };
        if *max_unroll != 0 || !bounded_lengths.is_empty() {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "unbounded native PCC receipt for `{fn_name}` has contradictory bounded fields (max_unroll={max_unroll}, bounded_lengths={bounded_lengths:?})"
                ),
            ));
        }

        if !*verified || status != "verified" || !*frame_condition_proved {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` is not verified with frame condition (status=`{status}`, verified={verified}, frame_condition_proved={frame_condition_proved})"
                ),
            ));
        }
        if schema != PCC_MEM_PROOF_SCHEMA && schema != PCC_MEM_PROOF_SCHEMA_V3 {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!("unsupported native PCC receipt schema `{schema}` for `{fn_name}`"),
            ));
        }
        if *consumer_native_axioms_count != 0 || *library_native_axioms_count != 0 {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` reports non-zero native axioms (consumer={consumer_native_axioms_count}, library={library_native_axioms_count})"
                ),
            ));
        }
        for ax in axioms {
            if !matches!(ax.as_str(), "propext" | "Classical.choice" | "Quot.sound") {
                return Err(RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!("native PCC receipt for `{fn_name}` uses forbidden axiom `{ax}`"),
                ));
            }
        }
        if !*nix_store_anchored || !*source_closure_anchored || !*olean_manifest_pinned {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` is not fully pinned (nix_store_anchored={nix_store_anchored}, source_closure_anchored={source_closure_anchored}, olean_manifest_pinned={olean_manifest_pinned})"
                ),
            ));
        }
        if lean_binary_sha256 != PINNED_LEAN_435_BINARY_SHA256 {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` lean_binary_sha256 does not match pinned Lean 4.35"
                ),
            ));
        }
        validate_native_contract_digest(stmt_blake3, "stmt_blake3")?;
        validate_native_contract_digest(semantics_blake3, "semantics_blake3")?;
        validate_native_contract_digest(ssa_blake3, "ssa_blake3")?;
        validate_native_contract_digest(text_blake3, "text_blake3")?;
        validate_native_contract_digest(lean_binary_sha256, "lean_binary_sha256")?;

        if expected_semantics_pin != Some(semantics_blake3.as_str()) {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` semantics_blake3 `{semantics_blake3}` does not match pinned closure for {proof_mode:?}"
                ),
            ));
        }
        if trust_model != PCC_TRUST_MODEL_DUAL_KERNEL && trust_model != PCC_TRUST_MODEL_LEAN_ONLY {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` has non-pinned trust_model `{trust_model}`"
                ),
            ));
        }

        let code_bytes = decode_hex_bytes(verified_text_bytes_hex).map_err(|e| {
            RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!("invalid verified_text_bytes_hex in native PCC receipt for `{fn_name}`: {e}"),
            )
        })?;
        if code_bytes.is_empty() || code_bytes.len() != *text_size_bytes {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` text_size_bytes ({text_size_bytes}) mismatches decoded byte length ({})",
                    code_bytes.len()
                ),
            ));
        }
        if hash_pcc_text_bytes(&code_bytes) != *text_blake3 {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` failed verified machine-code text_blake3 self-check"
                ),
            ));
        }
        let code_blake3 = blake3::hash(&code_bytes).to_hex().to_string();
        validate_native_contract_digest(&code_blake3, "code_blake3")?;

        let actual_ssa_blake3 = hash_pcc_ssa_source(expected_ssa_src);
        if actual_ssa_blake3 != *ssa_blake3 {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "expected_ssa_src digest `{actual_ssa_blake3}` mismatches receipt ssa_blake3 `{ssa_blake3}` for `{fn_name}`"
                ),
            ));
        }

        // R40-P1-1 Step 1: Look up matching entry in hash-pinned `PinnedMemProofManifest`
        // matching `(fn_name, proof_mode, text_blake3, stmt_blake3, semantics_blake3, fuel)`
        // AND matching `ssa_source` digest. Never trust a raw deserializable receipt alone!
        let matching_entries: Vec<&PinnedMemProofEntry> = pinned_mem_manifest
            .entries()
            .iter()
            .filter(|entry| {
                let PinnedMemProofEntry {
                    fn_name: e_fn,
                    ssa_source: e_ssa,
                    proof_mode: e_mode,
                    fuel: e_fuel,
                    text_blake3: e_text,
                    stmt_blake3: e_stmt,
                    semantics_blake3: e_sem,
                    independent_kernel_verified: _,
                    export_blake3: _,
                } = entry;
                *e_fn == *fn_name
                    && *e_mode == *proof_mode
                    && *e_text == *text_blake3
                    && *e_stmt == *stmt_blake3
                    && *e_sem == *semantics_blake3
                    && *e_fuel == *fuel
                    && hash_pcc_ssa_source(e_ssa) == actual_ssa_blake3
            })
            .collect();

        if matching_entries.is_empty() {
            return Err(RefinementError::new(
                E_CALL_NATIVE_PROOF_UNPINNED,
                format!(
                    "native PCC receipt for `{fn_name}` (mode={proof_mode:?}, fuel={fuel}, text_blake3=`{text_blake3}`, stmt_blake3=`{stmt_blake3}`, semantics_blake3=`{semantics_blake3}`) has no matching entry in pinned mem manifest `{}`",
                    pinned_mem_manifest.manifest_blake3()
                ),
            )
            .with_details(json!({
                "fn_name": fn_name,
                "proof_mode": proof_mode,
                "fuel": fuel,
                "text_blake3": text_blake3,
                "stmt_blake3": stmt_blake3,
                "semantics_blake3": semantics_blake3,
                "manifest_blake3": pinned_mem_manifest.manifest_blake3(),
                "verified": false,
                "call_admitted": false,
            })));
        }

        // R40-P1-1 Step 2: Require `entry.independent_kernel_verified == true` and
        // `let Some(pinned_export) = entry.export_blake3.as_deref()`.
        let pinned_entry = matching_entries
            .iter()
            .copied()
            .find(|entry| entry.independent_kernel_verified && entry.export_blake3.is_some())
            .ok_or_else(|| {
                RefinementError::new(
                    E_CALL_NATIVE_PROOF_UNPINNED,
                    format!(
                        "pinned mem manifest `{}` entry for `{fn_name}` does not establish independent_kernel_verified=true with a pinned export_blake3",
                        pinned_mem_manifest.manifest_blake3()
                    ),
                )
                .with_details(json!({
                    "fn_name": fn_name,
                    "manifest_blake3": pinned_mem_manifest.manifest_blake3(),
                    "verified": false,
                    "call_admitted": false,
                }))
            })?;

        let PinnedMemProofEntry {
            fn_name: _,
            ssa_source: _,
            proof_mode: _,
            fuel: _,
            text_blake3: _,
            stmt_blake3: entry_stmt_blake3,
            semantics_blake3: _,
            independent_kernel_verified: entry_ind_verified,
            export_blake3: entry_export_blake3,
        } = pinned_entry;

        let Some(pinned_export) = entry_export_blake3.as_deref().filter(|_| *entry_ind_verified)
        else {
            return Err(RefinementError::new(
                E_CALL_NATIVE_PROOF_UNPINNED,
                format!(
                    "pinned mem manifest entry for `{fn_name}` lacks pinned export_blake3 with independent_kernel_verified=true"
                ),
            ));
        };
        validate_native_contract_digest(pinned_export, "pinned_mem_manifest.export_blake3")?;

        // R40-P1-1 Step 3: Require `receipt.independent_kernel_recheck.export_blake3 == pinned_export`
        // (and full dual-kernel tool pin + stack limit + axiom verification).
        let Some(ind) = independent_kernel_recheck else {
            return Err(RefinementError::new(
                E_CALL_NATIVE_EXPORT_MISMATCH,
                format!(
                    "native PCC receipt for `{fn_name}` is missing independent_kernel_recheck required to match pinned export_blake3 `{pinned_export}`"
                ),
            )
            .with_details(json!({
                "fn_name": fn_name,
                "expected_export_blake3": pinned_export,
                "actual_export_blake3": Value::Null,
                "verified": false,
                "call_admitted": false,
            })));
        };

        let IndependentKernelRecheckReport {
            nanoda_passed,
            nanoda_ms: _,
            nanoda_declarations_checked,
            nanoda_stack_size_bytes,
            leanchecker_paranoid_passed,
            leanchecker_paranoid_ms: _,
            leanexport_ms: _,
            exported_bytes: _,
            export_blake3: receipt_export_blake3,
            export_format_version: _,
            axioms: ind_axioms,
            leanexport_sha256,
            nanoda_sha256,
            leanchecker_paranoid_sha256,
        } = ind;

        if receipt_export_blake3 != pinned_export {
            return Err(RefinementError::new(
                E_CALL_NATIVE_EXPORT_MISMATCH,
                format!(
                    "native PCC receipt export_blake3 `{receipt_export_blake3}` disagrees with pinned mem manifest export_blake3 `{pinned_export}` for `{fn_name}`"
                ),
            )
            .with_details(json!({
                "fn_name": fn_name,
                "expected_export_blake3": pinned_export,
                "actual_export_blake3": receipt_export_blake3,
                "verified": false,
                "call_admitted": false,
            })));
        }

        let ind_valid = *nanoda_passed
            && *leanchecker_paranoid_passed
            && *nanoda_declarations_checked > 0
            && *nanoda_stack_size_bytes == REQUIRED_NANODA_STACK_BYTES
            && validate_non_placeholder_digest(receipt_export_blake3, "export_blake3").is_ok()
            && leanexport_sha256 == PINNED_LEANEXPORT_435_SHA256
            && nanoda_sha256 == PINNED_NANODA_435_SHA256
            && leanchecker_paranoid_sha256 == PINNED_LEANCHECKER_PARANOID_435_SHA256
            && ind_axioms
                .iter()
                .all(|a| matches!(a.as_str(), "propext" | "Classical.choice" | "Quot.sound"));
        if trust_model != PCC_TRUST_MODEL_DUAL_KERNEL || !ind_valid {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "native PCC receipt for `{fn_name}` failed dual-kernel independent_kernel_recheck validation (trust_model=`{trust_model}`)"
                ),
            ));
        }

        // R41-P1-4 & R41-P1-5: Require exact non-interleaved fixed 3-argument ABI
        // `(BufU8|BufWord64, BufWord64|BufU8, I64)` matching `X86_64LoopInv.unboundedPrecond`
        // and derive exact per-pointer alignment requirements BEFORE committing contract!
        let abi_profile = validate_fixed_unbounded_abi_and_alignments(expected_ssa_src, fn_name)?;

        let ssa_fn = parse_pcc_mem_ssa_function(expected_ssa_src, fn_name).map_err(|e| {
            RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "failed parsing expected_ssa_src for native PCC receipt `{fn_name}`: {}",
                    e.message
                ),
            )
        })?;
        if ssa_fn.name != *fn_name {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "parsed SSA function `{}` != receipt fn_name `{fn_name}`",
                    ssa_fn.name
                ),
            ));
        }
        let spec = derive_unbounded_loop_spec(&ssa_fn).map_err(|e| {
            RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "failed deriving unbounded output footprint for `{fn_name}`: {}",
                    e.message
                ),
            )
        })?;
        let words_u64 = u64::try_from(spec.writable_words).map_err(|_| {
            RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "writable_words ({}) overflows u64 for `{fn_name}`",
                    spec.writable_words
                ),
            )
        })?;
        let required_out_bytes = words_u64.checked_mul(8).ok_or_else(|| {
            RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!("writable_words * 8 overflows u64 for `{fn_name}`"),
            )
        })?;

        // R41-P2-2: Strict `?`-propagating stack-bound derivation for BOTH scalar and vector
        // unbounded modes (NEVER `unwrap_or(0)`!).
        let required_stack_bytes = match proof_mode {
            ProofMode::Unbounded => derive_scalar_stack_bound_bytes(&code_bytes).map_err(|e| {
                RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!(
                        "failed deriving scalar stack bound for `{fn_name}`: {}",
                        e.message
                    ),
                )
            })?,
            ProofMode::Avx2Unbounded | ProofMode::Avx512Unbounded => {
                derive_vector_stack_bound_bytes(&code_bytes).map_err(|e| {
                    RefinementError::new(
                        E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                        format!(
                            "failed deriving vector stack bound for `{fn_name}`: {}",
                            e.message
                        ),
                    )
                })?
            }
            ProofMode::RespIndexAvx512 | ProofMode::Bounded => {
                return Err(RefinementError::new(
                    E_CALL_CONTRACT_MODE_UNSUPPORTED,
                    format!("unsupported proof_mode {proof_mode:?} for NativePccFixedOut"),
                ));
            }
        };

        // R40-P1-1 Step 4: Recompute consumer-owned Lean `stmt_blake3` directly from
        // `(expected_ssa_src, code_bytes, proof_mode, fuel)` and require exact equality with
        // BOTH `entry.stmt_blake3` AND `receipt.stmt_blake3`!
        let recomputed_stmt_blake3 = recompute_mem_stmt_blake3(
            *proof_mode,
            &code_bytes,
            &ssa_fn,
            bounded_lengths,
            *max_unroll,
            *fuel,
        )
        .map_err(|e| {
            RefinementError::new(
                E_CALL_NATIVE_STMT_MISMATCH,
                format!(
                    "failed recomputing consumer-owned Lean statement for `{fn_name}`: {}",
                    e.message
                ),
            )
        })?;

        if recomputed_stmt_blake3 != *entry_stmt_blake3 || recomputed_stmt_blake3 != *stmt_blake3 {
            return Err(RefinementError::new(
                E_CALL_NATIVE_STMT_MISMATCH,
                format!(
                    "consumer-recomputed stmt_blake3 `{recomputed_stmt_blake3}` disagrees with pinned entry stmt_blake3 `{entry_stmt_blake3}` / receipt stmt_blake3 `{stmt_blake3}` for `{fn_name}`"
                ),
            )
            .with_details(json!({
                "fn_name": fn_name,
                "recomputed_stmt_blake3": recomputed_stmt_blake3,
                "manifest_stmt_blake3": entry_stmt_blake3,
                "receipt_stmt_blake3": stmt_blake3,
                "verified": false,
                "call_admitted": false,
            })));
        }

        // R40-P1-2 & R41-P1-1: Derive the certified implementation's canonical entry-bound hash
        // using the EXACT SAME lowering path (`lower_nssa_src_for_refinement`) as
        // `lower_nssa_for_refinement` (preserving `#hex` callees on multi-function modules!),
        // cross-check lowered LLVM IR signature/alignment parity, AND bind the exact raw
        // `certified_raw_ssa_blake3` (`hash_pcc_ssa_source(expected_ssa_src)`).
        let lowered_certified = lower_nssa_src_for_refinement(
            expected_ssa_src,
            fn_name,
            "certified.nssa",
            ".",
            noble_ssa::ir::X86_64_TRIPLE,
            "certified",
        )?;
        let lowered_abi = validate_ordered_params_fixed_unbounded_abi(
            &lowered_certified.ordered_params,
            fn_name,
        )?;
        if lowered_abi != abi_profile {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "lowered AST ABI profile {lowered_abi:?} disagrees with PCC ABI profile {abi_profile:?} for `{fn_name}`"
                ),
            ));
        }
        verify_llvm_ir_fixed_unbounded_abi(
            &lowered_certified.llvm_x86_64_ir,
            fn_name,
            abi_profile,
            "certified",
        )?;
        let certified_impl_entry_hash = lowered_certified.content_hash;
        validate_native_contract_digest(&certified_impl_entry_hash, "certified_impl_entry_hash")?;
        validate_native_contract_digest(&actual_ssa_blake3, "certified_raw_ssa_blake3")?;

        Ok(Self {
            fn_name: fn_name.clone(),
            certified_impl_entry_hash: certified_impl_entry_hash.clone(),
            certified_raw_ssa_blake3: actual_ssa_blake3.clone(),
            proof_scope: proof_scope.clone(),
            requires_avx2_popcnt: *requires_avx2_popcnt,
            requires_avx512bw: *requires_avx512bw,
            contract: RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: code_blake3.into_boxed_str(),
                stmt_blake3: stmt_blake3.clone().into_boxed_str(),
                semantics_blake3: semantics_blake3.clone().into_boxed_str(),
                export_blake3: pinned_export.to_string().into_boxed_str(),
                certified_impl_entry_hash: certified_impl_entry_hash.into_boxed_str(),
                certified_raw_ssa_blake3: actual_ssa_blake3.into_boxed_str(),
                native_max_admissible_len,
                required_out_bytes,
                required_stack_bytes,
                rdi_align_bytes: abi_profile.rdi_align_bytes,
                rsi_align_bytes: abi_profile.rsi_align_bytes,
                ref_required_in_bytes: 0,
                ref_required_out_bytes: required_out_bytes,
                ref_max_n: native_max_admissible_len,
                independent_kernel_verified: true,
            },
        })
    }

    /// Returns a cloned [`RefinementCallAdmissionContract::NativePccFixedOut`] with verified
    /// reference LLVM definedness bounds committed (`R43-P1-4`).
    pub fn contract_with_ref_bounds(
        &self,
        bounds: RefDefinednessBounds,
    ) -> Result<RefinementCallAdmissionContract, RefinementError> {
        let RefDefinednessBounds {
            ref_required_in_bytes,
            ref_required_out_bytes,
            ref_max_n,
        } = bounds;
        match &self.contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3,
                stmt_blake3,
                semantics_blake3,
                export_blake3,
                certified_impl_entry_hash,
                certified_raw_ssa_blake3,
                native_max_admissible_len,
                required_out_bytes,
                required_stack_bytes,
                rdi_align_bytes,
                rsi_align_bytes,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified,
            } => {
                if ref_required_out_bytes > *required_out_bytes
                    || ref_max_n == 0
                    || ref_max_n > *native_max_admissible_len
                    || ref_required_in_bytes > ref_max_n
                {
                    return Err(RefinementError::new(
                        E_CALL_REF_DEFINEDNESS_UNPROVED,
                        format!(
                            "invalid reference definedness bounds for `{}` (ref_in={ref_required_in_bytes}, ref_out={ref_required_out_bytes} > req_out={required_out_bytes}, ref_max_n={ref_max_n}, native_max={native_max_admissible_len})",
                            self.fn_name
                        ),
                    ));
                }
                Ok(RefinementCallAdmissionContract::NativePccFixedOut {
                    code_blake3: code_blake3.clone(),
                    stmt_blake3: stmt_blake3.clone(),
                    semantics_blake3: semantics_blake3.clone(),
                    export_blake3: export_blake3.clone(),
                    certified_impl_entry_hash: certified_impl_entry_hash.clone(),
                    certified_raw_ssa_blake3: certified_raw_ssa_blake3.clone(),
                    native_max_admissible_len: *native_max_admissible_len,
                    required_out_bytes: *required_out_bytes,
                    required_stack_bytes: *required_stack_bytes,
                    rdi_align_bytes: *rdi_align_bytes,
                    rsi_align_bytes: *rsi_align_bytes,
                    ref_required_in_bytes,
                    ref_required_out_bytes,
                    ref_max_n,
                    independent_kernel_verified: *independent_kernel_verified,
                })
            }
            RefinementCallAdmissionContract::RefinementOnly => Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!("binding for `{}` lacks NativePccFixedOut contract", self.fn_name),
            )),
        }
    }

    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    pub fn certified_impl_entry_hash(&self) -> &str {
        &self.certified_impl_entry_hash
    }

    pub fn certified_raw_ssa_blake3(&self) -> &str {
        &self.certified_raw_ssa_blake3
    }

    pub fn proof_scope(&self) -> &ProofScope {
        &self.proof_scope
    }

    pub fn requires_avx2_popcnt(&self) -> bool {
        self.requires_avx2_popcnt
    }

    pub fn requires_avx512bw(&self) -> bool {
        self.requires_avx512bw
    }

    pub fn contract(&self) -> &RefinementCallAdmissionContract {
        &self.contract
    }

    pub fn into_contract(self) -> RefinementCallAdmissionContract {
        self.contract
    }

    pub fn stmt_blake3(&self) -> &str {
        match &self.contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: _,
                stmt_blake3,
                semantics_blake3: _,
                export_blake3: _,
                certified_impl_entry_hash: _,
                certified_raw_ssa_blake3: _,
                native_max_admissible_len: _,
                required_out_bytes: _,
                required_stack_bytes: _,
                rdi_align_bytes: _,
                rsi_align_bytes: _,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified: _,
            } => stmt_blake3.as_ref(),
            RefinementCallAdmissionContract::RefinementOnly => "",
        }
    }

    pub fn export_blake3(&self) -> &str {
        match &self.contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: _,
                stmt_blake3: _,
                semantics_blake3: _,
                export_blake3,
                certified_impl_entry_hash: _,
                certified_raw_ssa_blake3: _,
                native_max_admissible_len: _,
                required_out_bytes: _,
                required_stack_bytes: _,
                rdi_align_bytes: _,
                rsi_align_bytes: _,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified: _,
            } => export_blake3.as_ref(),
            RefinementCallAdmissionContract::RefinementOnly => "",
        }
    }

    pub fn native_max_admissible_len(&self) -> u64 {
        match &self.contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: _,
                stmt_blake3: _,
                semantics_blake3: _,
                export_blake3: _,
                certified_impl_entry_hash: _,
                certified_raw_ssa_blake3: _,
                native_max_admissible_len,
                required_out_bytes: _,
                required_stack_bytes: _,
                rdi_align_bytes: _,
                rsi_align_bytes: _,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified: _,
            } => *native_max_admissible_len,
            RefinementCallAdmissionContract::RefinementOnly => 0,
        }
    }

    pub fn required_out_bytes(&self) -> u64 {
        match &self.contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: _,
                stmt_blake3: _,
                semantics_blake3: _,
                export_blake3: _,
                certified_impl_entry_hash: _,
                certified_raw_ssa_blake3: _,
                native_max_admissible_len: _,
                required_out_bytes,
                required_stack_bytes: _,
                rdi_align_bytes: _,
                rsi_align_bytes: _,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified: _,
            } => *required_out_bytes,
            RefinementCallAdmissionContract::RefinementOnly => 0,
        }
    }

    pub fn required_stack_bytes(&self) -> u64 {
        match &self.contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: _,
                stmt_blake3: _,
                semantics_blake3: _,
                export_blake3: _,
                certified_impl_entry_hash: _,
                certified_raw_ssa_blake3: _,
                native_max_admissible_len: _,
                required_out_bytes: _,
                required_stack_bytes,
                rdi_align_bytes: _,
                rsi_align_bytes: _,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified: _,
            } => *required_stack_bytes,
            RefinementCallAdmissionContract::RefinementOnly => 0,
        }
    }

    pub fn rdi_align_bytes(&self) -> u64 {
        match &self.contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: _,
                stmt_blake3: _,
                semantics_blake3: _,
                export_blake3: _,
                certified_impl_entry_hash: _,
                certified_raw_ssa_blake3: _,
                native_max_admissible_len: _,
                required_out_bytes: _,
                required_stack_bytes: _,
                rdi_align_bytes,
                rsi_align_bytes: _,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified: _,
            } => *rdi_align_bytes,
            RefinementCallAdmissionContract::RefinementOnly => 1,
        }
    }

    pub fn rsi_align_bytes(&self) -> u64 {
        match &self.contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: _,
                stmt_blake3: _,
                semantics_blake3: _,
                export_blake3: _,
                certified_impl_entry_hash: _,
                certified_raw_ssa_blake3: _,
                native_max_admissible_len: _,
                required_out_bytes: _,
                required_stack_bytes: _,
                rdi_align_bytes: _,
                rsi_align_bytes,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified: _,
            } => *rsi_align_bytes,
            RefinementCallAdmissionContract::RefinementOnly => 1,
        }
    }

    pub fn abi_profile(&self) -> VerifiedFixedAbiProfile {
        VerifiedFixedAbiProfile {
            rdi_align_bytes: self.rdi_align_bytes(),
            rsi_align_bytes: self.rsi_align_bytes(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RefinementRecord {
    pub fn_name: String,
    pub target_ref_hash: String,
    pub impl_fast_hash: String,
    /// Strictly directional: `"refines"` means `impl_fast_hash ⊑ target_ref_hash`.
    /// Symmetry is NEVER assumed.
    pub direction: String,
    pub prover: String,
    pub prover_version: String,
    pub target_triple: String,
    pub target_cpu: String,
    pub fast_math: bool,
    pub preconditions: Vec<String>,
    pub alive2_summary: String,
    pub ref_o3_llvm_blake3: String,
    pub impl_o3_llvm_blake3: String,
    /// Closed CFG coverage classification committed exhaustively into `record_blake3` (`R41-P1-3`).
    pub alive2_cfg_coverage: Alive2CfgCoverage,
    pub proof_blake3: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assurance_tier: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pcc_proof_cache_key: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub proof_scope: Option<ProofScope>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub stmt_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub required_out_bytes: Option<u64>,
    /// Closed call-admission contract distinguishing Alive2 LLVM-IR `RefinementOnly` records from
    /// native machine-code `NativePccFixedOut` contracts. Required non-optional field (no
    /// `#[serde(default)]`), committed exhaustively into `record_blake3` (`R39-P1-1`).
    pub call_admission_contract: RefinementCallAdmissionContract,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requires_avx2_popcnt: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub requires_avx512bw: Option<bool>,
    /// Canonical path of the executed prover binary (`alive-tv`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prover_binary_path: Option<String>,
    /// Measured SHA-256 hex digest of the executed prover binary (`alive-tv`) on disk.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prover_binary_sha256: Option<String>,
    /// Actual observed `--version` output from the executed prover binary (never hardcoded!).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub prover_version_observed: Option<String>,
    /// Canonical path of the executed LLVM optimizer binary (`opt`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub opt_binary_path: Option<String>,
    /// Measured SHA-256 hex digest of the executed LLVM optimizer binary (`opt`) on disk.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub opt_binary_sha256: Option<String>,
    /// Actual observed `--version` output from the executed LLVM optimizer binary (`opt`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub opt_version_observed: Option<String>,
    /// `true` ONLY when BOTH `opt` and `alive-tv` resolved to Nix-store-anchored paths matching
    /// compiled-in release SHA-256 pins with zero env/diagnostic overrides.
    #[serde(default)]
    pub prover_pinned: bool,
    /// Honest provenance classification (`"pinned-prover"` vs `"unpinned-dev"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trust_model: Option<String>,
    pub record_blake3: String,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum UnsignedCallAdmissionContract<'a> {
    RefinementOnly,
    NativePccFixedOut {
        code_blake3: &'a str,
        stmt_blake3: &'a str,
        semantics_blake3: &'a str,
        export_blake3: &'a str,
        certified_impl_entry_hash: &'a str,
        certified_raw_ssa_blake3: &'a str,
        native_max_admissible_len: u64,
        required_out_bytes: u64,
        required_stack_bytes: u64,
        rdi_align_bytes: u64,
        rsi_align_bytes: u64,
        ref_required_in_bytes: u64,
        ref_required_out_bytes: u64,
        ref_max_n: u64,
        independent_kernel_verified: bool,
    },
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum UnsignedAlive2CfgCoverage {
    LoopFreeBothSides,
    IdenticalOptimizedIr,
    UnrolledDiagnosticOnly {
        #[serde(skip_serializing_if = "Option::is_none")]
        unroll_factor: Option<u32>,
    },
}

#[derive(Serialize)]
struct UnsignedRefinementRecord<'a> {
    fn_name: &'a str,
    target_ref_hash: &'a str,
    impl_fast_hash: &'a str,
    direction: &'a str,
    prover: &'a str,
    prover_version: &'a str,
    target_triple: &'a str,
    target_cpu: &'a str,
    fast_math: bool,
    preconditions: &'a [String],
    alive2_summary: &'a str,
    ref_o3_llvm_blake3: &'a str,
    impl_o3_llvm_blake3: &'a str,
    alive2_cfg_coverage: UnsignedAlive2CfgCoverage,
    proof_blake3: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    assurance_tier: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pcc_proof_cache_key: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    proof_scope: Option<&'a ProofScope>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stmt_blake3: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    required_out_bytes: Option<u64>,
    call_admission_contract: UnsignedCallAdmissionContract<'a>,
    #[serde(skip_serializing_if = "Option::is_none")]
    requires_avx2_popcnt: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    requires_avx512bw: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prover_binary_path: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prover_binary_sha256: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prover_version_observed: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    opt_binary_path: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    opt_binary_sha256: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    opt_version_observed: Option<&'a str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prover_pinned: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    trust_model: Option<&'a str>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RefinementStore {
    pub schema: String,
    pub records: Vec<RefinementRecord>,
    pub store_blake3: String,
}

impl RefinementStore {
    pub fn empty() -> Self {
        let schema = REFINEMENT_STORE_SCHEMA.to_string();
        let records = Vec::new();
        let store_blake3 = compute_store_blake3(&schema, &records);
        Self {
            schema,
            records,
            store_blake3,
        }
    }
}

/// Computes the canonical tamper-evident BLAKE3 digest over all signed fields of a
/// `RefinementRecord` (excluding `record_blake3` itself, with exhaustive destructuring and
/// ZERO `..` wildcards).
pub fn compute_record_blake3(rec: &RefinementRecord) -> String {
    let RefinementRecord {
        fn_name,
        target_ref_hash,
        impl_fast_hash,
        direction,
        prover,
        prover_version,
        target_triple,
        target_cpu,
        fast_math,
        preconditions,
        alive2_summary,
        ref_o3_llvm_blake3,
        impl_o3_llvm_blake3,
        alive2_cfg_coverage,
        proof_blake3,
        assurance_tier,
        pcc_proof_cache_key,
        proof_scope,
        stmt_blake3,
        required_out_bytes,
        call_admission_contract,
        requires_avx2_popcnt,
        requires_avx512bw,
        prover_binary_path,
        prover_binary_sha256,
        prover_version_observed,
        opt_binary_path,
        opt_binary_sha256,
        opt_version_observed,
        prover_pinned,
        trust_model,
        record_blake3: _,
    } = rec;
    let unsigned_coverage = match alive2_cfg_coverage {
        Alive2CfgCoverage::LoopFreeBothSides => UnsignedAlive2CfgCoverage::LoopFreeBothSides,
        Alive2CfgCoverage::IdenticalOptimizedIr => UnsignedAlive2CfgCoverage::IdenticalOptimizedIr,
        Alive2CfgCoverage::UnrolledDiagnosticOnly { unroll_factor } => {
            UnsignedAlive2CfgCoverage::UnrolledDiagnosticOnly {
                unroll_factor: *unroll_factor,
            }
        }
    };
    let unsigned_contract = match call_admission_contract {
        RefinementCallAdmissionContract::RefinementOnly => {
            UnsignedCallAdmissionContract::RefinementOnly
        }
        RefinementCallAdmissionContract::NativePccFixedOut {
            code_blake3,
            stmt_blake3,
            semantics_blake3,
            export_blake3,
            certified_impl_entry_hash,
            certified_raw_ssa_blake3,
            native_max_admissible_len,
            required_out_bytes,
            required_stack_bytes,
            rdi_align_bytes,
            rsi_align_bytes,
            ref_required_in_bytes,
            ref_required_out_bytes,
            ref_max_n,
            independent_kernel_verified,
        } => UnsignedCallAdmissionContract::NativePccFixedOut {
            code_blake3: code_blake3.as_ref(),
            stmt_blake3: stmt_blake3.as_ref(),
            semantics_blake3: semantics_blake3.as_ref(),
            export_blake3: export_blake3.as_ref(),
            certified_impl_entry_hash: certified_impl_entry_hash.as_ref(),
            certified_raw_ssa_blake3: certified_raw_ssa_blake3.as_ref(),
            native_max_admissible_len: *native_max_admissible_len,
            required_out_bytes: *required_out_bytes,
            required_stack_bytes: *required_stack_bytes,
            rdi_align_bytes: *rdi_align_bytes,
            rsi_align_bytes: *rsi_align_bytes,
            ref_required_in_bytes: *ref_required_in_bytes,
            ref_required_out_bytes: *ref_required_out_bytes,
            ref_max_n: *ref_max_n,
            independent_kernel_verified: *independent_kernel_verified,
        },
    };
    let has_provenance = prover_binary_path.is_some()
        || prover_binary_sha256.is_some()
        || prover_version_observed.is_some()
        || opt_binary_path.is_some()
        || opt_binary_sha256.is_some()
        || opt_version_observed.is_some()
        || trust_model.is_some()
        || *prover_pinned;
    let unsigned = UnsignedRefinementRecord {
        fn_name,
        target_ref_hash,
        impl_fast_hash,
        direction,
        prover,
        prover_version,
        target_triple,
        target_cpu,
        fast_math: *fast_math,
        preconditions,
        alive2_summary,
        ref_o3_llvm_blake3,
        impl_o3_llvm_blake3,
        alive2_cfg_coverage: unsigned_coverage,
        proof_blake3,
        assurance_tier: assurance_tier.as_deref(),
        pcc_proof_cache_key: pcc_proof_cache_key.as_deref(),
        proof_scope: proof_scope.as_ref(),
        stmt_blake3: stmt_blake3.as_deref(),
        required_out_bytes: *required_out_bytes,
        call_admission_contract: unsigned_contract,
        requires_avx2_popcnt: *requires_avx2_popcnt,
        requires_avx512bw: *requires_avx512bw,
        prover_binary_path: prover_binary_path.as_deref(),
        prover_binary_sha256: prover_binary_sha256.as_deref(),
        prover_version_observed: prover_version_observed.as_deref(),
        opt_binary_path: opt_binary_path.as_deref(),
        opt_binary_sha256: opt_binary_sha256.as_deref(),
        opt_version_observed: opt_version_observed.as_deref(),
        prover_pinned: if has_provenance {
            Some(*prover_pinned)
        } else {
            None
        },
        trust_model: trust_model.as_deref(),
    };
    let bytes = serde_json::to_vec(&unsigned).unwrap_or_default();
    blake3_domain(REFINEMENT_RECORD_DOMAIN, &bytes)
}

/// Computes the canonical tamper-evident BLAKE3 digest over the store schema and ordered
/// record digests (detecting insertion, deletion, reordering, or schema mutation).
pub fn compute_store_blake3(schema: &str, records: &[RefinementRecord]) -> String {
    #[derive(Serialize)]
    struct StoreDigestPayload<'a> {
        schema: &'a str,
        record_count: usize,
        record_blake3s: Vec<&'a str>,
    }
    let payload = StoreDigestPayload {
        schema,
        record_count: records.len(),
        record_blake3s: records.iter().map(|r| r.record_blake3.as_str()).collect(),
    };
    let bytes = serde_json::to_vec(&payload).unwrap_or_default();
    blake3_domain(REFINEMENT_STORE_DOMAIN, &bytes)
}

/// Verifies every cryptographic commitment and directional invariant of a `RefinementStore`.
pub fn verify_store_integrity(store: &RefinementStore) -> Result<(), RefinementError> {
    if store.schema != REFINEMENT_STORE_SCHEMA {
        return Err(RefinementError::new(
            "E_STORE_TAMPERED",
            format!(
                "refinement store schema mismatch: expected `{}`, got `{}`",
                REFINEMENT_STORE_SCHEMA, store.schema
            ),
        ));
    }
    for (idx, rec) in store.records.iter().enumerate() {
        if rec.fn_name.trim().is_empty() || rec.fn_name.contains('\0') {
            return Err(RefinementError::new(
                "E_STORE_TAMPERED",
                format!(
                    "refinement record[{idx}] has invalid empty or NUL-containing fn_name"
                ),
            ));
        }
        let expected_rec = compute_record_blake3(rec);
        if expected_rec != rec.record_blake3 {
            return Err(RefinementError::new(
                "E_STORE_TAMPERED",
                format!(
                    "refinement record[{idx}] (`{}`) failed record_blake3 integrity check",
                    rec.fn_name
                ),
            )
            .with_details(json!({
                "record_index": idx,
                "fn_name": rec.fn_name,
                "expected_record_blake3": expected_rec,
                "actual_record_blake3": rec.record_blake3,
            })));
        }
        if rec.direction != REFINEMENT_DIRECTION_REFINES {
            return Err(RefinementError::new(
                "E_REFINEMENT_DIRECTION",
                format!(
                    "refinement record[{idx}] has invalid direction `{}` (must strictly be `{}`)",
                    rec.direction, REFINEMENT_DIRECTION_REFINES
                ),
            ));
        }
        match &rec.alive2_cfg_coverage {
            Alive2CfgCoverage::LoopFreeBothSides => {}
            Alive2CfgCoverage::IdenticalOptimizedIr => {
                if rec.ref_o3_llvm_blake3 != rec.impl_o3_llvm_blake3 {
                    return Err(RefinementError::new(
                        "E_STORE_TAMPERED",
                        format!(
                            "refinement record[{idx}] (`{}`) claims Alive2CfgCoverage::IdenticalOptimizedIr while ref_o3_llvm_blake3 != impl_o3_llvm_blake3",
                            rec.fn_name
                        ),
                    ));
                }
            }
            Alive2CfgCoverage::UnrolledDiagnosticOnly { unroll_factor: _ } => {}
        }
        if rec.prover_pinned {
            if rec
                .prover_binary_sha256
                .as_deref()
                .is_none_or(|s| !is_valid_sha256_hex(s))
                || rec
                    .opt_binary_sha256
                    .as_deref()
                    .is_none_or(|s| !is_valid_sha256_hex(s))
                || rec.trust_model.as_deref() != Some(TRUST_MODEL_PINNED_PROVER)
            {
                return Err(RefinementError::new(
                    "E_STORE_TAMPERED",
                    format!(
                        "refinement record[{idx}] (`{}`) claims prover_pinned=true with inconsistent provenance/trust_model",
                        rec.fn_name
                    ),
                ));
            }
        } else if rec.trust_model.as_deref() == Some(TRUST_MODEL_PINNED_PROVER) {
            return Err(RefinementError::new(
                "E_STORE_TAMPERED",
                format!(
                    "refinement record[{idx}] (`{}`) claims trust_model=`{TRUST_MODEL_PINNED_PROVER}` while prover_pinned=false",
                    rec.fn_name
                ),
            ));
        }
        match &rec.call_admission_contract {
            RefinementCallAdmissionContract::RefinementOnly => {}
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3,
                stmt_blake3,
                semantics_blake3,
                export_blake3,
                certified_impl_entry_hash,
                certified_raw_ssa_blake3,
                native_max_admissible_len,
                required_out_bytes,
                required_stack_bytes: _,
                rdi_align_bytes,
                rsi_align_bytes,
                ref_required_in_bytes,
                ref_required_out_bytes,
                ref_max_n,
                independent_kernel_verified: _,
            } => {
                validate_non_placeholder_digest(code_blake3, "call_admission_contract.code_blake3")
                    .map_err(|e| RefinementError::new("E_STORE_TAMPERED", e.message))?;
                validate_non_placeholder_digest(stmt_blake3, "call_admission_contract.stmt_blake3")
                    .map_err(|e| RefinementError::new("E_STORE_TAMPERED", e.message))?;
                validate_non_placeholder_digest(
                    semantics_blake3,
                    "call_admission_contract.semantics_blake3",
                )
                .map_err(|e| RefinementError::new("E_STORE_TAMPERED", e.message))?;
                validate_non_placeholder_digest(
                    export_blake3,
                    "call_admission_contract.export_blake3",
                )
                .map_err(|e| RefinementError::new("E_STORE_TAMPERED", e.message))?;
                validate_non_placeholder_digest(
                    certified_impl_entry_hash,
                    "call_admission_contract.certified_impl_entry_hash",
                )
                .map_err(|e| RefinementError::new("E_STORE_TAMPERED", e.message))?;
                validate_non_placeholder_digest(
                    certified_raw_ssa_blake3,
                    "call_admission_contract.certified_raw_ssa_blake3",
                )
                .map_err(|e| RefinementError::new("E_STORE_TAMPERED", e.message))?;
                if !rdi_align_bytes.is_power_of_two() || !rsi_align_bytes.is_power_of_two() {
                    return Err(RefinementError::new(
                        "E_STORE_TAMPERED",
                        format!(
                            "refinement record[{idx}] (`{}`) has invalid non-power-of-two pointer alignments (rdi_align_bytes={rdi_align_bytes}, rsi_align_bytes={rsi_align_bytes})",
                            rec.fn_name
                        ),
                    ));
                }
                if *native_max_admissible_len > DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN {
                    return Err(RefinementError::new(
                        "E_STORE_TAMPERED",
                        format!(
                            "refinement record[{idx}] (`{}`) native_max_admissible_len ({native_max_admissible_len}) exceeds DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN ({DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN})",
                            rec.fn_name
                        ),
                    ));
                }
                if *ref_required_out_bytes > *required_out_bytes
                    || *ref_max_n == 0
                    || *ref_max_n > *native_max_admissible_len
                    || *ref_required_in_bytes > *ref_max_n
                {
                    return Err(RefinementError::new(
                        "E_STORE_TAMPERED",
                        format!(
                            "refinement record[{idx}] (`{}`) has invalid reference definedness bounds (ref_required_in_bytes={ref_required_in_bytes}, ref_required_out_bytes={ref_required_out_bytes}, required_out_bytes={required_out_bytes}, ref_max_n={ref_max_n}, native_max_admissible_len={native_max_admissible_len})",
                            rec.fn_name
                        ),
                    ));
                }
            }
        }
    }
    let expected_store = compute_store_blake3(&store.schema, &store.records);
    if expected_store != store.store_blake3 {
        return Err(RefinementError::new(
            "E_STORE_TAMPERED",
            "refinement store failed store_blake3 integrity check",
        )
        .with_details(json!({
            "expected_store_blake3": expected_store,
            "actual_store_blake3": store.store_blake3,
        })));
    }
    Ok(())
}

/// Loads `<STORE.json>` from disk and verifies all BLAKE3 integrity commitments fail-closed.
pub fn load_and_verify_store(path: &Path) -> Result<RefinementStore, RefinementError> {
    let raw = std::fs::read_to_string(path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed reading refinement store {}: {e}", path.display()),
        )
    })?;
    let store: RefinementStore = serde_json::from_str(&raw).map_err(|e| {
        RefinementError::new(
            "E_STORE_TAMPERED",
            format!(
                "refinement store {} failed JSON integrity parse: {e}",
                path.display()
            ),
        )
    })?;
    verify_store_integrity(&store)?;
    Ok(store)
}

/// Verifies a predecessor store file on disk against an explicit [`ExpectedManifestPin`]
/// (`absent` or 64-hex `store_blake3` digest) fail-closed (`R41-P2-4`).
fn verify_prior_store_under_pin(
    path: &Path,
    expected_pin: &ExpectedManifestPin,
) -> Result<RefinementStore, RefinementError> {
    match expected_pin {
        ExpectedManifestPin::Absent => match std::fs::symlink_metadata(path) {
            Ok(_) => Err(RefinementError::new(
                E_REFINEMENT_STORE_UNEXPECTED_EXISTING,
                format!(
                    "refinement store {} already exists, violating --expected-prior-store-blake3 absent",
                    path.display()
                ),
            )
            .with_details(json!({
                "store_path": path.display().to_string(),
                "store_modified": false,
            }))),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(RefinementStore::empty()),
            Err(e) => Err(RefinementError::new(
                "E_IO",
                format!("failed stat on refinement store {}: {e}", path.display()),
            )),
        },
        ExpectedManifestPin::Digest(expected_hex) => {
            let meta = match std::fs::symlink_metadata(path) {
                Ok(m) => m,
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                    return Err(RefinementError::new(
                        E_REFINEMENT_STORE_PRIOR_PIN_MISMATCH,
                        format!(
                            "refinement store {} does not exist (expected predecessor store_blake3 `{}`)",
                            path.display(),
                            expected_hex.as_str()
                        ),
                    )
                    .with_details(json!({
                        "store_path": path.display().to_string(),
                        "expected_prior_store_blake3": expected_hex.as_str(),
                        "actual_prior_store_blake3": Value::Null,
                        "store_modified": false,
                    })));
                }
                Err(e) => {
                    return Err(RefinementError::new(
                        "E_IO",
                        format!("failed stat on refinement store {}: {e}", path.display()),
                    ));
                }
            };
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(RefinementError::new(
                    "E_STORE_TAMPERED",
                    format!(
                        "refinement store path {} must be a regular non-symlink file",
                        path.display()
                    ),
                ));
            }
            let existing = load_and_verify_store(path)?;
            if existing.store_blake3 != expected_hex.as_str() {
                return Err(RefinementError::new(
                    E_REFINEMENT_STORE_PRIOR_PIN_MISMATCH,
                    format!(
                        "refinement store {} prior store_blake3 `{}` disagrees with --expected-prior-store-blake3 `{}`",
                        path.display(),
                        existing.store_blake3,
                        expected_hex.as_str()
                    ),
                )
                .with_details(json!({
                    "store_path": path.display().to_string(),
                    "expected_prior_store_blake3": expected_hex.as_str(),
                    "actual_prior_store_blake3": existing.store_blake3,
                    "store_modified": false,
                })));
            }
            Ok(existing)
        }
    }
}

/// Atomically merges `record` into `<STORE.json>` while holding an exclusive [`ManifestFileLock`]
/// across predecessor verification -> merge -> canonical sort -> `sync_all()` -> commit
/// (`R41-P2-4`).
fn merge_and_commit_store_locked(
    store_path: &Path,
    expected_prior_pin: &ExpectedManifestPin,
    record: &RefinementRecord,
) -> Result<(RefinementStore, bool), RefinementError> {
    let lock = ManifestFileLock::acquire(store_path, 100, Duration::from_millis(20))
        .map_err(|e| RefinementError::new(e.code, e.message))?;
    let canon_path = lock.canon_path();

    let mut store = verify_prior_store_under_pin(canon_path, expected_prior_pin)?;

    // Deduplicate by (target_ref_hash, impl_fast_hash, fn_name, target_triple, target_cpu) (`R39-P1-2`)
    let mut deduplicated = false;
    if let Some(existing) = store.records.iter_mut().find(|r| {
        r.target_ref_hash == record.target_ref_hash
            && r.impl_fast_hash == record.impl_fast_hash
            && r.fn_name == record.fn_name
            && r.target_triple == record.target_triple
            && r.target_cpu == record.target_cpu
    }) {
        *existing = record.clone();
        deduplicated = true;
    } else {
        store.records.push(record.clone());
    }

    // Keep records canonically sorted so store_blake3 is order-independent and deterministic.
    store.records.sort_by(|a, b| {
        (
            &a.target_ref_hash,
            &a.impl_fast_hash,
            &a.fn_name,
            &a.target_triple,
            &a.target_cpu,
        )
            .cmp(&(
                &b.target_ref_hash,
                &b.impl_fast_hash,
                &b.fn_name,
                &b.target_triple,
                &b.target_cpu,
            ))
    });
    store.store_blake3 = compute_store_blake3(&store.schema, &store.records);
    verify_store_integrity(&store)?;

    let mut rendered = serde_json::to_string_pretty(&store)
        .map_err(|e| RefinementError::new("E_IO", format!("failed serializing store: {e}")))?;
    rendered.push('\n');

    let tmp_path = canon_path.with_extension(format!(
        "json.tmp.{}.{}",
        std::process::id(),
        TMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut tmp_file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&tmp_path)
        .map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed creating temp store {}: {e}", tmp_path.display()),
            )
        })?;
    if let Err(e) = tmp_file
        .write_all(rendered.as_bytes())
        .and_then(|()| tmp_file.sync_all())
    {
        let _ = std::fs::remove_file(&tmp_path);
        return Err(RefinementError::new(
            "E_IO",
            format!("failed writing temp store {}: {e}", tmp_path.display()),
        ));
    }
    drop(tmp_file);

    match expected_prior_pin {
        ExpectedManifestPin::Absent => {
            if let Err(e) = std::fs::hard_link(&tmp_path, canon_path) {
                let _ = std::fs::remove_file(&tmp_path);
                if e.kind() == std::io::ErrorKind::AlreadyExists {
                    return Err(RefinementError::new(
                        E_REFINEMENT_STORE_UNEXPECTED_EXISTING,
                        format!(
                            "refinement store {} appeared concurrently, violating --expected-prior-store-blake3 absent",
                            canon_path.display()
                        ),
                    ));
                }
                return Err(RefinementError::new(
                    "E_IO",
                    format!("failed committing new store {}: {e}", canon_path.display()),
                ));
            }
            let _ = std::fs::remove_file(&tmp_path);
        }
        ExpectedManifestPin::Digest(_) => {
            std::fs::rename(&tmp_path, canon_path).map_err(|e| {
                let _ = std::fs::remove_file(&tmp_path);
                RefinementError::new(
                    "E_IO",
                    format!("failed finalizing store {}: {e}", canon_path.display()),
                )
            })?;
        }
    }
    drop(lock);
    Ok((store, deduplicated))
}

// ---------------------------------------------------------------------------
// CLI Argument Structs
// ---------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct RegisterRefinementArgs {
    pub store_path: PathBuf,
    pub ref_path: PathBuf,
    pub impl_path: PathBuf,
    pub fn_name: String,
    pub target_cpu: String,
    pub target_triple: String,
    pub unroll: Option<u32>,
    pub assurance_tier: Option<String>,
    pub pcc_proof_cache_key: Option<String>,
    pub proof_scope: Option<ProofScope>,
    pub stmt_blake3: Option<String>,
    pub required_out_bytes: Option<u64>,
    pub requires_avx2_popcnt: Option<bool>,
    pub requires_avx512bw: Option<bool>,
    /// Mandatory predecessor store pin (`absent` or 64-hex `store_blake3`) verified under an
    /// exclusive lock across read -> merge -> atomic commit (`R41-P2-4`).
    pub expected_prior_store_blake3: ExpectedManifestPin,
}

#[derive(Clone, Debug)]
pub struct ResolvePinnedArgs {
    pub store_path: PathBuf,
    pub ref_hash: String,
    pub pin: Option<String>,
    pub fn_name: Option<String>,
    pub target_cpu: String,
    pub target_triple: String,
    pub call_len: Option<u64>,
}

/// Consumer-owned target CPU ISA & OS XCR0 state capability bitset (`R40-P1-5`, `R41-P1-2`).
///
/// All capabilities default to `false` (fail-closed) so AVX2/AVX-512 kernels can NEVER be
/// admitted unless the caller explicitly attests that the target CPU + OS XCR0 state enable ALL
/// required instructions (`POPCNT` is required separately on BOTH AVX2 and AVX-512 templates!)
/// and vector/opmask registers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
pub struct TargetCpuCapabilities {
    pub has_avx2: bool,
    pub has_popcnt: bool,
    pub has_avx512bw: bool,
    pub xcr0_ymm_enabled: bool,
    pub xcr0_zmm_enabled: bool,
    pub xcr0_opmask_enabled: bool,
}

/// Conditional numeric preflight arguments (`resolve-and-check-call`).
///
/// Accepts raw numeric `u64` addresses (`rdi`, `rsi`, `rsp`) and caller-asserted CPUID/XCR0 bits —
/// NOT live Rust/LLVM allocation handles or hardware-probed virtual-memory permission proofs.
/// Therefore a passing check emits an honest conditional numeric preflight verdict
/// (`admission_status: "conditional_numeric_preflight_ok"`, `numeric_preflight_ok: true`,
/// `call_admitted: false`, `unconditional_call_admitted: false`) together with explicit
/// `residual_caller_obligations` that the external caller/runtime MUST discharge before executing
/// native machine code (`R44-P1`).
#[derive(Clone, Debug)]
pub struct ResolveAndCheckCallArgs {
    pub store_path: PathBuf,
    pub target_hash: String,
    pub pin: Option<String>,
    /// Required entry function name matched strictly against `rec.fn_name` (`R39-P1-2`).
    pub fn_name: String,
    pub target_cpu: String,
    pub target_triple: String,
    /// Consumer-owned target CPUID & OS XCR0 capabilities (`R40-P1-5`, fail-closed default `false`).
    pub target_caps: TargetCpuCapabilities,
    pub rdi: u64,
    pub rsi: u64,
    pub rdx_len: u64,
    pub out_bytes: u64,
    pub required_out_bytes: Option<u64>,
    pub rsp: u64,
    pub stack_bytes: u64,
    pub expected_stmt_blake3: Option<String>,
    pub expected_store_blake3: Option<String>,
}

#[derive(Clone, Debug)]
pub struct PropagateHashArgs {
    pub ns_path: PathBuf,
    pub from_hash: String,
    pub to_hash: String,
    pub dir_path: PathBuf,
    pub apply: bool,
}

// ---------------------------------------------------------------------------
// Temp Directory & External Tooling Helpers (Pinned LLVM 21 + Alive2 v21.0)
// ---------------------------------------------------------------------------

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, RefinementError> {
        let dir = crate::pcc_elf::create_unique_private_sandbox_root(&std::env::temp_dir(), prefix)
            .map_err(|e| {
                RefinementError::new(
                    "E_IO",
                    format!(
                        "failed exclusively creating private 0700 temp dir ({}): {}",
                        e.code, e.message
                    ),
                )
            })?;
        Ok(Self { path: dir })
    }

    #[cfg(test)]
    fn create_exclusive_private_dir(dir: &Path) -> Result<Self, RefinementError> {
        let mut builder = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            builder.mode(0o700);
        }
        builder.create(dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!(
                    "failed exclusively creating private 0700 temp dir {}: {e}",
                    dir.display()
                ),
            )
        })?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            if let Err(e) = std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o700)) {
                let _ = std::fs::remove_dir(dir);
                return Err(RefinementError::new(
                    "E_IO",
                    format!(
                        "failed setting 0700 permissions on temp dir {}: {e}",
                        dir.display()
                    ),
                ));
            }
            let meta = std::fs::symlink_metadata(dir).map_err(|e| {
                let _ = std::fs::remove_dir(dir);
                RefinementError::new(
                    "E_IO",
                    format!("failed stating temp dir {}: {e}", dir.display()),
                )
            })?;
            if meta.file_type().is_symlink() || !meta.is_dir() || (meta.permissions().mode() & 0o777) != 0o700 {
                let _ = std::fs::remove_dir(dir);
                return Err(RefinementError::new(
                    "E_IO",
                    format!(
                        "temp dir {} failed private 0700 verification",
                        dir.display()
                    ),
                ));
            }
        }
        Ok(Self {
            path: dir.to_path_buf(),
        })
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// Explicit prover provenance & diagnostic override options for `register-refinement`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RegisterRefinementOptions {
    /// Diagnostic-only opt-in to run an unpinned or env/path-overridden `opt` / `alive-tv` binary.
    /// Default is `false` (fail-closed `E_REFINEMENT_UNPINNED_PROVER`).
    /// When `true`, any resulting record is explicitly stamped `prover_pinned = false` and
    /// `trust_model = "unpinned-dev"` (NEVER claiming pinned release provenance!).
    pub allow_unpinned_prover: bool,
    /// Optional explicit `opt` binary path override (treated as an override; fails closed with
    /// `E_REFINEMENT_UNPINNED_PROVER` unless `allow_unpinned_prover == true`).
    pub opt_bin_override: Option<PathBuf>,
    /// Optional explicit `alive-tv` binary path override (treated as an override; fails closed
    /// with `E_REFINEMENT_UNPINNED_PROVER` unless `allow_unpinned_prover == true`).
    pub alive_bin_override: Option<PathBuf>,
    /// Optional verifier-authenticated native PCC call-admission contract binding (`R39-P1-1`).
    /// Default is `None`, which ALWAYS produces `RefinementCallAdmissionContract::RefinementOnly`
    /// (NEVER fabricating `4096` stack bytes or guessing contract shape from `fn_name`!).
    pub native_pcc_binding: Option<NativePccContractBinding>,
}

/// Read-only on-disk binary provenance digest for a prover/optimizer tool (`alive-tv`, `opt`).
/// Obtained purely by reading/hashing the file on disk — NEVER spawns a subprocess.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProverBinaryDigest {
    pub tool_name: String,
    pub requested_path: String,
    pub canonical_path: String,
    pub sha256: String,
    pub nix_store_anchored: bool,
    pub pinned_sha256_matched: bool,
    pub env_overridden: bool,
    pub pinned: bool,
}

/// Measured binary provenance for an executed prover/optimizer tool (`alive-tv`, `opt`, etc.).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct MeasuredProverBinary {
    pub tool_name: String,
    pub requested_path: String,
    pub canonical_path: String,
    pub sha256: String,
    pub version_observed: String,
    pub nix_store_anchored: bool,
    pub pinned_sha256_matched: bool,
    pub env_overridden: bool,
    pub pinned: bool,
}

fn normalize_observed_version(stdout: &str, stderr: &str) -> String {
    let source = if !stdout.trim().is_empty() {
        stdout
    } else {
        stderr
    };
    let joined = source
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .take(4)
        .collect::<Vec<_>>()
        .join(" | ");
    if joined.len() > 512 {
        let mut end = 512;
        while end > 0 && !joined.is_char_boundary(end) {
            end -= 1;
        }
        joined[..end].to_string()
    } else {
        joined
    }
}

fn pre_measure_prover_file(
    tool_name: &str,
    path: &Path,
    expected_store_prefix: Option<&str>,
    pinned_sha256: Option<&str>,
    env_overridden: bool,
) -> Result<(PathBuf, String, String, bool, bool, bool), RefinementError> {
    let canonical = std::fs::canonicalize(path).map_err(|e| {
        RefinementError::new(
            "E_TOOLCHAIN_FAILED",
            format!(
                "failed resolving {tool_name} binary `{}`: {e}",
                path.display()
            ),
        )
    })?;
    let meta = std::fs::symlink_metadata(&canonical).map_err(|e| {
        RefinementError::new(
            "E_TOOLCHAIN_FAILED",
            format!(
                "failed stating canonical {tool_name} binary `{}`: {e}",
                canonical.display()
            ),
        )
    })?;
    if !meta.is_file() {
        return Err(RefinementError::new(
            "E_TOOLCHAIN_FAILED",
            format!(
                "{tool_name} binary `{}` is not a regular file",
                canonical.display()
            ),
        ));
    }
    let sha256 = crate::pcc_elf::hash_file_sha256_hex(&canonical).map_err(|e| {
        RefinementError::new(
            "E_TOOLCHAIN_FAILED",
            format!(
                "failed hashing {tool_name} binary `{}`: {}",
                canonical.display(),
                e.message
            ),
        )
    })?;
    let canonical_str = canonical.to_string_lossy().into_owned();
    let nix_store_anchored = canonical_str.starts_with("/nix/store/")
        && expected_store_prefix.is_none_or(|prefix| canonical_str.starts_with(prefix));
    let pinned_sha256_matched = pinned_sha256.is_some_and(|pin| sha256 == pin);
    let pinned = !env_overridden && nix_store_anchored && pinned_sha256_matched;
    Ok((
        canonical,
        canonical_str,
        sha256,
        nix_store_anchored,
        pinned_sha256_matched,
        pinned,
    ))
}

fn capture_prover_version(tool_name: &str, canonical_str: &str) -> Result<String, RefinementError> {
    let (rc, stdout, stderr) = run_cmd_capture(canonical_str, &["--version"])?;
    if rc != 0 {
        return Err(RefinementError::new(
            "E_TOOLCHAIN_FAILED",
            format!(
                "{tool_name} `--version` failed (rc={rc}) on `{canonical_str}`: {}",
                stderr.trim()
            ),
        ));
    }
    let observed = normalize_observed_version(&stdout, &stderr);
    if observed.is_empty() {
        return Err(RefinementError::new(
            "E_TOOLCHAIN_FAILED",
            format!(
                "{tool_name} `--version` on `{canonical_str}` produced empty output (refusing to fabricate version)"
            ),
        ));
    }
    Ok(observed)
}

/// Pure read-only on-disk inspection of a prover/LLVM binary (canonical path, SHA-256 digest,
/// `/nix/store` anchor, and compiled-in release SHA-256 pin check).
///
/// NEVER spawns `--version` or any subprocess, so it is always safe to call on untrusted paths.
pub fn inspect_prover_binary_digest(path: &Path) -> Result<ProverBinaryDigest, RefinementError> {
    let tool_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("prover")
        .to_string();
    let (expected_prefix, pinned_sha) = match tool_name.as_str() {
        "opt" => (Some(PINNED_LLVM21_STORE_PREFIX), PINNED_LLVM21_OPT_SHA256),
        "alive-tv" => (Some(PINNED_ALIVE2_STORE_PREFIX), PINNED_ALIVE2_BINARY_SHA256),
        _ => (None, None),
    };
    let (
        _canonical,
        canonical_str,
        sha256,
        nix_store_anchored,
        pinned_sha256_matched,
        pinned,
    ) = pre_measure_prover_file(&tool_name, path, expected_prefix, pinned_sha, false)?;
    Ok(ProverBinaryDigest {
        tool_name,
        requested_path: path.display().to_string(),
        canonical_path: canonical_str,
        sha256,
        nix_store_anchored,
        pinned_sha256_matched,
        env_overridden: false,
        pinned,
    })
}

/// Measure a prover/LLVM binary on disk (canonical path, real SHA-256, `/nix/store` anchor,
/// release SHA-256 pin match, and actual observed `--version` output).
///
/// Enforces pin verification BEFORE spawning `--version`: refuses to execute `--version` on
/// any unpinned binary with `E_REFINEMENT_UNPINNED_PROVER`. Use `inspect_prover_binary_digest`
/// for pure read-only digest inspection, or `measure_prover_binary_with_options(path, true)`
/// for explicit diagnostic opt-in.
pub fn measure_prover_binary(path: &Path) -> Result<MeasuredProverBinary, RefinementError> {
    measure_prover_binary_with_options(path, false)
}

/// Measure a prover/LLVM binary on disk with explicit diagnostic opt-in (`allow_unpinned_prover`).
///
/// Always computes and checks the on-disk SHA-256 pin BEFORE spawning `--version`, refusing
/// unpinned binaries fail-closed with `E_REFINEMENT_UNPINNED_PROVER` unless
/// `allow_unpinned_prover == true`.
pub fn measure_prover_binary_with_options(
    path: &Path,
    allow_unpinned_prover: bool,
) -> Result<MeasuredProverBinary, RefinementError> {
    let digest = inspect_prover_binary_digest(path)?;
    if !digest.pinned && !allow_unpinned_prover {
        return Err(RefinementError::new(
            E_REFINEMENT_UNPINNED_PROVER,
            format!(
                "refusing to execute `--version` on unpinned {} binary `{}` (sha256={}, nix_store_anchored={}, pinned_sha256_matched={}); use inspect_prover_binary_digest for read-only hashing or pass allow_unpinned_prover=true only for diagnostics",
                digest.tool_name,
                digest.canonical_path,
                digest.sha256,
                digest.nix_store_anchored,
                digest.pinned_sha256_matched
            ),
        )
        .with_details(json!({
            "tool_name": digest.tool_name,
            "requested_path": digest.requested_path,
            "canonical_path": digest.canonical_path,
            "sha256": digest.sha256,
            "nix_store_anchored": digest.nix_store_anchored,
            "pinned_sha256_matched": digest.pinned_sha256_matched,
            "verified": false,
            "call_admitted": false,
        })));
    }
    let version_observed = capture_prover_version(&digest.tool_name, &digest.canonical_path)?;
    Ok(MeasuredProverBinary {
        tool_name: digest.tool_name,
        requested_path: digest.requested_path,
        canonical_path: digest.canonical_path,
        sha256: digest.sha256,
        version_observed,
        nix_store_anchored: digest.nix_store_anchored,
        pinned_sha256_matched: digest.pinned_sha256_matched,
        env_overridden: digest.env_overridden,
        pinned: digest.pinned,
    })
}

fn resolve_and_verify_prover_binary(
    tool_name: &str,
    path: &Path,
    expected_store_prefix: &str,
    pinned_sha256: Option<&str>,
    env_overridden: bool,
    allow_unpinned_prover: bool,
) -> Result<MeasuredProverBinary, RefinementError> {
    // Hash and check pin BEFORE executing any subprocess (`--version` or prover) so an
    // unpinned/untrusted binary is NEVER executed when fail-closed rejection applies!
    let (
        _canonical,
        canonical_str,
        sha256,
        nix_store_anchored,
        pinned_sha256_matched,
        pinned,
    ) = pre_measure_prover_file(
        tool_name,
        path,
        Some(expected_store_prefix),
        pinned_sha256,
        env_overridden,
    )?;

    if !pinned && !allow_unpinned_prover {
        return Err(RefinementError::new(
            E_REFINEMENT_UNPINNED_PROVER,
            format!(
                "refusing to execute unpinned {tool_name} binary `{canonical_str}` (sha256={sha256}, env_overridden={env_overridden}, nix_store_anchored={nix_store_anchored}, pinned_sha256_matched={pinned_sha256_matched}); pass diagnostic opt-in `allow_unpinned_prover` only for unpinned-dev runs"
            ),
        )
        .with_details(json!({
            "tool_name": tool_name,
            "requested_path": path.display().to_string(),
            "canonical_path": canonical_str,
            "sha256": sha256,
            "expected_store_prefix": expected_store_prefix,
            "expected_pinned_sha256": pinned_sha256,
            "env_overridden": env_overridden,
            "nix_store_anchored": nix_store_anchored,
            "pinned_sha256_matched": pinned_sha256_matched,
            "store_modified": false,
        })));
    }

    let version_observed = capture_prover_version(tool_name, &canonical_str)?;
    Ok(MeasuredProverBinary {
        tool_name: tool_name.to_string(),
        requested_path: path.display().to_string(),
        canonical_path: canonical_str,
        sha256,
        version_observed,
        nix_store_anchored,
        pinned_sha256_matched,
        env_overridden,
        pinned,
    })
}

fn env_override_opt(key: &str) -> Option<String> {
    std::env::var(key).ok().filter(|s| !s.is_empty())
}

fn run_cmd_capture(bin: &str, args: &[&str]) -> Result<(i32, String, String), RefinementError> {
    let out = Command::new(bin)
        .env_clear()
        .args(args)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| {
            RefinementError::new(
                "E_TOOLCHAIN_FAILED",
                format!("failed executing `{bin}`: {e}"),
            )
        })?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    ))
}

fn canonicalize_llvm_ir_for_hash(ir: &str) -> String {
    ir.lines()
        .filter(|line| {
            let trimmed = line.trim_start();
            !trimmed.starts_with("; Noble multi-function .nssa module ")
                && !trimmed.starts_with("; ModuleID =")
                && !trimmed.starts_with("source_filename =")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn alive2_output_is_sound(rc: i32, stdout: &str) -> bool {
    rc == 0
        && stdout.contains("Transformation seems to be correct!")
        && stdout.contains("0 incorrect transformations")
        && stdout.contains("0 failed-to-prove transformations")
        && stdout.contains("0 Alive2 errors")
        && !stdout.contains("Transformation doesn't verify!")
        && !stdout.contains("0 correct transformations")
}

fn extract_alive2_summary(stdout: &str) -> String {
    let summary_lines: Vec<&str> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| {
            l.contains("correct transformations")
                || l.contains("incorrect transformations")
                || l.contains("failed-to-prove transformations")
                || l.contains("Alive2 errors")
                || l.contains("Transformation seems to be correct!")
                || l.contains("Transformation doesn't verify!")
                || l.starts_with("ERROR:")
        })
        .collect();
    if summary_lines.is_empty() {
        stdout
            .trim()
            .lines()
            .take(6)
            .collect::<Vec<_>>()
            .join(" | ")
    } else {
        summary_lines.join(" | ")
    }
}

// ---------------------------------------------------------------------------
// `.nssa` Lowering & Hash Normalization Helpers
// ---------------------------------------------------------------------------

#[derive(Debug)]
struct LoweredNssaFn {
    content_hash: String,
    raw_ssa_blake3: String,
    raw_src: String,
    ordered_params: Vec<OrderedSsaParam>,
    llvm_x86_64_ir: String,
    lowering_backend: &'static str,
}

fn lower_nssa_src_for_refinement(
    src: &str,
    fn_name: &str,
    filename: &str,
    dir: &str,
    target_triple: &str,
    role: &str,
) -> Result<LoweredNssaFn, RefinementError> {
    validate_supported_refinement_target_triple(target_triple)?;
    validate_fn_name(fn_name, "E_LOWER_FAILED")?;
    let raw_ssa_blake3 = hash_pcc_ssa_source(src);

    // R41-P1-1: Only take the single-function `ssa_surface` path when NO inline `#<hex>` callee
    // token is present (so `alpha_normalize_ssa` can NEVER silently strip `#hex` callees!).
    if !contains_inline_hash_callee_token(src) {
        if let Ok(art) = lower_noble_ssa_to_native_llvm(src) {
            if art.fn_name == fn_name {
                let content_hash = compute_entry_bound_fn_hash(&art.alpha_normalized_blake3, fn_name);
                return Ok(LoweredNssaFn {
                    content_hash,
                    raw_ssa_blake3,
                    raw_src: src.to_string(),
                    ordered_params: art.ordered_params,
                    llvm_x86_64_ir: art.llvm_x86_64_ir,
                    lowering_backend: "ssa_surface",
                });
            }
        }
    }

    let mod_art =
        lower_nssa_module_to_llvm(src, fn_name, filename, dir, false).map_err(|err| {
            RefinementError::new(
                "E_LOWER_FAILED",
                format!("failed lowering {role} source `{filename}` for fn `{fn_name}`: {err}"),
            )
        })?;
    if !mod_art.functions.iter().any(|f| f.name == fn_name) {
        return Err(RefinementError::new(
            "E_LOWER_FAILED",
            format!("function `{fn_name}` not found in {role} source `{filename}`"),
        ));
    }
    let ordered_params = mod_art
        .fn_ordered_params
        .get(fn_name)
        .cloned()
        .ok_or_else(|| {
            RefinementError::new(
                "E_LOWER_FAILED",
                format!(
                    "parsed AST ordered_params missing for function `{fn_name}` in {role} source `{filename}`"
                ),
            )
        })?;

    // R41-P1-1 & R42-P1-D: Derive module-aware entry identity directly from the lowered module
    // LLVM IR + `fn_name` + exact AST `ordered_params` under `"noble-module-entry-ir/v1"` —
    // retaining ALL resolved `#hex` callees AND exact source parameter declaration order!
    let content_hash =
        compute_module_entry_ir_hash(&mod_art.llvm_x86_64_ir, fn_name, &ordered_params);
    Ok(LoweredNssaFn {
        content_hash,
        raw_ssa_blake3,
        raw_src: src.to_string(),
        ordered_params,
        llvm_x86_64_ir: mod_art.llvm_x86_64_ir,
        lowering_backend: "nssa_module",
    })
}

fn lower_nssa_for_refinement(
    path: &Path,
    fn_name: &str,
    target_triple: &str,
    role: &str,
) -> Result<LoweredNssaFn, RefinementError> {
    validate_supported_refinement_target_triple(target_triple)?;
    validate_fn_name(fn_name, "E_LOWER_FAILED")?;
    let src = std::fs::read_to_string(path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed reading {role} file {}: {e}", path.display()),
        )
    })?;
    let filename = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("module.nssa");
    let dir = path
        .parent()
        .and_then(|p| p.to_str())
        .filter(|s| !s.is_empty())
        .unwrap_or(".");
    lower_nssa_src_for_refinement(&src, fn_name, filename, dir, target_triple, role)
}

fn normalize_hex_hash(raw: &str, label: &str) -> Result<String, RefinementError> {
    let trimmed = raw.trim();
    let stripped = trimmed.strip_prefix('#').unwrap_or(trimmed);
    if stripped.len() < 8 || stripped.len() > 64 {
        return Err(RefinementError::new(
            "E_INVALID_HASH",
            format!("{label} hash `{raw}` must be 8..=64 hex characters (optional leading `#`)"),
        ));
    }
    if !stripped.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(RefinementError::new(
            "E_INVALID_HASH",
            format!("{label} hash `{raw}` contains non-hex characters"),
        ));
    }
    Ok(stripped.to_ascii_lowercase())
}

/// Validates and normalizes an exact 64-character BLAKE3 hex digest for `propagate-hash`
/// (`R48-P1-2`): fails closed with `E_PROPAGATE_ABBREVIATED_HASH` on any abbreviated (`< 64`),
/// overlong (`> 64`), or non-hex digest so hash propagation NEVER guesses ambiguous prefixes.
fn normalize_propagate_exact_64hex(raw: &str, label: &str) -> Result<String, RefinementError> {
    let trimmed = raw.trim();
    let stripped = trimmed.strip_prefix('#').unwrap_or(trimmed);
    if stripped.len() != 64 || !stripped.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(RefinementError::new(
            E_PROPAGATE_ABBREVIATED_HASH,
            format!(
                "{label} hash `{raw}` must be an exact 64-character ASCII hex BLAKE3 digest (optional leading `#`); abbreviated or malformed hashes are refused fail-closed"
            ),
        ));
    }
    Ok(stripped.to_ascii_lowercase())
}

fn hash_matches(full_hash: &str, query_hash: &str) -> bool {
    full_hash == query_hash || full_hash.starts_with(query_hash)
}

fn short_hash_tag(hash: &str) -> String {
    let prefix_len = hash.len().min(16);
    format!("#{}", &hash[..prefix_len])
}

// ---------------------------------------------------------------------------
// 1. `register-refinement`
// ---------------------------------------------------------------------------

/// Lowers `<REF.nssa>` and `<FAST.nssa>`, optimizes both via pinned LLVM 21 `opt -passes=default<O3>`,
/// proves directional refinement (`fast ⊑ ref`) via pinned Alive2 (`alive-tv`), and writes a signed
/// `RefinementRecord` into `<STORE.json>` without mutating `#H_ref`.
///
/// Fails closed with `E_REFINEMENT_UNPINNED_PROVER` if an env-overridden or unpinned prover/optimizer
/// binary is supplied; use `run_register_refinement_with_options` with explicit
/// `allow_unpinned_prover: true` for diagnostic `unpinned-dev` runs.
pub fn run_register_refinement(args: &RegisterRefinementArgs) -> Result<Value, RefinementError> {
    run_register_refinement_with_options(args, &RegisterRefinementOptions::default())
}

/// Same as `run_register_refinement`, with explicit `RegisterRefinementOptions` controlling
/// diagnostic unpinned prover opt-in (`allow_unpinned_prover`) and explicit binary path overrides.
pub fn run_register_refinement_with_options(
    args: &RegisterRefinementArgs,
    opts: &RegisterRefinementOptions,
) -> Result<Value, RefinementError> {
    let t0 = Instant::now();

    // Validate target triple & entry name BEFORE touching disk, lowering LLVM x86_64 IR, or
    // executing any prover!
    validate_supported_refinement_target_triple(&args.target_triple)?;
    validate_fn_name(&args.fn_name, "E_LOWER_FAILED")?;

    // If an authenticated native PCC contract binding is supplied, validate its binding to
    // `args.fn_name`, `args.stmt_blake3`, and `args.required_out_bytes` fail-closed up front.
    let (
        mut call_admission_contract,
        effective_stmt_blake3,
        effective_required_out_bytes,
        effective_proof_scope,
        effective_requires_avx2_popcnt,
        effective_requires_avx512bw,
    ) = match &opts.native_pcc_binding {
        None => {
            let eff_avx512 = args.requires_avx512bw;
            let eff_avx2 = if eff_avx512 == Some(true) {
                Some(true)
            } else {
                args.requires_avx2_popcnt
            };
            (
                RefinementCallAdmissionContract::RefinementOnly,
                args.stmt_blake3.clone(),
                args.required_out_bytes,
                args.proof_scope.clone(),
                eff_avx2,
                eff_avx512,
            )
        }
        Some(binding) => {
            if binding.fn_name() != args.fn_name {
                return Err(RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!(
                        "native PCC contract binding fn_name `{}` mismatches register-refinement fn_name `{}`",
                        binding.fn_name(),
                        args.fn_name
                    ),
                ));
            }
            if let Some(arg_stmt) = &args.stmt_blake3 {
                if arg_stmt != binding.stmt_blake3() {
                    return Err(RefinementError::new(
                        E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                        format!(
                            "register-refinement --stmt-blake3 `{arg_stmt}` mismatches authenticated native PCC binding stmt_blake3 `{}`",
                            binding.stmt_blake3()
                        ),
                    ));
                }
            }
            if let Some(arg_out) = args.required_out_bytes {
                if arg_out < binding.required_out_bytes() {
                    return Err(RefinementError::new(
                        E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                        format!(
                            "register-refinement --required-out-bytes ({arg_out}) < authenticated native PCC binding required_out_bytes ({})",
                            binding.required_out_bytes()
                        ),
                    ));
                }
            }
            let eff_out = args
                .required_out_bytes
                .map_or(binding.required_out_bytes(), |b| {
                    b.max(binding.required_out_bytes())
                });
            let eff_scope = match &args.proof_scope {
                Some(s) => Some(s.clone()),
                None => Some(binding.proof_scope().clone()),
            };
            let eff_avx512 = match (args.requires_avx512bw, binding.requires_avx512bw()) {
                (Some(true), _) | (_, true) => Some(true),
                (other, false) => other,
            };
            let eff_avx2 = if eff_avx512 == Some(true) {
                Some(true)
            } else {
                match (args.requires_avx2_popcnt, binding.requires_avx2_popcnt()) {
                    (Some(true), _) | (_, true) => Some(true),
                    (other, false) => other,
                }
            };
            (
                binding.contract().clone(),
                Some(binding.stmt_blake3().to_string()),
                Some(eff_out),
                eff_scope,
                eff_avx2,
                eff_avx512,
            )
        }
    };

    // R41-P2-4: Pre-check predecessor store pin before running lowering/opt/Alive2 so tampered
    // stores or mismatched prior pins fail closed immediately without touching disk. (The
    // authoritative predecessor verification -> merge -> commit is re-executed under an exclusive
    // `ManifestFileLock` after proving succeeds!)
    let _ = verify_prior_store_under_pin(&args.store_path, &args.expected_prior_store_blake3)?;

    let lowered_ref =
        lower_nssa_for_refinement(&args.ref_path, &args.fn_name, &args.target_triple, "reference")?;
    let lowered_impl = lower_nssa_for_refinement(
        &args.impl_path,
        &args.fn_name,
        &args.target_triple,
        "implementation",
    )?;

    // R40-P1-2 & R41-P1-1 & R41-P1-4 & R41-P1-5: Require the authenticated native PCC binding's
    // certified entry hash, raw SSA digest (`hash_pcc_ssa_source(&impl_src)`), AND exact ordered
    // ABI + alignment profile to match BOTH the immutable `impl_src` snapshot and the lowered
    // LLVM IR of BOTH ref and impl BEFORE executing any prover or touching the store!
    if let Some(binding) = &opts.native_pcc_binding {
        if binding.certified_impl_entry_hash() != lowered_impl.content_hash {
            return Err(RefinementError::new(
                E_CALL_NATIVE_IMPL_MISMATCH,
                format!(
                    "native PCC contract binding certified_impl_entry_hash `{}` disagrees with lowered impl_fast_hash `{}` for `{}`",
                    binding.certified_impl_entry_hash(),
                    lowered_impl.content_hash,
                    args.fn_name
                ),
            )
            .with_details(json!({
                "fn_name": args.fn_name,
                "certified_impl_entry_hash": binding.certified_impl_entry_hash(),
                "impl_fast_hash": lowered_impl.content_hash,
                "verified": false,
                "call_admitted": false,
                "store_modified": false,
            })));
        }
        if binding.certified_raw_ssa_blake3() != lowered_impl.raw_ssa_blake3 {
            return Err(RefinementError::new(
                E_CALL_NATIVE_IMPL_MISMATCH,
                format!(
                    "native PCC contract binding certified_raw_ssa_blake3 `{}` disagrees with lowered impl_src raw SSA digest `{}` for `{}`",
                    binding.certified_raw_ssa_blake3(),
                    lowered_impl.raw_ssa_blake3,
                    args.fn_name
                ),
            )
            .with_details(json!({
                "fn_name": args.fn_name,
                "certified_raw_ssa_blake3": binding.certified_raw_ssa_blake3(),
                "actual_raw_ssa_blake3": lowered_impl.raw_ssa_blake3,
                "verified": false,
                "call_admitted": false,
                "store_modified": false,
            })));
        }
        let expected_abi = binding.abi_profile();
        let impl_pcc_abi =
            validate_fixed_unbounded_abi_and_alignments(&lowered_impl.raw_src, &args.fn_name)?;
        let impl_ast_abi = validate_ordered_params_fixed_unbounded_abi(
            &lowered_impl.ordered_params,
            &args.fn_name,
        )?;
        if impl_pcc_abi != expected_abi || impl_ast_abi != expected_abi {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "implementation ABI profile (pcc={impl_pcc_abi:?}, ast={impl_ast_abi:?}) disagrees with native PCC binding ABI profile {expected_abi:?} for `{}`",
                    args.fn_name
                ),
            ));
        }
        let ref_abi = validate_ordered_params_fixed_unbounded_abi(
            &lowered_ref.ordered_params,
            &args.fn_name,
        )?;
        if ref_abi.rdi_align_bytes > expected_abi.rdi_align_bytes
            || ref_abi.rsi_align_bytes > expected_abi.rsi_align_bytes
        {
            return Err(RefinementError::new(
                E_CALL_ABI_SIGNATURE_MISMATCH,
                format!(
                    "reference ABI alignment profile {ref_abi:?} exceeds committed native PCC binding alignment profile {expected_abi:?} for `{}`",
                    args.fn_name
                ),
            ));
        }
        verify_llvm_ir_fixed_unbounded_abi(
            &lowered_ref.llvm_x86_64_ir,
            &args.fn_name,
            expected_abi,
            "reference",
        )?;
        verify_llvm_ir_fixed_unbounded_abi(
            &lowered_impl.llvm_x86_64_ir,
            &args.fn_name,
            expected_abi,
            "implementation",
        )?;
        // R43-P1-4: Prove reference LLVM definedness over the admitted native PCC call domain
        // (total NobleMemSem ops, zero GEP inbounds scaling overflow, bounded rdi/rsi extents)
        // and commit `(ref_required_in_bytes, ref_required_out_bytes, ref_max_n)` into the
        // signed `NativePccFixedOut` call contract!
        let ref_bounds = verify_and_derive_ref_definedness_bounds(
            &lowered_ref.raw_src,
            &args.fn_name,
            binding,
        )?;
        call_admission_contract = binding.contract_with_ref_bounds(ref_bounds)?;
    }

    let (opt_path, opt_overridden) = if let Some(p) = &opts.opt_bin_override {
        (p.clone(), true)
    } else if let Some(dir) = env_override_opt("NOBLE_LLVM21_BIN_DIR") {
        (PathBuf::from(format!("{dir}/opt")), true)
    } else {
        (PathBuf::from(format!("{DEFAULT_LLVM21_BIN_DIR}/opt")), false)
    };

    let (alive_path, alive_overridden) = if let Some(p) = &opts.alive_bin_override {
        (p.clone(), true)
    } else if let Some(bin) = env_override_opt("NOBLE_ALIVE2_BIN") {
        (PathBuf::from(bin), true)
    } else {
        (PathBuf::from(DEFAULT_ALIVE2_BIN), false)
    };

    // Measure SHA-256 and enforce pinning BEFORE executing either binary!
    let opt_measured = resolve_and_verify_prover_binary(
        "opt",
        &opt_path,
        PINNED_LLVM21_STORE_PREFIX,
        PINNED_LLVM21_OPT_SHA256,
        opt_overridden,
        opts.allow_unpinned_prover,
    )?;
    let alive_measured = resolve_and_verify_prover_binary(
        "alive-tv",
        &alive_path,
        PINNED_ALIVE2_STORE_PREFIX,
        PINNED_ALIVE2_BINARY_SHA256,
        alive_overridden,
        opts.allow_unpinned_prover,
    )?;

    let prover_pinned = !opts.allow_unpinned_prover && opt_measured.pinned && alive_measured.pinned;
    let trust_model = if prover_pinned {
        TRUST_MODEL_PINNED_PROVER
    } else {
        TRUST_MODEL_UNPINNED_DEV
    };

    let tmp = TempDirGuard::new("noble_refinement_register")?;
    let ref_raw = tmp.path.join("ref.raw.ll");
    let fast_raw = tmp.path.join("fast.raw.ll");
    let ref_o3 = tmp.path.join("ref.o3.ll");
    let fast_o3 = tmp.path.join("fast.o3.ll");

    std::fs::write(&ref_raw, &lowered_ref.llvm_x86_64_ir)
        .map_err(|e| RefinementError::new("E_IO", format!("failed writing ref.raw.ll: {e}")))?;
    std::fs::write(&fast_raw, &lowered_impl.llvm_x86_64_ir)
        .map_err(|e| RefinementError::new("E_IO", format!("failed writing fast.raw.ll: {e}")))?;

    let mcpu_flag = format!("-mcpu={}", args.target_cpu);
    let ref_raw_s = ref_raw.to_string_lossy().into_owned();
    let fast_raw_s = fast_raw.to_string_lossy().into_owned();
    let ref_o3_s = ref_o3.to_string_lossy().into_owned();
    let fast_o3_s = fast_o3.to_string_lossy().into_owned();

    let scalar_no_vec = args.unroll.is_some_and(|u| u > 0);
    let mut ref_opt_args: Vec<&str> = vec!["-passes=default<O3>"];
    let mut fast_opt_args: Vec<&str> = vec!["-passes=default<O3>"];
    if scalar_no_vec {
        ref_opt_args.push("-mattr=-sse,-sse2,-avx");
        fast_opt_args.push("-mattr=-sse,-sse2,-avx");
    } else {
        ref_opt_args.push(&mcpu_flag);
        fast_opt_args.push(&mcpu_flag);
    }
    ref_opt_args.extend(["-S", &ref_raw_s, "-o", &ref_o3_s]);
    fast_opt_args.extend(["-S", &fast_raw_s, "-o", &fast_o3_s]);

    let (r_rc, _r_out, r_err) = run_cmd_capture(&opt_measured.canonical_path, &ref_opt_args)?;
    if r_rc != 0 {
        return Err(RefinementError::new(
            "E_TOOLCHAIN_FAILED",
            format!("opt -passes=default<O3> failed on reference IR: {r_err}"),
        ));
    }

    let (f_rc, _f_out, f_err) = run_cmd_capture(&opt_measured.canonical_path, &fast_opt_args)?;
    if f_rc != 0 {
        return Err(RefinementError::new(
            "E_TOOLCHAIN_FAILED",
            format!("opt -passes=default<O3> failed on implementation IR: {f_err}"),
        ));
    }

    let ref_o3_text = std::fs::read_to_string(&ref_o3)
        .map_err(|e| RefinementError::new("E_IO", format!("failed reading ref.o3.ll: {e}")))?;
    let fast_o3_text = std::fs::read_to_string(&fast_o3)
        .map_err(|e| RefinementError::new("E_IO", format!("failed reading fast.o3.ll: {e}")))?;

    // Cross-check post-opt LLVM IR signature/alignments against committed ABI profile so `opt`
    // can never silently strengthen `align N` beyond what call admission enforces (`R41-P1-5`).
    if let Some(binding) = &opts.native_pcc_binding {
        let expected_abi = binding.abi_profile();
        verify_llvm_ir_fixed_unbounded_abi(
            &ref_o3_text,
            &args.fn_name,
            expected_abi,
            "reference-o3",
        )?;
        verify_llvm_ir_fixed_unbounded_abi(
            &fast_o3_text,
            &args.fn_name,
            expected_abi,
            "implementation-o3",
        )?;
    }

    // Alive2 does not yet translate LLVM 21 `noalias` pointer parameter attributes;
    // strip `noalias ` only in the Alive2 temp copy when memory buffers are present (buffer
    // disjointness is separately enforced by Noble's affine checker + `AffineNoAliasSound.lean`).
    let stripped_noalias =
        ref_o3_text.contains(" noalias ") || fast_o3_text.contains(" noalias ");
    let (alive_ref_s, alive_fast_s) = if stripped_noalias {
        let ref_alive = tmp.path.join("ref.alive.ll");
        let fast_alive = tmp.path.join("fast.alive.ll");
        std::fs::write(&ref_alive, ref_o3_text.replace(" noalias ", " "))
            .map_err(|e| RefinementError::new("E_IO", format!("failed writing ref.alive.ll: {e}")))?;
        std::fs::write(&fast_alive, fast_o3_text.replace(" noalias ", " "))
            .map_err(|e| RefinementError::new("E_IO", format!("failed writing fast.alive.ll: {e}")))?;
        (
            ref_alive.to_string_lossy().into_owned(),
            fast_alive.to_string_lossy().into_owned(),
        )
    } else {
        (ref_o3_s.clone(), fast_o3_s.clone())
    };

    // Strict directional refinement check in Alive2:
    // source = ref.o3.ll, target = fast.o3.ll  ==>  proves `fast ⊑ ref`!
    let func_flag = format!("--func={}", args.fn_name);
    let mut alive_args: Vec<String> = vec![
        DEFAULT_PRECONDITIONS[0].to_string(),
        DEFAULT_PRECONDITIONS[1].to_string(),
    ];
    if let Some(u) = args.unroll.filter(|&u| u > 0) {
        alive_args.push(format!("--src-unroll={u}"));
        alive_args.push(format!("--tgt-unroll={u}"));
    }
    alive_args.push(func_flag);
    alive_args.push(alive_ref_s);
    alive_args.push(alive_fast_s);
    let alive_arg_refs: Vec<&str> = alive_args.iter().map(String::as_str).collect();
    let (alive_rc, alive_stdout, alive_stderr) =
        run_cmd_capture(&alive_measured.canonical_path, &alive_arg_refs)?;

    let summary = extract_alive2_summary(&alive_stdout);
    if !alive2_output_is_sound(alive_rc, &alive_stdout) {
        return Err(RefinementError::new(
            "E_REFINEMENT_REFUTED",
            format!(
                "Alive2 ({}) refuted directional refinement #{} ⊑ #{} for `{}` (store untouched)",
                alive_measured.version_observed,
                &lowered_impl.content_hash[..16],
                &lowered_ref.content_hash[..16],
                args.fn_name
            ),
        )
        .with_details(json!({
            "fn_name": args.fn_name,
            "target_ref_hash": lowered_ref.content_hash,
            "impl_fast_hash": lowered_impl.content_hash,
            "prover": DEFAULT_PROVER,
            "prover_version": alive_measured.version_observed,
            "prover_version_observed": alive_measured.version_observed,
            "prover_binary_path": alive_measured.canonical_path,
            "prover_binary_sha256": alive_measured.sha256,
            "prover_pinned": prover_pinned,
            "trust_model": trust_model,
            "exit_code": alive_rc,
            "alive2_summary": summary,
            "alive2_stdout": alive_stdout,
            "alive2_stderr": alive_stderr,
            "store_modified": false,
        })));
    }

    let ref_o3_canon = canonicalize_llvm_ir_for_hash(&ref_o3_text);
    let fast_o3_canon = canonicalize_llvm_ir_for_hash(&fast_o3_text);
    let ref_o3_llvm_blake3 = blake3_domain("noble-refinement-o3-ir/v1", ref_o3_canon.as_bytes());
    let impl_o3_llvm_blake3 = blake3_domain("noble-refinement-o3-ir/v1", fast_o3_canon.as_bytes());

    // R41-P1-3: Classify post-opt CFG coverage deterministically. Alive2 `--unroll` is a CFG
    // sink operation, NEVER induction over `rdx_len`: only `LoopFreeBothSides` or
    // `IdenticalOptimizedIr` certify call admission!
    let ref_loop_free = llvm_ir_function_is_loop_free(&ref_o3_text, &args.fn_name)?;
    let impl_loop_free = llvm_ir_function_is_loop_free(&fast_o3_text, &args.fn_name)?;
    let alive2_cfg_coverage = if ref_loop_free && impl_loop_free {
        Alive2CfgCoverage::LoopFreeBothSides
    } else if ref_o3_canon == fast_o3_canon {
        Alive2CfgCoverage::IdenticalOptimizedIr
    } else {
        Alive2CfgCoverage::UnrolledDiagnosticOnly {
            unroll_factor: args.unroll.filter(|&u| u > 0),
        }
    };

    let mut preconditions: Vec<String> = DEFAULT_PRECONDITIONS
        .iter()
        .map(|s| (*s).to_string())
        .collect();
    if let Some(u) = args.unroll.filter(|&u| u > 0) {
        preconditions.push(format!("--src-unroll={u}"));
        preconditions.push(format!("--tgt-unroll={u}"));
    }
    if stripped_noalias {
        preconditions.push("--noble-affine-noalias-disjoint".to_string());
    }
    validate_proof_scope_against_unroll_preconditions(
        &args.fn_name,
        &preconditions,
        effective_proof_scope.as_ref(),
    )?;

    let proof_payload = json!({
        "prover": DEFAULT_PROVER,
        "prover_version": alive_measured.version_observed,
        "prover_binary_path": alive_measured.canonical_path,
        "prover_binary_sha256": alive_measured.sha256,
        "prover_version_observed": alive_measured.version_observed,
        "opt_binary_path": opt_measured.canonical_path,
        "opt_binary_sha256": opt_measured.sha256,
        "opt_version_observed": opt_measured.version_observed,
        "prover_pinned": prover_pinned,
        "trust_model": trust_model,
        "direction": REFINEMENT_DIRECTION_REFINES,
        "fn_name": args.fn_name,
        "target_ref_hash": lowered_ref.content_hash,
        "impl_fast_hash": lowered_impl.content_hash,
        "target_triple": args.target_triple,
        "target_cpu": args.target_cpu,
        "fast_math": false,
        "preconditions": preconditions,
        "ref_o3_llvm_blake3": ref_o3_llvm_blake3,
        "impl_o3_llvm_blake3": impl_o3_llvm_blake3,
        "alive2_cfg_coverage": alive2_cfg_coverage,
        "assurance_tier": args.assurance_tier,
        "pcc_proof_cache_key": args.pcc_proof_cache_key,
        "proof_scope": effective_proof_scope,
        "stmt_blake3": effective_stmt_blake3,
        "required_out_bytes": effective_required_out_bytes,
        "call_admission_contract": call_admission_contract,
        "requires_avx2_popcnt": effective_requires_avx2_popcnt,
        "requires_avx512bw": effective_requires_avx512bw,
        "alive2_stdout": alive_stdout,
    });
    let proof_bytes = serde_json::to_vec(&proof_payload).unwrap_or_default();
    let proof_blake3 = blake3_domain(REFINEMENT_PROOF_DOMAIN, &proof_bytes);

    let mut record = RefinementRecord {
        fn_name: args.fn_name.clone(),
        target_ref_hash: lowered_ref.content_hash.clone(),
        impl_fast_hash: lowered_impl.content_hash.clone(),
        direction: REFINEMENT_DIRECTION_REFINES.to_string(),
        prover: DEFAULT_PROVER.to_string(),
        prover_version: alive_measured.version_observed.clone(),
        target_triple: args.target_triple.clone(),
        target_cpu: args.target_cpu.clone(),
        fast_math: false,
        preconditions,
        alive2_summary: summary,
        ref_o3_llvm_blake3,
        impl_o3_llvm_blake3,
        alive2_cfg_coverage,
        proof_blake3,
        assurance_tier: args.assurance_tier.clone(),
        pcc_proof_cache_key: args.pcc_proof_cache_key.clone(),
        proof_scope: effective_proof_scope,
        stmt_blake3: effective_stmt_blake3,
        required_out_bytes: effective_required_out_bytes,
        call_admission_contract,
        requires_avx2_popcnt: effective_requires_avx2_popcnt,
        requires_avx512bw: effective_requires_avx512bw,
        prover_binary_path: Some(alive_measured.canonical_path.clone()),
        prover_binary_sha256: Some(alive_measured.sha256.clone()),
        prover_version_observed: Some(alive_measured.version_observed.clone()),
        opt_binary_path: Some(opt_measured.canonical_path.clone()),
        opt_binary_sha256: Some(opt_measured.sha256.clone()),
        opt_version_observed: Some(opt_measured.version_observed.clone()),
        prover_pinned,
        trust_model: Some(trust_model.to_string()),
        record_blake3: String::new(),
    };
    record.record_blake3 = compute_record_blake3(&record);

    // R41-P2-4: Exclusive lock across predecessor verification -> merge -> atomic commit!
    let (store, deduplicated) =
        merge_and_commit_store_locked(&args.store_path, &args.expected_prior_store_blake3, &record)?;

    let rel_op = record
        .proof_scope
        .as_ref()
        .map(ProofScope::format_relation_op)
        .unwrap_or_else(|| "⊑".to_string());
    // Derive from FULL admission policy (`R42-P1-C`): diagnostic/unpinned registration
    // (`prover_pinned == false`) OR `UnrolledDiagnosticOnly` CFG coverage MUST NEVER emit
    // `verified: true`, `diagnostic_only: false`, `admissible_for_pinned_resolution: true`, or
    // `native_pcc_call_admissible: true`!
    let verified_complete =
        record.prover_pinned && record.alive2_cfg_coverage.is_call_admissible();
    let native_pcc_call_admissible = verified_complete
        && record
            .call_admission_contract
            .is_native_pcc_call_admissible();
    let outcome = if verified_complete {
        "registered_verified"
    } else {
        "registered_diagnostic_only"
    };
    let elapsed_ms = t0.elapsed().as_millis() as u64;
    Ok(json!({
        "status": "ok",
        "verified": verified_complete,
        "diagnostic_only": !verified_complete,
        "admissible_for_pinned_resolution": verified_complete,
        "native_pcc_call_admissible": native_pcc_call_admissible,
        "alive2_cfg_coverage": record.alive2_cfg_coverage,
        "call_admission_contract": record.call_admission_contract,
        "outcome": outcome,
        "schema": REFINEMENT_STORE_SCHEMA,
        "store_path": args.store_path.display().to_string(),
        "store_blake3": store.store_blake3,
        "store_record_count": store.records.len(),
        "deduplicated": deduplicated,
        "ref_lowering_backend": lowered_ref.lowering_backend,
        "impl_lowering_backend": lowered_impl.lowering_backend,
        "target_ref_short": short_hash_tag(&record.target_ref_hash),
        "impl_fast_short": short_hash_tag(&record.impl_fast_hash),
        "relation": format!("{} {} {}", short_hash_tag(&record.impl_fast_hash), rel_op, short_hash_tag(&record.target_ref_hash)),
        "proof_scope": record.proof_scope,
        "prover_pinned": record.prover_pinned,
        "trust_model": record.trust_model,
        "prover_binary_path": record.prover_binary_path,
        "prover_binary_sha256": record.prover_binary_sha256,
        "prover_version_observed": record.prover_version_observed,
        "opt_binary_path": record.opt_binary_path,
        "opt_binary_sha256": record.opt_binary_sha256,
        "opt_version_observed": record.opt_version_observed,
        "record": record,
        "elapsed_ms": elapsed_ms,
    }))
}

// ---------------------------------------------------------------------------
// 2. `resolve-pinned`
// ---------------------------------------------------------------------------

/// Explicit consumer-trusted admission policy authenticating BOTH an external refinement store
/// snapshot (`expected_store_blake3`) AND exact prover/optimizer binary SHA-256 pins
/// (`pinned_prover_sha256`, `pinned_opt_sha256`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct TrustedRefinementStorePolicy {
    /// Expected full 64-hex BLAKE3 digest of the loaded `RefinementStore` snapshot.
    pub expected_store_blake3: String,
    /// Expected full 64-hex lowercase SHA-256 digest of the executed Alive2 (`alive-tv`) binary.
    pub pinned_prover_sha256: String,
    /// Expected full 64-hex lowercase SHA-256 digest of the executed LLVM `opt` binary.
    pub pinned_opt_sha256: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PinPolicy<'a> {
    /// Default compiled-in release pins (`PINNED_ALIVE2_BINARY_SHA256`, `PINNED_LLVM21_OPT_SHA256`).
    /// Fails closed with `E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED` whenever either compiled-in pin
    /// is `None`.
    CompiledIn,
    /// Explicit consumer-supplied pins validated alongside `expected_store_blake3`.
    ConsumerTrusted {
        pinned_prover_sha256: &'a str,
        pinned_opt_sha256: &'a str,
    },
}

struct ValidatedTrustedStorePolicy<'a> {
    expected_store_blake3: String,
    pins: PinPolicy<'a>,
}

fn validate_trusted_store_policy<'a>(
    policy: &'a TrustedRefinementStorePolicy,
) -> Result<ValidatedTrustedStorePolicy<'a>, RefinementError> {
    let TrustedRefinementStorePolicy {
        expected_store_blake3,
        pinned_prover_sha256,
        pinned_opt_sha256,
    } = policy;

    let norm_store = normalize_hex_hash(expected_store_blake3, "expected-store-blake3")?;
    if norm_store.len() != 64 {
        return Err(RefinementError::new(
            "E_INVALID_HASH",
            format!(
                "TrustedRefinementStorePolicy.expected_store_blake3 `{expected_store_blake3}` must be a full 64-hex BLAKE3 digest"
            ),
        ));
    }
    if !is_valid_sha256_hex(pinned_prover_sha256) {
        return Err(RefinementError::new(
            E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED,
            "TrustedRefinementStorePolicy.pinned_prover_sha256 must be a valid 64-hex lowercase SHA-256 digest",
        )
        .with_details(json!({
            "tool_name": "alive-tv",
            "verified": false,
            "call_admitted": false,
        })));
    }
    if !is_valid_sha256_hex(pinned_opt_sha256) {
        return Err(RefinementError::new(
            E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED,
            "TrustedRefinementStorePolicy.pinned_opt_sha256 must be a valid 64-hex lowercase SHA-256 digest",
        )
        .with_details(json!({
            "tool_name": "opt",
            "verified": false,
            "call_admitted": false,
        })));
    }
    Ok(ValidatedTrustedStorePolicy {
        expected_store_blake3: norm_store,
        pins: PinPolicy::ConsumerTrusted {
            pinned_prover_sha256: pinned_prover_sha256.as_str(),
            pinned_opt_sha256: pinned_opt_sha256.as_str(),
        },
    })
}

fn verify_store_matches_expected_blake3(
    store: &RefinementStore,
    expected_store_blake3: &str,
) -> Result<(), RefinementError> {
    if store.store_blake3 != expected_store_blake3 {
        return Err(RefinementError::new(
            "E_STORE_TAMPERED",
            format!(
                "refinement store_blake3 {} != expected {}",
                store.store_blake3, expected_store_blake3
            ),
        )
        .with_details(json!({
            "actual_store_blake3": store.store_blake3,
            "expected_store_blake3": expected_store_blake3,
            "verified": false,
            "call_admitted": false,
        })));
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ResolutionMode<'a> {
    /// Production resolution / checked-call admission: strictly requires pinned release prover
    /// provenance (`prover_pinned == true`, `trust_model == "pinned-prover"`, valid 64-hex
    /// pin-matching `prover_binary_sha256` & `opt_binary_sha256`, Nix-store-anchored binary paths,
    /// and non-empty observed versions). Fails closed with `E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED`
    /// if the effective prover/opt SHA-256 pin is `None`, and rejects diagnostic (`unpinned-dev`)
    /// or legacy-unattested records fail-closed with `E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE`.
    PinnedOnly(PinPolicy<'a>),
    /// Diagnostic-only inspection: permits reading diagnostic (`unpinned-dev`) or legacy records
    /// for debugging, NEVER sets `verified: true` and NEVER sets `call_admitted: true`.
    DiagnosticInspection,
}

fn reject_diagnostic_record(rec: &RefinementRecord, reason: &str) -> RefinementError {
    RefinementError::new(
        E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE,
        format!(
            "refinement record for `{}` is not admissible for pinned resolution or checked-call admission: {reason}",
            rec.fn_name
        ),
    )
    .with_details(json!({
        "fn_name": rec.fn_name,
        "target_ref_hash": rec.target_ref_hash,
        "impl_fast_hash": rec.impl_fast_hash,
        "prover_pinned": rec.prover_pinned,
        "trust_model": rec.trust_model,
        "prover_binary_path": rec.prover_binary_path,
        "prover_binary_sha256": rec.prover_binary_sha256,
        "opt_binary_path": rec.opt_binary_path,
        "opt_binary_sha256": rec.opt_binary_sha256,
        "reason": reason,
        "verified": false,
        "call_admitted": false,
    }))
}

fn reject_prover_pin_not_configured(
    rec: &RefinementRecord,
    tool_name: &str,
    reason: &str,
) -> RefinementError {
    RefinementError::new(
        E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED,
        format!(
            "cannot admit refinement record for `{}`: {tool_name} release SHA-256 pin is not configured ({reason})",
            rec.fn_name
        ),
    )
    .with_details(json!({
        "fn_name": rec.fn_name,
        "tool_name": tool_name,
        "target_ref_hash": rec.target_ref_hash,
        "impl_fast_hash": rec.impl_fast_hash,
        "prover_binary_path": rec.prover_binary_path,
        "prover_binary_sha256": rec.prover_binary_sha256,
        "opt_binary_path": rec.opt_binary_path,
        "opt_binary_sha256": rec.opt_binary_sha256,
        "reason": reason,
        "verified": false,
        "call_admitted": false,
    }))
}

/// Strictly enforces pinned prover provenance for ordinary resolution and checked-call admission.
/// Rejects diagnostic (`unpinned-dev` / `!prover_pinned`) and legacy-unattested records fail-closed
/// with `E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE`, and FAILS CLOSED with
/// `E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED` whenever the effective `opt` or `alive-tv` SHA-256
/// pin is `None` (exhaustive destructuring, zero `..` wildcards).
fn check_record_pinned_provenance(
    rec: &RefinementRecord,
    pins: PinPolicy<'_>,
) -> Result<(), RefinementError> {
    let RefinementRecord {
        fn_name: _,
        target_ref_hash: _,
        impl_fast_hash: _,
        direction: _,
        prover: _,
        prover_version: _,
        target_triple: _,
        target_cpu: _,
        fast_math: _,
        preconditions: _,
        alive2_summary: _,
        ref_o3_llvm_blake3: _,
        impl_o3_llvm_blake3: _,
        alive2_cfg_coverage: _,
        proof_blake3: _,
        assurance_tier: _,
        pcc_proof_cache_key: _,
        proof_scope: _,
        stmt_blake3: _,
        required_out_bytes: _,
        call_admission_contract: _,
        requires_avx2_popcnt: _,
        requires_avx512bw: _,
        prover_binary_path,
        prover_binary_sha256,
        prover_version_observed,
        opt_binary_path,
        opt_binary_sha256,
        opt_version_observed,
        prover_pinned,
        trust_model,
        record_blake3: _,
    } = rec;

    let (effective_prover_pin, effective_opt_pin) = match pins {
        PinPolicy::CompiledIn => (PINNED_ALIVE2_BINARY_SHA256, PINNED_LLVM21_OPT_SHA256),
        PinPolicy::ConsumerTrusted {
            pinned_prover_sha256,
            pinned_opt_sha256,
        } => (Some(pinned_prover_sha256), Some(pinned_opt_sha256)),
    };

    if !*prover_pinned {
        return Err(reject_diagnostic_record(
            rec,
            "record has prover_pinned=false (diagnostic or legacy-unattested record)",
        ));
    }
    if trust_model.as_deref() != Some(TRUST_MODEL_PINNED_PROVER) {
        return Err(reject_diagnostic_record(
            rec,
            "record trust_model is not `pinned-prover`",
        ));
    }
    let Some(prover_sha) = prover_binary_sha256.as_deref() else {
        return Err(reject_diagnostic_record(
            rec,
            "record is missing attested prover_binary_sha256",
        ));
    };
    if !is_valid_sha256_hex(prover_sha) {
        return Err(reject_diagnostic_record(
            rec,
            "record prover_binary_sha256 is not a valid 64-hex lowercase SHA-256 digest",
        ));
    }
    let Some(opt_sha) = opt_binary_sha256.as_deref() else {
        return Err(reject_diagnostic_record(
            rec,
            "record is missing attested opt_binary_sha256",
        ));
    };
    if !is_valid_sha256_hex(opt_sha) {
        return Err(reject_diagnostic_record(
            rec,
            "record opt_binary_sha256 is not a valid 64-hex lowercase SHA-256 digest",
        ));
    }
    let Some(pinned_opt_sha) = effective_opt_pin.filter(|s| is_valid_sha256_hex(s)) else {
        return Err(reject_prover_pin_not_configured(
            rec,
            "opt",
            "effective LLVM opt release SHA-256 pin is None (never skipping digest check)",
        ));
    };
    if opt_sha != pinned_opt_sha {
        return Err(reject_diagnostic_record(
            rec,
            "record opt_binary_sha256 does not match pinned opt SHA-256",
        ));
    }
    let Some(pinned_alive_sha) = effective_prover_pin.filter(|s| is_valid_sha256_hex(s)) else {
        return Err(reject_prover_pin_not_configured(
            rec,
            "alive-tv",
            "effective Alive2 prover release SHA-256 pin is None (never skipping digest check; supply an authenticated TrustedRefinementStorePolicy or compile in PINNED_ALIVE2_BINARY_SHA256)",
        ));
    };
    if prover_sha != pinned_alive_sha {
        return Err(reject_diagnostic_record(
            rec,
            "record prover_binary_sha256 does not match pinned Alive2 prover SHA-256",
        ));
    }
    let Some(prover_path) = prover_binary_path.as_deref() else {
        return Err(reject_diagnostic_record(
            rec,
            "record is missing attested prover_binary_path",
        ));
    };
    if !prover_path.starts_with(PINNED_ALIVE2_STORE_PREFIX)
        || prover_path.contains("/../")
        || prover_path.ends_with("/..")
    {
        return Err(reject_diagnostic_record(
            rec,
            "record prover_binary_path is not anchored in PINNED_ALIVE2_STORE_PREFIX",
        ));
    }
    let Some(opt_path) = opt_binary_path.as_deref() else {
        return Err(reject_diagnostic_record(
            rec,
            "record is missing attested opt_binary_path",
        ));
    };
    if !opt_path.starts_with(PINNED_LLVM21_STORE_PREFIX)
        || opt_path.contains("/../")
        || opt_path.ends_with("/..")
    {
        return Err(reject_diagnostic_record(
            rec,
            "record opt_binary_path is not anchored in PINNED_LLVM21_STORE_PREFIX",
        ));
    }
    if prover_version_observed
        .as_deref()
        .is_none_or(|v| v.trim().is_empty())
    {
        return Err(reject_diagnostic_record(
            rec,
            "record is missing non-empty prover_version_observed",
        ));
    }
    if opt_version_observed
        .as_deref()
        .is_none_or(|v| v.trim().is_empty())
    {
        return Err(reject_diagnostic_record(
            rec,
            "record is missing non-empty opt_version_observed",
        ));
    }
    Ok(())
}

fn check_record_preconditions(rec: &RefinementRecord) -> Result<(), RefinementError> {
    validate_supported_refinement_target_triple(&rec.target_triple)?;
    if rec.prover != DEFAULT_PROVER {
        return Err(RefinementError::new(
            "E_PRECONDITION_MISMATCH",
            format!(
                "unsupported prover `{}` (expected `{}`)",
                rec.prover, DEFAULT_PROVER
            ),
        ));
    }
    if rec.fast_math {
        return Err(RefinementError::new(
            "E_PRECONDITION_MISMATCH",
            "refinement record enables fast_math=true, but strict IEEE/UB-free build requires fast_math=false",
        ));
    }
    for req in DEFAULT_PRECONDITIONS {
        if !rec.preconditions.iter().any(|p| p == req) {
            return Err(RefinementError::new(
                "E_PRECONDITION_MISMATCH",
                format!("refinement record missing required precondition `{req}`"),
            ));
        }
    }
    Ok(())
}

fn extract_bounded_unroll_limit(preconditions: &[String]) -> Result<Option<u64>, RefinementError> {
    let mut min_bound: Option<u64> = None;
    for pre in preconditions {
        for prefix in ["--src-unroll=", "--tgt-unroll="] {
            if let Some(raw_u) = pre.strip_prefix(prefix) {
                let u = raw_u.parse::<u64>().map_err(|_| {
                    RefinementError::new(
                        "E_PRECONDITION_MISMATCH",
                        format!("malformed unroll precondition `{pre}`"),
                    )
                })?;
                min_bound = Some(min_bound.map_or(u, |cur| cur.min(u)));
            }
        }
    }
    Ok(min_bound)
}

/// Fail closed if a record or registration claims a `proof_scope` wider than an actual
/// bounded `--src-unroll=<U>` / `--tgt-unroll=<U>` check.
fn validate_proof_scope_against_unroll_preconditions(
    fn_name: &str,
    preconditions: &[String],
    proof_scope: Option<&ProofScope>,
) -> Result<Option<u64>, RefinementError> {
    let unroll_bound = extract_bounded_unroll_limit(preconditions)?;
    if let (Some(u), Some(scope)) = (unroll_bound, proof_scope) {
        match scope {
            ProofScope::Unbounded {
                max_admissible_len: _,
            } => {
                return Err(RefinementError::new(
                    "E_REFINEMENT_SCOPE_EXCEEDED",
                    format!(
                        "refinement for `{fn_name}` was checked under bounded unroll limit {u} and cannot claim ProofScope::Unbounded"
                    ),
                )
                .with_details(json!({
                    "fn_name": fn_name,
                    "bounded_unroll_limit": u,
                    "proof_scope": scope,
                })));
            }
            ProofScope::LoopFree => {
                return Err(RefinementError::new(
                    "E_REFINEMENT_SCOPE_EXCEEDED",
                    format!(
                        "refinement for `{fn_name}` was checked under bounded unroll limit {u} and cannot claim ProofScope::LoopFree"
                    ),
                )
                .with_details(json!({
                    "fn_name": fn_name,
                    "bounded_unroll_limit": u,
                    "proof_scope": scope,
                })));
            }
            ProofScope::Bounded { lengths } => {
                if let Some(&excess) = lengths.iter().find(|&&l| l > u) {
                    return Err(RefinementError::new(
                        "E_REFINEMENT_SCOPE_EXCEEDED",
                        format!(
                            "refinement for `{fn_name}` claims bounded length {excess} exceeding actual unroll limit {u}"
                        ),
                    )
                    .with_details(json!({
                        "fn_name": fn_name,
                        "bounded_unroll_limit": u,
                        "excess_claimed_len": excess,
                        "proof_scope": scope,
                    })));
                }
            }
        }
    }
    Ok(unroll_bound)
}

fn check_call_len_scope(rec: &RefinementRecord, call_len: Option<u64>) -> Result<(), RefinementError> {
    // Always fail closed if `proof_scope` claims wider than an actual bounded unroll check!
    let unroll_bound = validate_proof_scope_against_unroll_preconditions(
        &rec.fn_name,
        &rec.preconditions,
        rec.proof_scope.as_ref(),
    )?;

    let Some(n) = call_len else {
        return Ok(());
    };

    // Enforce BOTH `proof_scope` AND any bounded unroll limit — never allow `proof_scope` to
    // override or widen past an actual `--src-unroll=<U>` / `--tgt-unroll=<U>` check!
    if let Some(u) = unroll_bound {
        if n > u {
            return Err(RefinementError::new(
                "E_REFINEMENT_SCOPE_EXCEEDED",
                format!(
                    "call length {n} exceeds bounded unroll limit {u} for `{}` (re-prove without bounded unroll)",
                    rec.fn_name
                ),
            )
            .with_details(json!({
                "fn_name": rec.fn_name,
                "call_len": n,
                "bounded_unroll_limit": u,
                "proof_scope": rec.proof_scope,
                "target_ref_hash": rec.target_ref_hash,
                "impl_fast_hash": rec.impl_fast_hash,
            })));
        }
    }

    if let Some(scope) = &rec.proof_scope {
        if !scope.admits_call_len(n) {
            return Err(RefinementError::new(
                "E_REFINEMENT_SCOPE_EXCEEDED",
                format!(
                    "call length {n} exceeds proved scope {} for `{}` ({} ⊑ {})",
                    scope.format_relation_op(),
                    rec.fn_name,
                    short_hash_tag(&rec.impl_fast_hash),
                    short_hash_tag(&rec.target_ref_hash)
                ),
            )
            .with_details(json!({
                "fn_name": rec.fn_name,
                "call_len": n,
                "proof_scope": scope,
                "target_ref_hash": rec.target_ref_hash,
                "impl_fast_hash": rec.impl_fast_hash,
            })));
        }
    }
    Ok(())
}

/// Enforces complete Alive2 CFG coverage (`LoopFreeBothSides` or `IdenticalOptimizedIr`) on
/// verified pinned resolution (`R42-P1-C`, exhaustive match with zero `..` wildcards).
///
/// `UnrolledDiagnosticOnly` ALWAYS fails closed with `E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED` so
/// ordinary pinned resolution can NEVER emit `verified: true` / `diagnostic_only: false` /
/// `scope_admitted: true` for a bounded-unroll diagnostic record!
fn check_record_complete_cfg_coverage(rec: &RefinementRecord) -> Result<(), RefinementError> {
    match &rec.alive2_cfg_coverage {
        Alive2CfgCoverage::LoopFreeBothSides => Ok(()),
        Alive2CfgCoverage::IdenticalOptimizedIr => {
            if rec.ref_o3_llvm_blake3 != rec.impl_o3_llvm_blake3 {
                return Err(RefinementError::new(
                    "E_STORE_TAMPERED",
                    format!(
                        "refinement record `{}` claims IdenticalOptimizedIr while ref_o3_llvm_blake3 != impl_o3_llvm_blake3",
                        rec.fn_name
                    ),
                ));
            }
            Ok(())
        }
        Alive2CfgCoverage::UnrolledDiagnosticOnly { unroll_factor } => Err(RefinementError::new(
            E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED,
            format!(
                "refinement record `{}` has Alive2CfgCoverage::UnrolledDiagnosticOnly (unroll_factor={unroll_factor:?}): bounded Alive2 CFG unrolling is diagnostic only and cannot resolve as verified",
                rec.fn_name
            ),
        )
        .with_details(json!({
            "fn_name": rec.fn_name,
            "target_ref_hash": rec.target_ref_hash,
            "impl_fast_hash": rec.impl_fast_hash,
            "alive2_cfg_coverage": rec.alive2_cfg_coverage,
            "verified": false,
            "diagnostic_only": true,
            "scope_admitted": false,
            "call_admitted": false,
        }))),
    }
}

/// Unified single source of truth for ISA and OS XCR0 requirements across JSON disclosure and
/// call admission, derived directly from [`ProofMode::required_isa`] (`R43-P2-5`).
fn derive_effective_isa_requirements(
    rec: &RefinementRecord,
    contract_semantics_blake3: Option<&str>,
) -> ProofModeIsaRequirements {
    let sem_from_contract =
        contract_semantics_blake3.or(match &rec.call_admission_contract {
            RefinementCallAdmissionContract::NativePccFixedOut {
                code_blake3: _,
                stmt_blake3: _,
                semantics_blake3,
                export_blake3: _,
                certified_impl_entry_hash: _,
                certified_raw_ssa_blake3: _,
                native_max_admissible_len: _,
                required_out_bytes: _,
                required_stack_bytes: _,
                rdi_align_bytes: _,
                rsi_align_bytes: _,
                ref_required_in_bytes: _,
                ref_required_out_bytes: _,
                ref_max_n: _,
                independent_kernel_verified: _,
            } => Some(semantics_blake3.as_ref()),
            RefinementCallAdmissionContract::RefinementOnly => None,
        });
    let mode = if rec.requires_avx512bw == Some(true)
        || sem_from_contract.is_some_and(|s| ANCHORED_AVX512_SOURCE_CLOSURE == Some(s))
    {
        ProofMode::Avx512Unbounded
    } else if rec.requires_avx2_popcnt == Some(true)
        || sem_from_contract.is_some_and(|s| ANCHORED_AVX2_SOURCE_CLOSURE == Some(s))
    {
        ProofMode::Avx2Unbounded
    } else {
        ProofMode::Unbounded
    };
    mode.required_isa()
}

fn format_resolved_record_json(
    store: &RefinementStore,
    rec: &RefinementRecord,
    args: &ResolvePinnedArgs,
    explicit_pin: bool,
    mode: ResolutionMode<'_>,
) -> Value {
    let rel_op = rec
        .proof_scope
        .as_ref()
        .map(ProofScope::format_relation_op)
        .unwrap_or_else(|| "⊑".to_string());
    let isa_req = derive_effective_isa_requirements(rec, None);
    let isa_requires_avx2_popcnt = isa_req.requires_avx2 && isa_req.requires_popcnt;
    match mode {
        ResolutionMode::PinnedOnly(pins) => json!({
            "status": "ok",
            "verified": true,
            "pinned": explicit_pin,
            "store_authenticated": matches!(
                pins,
                PinPolicy::ConsumerTrusted {
                    pinned_prover_sha256: _,
                    pinned_opt_sha256: _,
                }
            ),
            "diagnostic_only": false,
            "fn_name": rec.fn_name,
            "alive2_cfg_coverage": rec.alive2_cfg_coverage,
            "call_admission_contract": rec.call_admission_contract,
            "prover_pinned": rec.prover_pinned,
            "trust_model": rec.trust_model,
            "direction": rec.direction,
            "store_blake3": store.store_blake3,
            "target_ref_hash": rec.target_ref_hash,
            "impl_fast_hash": rec.impl_fast_hash,
            "target_ref_short": short_hash_tag(&rec.target_ref_hash),
            "impl_fast_short": short_hash_tag(&rec.impl_fast_hash),
            "relation": format!("{} {} {}", short_hash_tag(&rec.impl_fast_hash), rel_op, short_hash_tag(&rec.target_ref_hash)),
            "proof_scope": rec.proof_scope,
            "requires_avx2": isa_req.requires_avx2,
            "requires_popcnt": isa_req.requires_popcnt,
            "requires_avx2_popcnt": isa_requires_avx2_popcnt,
            "requires_avx512bw": isa_req.requires_avx512bw,
            "max_admissible_len_str": rec.proof_scope.as_ref().and_then(ProofScope::max_admissible_len_str),
            "call_len_checked": args.call_len,
            "call_len_checked_str": args.call_len.map(|n| n.to_string()),
            "scope_admitted": true,
            "record": rec,
        }),
        ResolutionMode::DiagnosticInspection => json!({
            "status": "diagnostic",
            "verified": false,
            "call_admitted": false,
            "diagnostic_only": true,
            "fn_name": rec.fn_name,
            "alive2_cfg_coverage": rec.alive2_cfg_coverage,
            "call_admission_contract": rec.call_admission_contract,
            "pinned": explicit_pin,
            "prover_pinned": rec.prover_pinned,
            "trust_model": rec.trust_model,
            "direction": rec.direction,
            "store_blake3": store.store_blake3,
            "target_ref_hash": rec.target_ref_hash,
            "impl_fast_hash": rec.impl_fast_hash,
            "target_ref_short": short_hash_tag(&rec.target_ref_hash),
            "impl_fast_short": short_hash_tag(&rec.impl_fast_hash),
            "relation": format!("{} {} {}", short_hash_tag(&rec.impl_fast_hash), rel_op, short_hash_tag(&rec.target_ref_hash)),
            "proof_scope": rec.proof_scope,
            "requires_avx2": isa_req.requires_avx2,
            "requires_popcnt": isa_req.requires_popcnt,
            "requires_avx2_popcnt": isa_requires_avx2_popcnt,
            "requires_avx512bw": isa_req.requires_avx512bw,
            "max_admissible_len_str": rec.proof_scope.as_ref().and_then(ProofScope::max_admissible_len_str),
            "call_len_checked": args.call_len,
            "call_len_checked_str": args.call_len.map(|n| n.to_string()),
            "scope_admitted": false,
            "record": rec,
        }),
    }
}

/// Resolves a pinned verified implementation for `#H_ref` from an already-loaded, digest-verified
/// in-memory `RefinementStore` snapshot (zero second disk read / zero TOCTOU!) using the
/// supplied `PinPolicy`.
fn resolve_pinned_in_store(
    store: &RefinementStore,
    args: &ResolvePinnedArgs,
    pins: PinPolicy<'_>,
) -> Result<(Value, RefinementRecord), RefinementError> {
    resolve_in_store_with_mode(store, args, ResolutionMode::PinnedOnly(pins))
}

#[cfg(test)]
fn resolve_pinned_in_store_with_policy(
    store: &RefinementStore,
    args: &ResolvePinnedArgs,
    policy: &TrustedRefinementStorePolicy,
) -> Result<(Value, RefinementRecord), RefinementError> {
    let validated = validate_trusted_store_policy(policy)?;
    verify_store_matches_expected_blake3(store, &validated.expected_store_blake3)?;
    resolve_pinned_in_store(store, args, validated.pins)
}

fn resolve_in_store_with_mode(
    store: &RefinementStore,
    args: &ResolvePinnedArgs,
    mode: ResolutionMode<'_>,
) -> Result<(Value, RefinementRecord), RefinementError> {
    validate_supported_refinement_target_triple(&args.target_triple)?;
    if let Some(req_fn) = &args.fn_name {
        validate_fn_name(req_fn, E_REFINEMENT_ENTRY_MISMATCH)?;
    }
    let ref_q = normalize_hex_hash(&args.ref_hash, "ref-hash")?;
    let pin_q = match &args.pin {
        Some(p) => Some(normalize_hex_hash(p, "pin")?),
        None => None,
    };

    if let Some(pin_hex) = &pin_q {
        let forward_matches: Vec<&RefinementRecord> = store
            .records
            .iter()
            .filter(|r| {
                hash_matches(&r.target_ref_hash, &ref_q) && hash_matches(&r.impl_fast_hash, pin_hex)
            })
            .collect();

        if forward_matches.is_empty() {
            // Check whether caller attempted to reverse an existing directed proof!
            let reverse_exists = store.records.iter().any(|r| {
                hash_matches(&r.target_ref_hash, pin_hex) && hash_matches(&r.impl_fast_hash, &ref_q)
            });
            if reverse_exists {
                return Err(RefinementError::new(
                    "E_REFINEMENT_DIRECTION",
                    format!(
                        "directed refinement is asymmetric: store proves {} ⊑ {}, NOT reverse {} ⊑ {}",
                        short_hash_tag(&ref_q),
                        short_hash_tag(pin_hex),
                        short_hash_tag(pin_hex),
                        short_hash_tag(&ref_q),
                    ),
                )
                .with_details(json!({
                    "requested_ref_hash": ref_q,
                    "requested_pin": pin_hex,
                    "reverse_proof_present": true,
                })));
            }
            return Err(RefinementError::new(
                "E_REFINEMENT_NOT_FOUND",
                format!(
                    "no verified refinement record found for pin {} ⊑ {}",
                    short_hash_tag(pin_hex),
                    short_hash_tag(&ref_q)
                ),
            ));
        }

        let target_matches: Vec<&RefinementRecord> = forward_matches
            .iter()
            .copied()
            .filter(|r| r.target_cpu == args.target_cpu && r.target_triple == args.target_triple)
            .collect();

        if target_matches.is_empty() {
            let available: Vec<Value> = forward_matches
                .iter()
                .map(|r| {
                    json!({
                        "fn_name": r.fn_name,
                        "target_triple": r.target_triple,
                        "target_cpu": r.target_cpu,
                    })
                })
                .collect();
            return Err(RefinementError::new(
                "E_TARGET_MISMATCH",
                format!(
                    "refinement record exists for {} ⊑ {}, but not for target ({}, cpu={})",
                    short_hash_tag(pin_hex),
                    short_hash_tag(&ref_q),
                    args.target_triple,
                    args.target_cpu
                ),
            )
            .with_details(json!({
                "requested_target_triple": args.target_triple,
                "requested_target_cpu": args.target_cpu,
                "available_targets": available,
            })));
        }

        // Key lookup on full 5-tuple `(target_ref_hash, impl_fast_hash, fn_name, target_triple,
        // target_cpu)` (`R39-P1-2`): enforce exact `rec.fn_name == req_fn` whenever supplied!
        let entry_matches: Vec<&RefinementRecord> = match &args.fn_name {
            Some(req_fn) => {
                let matched: Vec<&RefinementRecord> = target_matches
                    .iter()
                    .copied()
                    .filter(|r| r.fn_name == *req_fn)
                    .collect();
                if matched.is_empty() {
                    let available_entries: Vec<&str> =
                        target_matches.iter().map(|r| r.fn_name.as_str()).collect();
                    return Err(RefinementError::new(
                        E_REFINEMENT_ENTRY_MISMATCH,
                        format!(
                            "refinement record for {} ⊑ {} does not match requested entry fn_name `{req_fn}` (available: {:?})",
                            short_hash_tag(pin_hex),
                            short_hash_tag(&ref_q),
                            available_entries
                        ),
                    )
                    .with_details(json!({
                        "requested_fn_name": req_fn,
                        "available_fn_names": available_entries,
                        "requested_ref_hash": ref_q,
                        "requested_pin": pin_hex,
                        "verified": false,
                        "call_admitted": false,
                    })));
                }
                matched
            }
            None => target_matches,
        };

        if entry_matches.len() > 1 {
            return Err(RefinementError::new(
                "E_AMBIGUOUS_HASH",
                format!(
                    "hash prefix matched {} refinement records; supply full 64-hex hashes and --fn-name",
                    entry_matches.len()
                ),
            ));
        }

        let rec = entry_matches[0];
        if rec.direction != REFINEMENT_DIRECTION_REFINES {
            return Err(RefinementError::new(
                "E_REFINEMENT_DIRECTION",
                format!("invalid direction `{}`", rec.direction),
            ));
        }
        if let ResolutionMode::PinnedOnly(pins) = mode {
            check_record_pinned_provenance(rec, pins)?;
            check_record_complete_cfg_coverage(rec)?;
        }
        check_record_preconditions(rec)?;
        check_call_len_scope(rec, args.call_len)?;

        let val = format_resolved_record_json(store, rec, args, true, mode);
        return Ok((val, rec.clone()));
    }

    // No explicit `--pin`: locate verified refinements targeting `ref_q`.
    let by_ref: Vec<&RefinementRecord> = store
        .records
        .iter()
        .filter(|r| hash_matches(&r.target_ref_hash, &ref_q))
        .collect();

    if by_ref.is_empty() {
        let only_as_impl = store
            .records
            .iter()
            .any(|r| hash_matches(&r.impl_fast_hash, &ref_q));
        if only_as_impl {
            return Err(RefinementError::new(
                "E_REFINEMENT_DIRECTION",
                format!(
                    "hash {} appears only as a refined implementation (impl_fast_hash), never as target_ref_hash; refinement is strictly directional",
                    short_hash_tag(&ref_q)
                ),
            ));
        }
        return Err(RefinementError::new(
            "E_REFINEMENT_NOT_FOUND",
            format!(
                "no verified refinement records found for reference {}",
                short_hash_tag(&ref_q)
            ),
        ));
    }

    let matching_target: Vec<&RefinementRecord> = by_ref
        .iter()
        .copied()
        .filter(|r| r.target_cpu == args.target_cpu && r.target_triple == args.target_triple)
        .collect();

    if matching_target.is_empty() {
        return Err(RefinementError::new(
            "E_TARGET_MISMATCH",
            format!(
                "no refinement record for {} matches target ({}, cpu={})",
                short_hash_tag(&ref_q),
                args.target_triple,
                args.target_cpu
            ),
        ));
    }

    let matching_entry: Vec<&RefinementRecord> = match &args.fn_name {
        Some(req_fn) => {
            let matched: Vec<&RefinementRecord> = matching_target
                .iter()
                .copied()
                .filter(|r| r.fn_name == *req_fn)
                .collect();
            if matched.is_empty() {
                let available_entries: Vec<&str> =
                    matching_target.iter().map(|r| r.fn_name.as_str()).collect();
                return Err(RefinementError::new(
                    E_REFINEMENT_ENTRY_MISMATCH,
                    format!(
                        "refinement record for reference {} does not match requested entry fn_name `{req_fn}` (available: {:?})",
                        short_hash_tag(&ref_q),
                        available_entries
                    ),
                )
                .with_details(json!({
                    "requested_fn_name": req_fn,
                    "available_fn_names": available_entries,
                    "requested_ref_hash": ref_q,
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            matched
        }
        None => matching_target,
    };

    if matching_entry.len() > 1 {
        let candidates: Vec<&str> = matching_entry
            .iter()
            .map(|r| r.impl_fast_hash.as_str())
            .collect();
        return Err(RefinementError::new(
            "E_PIN_REQUIRED",
            format!(
                "multiple ({}) verified refinements exist for {}; pass `--pin <H_IMPL>` (and `--fn-name <NAME>`) for reproducible builds",
                matching_entry.len(),
                short_hash_tag(&ref_q)
            ),
        )
        .with_details(json!({ "candidate_impl_hashes": candidates })));
    }

    let rec = matching_entry[0];
    if rec.direction != REFINEMENT_DIRECTION_REFINES {
        return Err(RefinementError::new(
            "E_REFINEMENT_DIRECTION",
            format!("invalid direction `{}`", rec.direction),
        ));
    }
    if let ResolutionMode::PinnedOnly(pins) = mode {
        check_record_pinned_provenance(rec, pins)?;
        check_record_complete_cfg_coverage(rec)?;
    }
    check_record_preconditions(rec)?;
    check_call_len_scope(rec, args.call_len)?;

    let val = format_resolved_record_json(store, rec, args, false, mode);
    Ok((val, rec.clone()))
}

/// Resolves a pinned verified implementation for `#H_ref` from `<STORE.json>` using ONLY the
/// compiled-in release prover pins (`PINNED_ALIVE2_BINARY_SHA256`, `PINNED_LLVM21_OPT_SHA256`),
/// enforcing:
/// 1. Full store & per-record BLAKE3 integrity (`E_STORE_TAMPERED`)
/// 2. Strict directional asymmetry `impl ⊑ ref` (`E_REFINEMENT_DIRECTION`)
/// 3. Exact target triple + target CPU match (`E_REFINEMENT_UNSUPPORTED_TARGET` / `E_TARGET_MISMATCH`)
/// 4. Strict pinned release prover provenance (`E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED` when a
///    compiled-in release pin is `None`, or `E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE` on mismatch)
/// 5. Strict prover & precondition match (`E_PRECONDITION_MISMATCH`)
pub fn run_resolve_pinned(args: &ResolvePinnedArgs) -> Result<Value, RefinementError> {
    let store = load_and_verify_store(&args.store_path)?;
    let (val, _) = resolve_pinned_in_store(&store, args, PinPolicy::CompiledIn)?;
    Ok(val)
}

/// Consumer-trusted pinned resolution authenticating BOTH:
/// 1. The loaded store snapshot (`store.store_blake3 == policy.expected_store_blake3`, failing
///    closed with `E_STORE_TAMPERED` on mismatch), AND
/// 2. Exact prover & optimizer binary SHA-256 digests (`record.prover_binary_sha256 ==
///    policy.pinned_prover_sha256` and `record.opt_binary_sha256 == policy.pinned_opt_sha256`).
pub fn run_resolve_pinned_with_policy(
    args: &ResolvePinnedArgs,
    policy: &TrustedRefinementStorePolicy,
) -> Result<Value, RefinementError> {
    let validated = validate_trusted_store_policy(policy)?;
    let store = load_and_verify_store(&args.store_path)?;
    verify_store_matches_expected_blake3(&store, &validated.expected_store_blake3)?;
    let (val, _) = resolve_pinned_in_store(&store, args, validated.pins)?;
    Ok(val)
}

/// Diagnostic-only inspection helper for reading refinement store records including
/// `unpinned-dev` diagnostic or legacy-unattested records.
///
/// NEVER sets `verified: true` and NEVER sets `call_admitted: true` (`diagnostic_only: true`,
/// `verified: false`, `call_admitted: false`).
pub fn resolve_diagnostic_refinement(args: &ResolvePinnedArgs) -> Result<Value, RefinementError> {
    let store = load_and_verify_store(&args.store_path)?;
    let (val, _) = resolve_in_store_with_mode(&store, args, ResolutionMode::DiagnosticInspection)?;
    Ok(val)
}

// ---------------------------------------------------------------------------
// 2b. `resolve-and-check-call` — Unified 5-Precondition Checked Invocation Contract (`GPU-HW-49B`)
// ---------------------------------------------------------------------------

pub fn parse_u64_dec_or_hex(raw: &str, flag: &str) -> Result<u64, RefinementError> {
    let trimmed = raw.trim();
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        u64::from_str_radix(hex, 16).map_err(|_| {
            RefinementError::new(
                "E_USAGE",
                format!("invalid hex u64 `{raw}` for {flag}"),
            )
        })
    } else {
        trimmed.parse::<u64>().map_err(|_| {
            RefinementError::new(
                "E_USAGE",
                format!("invalid u64 `{raw}` for {flag}"),
            )
        })
    }
}

fn half_open_ranges_overlap(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> bool {
    a_lo < a_hi && b_lo < b_hi && a_lo < b_hi && b_lo < a_hi
}

fn map_store_tamper_to_refinement_tampered(mut err: RefinementError) -> RefinementError {
    if err.code == "E_STORE_TAMPERED" {
        err.code = "E_REFINEMENT_TAMPERED".to_string();
    }
    err
}

/// Atomically runs numeric preflight checks + cryptographic store/record integrity checks using
/// ONLY the compiled-in release prover pins (`PINNED_ALIVE2_BINARY_SHA256`,
/// `PINNED_LLVM21_OPT_SHA256`) for a proved refinement implementation.
///
/// Because [`ResolveAndCheckCallArgs`] supplies raw numeric `u64` addresses rather than trusted
/// live allocation handles or hardware permission proofs, this function NEVER claims unconditional
/// call admission: on success it returns `admission_status: "conditional_numeric_preflight_ok"`,
/// `numeric_preflight_ok: true`, `call_admitted: false`, `unconditional_call_admitted: false`,
/// and explicit `residual_caller_obligations` (`R44-P1`).
///
/// When a compiled-in prover release pin is `None`, fails closed with
/// `E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED` (`verified: false`, `numeric_preflight_ok: false`,
/// `call_admitted: false`). Use [`resolve_and_check_call_with_policy`] to authenticate an external
/// store snapshot and consumer-supplied prover/opt pins explicitly.
pub fn resolve_and_check_call(args: &ResolveAndCheckCallArgs) -> Result<Value, RefinementError> {
    resolve_and_check_call_impl(args, None)
}

/// Atomically runs numeric preflight checks + cryptographic store/record integrity checks under an
/// explicit consumer-trusted [`TrustedRefinementStorePolicy`] authenticating BOTH:
/// 1. `store.store_blake3 == policy.expected_store_blake3` (`E_REFINEMENT_TAMPERED` on mismatch),
/// 2. `record.prover_binary_sha256 == policy.pinned_prover_sha256` AND
///    `record.opt_binary_sha256 == policy.pinned_opt_sha256`.
///
/// Because [`ResolveAndCheckCallArgs`] supplies raw numeric `u64` addresses rather than trusted
/// live allocation handles or hardware permission proofs, a passing check returns an honest
/// conditional numeric preflight verdict (`admission_status: "conditional_numeric_preflight_ok"`,
/// `numeric_preflight_ok: true`, `call_admitted: false`, `unconditional_call_admitted: false`)
/// with explicit `residual_caller_obligations` (`R44-P1`).
pub fn resolve_and_check_call_with_policy(
    args: &ResolveAndCheckCallArgs,
    policy: &TrustedRefinementStorePolicy,
) -> Result<Value, RefinementError> {
    let validated = validate_trusted_store_policy(policy)?;
    resolve_and_check_call_impl(args, Some(validated))
}

fn resolve_and_check_call_impl(
    args: &ResolveAndCheckCallArgs,
    policy: Option<ValidatedTrustedStorePolicy<'_>>,
) -> Result<Value, RefinementError> {
    // Precondition 0: Valid required entry `fn_name` (`R39-P1-2`)
    validate_fn_name(&args.fn_name, E_REFINEMENT_ENTRY_MISMATCH)?;

    // Precondition 0b: Mandatory external store authentication pin on `resolve_and_check_call`
    // (when no `TrustedRefinementStorePolicy` supplies `expected_store_blake3`, caller MUST supply
    // `args.expected_store_blake3: Some(<64-HEX>)` -> else fail closed `E_CALL_STORE_PIN_REQUIRED`).
    let normalized_arg_store_pin = match &args.expected_store_blake3 {
        Some(exp_store) => {
            let norm = normalize_hex_hash(exp_store, "expected-store-blake3")?;
            if norm.len() != 64 {
                return Err(RefinementError::new(
                    "E_INVALID_HASH",
                    format!(
                        "expected-store-blake3 `{exp_store}` must be a full 64-hex BLAKE3 digest"
                    ),
                ));
            }
            validate_non_placeholder_digest(&norm, "expected-store-blake3")
                .map_err(|e| RefinementError::new("E_INVALID_HASH", e.message))?;
            Some(norm)
        }
        None => {
            if policy.is_none() {
                return Err(RefinementError::new(
                    E_CALL_STORE_PIN_REQUIRED,
                    "resolve_and_check_call requires an explicit external expected_store_blake3 pin (fail-closed store authentication)",
                )
                .with_details(json!({
                    "fn_name": args.fn_name,
                    "store_path": args.store_path.display().to_string(),
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            None
        }
    };

    // Precondition 1: Store + record BLAKE3 integrity (`E_REFINEMENT_TAMPERED`)
    let store = load_and_verify_store(&args.store_path)
        .map_err(map_store_tamper_to_refinement_tampered)?;

    if let Some(pol) = &policy {
        verify_store_matches_expected_blake3(&store, &pol.expected_store_blake3)
            .map_err(map_store_tamper_to_refinement_tampered)?;
    }

    if let Some(norm) = &normalized_arg_store_pin {
        if store.store_blake3 != *norm {
            return Err(RefinementError::new(
                "E_REFINEMENT_TAMPERED",
                format!(
                    "refinement store_blake3 {} != expected {}",
                    store.store_blake3, norm
                ),
            ));
        }
    }

    let pins = match &policy {
        Some(pol) => pol.pins,
        None => PinPolicy::CompiledIn,
    };

    // Resolve the directed record directly from the already-loaded, digest-verified in-memory
    // `store` snapshot (eliminating TOCTOU double-read from disk!), requiring exact
    // `rec.fn_name == args.fn_name` (`R39-P1-2`) and mapping any tamper error to
    // `E_REFINEMENT_TAMPERED`. Note: pass `call_len: None` here so `Alive2CfgCoverage` is checked
    // BEFORE length-scope checks (ensuring `UnrolledDiagnosticOnly` ALWAYS fails closed with
    // `E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED` rather than treating `--unroll` as a length bound!).
    let (_resolved_val, rec) = resolve_pinned_in_store(
        &store,
        &ResolvePinnedArgs {
            store_path: args.store_path.clone(),
            ref_hash: args.target_hash.clone(),
            pin: args.pin.clone(),
            fn_name: Some(args.fn_name.clone()),
            target_cpu: args.target_cpu.clone(),
            target_triple: args.target_triple.clone(),
            call_len: None,
        },
        pins,
    )
    .map_err(map_store_tamper_to_refinement_tampered)?;

    if rec.fn_name != args.fn_name {
        return Err(RefinementError::new(
            E_REFINEMENT_ENTRY_MISMATCH,
            format!(
                "resolved refinement record fn_name `{}` != requested fn_name `{}`",
                rec.fn_name, args.fn_name
            ),
        )
        .with_details(json!({
            "resolved_fn_name": rec.fn_name,
            "requested_fn_name": args.fn_name,
            "verified": false,
            "call_admitted": false,
        })));
    }

    // Precondition 1b (`R41-P1-3`): Exhaustively match `rec.alive2_cfg_coverage` (ZERO `..`
    // wildcards). ONLY `LoopFreeBothSides` or `IdenticalOptimizedIr` certify call admission;
    // `UnrolledDiagnosticOnly` ALWAYS fails closed with `E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED`
    // (NEVER treating Alive2 `--unroll` as an input-length certificate!).
    match &rec.alive2_cfg_coverage {
        Alive2CfgCoverage::LoopFreeBothSides => {}
        Alive2CfgCoverage::IdenticalOptimizedIr => {
            if rec.ref_o3_llvm_blake3 != rec.impl_o3_llvm_blake3 {
                return Err(RefinementError::new(
                    "E_REFINEMENT_TAMPERED",
                    format!(
                        "refinement record `{}` claims IdenticalOptimizedIr while ref_o3_llvm_blake3 != impl_o3_llvm_blake3",
                        rec.fn_name
                    ),
                ));
            }
        }
        Alive2CfgCoverage::UnrolledDiagnosticOnly { unroll_factor } => {
            return Err(RefinementError::new(
                E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED,
                format!(
                    "refinement record `{}` has Alive2CfgCoverage::UnrolledDiagnosticOnly (unroll_factor={unroll_factor:?}): bounded Alive2 CFG unrolling is diagnostic only and NEVER certifies call admission for any rdx_len",
                    rec.fn_name
                ),
            )
            .with_details(json!({
                "fn_name": rec.fn_name,
                "alive2_cfg_coverage": rec.alive2_cfg_coverage,
                "rdx_len_str": args.rdx_len.to_string(),
                "verified": false,
                "call_admitted": false,
            })));
        }
    }

    // Precondition 2: Exact u64 length scope (`E_REFINEMENT_SCOPE_EXCEEDED`)
    check_call_len_scope(&rec, Some(args.rdx_len))?;

    if let Some(exp_stmt) = &args.expected_stmt_blake3 {
        let norm = normalize_hex_hash(exp_stmt, "expected-stmt-blake3")?;
        if rec.stmt_blake3.as_deref() != Some(norm.as_str()) {
            return Err(RefinementError::new(
                "E_REFINEMENT_TAMPERED",
                format!(
                    "refinement record stmt_blake3 {:?} != expected `{norm}`",
                    rec.stmt_blake3
                ),
            ));
        }
    }

    // Precondition 2b (`R39-P1-1`, `R40-P1-1`, `R40-P1-2`, `R40-P1-3`, `R41-P1-1`, `R41-P1-4`,
    // `R41-P1-5`, `R43-P1-4`): Exhaustively match `rec.call_admission_contract` (ZERO `..`
    // wildcards). Alive2-only `RefinementOnly` records and unverified/non-dual-kernel native
    // records MUST fail closed with `E_CALL_NOT_NATIVE_PCC_ADMISSIBLE` (`call_admitted: false`).
    let (
        contract_code_blake3,
        contract_stmt_blake3,
        contract_semantics_blake3,
        contract_export_blake3,
        contract_certified_impl_entry_hash,
        contract_certified_raw_ssa_blake3,
        contract_native_max_admissible_len,
        contract_required_out_bytes,
        contract_required_stack_bytes,
        contract_rdi_align_bytes,
        contract_rsi_align_bytes,
        contract_ref_required_in_bytes,
        contract_ref_required_out_bytes,
        contract_ref_max_n,
        contract_independent_kernel_verified,
    ) = match &rec.call_admission_contract {
        RefinementCallAdmissionContract::RefinementOnly => {
            return Err(RefinementError::new(
                E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                format!(
                    "refinement record for `{}` is RefinementOnly (Alive2 LLVM-IR refinement with no authenticated native PCC machine-code contract) and cannot be admitted for native call execution",
                    rec.fn_name
                ),
            )
            .with_details(json!({
                "fn_name": rec.fn_name,
                "call_admission_contract": rec.call_admission_contract,
                "verified": false,
                "call_admitted": false,
            })));
        }
        RefinementCallAdmissionContract::NativePccFixedOut {
            code_blake3,
            stmt_blake3,
            semantics_blake3,
            export_blake3,
            certified_impl_entry_hash,
            certified_raw_ssa_blake3,
            native_max_admissible_len,
            required_out_bytes,
            required_stack_bytes,
            rdi_align_bytes,
            rsi_align_bytes,
            ref_required_in_bytes,
            ref_required_out_bytes,
            ref_max_n,
            independent_kernel_verified,
        } => {
            if !*independent_kernel_verified {
                return Err(RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!(
                        "native PCC call contract for `{}` has independent_kernel_verified=false (requires dual-kernel nanoda_bin 8MB + leanchecker-paranoid verification)",
                        rec.fn_name
                    ),
                )
                .with_details(json!({
                    "fn_name": rec.fn_name,
                    "independent_kernel_verified": false,
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            validate_native_contract_digest(code_blake3, "call_admission_contract.code_blake3")?;
            validate_native_contract_digest(stmt_blake3, "call_admission_contract.stmt_blake3")?;
            validate_native_contract_digest(
                semantics_blake3,
                "call_admission_contract.semantics_blake3",
            )?;
            validate_native_contract_digest(
                export_blake3,
                "call_admission_contract.export_blake3",
            )?;
            validate_native_contract_digest(
                certified_impl_entry_hash,
                "call_admission_contract.certified_impl_entry_hash",
            )?;
            validate_native_contract_digest(
                certified_raw_ssa_blake3,
                "call_admission_contract.certified_raw_ssa_blake3",
            )?;
            if !rdi_align_bytes.is_power_of_two() || !rsi_align_bytes.is_power_of_two() {
                return Err(RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!(
                        "native PCC call contract for `{}` has invalid non-power-of-two alignments (rdi_align_bytes={rdi_align_bytes}, rsi_align_bytes={rsi_align_bytes})",
                        rec.fn_name
                    ),
                ));
            }
            if !is_pinned_fixed_out_mem_semantics(semantics_blake3) {
                return Err(RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!(
                        "native PCC call contract for `{}` carries unpinned semantics_blake3 `{semantics_blake3}`",
                        rec.fn_name
                    ),
                )
                .with_details(json!({
                    "fn_name": rec.fn_name,
                    "semantics_blake3": semantics_blake3,
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            if rec.stmt_blake3.as_deref() != Some(stmt_blake3.as_ref()) {
                return Err(RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!(
                        "native PCC call contract stmt_blake3 `{stmt_blake3}` disagrees with record stmt_blake3 {:?} for `{}`",
                        rec.stmt_blake3, rec.fn_name
                    ),
                )
                .with_details(json!({
                    "fn_name": rec.fn_name,
                    "record_stmt_blake3": rec.stmt_blake3,
                    "contract_stmt_blake3": stmt_blake3,
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            // R40-P1-2: Enforce certified implementation entry hash equals record `impl_fast_hash`!
            if certified_impl_entry_hash.as_ref() != rec.impl_fast_hash.as_str() {
                return Err(RefinementError::new(
                    E_CALL_NATIVE_IMPL_MISMATCH,
                    format!(
                        "native PCC call contract certified_impl_entry_hash `{certified_impl_entry_hash}` disagrees with record impl_fast_hash `{}` for `{}`",
                        rec.impl_fast_hash, rec.fn_name
                    ),
                )
                .with_details(json!({
                    "fn_name": rec.fn_name,
                    "certified_impl_entry_hash": certified_impl_entry_hash,
                    "impl_fast_hash": rec.impl_fast_hash,
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            // R40-P1-3: Enforce `native_max_admissible_len` (EXACT INTERSECTION with `record.proof_scope`
            // already checked by `check_call_len_scope`!).
            if *native_max_admissible_len > DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN {
                return Err(RefinementError::new(
                    E_CALL_NOT_NATIVE_PCC_ADMISSIBLE,
                    format!(
                        "native PCC call contract for `{}` claims native_max_admissible_len ({native_max_admissible_len}) > DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN ({DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN})",
                        rec.fn_name
                    ),
                ));
            }
            if args.rdx_len > *native_max_admissible_len {
                return Err(RefinementError::new(
                    E_CALL_PRECOND_LEN_OUT_OF_NATIVE_SCOPE,
                    format!(
                        "call length {} exceeds native PCC max_admissible_len {} for `{}` (cannot widen past native unboundedPrecond domain)",
                        args.rdx_len, native_max_admissible_len, rec.fn_name
                    ),
                )
                .with_details(json!({
                    "fn_name": rec.fn_name,
                    "rdx_len_str": args.rdx_len.to_string(),
                    "native_max_admissible_len_str": native_max_admissible_len.to_string(),
                    "proof_scope": rec.proof_scope,
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            // R43-P1-4: Enforce committed reference LLVM definedness bounds!
            if *ref_required_out_bytes > *required_out_bytes
                || *ref_max_n == 0
                || *ref_max_n > *native_max_admissible_len
                || *ref_required_in_bytes > *ref_max_n
            {
                return Err(RefinementError::new(
                    E_CALL_REF_DEFINEDNESS_UNPROVED,
                    format!(
                        "native PCC call contract for `{}` has inconsistent reference definedness bounds (ref_in={ref_required_in_bytes}, ref_out={ref_required_out_bytes}, req_out={required_out_bytes}, ref_max_n={ref_max_n}, native_max={native_max_admissible_len})",
                        rec.fn_name
                    ),
                ));
            }
            if args.rdx_len < *ref_required_in_bytes || args.rdx_len > *ref_max_n {
                return Err(RefinementError::new(
                    E_CALL_REF_DEFINEDNESS_UNPROVED,
                    format!(
                        "call length {} outside reference LLVM definedness domain [{ref_required_in_bytes}, {ref_max_n}] for `{}`",
                        args.rdx_len, rec.fn_name
                    ),
                )
                .with_details(json!({
                    "fn_name": rec.fn_name,
                    "rdx_len_str": args.rdx_len.to_string(),
                    "ref_required_in_bytes_str": ref_required_in_bytes.to_string(),
                    "ref_max_n_str": ref_max_n.to_string(),
                    "verified": false,
                    "call_admitted": false,
                })));
            }
            (
                code_blake3.as_ref(),
                stmt_blake3.as_ref(),
                semantics_blake3.as_ref(),
                export_blake3.as_ref(),
                certified_impl_entry_hash.as_ref(),
                certified_raw_ssa_blake3.as_ref(),
                *native_max_admissible_len,
                *required_out_bytes,
                *required_stack_bytes,
                *rdi_align_bytes,
                *rsi_align_bytes,
                *ref_required_in_bytes,
                *ref_required_out_bytes,
                *ref_max_n,
                *independent_kernel_verified,
            )
        }
    };

    // Precondition 2c (`R40-P1-5`, `R41-P1-2`, `R42-P1-A`, `R43-P2-5`): Unified consumer-owned
    // target CPU ISA & OS XCR0 capability check derived directly from `ProofMode::required_isa()`
    // so BOTH admission enforcement AND JSON disclosure share ONE source of truth (exhaustive
    // destructuring, zero `..` wildcards).
    let ProofModeIsaRequirements {
        requires_avx2,
        requires_popcnt,
        requires_avx512bw,
        requires_bmi1,
        requires_bmi2,
        requires_xcr0_ymm,
        requires_xcr0_zmm,
        requires_xcr0_opmask,
    } = derive_effective_isa_requirements(&rec, Some(contract_semantics_blake3));
    let requires_avx2_popcnt = requires_avx2 && requires_popcnt;
    let TargetCpuCapabilities {
        has_avx2,
        has_popcnt,
        has_avx512bw,
        xcr0_ymm_enabled,
        xcr0_zmm_enabled,
        xcr0_opmask_enabled,
    } = args.target_caps;
    let isa_caps_ok = (!requires_avx2 || has_avx2)
        && (!requires_popcnt || has_popcnt)
        && (!requires_avx512bw || has_avx512bw)
        && !requires_bmi1
        && !requires_bmi2
        && (!requires_xcr0_ymm || xcr0_ymm_enabled)
        && (!requires_xcr0_zmm || xcr0_zmm_enabled)
        && (!requires_xcr0_opmask || xcr0_opmask_enabled);
    if !isa_caps_ok {
        return Err(RefinementError::new(
            E_CALL_PRECOND_ISA_UNSUPPORTED,
            format!(
                "refinement record `{}` requires ISA/XCR0 capabilities (avx2={requires_avx2}, popcnt={requires_popcnt}, avx512bw={requires_avx512bw}, xcr0_ymm={requires_xcr0_ymm}, xcr0_zmm={requires_xcr0_zmm}, xcr0_opmask={requires_xcr0_opmask}), but target_caps are insufficient (has_avx2={has_avx2}, has_popcnt={has_popcnt}, has_avx512bw={has_avx512bw}, xcr0_ymm_enabled={xcr0_ymm_enabled}, xcr0_zmm_enabled={xcr0_zmm_enabled}, xcr0_opmask_enabled={xcr0_opmask_enabled})",
                rec.fn_name
            ),
        )
        .with_details(json!({
            "fn_name": rec.fn_name,
            "requires_avx2": requires_avx2,
            "requires_popcnt": requires_popcnt,
            "requires_avx2_popcnt": requires_avx2_popcnt,
            "requires_avx512bw": requires_avx512bw,
            "requires_xcr0_ymm": requires_xcr0_ymm,
            "requires_xcr0_zmm": requires_xcr0_zmm,
            "requires_xcr0_opmask": requires_xcr0_opmask,
            "target_caps": args.target_caps,
            "verified": false,
            "call_admitted": false,
        })));
    }

    // Precondition 3: Output footprint `out_bytes >= required_out_bytes` (derived from the
    // authenticated `NativePccFixedOut` contract — NEVER fabricated from an arbitrary default!)
    let base_required_out = match rec.required_out_bytes {
        Some(rec_out) => rec_out.max(contract_required_out_bytes),
        None => contract_required_out_bytes,
    };
    let required_out_bytes = match args.required_out_bytes {
        Some(caller_req) => base_required_out.max(caller_req),
        None => base_required_out,
    };
    if args.out_bytes < required_out_bytes {
        return Err(RefinementError::new(
            "E_CALL_PRECOND_OUT_BYTES",
            format!(
                "output buffer footprint {} bytes < required {} bytes for `{}`",
                args.out_bytes, required_out_bytes, rec.fn_name
            ),
        )
        .with_details(json!({
            "fn_name": rec.fn_name,
            "out_bytes": args.out_bytes,
            "required_out_bytes": required_out_bytes,
        })));
    }
    if args.out_bytes < contract_ref_required_out_bytes {
        return Err(RefinementError::new(
            E_CALL_REF_DEFINEDNESS_UNPROVED,
            format!(
                "output buffer footprint {} bytes < reference definedness required_out_bytes {} for `{}`",
                args.out_bytes, contract_ref_required_out_bytes, rec.fn_name
            ),
        )
        .with_details(json!({
            "fn_name": rec.fn_name,
            "out_bytes": args.out_bytes,
            "ref_required_out_bytes": contract_ref_required_out_bytes,
            "verified": false,
            "call_admitted": false,
        })));
    }

    // Precondition 3b: Caller-reserved stack headroom
    // `args.stack_bytes >= contract_required_stack_bytes` (`R38-P1-2` + `R39-P1-1`).
    // A caller may reserve MORE stack than required, NEVER less.
    if args.stack_bytes < contract_required_stack_bytes {
        return Err(RefinementError::new(
            "E_CALL_PRECOND_STACK_UNDERFLOW",
            format!(
                "caller supplied stack_bytes ({}) < callee required_stack_bytes ({}) for `{}`",
                args.stack_bytes, contract_required_stack_bytes, rec.fn_name
            ),
        )
        .with_details(json!({
            "fn_name": rec.fn_name,
            "required_stack_bytes": contract_required_stack_bytes,
            "supplied_stack_bytes": args.stack_bytes,
        })));
    }

    // Precondition 3c (`R44-P1`): Fail-closed null-pointer / zero-address rejection.
    // Address-space-zero LLVM `noundef ptr` arguments (`rdi`, `rsi`) and stack pointer / stack
    // arena (`rsp`, `stack_lo = rsp - stack_bytes`) in Noble `NativePccFixedOut` contracts can
    // NEVER be null (`0`) or underflow through address `0`.
    if args.rdi == 0 || args.rsi == 0 || args.rsp == 0 || args.rsp <= args.stack_bytes {
        let null_reason = if args.rdi == 0 {
            "input pointer rdi == 0 (null)"
        } else if args.rsi == 0 {
            "output pointer rsi == 0 (null)"
        } else if args.rsp == 0 {
            "stack pointer rsp == 0 (null)"
        } else {
            "stack arena lower bound rsp - stack_bytes <= 0 (null/underflow)"
        };
        return Err(RefinementError::new(
            E_CALL_PRECOND_NULL_POINTER,
            format!(
                "null pointer / zero-address precondition violated for `{}`: {null_reason} (rdi=0x{:x}, rsi=0x{:x}, rsp=0x{:x}, stack_bytes={})",
                rec.fn_name, args.rdi, args.rsi, args.rsp, args.stack_bytes
            ),
        )
        .with_details(json!({
            "fn_name": rec.fn_name,
            "reason": null_reason,
            "rdi_str": args.rdi.to_string(),
            "rsi_str": args.rsi.to_string(),
            "rdx_len_str": args.rdx_len.to_string(),
            "out_bytes_str": args.out_bytes.to_string(),
            "rsp_str": args.rsp.to_string(),
            "stack_bytes_str": args.stack_bytes.to_string(),
            "admission_status": "rejected",
            "verified": false,
            "numeric_preflight_ok": false,
            "call_admitted": false,
            "unconditional_call_admitted": false,
        })));
    }

    // Precondition 4: Non-wrapping addresses (`rdi + rdx_len`, `rsi + out_bytes`,
    // `rsp - stack_bytes`, and saved return-address slot `rsp + 8`) (`R37-P1-1`)
    let in_end = args.rdi.checked_add(args.rdx_len).ok_or_else(|| {
        RefinementError::new(
            "E_CALL_PRECOND_WRAP",
            format!(
                "input buffer range [0x{:x}, 0x{:x} + {}) wraps 64-bit address space",
                args.rdi, args.rdi, args.rdx_len
            ),
        )
        .with_details(json!({
            "buffer": "input_rdi",
            "rdi_str": args.rdi.to_string(),
            "rdx_len_str": args.rdx_len.to_string(),
        }))
    })?;
    let out_end = args.rsi.checked_add(args.out_bytes).ok_or_else(|| {
        RefinementError::new(
            "E_CALL_PRECOND_WRAP",
            format!(
                "output buffer range [0x{:x}, 0x{:x} + {}) wraps 64-bit address space",
                args.rsi, args.rsi, args.out_bytes
            ),
        )
        .with_details(json!({
            "buffer": "output_rsi",
            "rsi_str": args.rsi.to_string(),
            "out_bytes_str": args.out_bytes.to_string(),
        }))
    })?;
    let stack_lo = args.rsp.checked_sub(args.stack_bytes).ok_or_else(|| {
        RefinementError::new(
            "E_CALL_PRECOND_WRAP",
            format!(
                "stack arena [0x{:x} - {}, 0x{:x}) underflows 64-bit address space",
                args.rsp, args.stack_bytes, args.rsp
            ),
        )
        .with_details(json!({
            "buffer": "stack_rsp",
            "rsp_str": args.rsp.to_string(),
            "stack_bytes_str": args.stack_bytes.to_string(),
        }))
    })?;
    let stack_hi = args.rsp.checked_add(8).ok_or_else(|| {
        RefinementError::new(
            "E_CALL_PRECOND_WRAP",
            format!(
                "saved return-address slot [0x{:x}, 0x{:x} + 8) wraps 64-bit address space",
                args.rsp, args.rsp
            ),
        )
        .with_details(json!({
            "buffer": "stack_ret_addr",
            "rsp_str": args.rsp.to_string(),
            "ret_slot_bytes": 8,
        }))
    })?;

    // Precondition 5a: Disjointness between input `[rdi, rdi+rdx_len)` and output `[rsi, rsi+out_bytes)`
    if half_open_ranges_overlap(args.rdi, in_end, args.rsi, out_end) {
        return Err(RefinementError::new(
            "E_CALL_PRECOND_ALIASING",
            format!(
                "input buffer [0x{:x}, 0x{:x}) aliases output buffer [0x{:x}, 0x{:x})",
                args.rdi, in_end, args.rsi, out_end
            ),
        )
        .with_details(json!({
            "input_lo_str": args.rdi.to_string(),
            "input_hi_str": in_end.to_string(),
            "output_lo_str": args.rsi.to_string(),
            "output_hi_str": out_end.to_string(),
        })));
    }

    // Precondition 5b: Disjointness between stack arena + 8-byte saved return-address slot
    // `[rsp - stack_bytes, rsp + 8)` and BOTH buffers (`R37-P1-1`)
    if half_open_ranges_overlap(stack_lo, stack_hi, args.rdi, in_end) {
        return Err(RefinementError::new(
            "E_CALL_PRECOND_STACK_OVERLAP",
            format!(
                "stack arena + saved return-address slot [0x{:x}, 0x{:x}) overlaps input buffer [0x{:x}, 0x{:x})",
                stack_lo, stack_hi, args.rdi, in_end
            ),
        )
        .with_details(json!({
            "stack_lo_str": stack_lo.to_string(),
            "stack_hi_str": stack_hi.to_string(),
            "conflicting_buffer": "input_rdi",
        })));
    }
    if half_open_ranges_overlap(stack_lo, stack_hi, args.rsi, out_end) {
        return Err(RefinementError::new(
            "E_CALL_PRECOND_STACK_OVERLAP",
            format!(
                "stack arena + saved return-address slot [0x{:x}, 0x{:x}) overlaps output buffer [0x{:x}, 0x{:x})",
                stack_lo, stack_hi, args.rsi, out_end
            ),
        )
        .with_details(json!({
            "stack_lo_str": stack_lo.to_string(),
            "stack_hi_str": stack_hi.to_string(),
            "conflicting_buffer": "output_rsi",
        })));
    }

    // Precondition 5c (`R41-P1-5`): Enforce committed per-argument pointer alignment
    // (`args.rdi % rdi_align_bytes == 0` AND `args.rsi % rsi_align_bytes == 0`) matching the
    // `align N` assumptions emitted into LLVM IR for Alive2 (`BufWord64` => `align 8`).
    if !args.rdi.is_multiple_of(contract_rdi_align_bytes)
        || !args.rsi.is_multiple_of(contract_rsi_align_bytes)
    {
        return Err(RefinementError::new(
            E_CALL_PRECOND_ALIGNMENT,
            format!(
                "buffer pointer alignment violated for `{}` (rdi=0x{:x} requires align {}, rsi=0x{:x} requires align {})",
                rec.fn_name, args.rdi, contract_rdi_align_bytes, args.rsi, contract_rsi_align_bytes
            ),
        )
        .with_details(json!({
            "fn_name": rec.fn_name,
            "rdi_str": args.rdi.to_string(),
            "rdi_align_bytes": contract_rdi_align_bytes,
            "rsi_str": args.rsi.to_string(),
            "rsi_align_bytes": contract_rsi_align_bytes,
            "verified": false,
            "call_admitted": false,
        })));
    }

    let rel_op = rec
        .proof_scope
        .as_ref()
        .map(ProofScope::format_relation_op)
        .unwrap_or_else(|| "⊑".to_string());
    let effective_max_admissible_len_str = match &rec.proof_scope {
        Some(ProofScope::Unbounded { max_admissible_len }) => Some(
            (*max_admissible_len)
                .min(contract_native_max_admissible_len)
                .min(contract_ref_max_n)
                .to_string(),
        ),
        Some(ProofScope::LoopFree) | None => Some(
            contract_native_max_admissible_len
                .min(contract_ref_max_n)
                .to_string(),
        ),
        Some(ProofScope::Bounded { lengths }) => lengths
            .iter()
            .copied()
            .filter(|&l| {
                l <= contract_native_max_admissible_len
                    && l <= contract_ref_max_n
                    && l >= contract_ref_required_in_bytes
            })
            .max()
            .map(|m| m.to_string()),
    };
    let preconditions_verified = json!({
        "record_store_blake3_integrity": true,
        "entry_fn_name_matched": true,
        "alive2_cfg_coverage_complete": true,
        "native_pcc_contract_admissible": true,
        "native_impl_entry_hash_matched": true,
        "independent_kernel_verified": contract_independent_kernel_verified,
        "exact_u64_length_scope": true,
        "native_pcc_length_scope": true,
        "ref_definedness_bounds_satisfied": true,
        "target_isa_capabilities_satisfied": true,
        "buffer_pointer_alignment": true,
        "call_contract_mode_supported": true,
        "out_bytes_footprint": true,
        "required_stack_bytes_satisfied": true,
        "non_null_pointers": true,
        "non_wrapping_addresses": true,
        "pairwise_disjoint_buffers_and_stack": true,
        "saved_return_address_slot_disjoint": true,
    });
    let call_contract = json!({
        "call_admission_contract": rec.call_admission_contract,
        "code_blake3": contract_code_blake3,
        "stmt_blake3": contract_stmt_blake3,
        "semantics_blake3": contract_semantics_blake3,
        "export_blake3": contract_export_blake3,
        "certified_impl_entry_hash": contract_certified_impl_entry_hash,
        "certified_raw_ssa_blake3": contract_certified_raw_ssa_blake3,
        "native_max_admissible_len_str": contract_native_max_admissible_len.to_string(),
        "ref_required_in_bytes": contract_ref_required_in_bytes,
        "ref_required_out_bytes": contract_ref_required_out_bytes,
        "ref_max_n_str": contract_ref_max_n.to_string(),
        "rdi_align_bytes": contract_rdi_align_bytes,
        "rsi_align_bytes": contract_rsi_align_bytes,
        "independent_kernel_verified": contract_independent_kernel_verified,
        "target_caps": args.target_caps,
        "rdi_str": args.rdi.to_string(),
        "in_end_str": in_end.to_string(),
        "rsi_str": args.rsi.to_string(),
        "out_end_str": out_end.to_string(),
        "rdx_len_str": args.rdx_len.to_string(),
        "out_bytes_str": args.out_bytes.to_string(),
        "required_out_bytes_str": required_out_bytes.to_string(),
        "rsp_str": args.rsp.to_string(),
        "stack_lo_str": stack_lo.to_string(),
        "stack_hi_str": stack_hi.to_string(),
        "stack_bytes_str": args.stack_bytes.to_string(),
        "required_stack_bytes_str": contract_required_stack_bytes.to_string(),
    });
    // R44-P1: Numeric `u64` CLI/policy preflight NEVER establishes live-object allocation
    // lifetime, extent, virtual-memory permissions, or live host CPUID/XCR0 hardware state.
    // Always report an honest conditional numeric preflight verdict (`call_admitted: false`,
    // `unconditional_call_admitted: false`) naming every residual caller obligation.
    let residual_caller_obligations = json!([
        "live_readable_llvm_object(rdi, rdx_len): [rdi, rdi + rdx_len) must point to a live, readable, non-freed allocation for the call duration",
        "live_writable_llvm_object(rsi, out_bytes): [rsi, rsi + out_bytes) must point to a live, writable, non-aliasing allocation for the call duration",
        "live_writable_stack_frame(rsp - stack_bytes, stack_bytes + 8): stack frame must be live, writable, and satisfy System V ABI 16-byte entry alignment",
        "host_cpu_isa_and_xcr0_verified: runtime host CPU hardware must actually support the caller-asserted ISA and XCR0 capabilities",
    ]);
    Ok(json!({
        "status": "ok",
        "admission_status": "conditional_numeric_preflight_ok",
        "verified": true,
        "numeric_preflight_ok": true,
        "call_admitted": false,
        "unconditional_call_admitted": false,
        "residual_caller_obligations": residual_caller_obligations,
        "fn_name": rec.fn_name,
        "direction": rec.direction,
        "store_blake3": store.store_blake3,
        "record_blake3": rec.record_blake3,
        "stmt_blake3": rec.stmt_blake3,
        "target_ref_hash": rec.target_ref_hash,
        "impl_fast_hash": rec.impl_fast_hash,
        "relation": format!("{} {} {}", short_hash_tag(&rec.impl_fast_hash), rel_op, short_hash_tag(&rec.target_ref_hash)),
        "proof_scope": rec.proof_scope,
        "alive2_cfg_coverage": rec.alive2_cfg_coverage,
        "requires_avx2": requires_avx2,
        "requires_popcnt": requires_popcnt,
        "requires_avx2_popcnt": requires_avx2_popcnt,
        "requires_avx512bw": requires_avx512bw,
        "max_admissible_len_str": effective_max_admissible_len_str,
        "native_max_admissible_len_str": contract_native_max_admissible_len.to_string(),
        "preconditions_verified": preconditions_verified,
        "call_contract": call_contract,
        "record": rec,
    }))
}

// ---------------------------------------------------------------------------
// 3. Mutable Namespace Manifest (`noble-ns.json`) & `propagate-hash`
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NamespaceBinding {
    pub hash: String,
    #[serde(default)]
    pub history: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NamespaceManifest {
    pub schema: String,
    pub bindings: BTreeMap<String, NamespaceBinding>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct NamespaceDiff {
    pub name: String,
    pub old_hash: String,
    pub new_hash: String,
    pub history_len_after: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FileSiteDiff {
    pub line: u32,
    pub col: u32,
    pub kind: String,
    pub old_ref: String,
    pub new_ref: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FileLineDiff {
    pub line: u32,
    pub columns: Vec<u32>,
    pub site_count: usize,
    pub old_line: String,
    pub new_line: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FileDiff {
    pub path: String,
    pub old_blake3: String,
    pub new_blake3: String,
    pub replacements: Vec<FileSiteDiff>,
    pub modified_lines: Vec<FileLineDiff>,
}

/// Computes a strictly injective, canonical `/`-delimited relative path for propagation receipts
/// (`R47-P2-5`):
/// - Requires `bound_path` to be strictly beneath `root_canon` (`strip_prefix` non-empty).
/// - Accepts ONLY `Component::Normal(os)` segments.
/// - Converts each segment strictly via `os.to_str()` (failing closed with
///   `E_PROPAGATE_AMBIGUOUS_PATH` on non-UTF-8 names rather than lossy replacement).
/// - Rejects any segment containing `'/'` or `'\\'` (e.g., a literal backslash in a Unix filename
///   that would collide with a nested subdirectory path in receipt diffs).
fn canonical_relative_receipt_path(
    root_canon: &Path,
    bound_path: &Path,
) -> Result<String, RefinementError> {
    let rel = bound_path.strip_prefix(root_canon).map_err(|_| {
        RefinementError::new(
            E_PROPAGATE_AMBIGUOUS_PATH,
            format!(
                "bound path {} escapes canonical source directory {}",
                bound_path.display(),
                root_canon.display()
            ),
        )
    })?;
    let mut parts: Vec<&str> = Vec::new();
    for comp in rel.components() {
        let seg = match comp {
            std::path::Component::Normal(os) => os.to_str().ok_or_else(|| {
                RefinementError::new(
                    E_PROPAGATE_AMBIGUOUS_PATH,
                    format!(
                        "non-UTF-8 path component in {} beneath {} cannot be represented injectively in receipt",
                        bound_path.display(),
                        root_canon.display()
                    ),
                )
            })?,
            _ => {
                return Err(RefinementError::new(
                    E_PROPAGATE_AMBIGUOUS_PATH,
                    format!(
                        "non-normal path component in {} beneath {}",
                        bound_path.display(),
                        root_canon.display()
                    ),
                ));
            }
        };
        if seg.is_empty() || seg.contains('/') || seg.contains('\\') {
            return Err(RefinementError::new(
                E_PROPAGATE_AMBIGUOUS_PATH,
                format!(
                    "ambiguous path component `{seg}` in {} contains `/` or `\\` separator",
                    bound_path.display()
                ),
            ));
        }
        parts.push(seg);
    }
    if parts.is_empty() {
        return Err(RefinementError::new(
            E_PROPAGATE_AMBIGUOUS_PATH,
            format!(
                "bound path {} equals canonical source directory {}",
                bound_path.display(),
                root_canon.display()
            ),
        ));
    }
    Ok(parts.join("/"))
}

/// Canonicalizes `dir_path` into a verified real directory root (`R42-P2-D`).
fn canonicalize_propagate_root_dir(dir_path: &Path) -> Result<PathBuf, RefinementError> {
    let root_canon = std::fs::canonicalize(dir_path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing source directory {}: {e}",
                dir_path.display()
            ),
        )
    })?;
    let meta = std::fs::symlink_metadata(&root_canon).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed stating canonical source directory {}: {e}",
                root_canon.display()
            ),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(RefinementError::new(
            "E_IO",
            format!(
                "source directory {} is not a real directory",
                root_canon.display()
            ),
        ));
    }
    Ok(root_canon)
}

/// Verifies that every path component strictly beneath `root_canon` down to `target` is a real
/// non-symlink entry (`R42-P2-D`), failing closed with `E_PROPAGATE_SYMLINK_FORBIDDEN` on any
/// symlink or escape outside `root_canon`.
fn verify_no_symlink_components_under_root(
    root_canon: &Path,
    target: &Path,
) -> Result<(), RefinementError> {
    let rel = target.strip_prefix(root_canon).map_err(|_| {
        RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "target path {} escapes canonical source directory {}",
                target.display(),
                root_canon.display()
            ),
        )
    })?;
    if rel.as_os_str().is_empty() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "target path {} equals source directory root {}",
                target.display(),
                root_canon.display()
            ),
        ));
    }
    let mut cur = root_canon.to_path_buf();
    let comps: Vec<_> = rel.components().collect();
    for (idx, comp) in comps.iter().enumerate() {
        match comp {
            std::path::Component::Normal(seg) => cur.push(seg),
            _ => {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "non-normal path component in {} beneath {}",
                        target.display(),
                        root_canon.display()
                    ),
                ));
            }
        }
        let meta = std::fs::symlink_metadata(&cur).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating path component {}: {e}", cur.display()),
            )
        })?;
        if meta.file_type().is_symlink() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "refusing to traverse or modify symlink {} beneath {}",
                    cur.display(),
                    root_canon.display()
                ),
            ));
        }
        let is_last = idx + 1 == comps.len();
        if is_last {
            if !meta.is_file() {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!("target {} is not a regular file", cur.display()),
                ));
            }
        } else if !meta.is_dir() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!("intermediate component {} is not a directory", cur.display()),
            ));
        }
    }
    Ok(())
}

fn current_propagate_effective_uid() -> Result<u32, RefinementError> {
    crate::pcc_elf::current_effective_uid().map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed determining current effective UID ({}): {}",
                e.code, e.message
            ),
        )
    })
}

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "x86_64",
        target_arch = "x86",
        target_arch = "riscv64",
        target_arch = "riscv32",
        target_arch = "s390x",
        target_arch = "loongarch64",
    )
))]
const UNIX_O_NOFOLLOW: Option<i32> = Some(0o400_000);

#[cfg(all(
    target_os = "linux",
    any(
        target_arch = "aarch64",
        target_arch = "arm",
        target_arch = "powerpc",
        target_arch = "powerpc64",
    )
))]
const UNIX_O_NOFOLLOW: Option<i32> = Some(0o100_000);

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "dragonfly",
    target_os = "openbsd",
    target_os = "netbsd",
))]
const UNIX_O_NOFOLLOW: Option<i32> = Some(0x0100);

#[cfg(all(
    unix,
    not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "riscv32",
                target_arch = "s390x",
                target_arch = "loongarch64",
                target_arch = "aarch64",
                target_arch = "arm",
                target_arch = "powerpc",
                target_arch = "powerpc64",
            )
        ),
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "dragonfly",
        target_os = "openbsd",
        target_os = "netbsd",
    ))
))]
const UNIX_O_NOFOLLOW: Option<i32> = None;

#[cfg(unix)]
fn unix_o_nofollow_from_opt(flag: Option<i32>) -> Result<i32, RefinementError> {
    match flag {
        Some(o_nofollow) => Ok(o_nofollow),
        None => Err(RefinementError::new(
            E_PROPAGATE_NOFOLLOW_UNSUPPORTED,
            "O_NOFOLLOW flag constant is not defined for this Unix target; refusing to open without kernel O_NOFOLLOW protection",
        )),
    }
}

#[cfg(unix)]
fn unix_o_nofollow_required() -> Result<i32, RefinementError> {
    unix_o_nofollow_from_opt(UNIX_O_NOFOLLOW)
}

#[cfg(unix)]
fn is_eloop_io_error(e: &std::io::Error) -> bool {
    #[cfg(target_os = "linux")]
    const ELOOP_CODE: i32 = 40;
    #[cfg(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "dragonfly",
        target_os = "openbsd",
        target_os = "netbsd",
    ))]
    const ELOOP_CODE: i32 = 62;
    #[cfg(not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "dragonfly",
        target_os = "openbsd",
        target_os = "netbsd",
    )))]
    const ELOOP_CODE: i32 = -1;

    e.raw_os_error() == Some(ELOOP_CODE)
}

#[cfg(unix)]
fn dir_dev_ino(path: &Path) -> Result<(u64, u64), RefinementError> {
    use std::os::unix::fs::MetadataExt as _;
    let meta = std::fs::symlink_metadata(path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed stating directory {}: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() || !meta.is_dir() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!("directory {} is a symlink or non-directory", path.display()),
        ));
    }
    Ok((meta.dev(), meta.ino()))
}

/// Verifies that the staging/target parent directory chain cannot have entries substituted by
/// another non-root principal or alter GID inheritance (`R45-P1-1`, `R46-P1-2`, `R46-P2-1`):
/// - Every directory from `required_root_canon` (when present) down to `parent_canon` inclusive
///   MUST be a real non-symlink directory, MUST NOT be group- or world-writable
///   (`(mode & 0o022) == 0`), MUST NOT have setuid/setgid bits (`(mode & 0o6000) == 0`), and when
///   `expected_uid` is known MUST be owned by `expected_uid`.
/// - Every strict ancestor above that top directory up to `/` MUST be a real non-symlink
///   directory that is either non-group/world-writable (`(mode & 0o022) == 0`) or sticky
///   (`(mode & 0o1000) != 0`, e.g., `/tmp` `1777`), and when `expected_uid` is known MUST be
///   owned by `0` (root) or `expected_uid`.
#[cfg(unix)]
fn verify_safe_parent_dir_chain(
    parent_canon: &Path,
    required_root_canon: Option<&Path>,
    expected_uid: Option<u32>,
) -> Result<(), RefinementError> {
    use std::os::unix::fs::MetadataExt as _;

    let top_dir = required_root_canon.unwrap_or(parent_canon);
    let mut managed_dirs: Vec<PathBuf> = Vec::new();
    if let Some(root_canon) = required_root_canon {
        let rel = parent_canon.strip_prefix(root_canon).map_err(|_| {
            RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "parent directory {} escapes canonical source directory {}",
                    parent_canon.display(),
                    root_canon.display()
                ),
            )
        })?;
        let mut cur = root_canon.to_path_buf();
        managed_dirs.push(cur.clone());
        for comp in rel.components() {
            match comp {
                std::path::Component::Normal(seg) => {
                    cur.push(seg);
                    managed_dirs.push(cur.clone());
                }
                _ => {
                    return Err(RefinementError::new(
                        E_PROPAGATE_SYMLINK_FORBIDDEN,
                        format!(
                            "non-normal path component in parent {} beneath {}",
                            parent_canon.display(),
                            root_canon.display()
                        ),
                    ));
                }
            }
        }
    } else {
        managed_dirs.push(parent_canon.to_path_buf());
    }

    for dir in &managed_dirs {
        let meta = std::fs::symlink_metadata(dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating parent directory {}: {e}", dir.display()),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "parent directory {} is a symlink or non-directory",
                    dir.display()
                ),
            ));
        }
        let mode = meta.mode();
        if (mode & 0o022) != 0 {
            return Err(RefinementError::new(
                E_PROPAGATE_UNSAFE_PARENT_DIR,
                format!(
                    "refusing apply/rollback in group- or world-writable directory {} (mode {:04o})",
                    dir.display(),
                    mode & 0o7777
                ),
            ));
        }
        if (mode & 0o6000) != 0 {
            return Err(RefinementError::new(
                E_PROPAGATE_UNSAFE_PARENT_DIR,
                format!(
                    "refusing propagate in setuid/setgid directory {} (mode {:04o}) that alters group inheritance",
                    dir.display(),
                    mode & 0o7777
                ),
            ));
        }
        if let Some(uid) = expected_uid {
            if meta.uid() != uid {
                return Err(RefinementError::new(
                    E_PROPAGATE_UNSAFE_PARENT_DIR,
                    format!(
                        "refusing apply/rollback in directory {} owned by uid {} (expected effective uid {})",
                        dir.display(),
                        meta.uid(),
                        uid
                    ),
                ));
            }
        }
    }

    let mut cur_anc = top_dir.parent();
    while let Some(anc) = cur_anc {
        let meta = std::fs::symlink_metadata(anc).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating ancestor directory {}: {e}", anc.display()),
            )
        })?;
        if meta.file_type().is_symlink() || !meta.is_dir() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "ancestor directory {} is a symlink or non-directory",
                    anc.display()
                ),
            ));
        }
        let mode = meta.mode();
        if (mode & 0o022) != 0 && (mode & 0o1000) == 0 {
            return Err(RefinementError::new(
                E_PROPAGATE_UNSAFE_PARENT_DIR,
                format!(
                    "refusing apply/rollback beneath non-sticky group- or world-writable ancestor directory {} (mode {:04o})",
                    anc.display(),
                    mode & 0o7777
                ),
            ));
        }
        if let Some(uid) = expected_uid {
            if meta.uid() != 0 && meta.uid() != uid {
                return Err(RefinementError::new(
                    E_PROPAGATE_UNSAFE_PARENT_DIR,
                    format!(
                        "refusing apply/rollback beneath ancestor directory {} owned by uid {} (expected 0 or effective uid {})",
                        anc.display(),
                        meta.uid(),
                        uid
                    ),
                ));
            }
        }
        cur_anc = anc.parent();
    }

    Ok(())
}

/// Fail-closed Unix owner-only / POSIX-ACL non-widening guard (`R47-P1-1`, `R46-P1-2`):
/// ensures atomic replacement with a newly created `0o600` temp inode can NEVER drop restrictive
/// POSIX.1e access ACLs or widen access to any non-owner principal in pure safe Rust
/// (`#![forbid(unsafe_code)]`):
/// 1. Target MUST be owned by `expected_uid` (`orig_uid == expected_uid`).
/// 2. Special mode bits (`setuid`/`setgid`/`sticky`, `0o7000`) MUST be zero.
/// 3. Non-owner permission bits (`group` and `other`, `0o077`) MUST ALL be zero (strictly
///    owner-only: e.g., `0o600`, `0o400`, `0o700`), failing closed with
///    `E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN` on any `0o644`/`0o640`/`0o664`/`0o666`/`0o755` target!
///    Because `(mode & 0o077) == 0` enforces BOTH `ACL_MASK == 0` AND `other == 0` on both the
///    original and staged inodes, ZERO non-owner access existed before or can exist after,
///    regardless of POSIX.1e access ACLs, inherited default ACLs, or GIDs.
#[cfg(unix)]
fn verify_regular_file_mode_and_owner_safe(
    path: &Path,
    orig_uid: u32,
    mode_bits: u32,
    expected_uid: u32,
) -> Result<(), RefinementError> {
    let mode = mode_bits & 0o7777;
    if orig_uid != expected_uid {
        return Err(RefinementError::new(
            E_PROPAGATE_GROUP_ACCESS_WIDENING,
            format!(
                "refusing atomic replacement of {} owned by uid {} (expected effective uid {})",
                path.display(),
                orig_uid,
                expected_uid
            ),
        ));
    }
    if (mode & 0o7000) != 0 {
        return Err(RefinementError::new(
            E_PROPAGATE_GROUP_ACCESS_WIDENING,
            format!(
                "refusing atomic replacement of {} with special mode bits {:04o}",
                path.display(),
                mode
            ),
        ));
    }
    if (mode & 0o077) != 0 {
        return Err(RefinementError::new(
            E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN,
            format!(
                "refusing atomic replacement of non-owner-accessible target {} (mode {:04o}): safe-Rust (#![forbid(unsafe_code)]) propagate-hash --apply cannot inspect or copy POSIX.1e access ACLs on non-owner-accessible files; restrict target files to owner-only permissions (e.g., 0600) before applying",
                path.display(),
                mode
            ),
        ));
    }
    Ok(())
}

/// Snapshot of a regular file bound ONCE to its canonical parent directory, basename, open-fd
/// inode identity, metadata, and exact bytes read strictly from that single `O_NOFOLLOW` descriptor
/// (`R46-P1-1`, `R46-P2-3`).
#[derive(Clone, Debug)]
struct BoundRegularFile {
    parent_canon: PathBuf,
    file_name: OsString,
    bound_path: PathBuf,
    bytes: Vec<u8>,
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
    #[cfg(unix)]
    uid: u32,
    #[cfg(unix)]
    mode: u32,
    perms: std::fs::Permissions,
}

/// Resolves `raw_path` ONCE into `(parent_canon, file_name, bound_path)`, verifies parent directory
/// chain safety and optional root confinement, opens `bound_path` with `O_NOFOLLOW` on Unix, checks
/// `fstat(fd)` matches `lstat(bound_path)` `(dev, ino)`, and reads all bytes strictly from that
/// single open `File` descriptor (`R46-P1-1`, `R46-P2-3`).
fn open_bound_regular_file_no_symlink(
    raw_path: &Path,
    required_root: Option<&Path>,
    expected_uid: Option<u32>,
) -> Result<BoundRegularFile, RefinementError> {
    if let Some(root_canon) = required_root {
        if raw_path.starts_with(root_canon) {
            verify_no_symlink_components_under_root(root_canon, raw_path)?;
        }
    }

    let parent_raw = raw_path.parent().ok_or_else(|| {
        RefinementError::new(
            "E_IO",
            format!("path {} has no parent directory", raw_path.display()),
        )
    })?;
    let parent = if parent_raw.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent_raw
    };
    let parent_canon = std::fs::canonicalize(parent).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing parent directory {}: {e}",
                parent.display()
            ),
        )
    })?;
    let file_name = raw_path
        .file_name()
        .ok_or_else(|| {
            RefinementError::new(
                "E_IO",
                format!("path {} has no file name", raw_path.display()),
            )
        })?
        .to_os_string();
    let bound_path = parent_canon.join(&file_name);

    if let Some(root_canon) = required_root {
        if !parent_canon.starts_with(root_canon) || !bound_path.starts_with(root_canon) {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "target {} escapes canonical source directory {}",
                    bound_path.display(),
                    root_canon.display()
                ),
            ));
        }
        verify_no_symlink_components_under_root(root_canon, &bound_path)?;
    }

    #[cfg(unix)]
    verify_safe_parent_dir_chain(&parent_canon, required_root, expected_uid)?;
    #[cfg(not(unix))]
    let _ = expected_uid;

    let sym_meta = std::fs::symlink_metadata(&bound_path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed stating bound file {}: {e}", bound_path.display()),
        )
    })?;
    if sym_meta.file_type().is_symlink() || !sym_meta.is_file() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "refusing to read symlinked or non-regular file {}",
                bound_path.display()
            ),
        ));
    }

    let mut open_opts = std::fs::OpenOptions::new();
    open_opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        let o_nofollow = unix_o_nofollow_required()?;
        open_opts.custom_flags(o_nofollow);
    }
    let mut file = open_opts.open(&bound_path).map_err(|e| {
        #[cfg(unix)]
        if is_eloop_io_error(&e) {
            return RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "refusing to follow symlink while opening {}: {e}",
                    bound_path.display()
                ),
            );
        }
        RefinementError::new(
            "E_IO",
            format!("failed opening bound file {}: {e}", bound_path.display()),
        )
    })?;

    let fd_meta = file.metadata().map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed stating open descriptor for {}: {e}",
                bound_path.display()
            ),
        )
    })?;
    if !fd_meta.is_file() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "open descriptor for {} is not a regular file",
                bound_path.display()
            ),
        ));
    }

    #[cfg(unix)]
    let (dev, ino, uid, mode) = {
        use std::os::unix::fs::MetadataExt as _;
        let sym_id = (sym_meta.dev(), sym_meta.ino());
        let fd_id = (fd_meta.dev(), fd_meta.ino());
        if fd_id != sym_id {
            return Err(RefinementError::new(
                E_PROPAGATE_DEST_IDENTITY_CHANGED,
                format!(
                    "file {} changed identity between lstat ({:?}) and open ({:?})",
                    bound_path.display(),
                    sym_id,
                    fd_id
                ),
            ));
        }
        (fd_meta.dev(), fd_meta.ino(), fd_meta.uid(), fd_meta.mode())
    };
    let perms = fd_meta.permissions();

    let mut bytes = Vec::new();
    file.read_to_end(&mut bytes).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed reading bound file {}: {e}", bound_path.display()),
        )
    })?;

    Ok(BoundRegularFile {
        parent_canon,
        file_name,
        bound_path,
        bytes,
        #[cfg(unix)]
        dev,
        #[cfg(unix)]
        ino,
        #[cfg(unix)]
        uid,
        #[cfg(unix)]
        mode,
        perms,
    })
}

#[cfg(unix)]
fn remove_tmp_if_same_inode(tmp_path: &Path, expected_id: (u64, u64)) {
    use std::os::unix::fs::MetadataExt as _;
    if let Ok(meta) = std::fs::symlink_metadata(tmp_path) {
        if !meta.file_type().is_symlink()
            && meta.is_file()
            && (meta.dev(), meta.ino()) == expected_id
        {
            let _ = std::fs::remove_file(tmp_path);
        }
    }
}

#[derive(Debug)]
struct AtomicReplaceOutcome {
    orig_perms: std::fs::Permissions,
    new_identity: Option<(u64, u64)>,
}

/// Atomically replaces an existing regular non-symlink file using an `O_CREAT | O_EXCL` temp file
/// (initial Unix mode `0o600` so sensitive content is never briefly world-readable under umask
/// `022`) in its verified owner-only non-group/world-writable non-setgid canonical parent directory,
/// enforcing:
/// - `R47-P1-1`: strictly owner-only target mode (`(mode & 0o077) == 0`, `(mode & 0o7000) == 0`,
///   `uid == expected_uid`) so POSIX.1e access ACLs can NEVER be dropped to widen access;
/// - `R47-P1-2`: exact destination permission preservation (`expected_dest_mode` verified BOTH
///   before staging AND immediately before `fs::rename`, failing closed with
///   `E_PROPAGATE_DEST_PERMS_CHANGED` on any permission drift);
/// - `R47-P2-1`: pre-staging `O_NOFOLLOW` destination content BLAKE3 verification
///   (`E_PROPAGATE_DEST_CONTENT_CHANGED`) so concurrent in-place edits fail closed;
/// - `R46-P1-1`/`R46-P2-3`: destination `(dev, ino)` identity binding immediately before `fs::rename`,
///   restoring owner-only permissions strictly through the open `File` descriptor (`fchmod`, NEVER
///   pathname `chmod`) + `sync_all()`.
///
/// Used identically on both `--apply` AND rollback so both enforce the exact same invariants.
///
/// `R48-P1-3`: On non-Unix platforms, fails closed with `E_PROPAGATE_UNSUPPORTED_PLATFORM`
/// because pure safe Rust cannot preserve native ACLs/DACLs via fd-bound permissions.
#[cfg(not(unix))]
fn write_regular_file_atomic_no_symlink(
    _target_path: &Path,
    _required_root_canon: Option<&Path>,
    _bytes: &[u8],
    _explicit_perms: Option<&std::fs::Permissions>,
    _expected_dest_identity: Option<(u64, u64)>,
    _expected_dest_mode: Option<u32>,
    _expected_dest_blake3: Option<&str>,
) -> Result<AtomicReplaceOutcome, RefinementError> {
    Err(RefinementError::new(
        E_PROPAGATE_UNSUPPORTED_PLATFORM,
        "propagate-hash --apply requires Unix owner-only fd-bound permission preservation; non-Unix mutation is refused fail-closed because safe Rust cannot preserve native ACLs/DACLs",
    ))
}

#[cfg(unix)]
fn write_regular_file_atomic_no_symlink(
    target_path: &Path,
    required_root_canon: Option<&Path>,
    bytes: &[u8],
    explicit_perms: Option<&std::fs::Permissions>,
    expected_dest_identity: Option<(u64, u64)>,
    expected_dest_mode: Option<u32>,
    expected_dest_blake3: Option<&str>,
) -> Result<AtomicReplaceOutcome, RefinementError> {
    let expected_uid = current_propagate_effective_uid()?;

    if let Some(root_canon) = required_root_canon {
        if target_path.starts_with(root_canon) {
            verify_no_symlink_components_under_root(root_canon, target_path)?;
        }
    }

    let parent_raw = target_path.parent().ok_or_else(|| {
        RefinementError::new(
            "E_IO",
            format!("target path {} has no parent directory", target_path.display()),
        )
    })?;
    let parent = if parent_raw.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent_raw
    };
    let parent_canon = std::fs::canonicalize(parent).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing parent directory {}: {e}",
                parent.display()
            ),
        )
    })?;
    let file_name = target_path.file_name().ok_or_else(|| {
        RefinementError::new(
            "E_IO",
            format!("target path {} has no file name", target_path.display()),
        )
    })?;
    let safe_target = parent_canon.join(file_name);

    if let Some(root_canon) = required_root_canon {
        if !parent_canon.starts_with(root_canon) || !safe_target.starts_with(root_canon) {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "target {} escapes canonical source directory {}",
                    safe_target.display(),
                    root_canon.display()
                ),
            ));
        }
        verify_no_symlink_components_under_root(root_canon, &safe_target)?;
    }

    // R45-P1-1 & R46-P1-2 & R46-P2-1: Verify owner-only, non-group/world-writable, non-setgid
    // parent directory chain BEFORE stating/creating any temp file!
    #[cfg(unix)]
    verify_safe_parent_dir_chain(&parent_canon, required_root_canon, Some(expected_uid))?;
    #[cfg(unix)]
    let expected_parent_id = dir_dev_ino(&parent_canon)?;

    let target_meta = std::fs::symlink_metadata(&safe_target).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed stating target file {}: {e}", safe_target.display()),
        )
    })?;
    if target_meta.file_type().is_symlink() || !target_meta.is_file() {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "refusing to write non-regular or symlinked target {}",
                safe_target.display()
            ),
        ));
    }

    let canon_target = std::fs::canonicalize(&safe_target).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing target file {}: {e}",
                safe_target.display()
            ),
        )
    })?;
    if canon_target != safe_target {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "canonical path {} disagrees with confined target {}",
                canon_target.display(),
                safe_target.display()
            ),
        ));
    }

    let orig_perms = target_meta.permissions();

    let (orig_dev_ino, orig_uid, staged_mode) = {
        use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
        let cur_id = (target_meta.dev(), target_meta.ino());
        if let Some(exp_id) = expected_dest_identity {
            if cur_id != exp_id {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_IDENTITY_CHANGED,
                    format!(
                        "destination {} changed (dev, ino) from {:?} to {:?} before staging",
                        safe_target.display(),
                        exp_id,
                        cur_id
                    ),
                ));
            }
        }
        let orig_uid = target_meta.uid();
        let orig_mode = target_meta.mode() & 0o7777;
        // R47-P1-2: Reject ANY destination permission drift before staging!
        if let Some(exp_mode_raw) = expected_dest_mode {
            let exp_mode = exp_mode_raw & 0o7777;
            if orig_mode != exp_mode {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "destination {} changed permissions from {:04o} to {:04o} before staging",
                        safe_target.display(),
                        exp_mode,
                        orig_mode
                    ),
                ));
            }
        }
        if let Some(exp_perms) = explicit_perms {
            let desired_mode = exp_perms.mode() & 0o7777;
            if desired_mode != orig_mode {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "destination {} current permissions {:04o} disagree with planned permissions {:04o} before staging",
                        safe_target.display(),
                        orig_mode,
                        desired_mode
                    ),
                ));
            }
        }
        // R47-P1-1: Fail closed unless destination is owned by `expected_uid`, has zero special
        // bits (`0o7000`), and is strictly owner-only (`(mode & 0o077) == 0`).
        verify_regular_file_mode_and_owner_safe(&safe_target, orig_uid, orig_mode, expected_uid)?;
        (cur_id, orig_uid, orig_mode & 0o700)
    };

    // R47-P2-1: Pre-staging `O_NOFOLLOW` destination content BLAKE3 verification so concurrent
    // in-place edits between planning and apply fail closed instead of silently being overwritten!
    if let Some(expected_digest) = expected_dest_blake3 {
        let mut read_opts = std::fs::OpenOptions::new();
        read_opts.read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt as _;
            let o_nofollow = unix_o_nofollow_required()?;
            read_opts.custom_flags(o_nofollow);
        }
        let mut cur_file = read_opts.open(&safe_target).map_err(|e| {
            #[cfg(unix)]
            if is_eloop_io_error(&e) {
                return RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "refusing to follow symlink while verifying destination {}: {e}",
                        safe_target.display()
                    ),
                );
            }
            RefinementError::new(
                "E_IO",
                format!(
                    "failed opening destination {} for pre-stage digest verification: {e}",
                    safe_target.display()
                ),
            )
        })?;
        let cur_fd_meta = cur_file.metadata().map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!(
                    "failed stating open destination descriptor {}: {e}",
                    safe_target.display()
                ),
            )
        })?;
        if !cur_fd_meta.is_file() {
            return Err(RefinementError::new(
                E_PROPAGATE_SYMLINK_FORBIDDEN,
                format!(
                    "open destination descriptor {} is not a regular file",
                    safe_target.display()
                ),
            ));
        }
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt as _;
            let cur_fd_id = (cur_fd_meta.dev(), cur_fd_meta.ino());
            let required_id = expected_dest_identity.unwrap_or(orig_dev_ino);
            if cur_fd_id != required_id {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_IDENTITY_CHANGED,
                    format!(
                        "destination {} changed (dev, ino) from {:?} to {:?} during pre-stage digest check",
                        safe_target.display(),
                        required_id,
                        cur_fd_id
                    ),
                ));
            }
            let cur_fd_mode = cur_fd_meta.mode() & 0o7777;
            if cur_fd_mode != staged_mode {
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "destination {} changed permissions from {:04o} to {:04o} during pre-stage digest check",
                        safe_target.display(),
                        staged_mode,
                        cur_fd_mode
                    ),
                ));
            }
            verify_regular_file_mode_and_owner_safe(
                &safe_target,
                cur_fd_meta.uid(),
                cur_fd_mode,
                expected_uid,
            )?;
        }
        let mut cur_bytes = Vec::new();
        cur_file.read_to_end(&mut cur_bytes).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!(
                    "failed reading destination {} for pre-stage digest verification: {e}",
                    safe_target.display()
                ),
            )
        })?;
        let actual_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &cur_bytes);
        if actual_digest != expected_digest {
            return Err(RefinementError::new(
                E_PROPAGATE_DEST_CONTENT_CHANGED,
                format!(
                    "destination {} content changed before staging (expected blake3 {}, observed {})",
                    safe_target.display(),
                    expected_digest,
                    actual_digest
                ),
            ));
        }
    }

    let file_name_str = file_name.to_string_lossy();
    let tmp_path = parent_canon.join(format!(
        ".{file_name_str}.noble-prop.tmp.{}.{}",
        std::process::id(),
        TMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let mut open_opts = std::fs::OpenOptions::new();
    open_opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        let o_nofollow = unix_o_nofollow_required()?;
        open_opts.mode(0o600).custom_flags(o_nofollow);
    }
    let mut tmp_file = open_opts.open(&tmp_path).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!("failed creating temp file {}: {e}", tmp_path.display()),
        )
    })?;

    #[cfg(unix)]
    let (effective_uid, expected_tmp_id) = {
        use std::os::unix::fs::MetadataExt as _;
        let tmp_meta = tmp_file.metadata().map_err(|e| {
            let _ = std::fs::remove_file(&tmp_path);
            RefinementError::new(
                "E_IO",
                format!("failed stating open temp file {}: {e}", tmp_path.display()),
            )
        })?;
        (tmp_meta.uid(), (tmp_meta.dev(), tmp_meta.ino()))
    };
    let cleanup_tmp = || {
        remove_tmp_if_same_inode(&tmp_path, expected_tmp_id);
    };

    // R45-P1-1 & R47-P1-1: Verify parent directory chain and effective UID of the newly created
    // `0o600` temp inode BEFORE writing/setting permissions!
    #[cfg(unix)]
    {
        if effective_uid != expected_uid {
            cleanup_tmp();
            return Err(RefinementError::new(
                E_PROPAGATE_UNSAFE_PARENT_DIR,
                format!(
                    "new temp file {} has uid {} disagreeing with effective uid {}",
                    tmp_path.display(),
                    effective_uid,
                    expected_uid
                ),
            ));
        }
        if let Err(err) =
            verify_safe_parent_dir_chain(&parent_canon, required_root_canon, Some(effective_uid))
        {
            cleanup_tmp();
            return Err(err);
        }
        if let Err(err) = verify_regular_file_mode_and_owner_safe(
            &safe_target,
            orig_uid,
            staged_mode,
            effective_uid,
        ) {
            cleanup_tmp();
            return Err(err);
        }
    }

    // R45-P1-1: Write bytes, restore exact verified owner-only permissions STRICTLY through the
    // open `File` fd (`fchmod`, NEVER pathname `std::fs::set_permissions`), and `sync_all()` while
    // `tmp_file` is open!
    let staged_perms = {
        use std::os::unix::fs::PermissionsExt as _;
        std::fs::Permissions::from_mode(staged_mode & 0o700)
    };

    if let Err(e) = tmp_file
        .write_all(bytes)
        .and_then(|()| tmp_file.set_permissions(staged_perms))
        .and_then(|()| tmp_file.sync_all())
    {
        cleanup_tmp();
        return Err(RefinementError::new(
            "E_IO",
            format!(
                "failed writing/restoring permissions/syncing temp file {}: {e}",
                tmp_path.display()
            ),
        ));
    }

    // R45-P1-1 & R47-P1-1 & R47-P1-2: Confirm open temp fd carries the exact verified owner-only
    // mode, re-verify parent directory safety and `(dev, ino)`, AND confirm `&tmp_path` still
    // resolves (without following symlinks) to our exact open `tmp_file` `(dev, ino)` right
    // before atomic rename!
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        match tmp_file.metadata() {
            Ok(fd_m) if (fd_m.mode() & 0o7777) == (staged_mode & 0o700) => {}
            Ok(fd_m) => {
                cleanup_tmp();
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "staged temp file {} mode {:04o} disagrees with verified owner-only mode {:04o}",
                        tmp_path.display(),
                        fd_m.mode() & 0o7777,
                        staged_mode & 0o700
                    ),
                ));
            }
            Err(e) => {
                cleanup_tmp();
                return Err(RefinementError::new(
                    "E_IO",
                    format!(
                        "failed fstat on staged temp file {} before rename: {e}",
                        tmp_path.display()
                    ),
                ));
            }
        }
        if let Err(err) =
            verify_safe_parent_dir_chain(&parent_canon, required_root_canon, Some(effective_uid))
        {
            cleanup_tmp();
            return Err(err);
        }
        match dir_dev_ino(&parent_canon) {
            Ok(cur_id) if cur_id == expected_parent_id => {}
            Ok(_) => {
                cleanup_tmp();
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "parent directory {} changed (dev, ino) before atomic rename",
                        parent_canon.display()
                    ),
                ));
            }
            Err(err) => {
                cleanup_tmp();
                return Err(err);
            }
        }
        match std::fs::symlink_metadata(&tmp_path) {
            Ok(m)
                if !m.file_type().is_symlink()
                    && m.is_file()
                    && (m.dev(), m.ino()) == expected_tmp_id => {}
            Ok(_) => {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "staging temp path {} changed inode or became a symlink before rename",
                        tmp_path.display()
                    ),
                ));
            }
            Err(e) => {
                return Err(RefinementError::new(
                    "E_IO",
                    format!(
                        "failed re-stating temp file {} before rename: {e}",
                        tmp_path.display()
                    ),
                ));
            }
        }
    }
    drop(tmp_file);

    if let Some(root_canon) = required_root_canon {
        if let Err(err) = verify_no_symlink_components_under_root(root_canon, &safe_target) {
            cleanup_tmp();
            return Err(err);
        }
    }
    let dest_meta = match std::fs::symlink_metadata(&safe_target) {
        Ok(m) => m,
        Err(e) => {
            cleanup_tmp();
            return Err(RefinementError::new(
                "E_IO",
                format!(
                    "failed re-stating target {} before rename: {e}",
                    safe_target.display()
                ),
            ));
        }
    };
    if dest_meta.file_type().is_symlink() || !dest_meta.is_file() {
        cleanup_tmp();
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "target {} became a symlink or non-regular file before rename",
                safe_target.display()
            ),
        ));
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt as _;
        let cur_dest_id = (dest_meta.dev(), dest_meta.ino());
        let required_dest_id = expected_dest_identity.unwrap_or(orig_dev_ino);
        if cur_dest_id != required_dest_id {
            cleanup_tmp();
            return Err(RefinementError::new(
                E_PROPAGATE_DEST_IDENTITY_CHANGED,
                format!(
                    "destination {} changed (dev, ino) from {:?} to {:?} immediately before rename",
                    safe_target.display(),
                    required_dest_id,
                    cur_dest_id
                ),
            ));
        }
        // R47-P1-2: Reject ANY destination permission drift immediately before `fs::rename`!
        let final_dest_mode = dest_meta.mode() & 0o7777;
        if let Some(exp_mode_raw) = expected_dest_mode {
            let exp_mode = exp_mode_raw & 0o7777;
            if final_dest_mode != exp_mode {
                cleanup_tmp();
                return Err(RefinementError::new(
                    E_PROPAGATE_DEST_PERMS_CHANGED,
                    format!(
                        "destination {} changed permissions from {:04o} to {:04o} immediately before rename",
                        safe_target.display(),
                        exp_mode,
                        final_dest_mode
                    ),
                ));
            }
        }
        if final_dest_mode != staged_mode {
            cleanup_tmp();
            return Err(RefinementError::new(
                E_PROPAGATE_DEST_PERMS_CHANGED,
                format!(
                    "destination {} permissions {:04o} disagree with staged mode {:04o} immediately before rename",
                    safe_target.display(),
                    final_dest_mode,
                    staged_mode
                ),
            ));
        }
        if let Err(err) = verify_regular_file_mode_and_owner_safe(
            &safe_target,
            dest_meta.uid(),
            final_dest_mode,
            effective_uid,
        ) {
            cleanup_tmp();
            return Err(err);
        }
    }

    std::fs::rename(&tmp_path, &safe_target).map_err(|e| {
        cleanup_tmp();
        RefinementError::new(
            "E_IO",
            format!("failed atomically replacing {}: {e}", safe_target.display()),
        )
    })?;

    let new_identity = Some(expected_tmp_id);

    Ok(AtomicReplaceOutcome {
        orig_perms,
        new_identity,
    })
}

/// Acquires ONE canonical workspace lock inside `root_canon` (`R50-P1-1`):
/// `<root_canon>/.noble-propagate-workspace.noble-store.lock` via atomic `O_CREAT|O_EXCL`.
fn acquire_propagate_workspace_lock(
    root_canon: &Path,
    max_attempts: usize,
    backoff: Duration,
) -> Result<ManifestFileLock, RefinementError> {
    let sentinel = root_canon.join(PROPAGATE_WORKSPACE_LOCK_SENTINEL);
    ManifestFileLock::acquire(&sentinel, max_attempts, backoff)
        .map_err(|e| RefinementError::new(e.code, e.message))
}

/// Dekker's protocol overlap exclusion (`R50-P1-1`): called IMMEDIATELY AFTER acquiring our own
/// workspace lock in `root_canon` and BEFORE reading/planning/writing ANY file.
///
/// Fails closed with `E_PROPAGATE_OVERLAPPING_WORKSPACE` if:
/// 1. ANY strict ancestor directory (`root_canon.ancestors().skip(1)`) holds an active
///    `.noble-propagate-workspace.noble-store.lock`, OR
/// 2. ANY strict non-symlink descendant directory in the propagation traversal domain holds an
///    active `.noble-propagate-workspace.noble-store.lock`.
fn check_no_overlapping_workspace_locks(root_canon: &Path) -> Result<(), RefinementError> {
    for anc in root_canon.ancestors().skip(1) {
        let anc_lock = anc.join(PROPAGATE_WORKSPACE_LOCK_FILENAME);
        match std::fs::symlink_metadata(&anc_lock) {
            Ok(_) => {
                return Err(RefinementError::new(
                    E_PROPAGATE_OVERLAPPING_WORKSPACE,
                    format!(
                        "refusing propagate-hash --apply on {}: overlapping active workspace lock detected in ancestor directory {} ({})",
                        root_canon.display(),
                        anc.display(),
                        anc_lock.display()
                    ),
                ));
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(RefinementError::new(
                    E_PROPAGATE_OVERLAPPING_WORKSPACE,
                    format!(
                        "failed checking ancestor workspace lock {}: {e}",
                        anc_lock.display()
                    ),
                ));
            }
        }
    }

    let mut stack = vec![root_canon.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let dir_meta = std::fs::symlink_metadata(&dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating directory {}: {e}", dir.display()),
            )
        })?;
        if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() || !dir.starts_with(root_canon) {
            continue;
        }
        if dir != root_canon {
            let sub_lock = dir.join(PROPAGATE_WORKSPACE_LOCK_FILENAME);
            match std::fs::symlink_metadata(&sub_lock) {
                Ok(_) => {
                    return Err(RefinementError::new(
                        E_PROPAGATE_OVERLAPPING_WORKSPACE,
                        format!(
                            "refusing propagate-hash --apply on {}: overlapping active workspace lock detected in descendant directory {} ({})",
                            root_canon.display(),
                            dir.display(),
                            sub_lock.display()
                        ),
                    ));
                }
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => {
                    return Err(RefinementError::new(
                        E_PROPAGATE_OVERLAPPING_WORKSPACE,
                        format!(
                            "failed checking descendant workspace lock {}: {e}",
                            sub_lock.display()
                        ),
                    ));
                }
            }
        }
        let entries = std::fs::read_dir(&dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed reading directory {}: {e}", dir.display()),
            )
        })?;
        for entry in entries {
            let entry = entry.map_err(|e| {
                RefinementError::new("E_IO", format!("failed iterating directory entry: {e}"))
            })?;
            let p = entry.path();
            let meta = std::fs::symlink_metadata(&p).map_err(|e| {
                RefinementError::new("E_IO", format!("failed stating {}: {e}", p.display()))
            })?;
            if meta.file_type().is_symlink() || !meta.is_dir() {
                continue;
            }
            let name = entry.file_name();
            let name_s = name.to_string_lossy();
            if name_s.starts_with('.') || name_s == "target" || name_s == "node_modules" {
                continue;
            }
            let sub_canon = std::fs::canonicalize(&p).map_err(|e| {
                RefinementError::new(
                    "E_IO",
                    format!("failed canonicalizing subdirectory {}: {e}", p.display()),
                )
            })?;
            if sub_canon.starts_with(root_canon) && sub_canon != root_canon {
                stack.push(sub_canon);
            }
        }
    }
    Ok(())
}

/// Strictly parses `noble-ns.json` (`R50-P1-2`, `R50-P2-3`):
/// - Rejects ANY duplicate JSON object key at ANY nesting level with `E_PCC_DUPLICATE_JSON_KEY`,
/// - Rejects positional JSON array root (`["noble-namespace/v1", {}]`) with `E_NAMESPACE_INVALID`,
/// - Rejects non-object `bindings` or positional JSON array bindings (`["<hash>", []]`) with
///   `E_NAMESPACE_INVALID`,
/// - Enforces `#[serde(deny_unknown_fields)]` on both `NamespaceManifest` and `NamespaceBinding`.
fn parse_strict_namespace_manifest(
    ns_raw: &str,
    path: &Path,
) -> Result<NamespaceManifest, RefinementError> {
    let strict_val =
        noble_ssa::nssa_call_ir::parse_strict_json_object(ns_raw).map_err(|e| match e {
            noble_ssa::nssa_call_ir::StrictJsonError::DuplicateKey(k) => RefinementError::new(
                "E_PCC_DUPLICATE_JSON_KEY",
                format!(
                    "namespace manifest {} contains duplicate JSON key `{k}`",
                    path.display()
                ),
            ),
            other => RefinementError::new(
                "E_NAMESPACE_INVALID",
                format!("invalid namespace manifest JSON {}: {other}", path.display()),
            ),
        })?;
    let root_map = strict_val.as_object().ok_or_else(|| {
        RefinementError::new(
            "E_NAMESPACE_INVALID",
            format!(
                "invalid namespace manifest JSON {}: root must be a JSON object",
                path.display()
            ),
        )
    })?;
    let bindings_map = match root_map.get("bindings") {
        Some(Value::Object(map)) => map,
        _ => {
            return Err(RefinementError::new(
                "E_NAMESPACE_INVALID",
                format!(
                    "invalid namespace manifest JSON {}: `bindings` must be a JSON object",
                    path.display()
                ),
            ));
        }
    };
    for (name, binding_val) in bindings_map {
        if !binding_val.is_object() {
            return Err(RefinementError::new(
                "E_NAMESPACE_INVALID",
                format!(
                    "invalid namespace manifest JSON {}: binding `{name}` must be a JSON object (positional arrays are forbidden)",
                    path.display()
                ),
            ));
        }
    }
    serde_json::from_value::<NamespaceManifest>(strict_val).map_err(|e| {
        RefinementError::new(
            "E_NAMESPACE_INVALID",
            format!("invalid namespace manifest JSON {}: {e}", path.display()),
        )
    })
}

/// Discovers regular `.nssa` files strictly beneath canonical `root_canon` without EVER following
/// symlinks (`fs::symlink_metadata` only, skipping symlinked files and symlinked directories, and
/// checking `canonicalize(p).starts_with(root_canon)`, `R42-P2-D`).
///
/// When `check_descendant_locks` is `true` (`R50-P1-1`), also fails closed with
/// `E_PROPAGATE_OVERLAPPING_WORKSPACE` if any strict subdirectory contains an active workspace
/// lockfile.
fn collect_nssa_files_sorted(
    root_canon: &Path,
    check_descendant_locks: bool,
) -> Result<Vec<PathBuf>, RefinementError> {
    let mut out = Vec::new();
    let mut stack = vec![root_canon.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let dir_meta = std::fs::symlink_metadata(&dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed stating directory {}: {e}", dir.display()),
            )
        })?;
        if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() || !dir.starts_with(root_canon) {
            continue;
        }
        let entries = std::fs::read_dir(&dir).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed reading directory {}: {e}", dir.display()),
            )
        })?;
        for entry in entries {
            let entry = entry.map_err(|e| {
                RefinementError::new("E_IO", format!("failed iterating directory entry: {e}"))
            })?;
            let p = entry.path();
            let name = entry.file_name();
            if check_descendant_locks
                && dir != root_canon
                && name == PROPAGATE_WORKSPACE_LOCK_FILENAME
            {
                return Err(RefinementError::new(
                    E_PROPAGATE_OVERLAPPING_WORKSPACE,
                    format!(
                        "refusing propagate-hash --apply on {}: overlapping active workspace lock detected in descendant directory {} ({})",
                        root_canon.display(),
                        dir.display(),
                        p.display()
                    ),
                ));
            }
            let meta = std::fs::symlink_metadata(&p).map_err(|e| {
                RefinementError::new("E_IO", format!("failed stating {}: {e}", p.display()))
            })?;
            // NEVER follow symlinks (files OR directories) during propagation discovery!
            if meta.file_type().is_symlink() {
                continue;
            }
            let name_s = name.to_string_lossy();
            if meta.is_dir() {
                if name_s.starts_with('.') || name_s == "target" || name_s == "node_modules" {
                    continue;
                }
                let sub_canon = std::fs::canonicalize(&p).map_err(|e| {
                    RefinementError::new(
                        "E_IO",
                        format!("failed canonicalizing subdirectory {}: {e}", p.display()),
                    )
                })?;
                if sub_canon.starts_with(root_canon) {
                    stack.push(sub_canon);
                }
            } else if meta.is_file() && p.extension().and_then(|e| e.to_str()) == Some("nssa") {
                let file_canon = std::fs::canonicalize(&p).map_err(|e| {
                    RefinementError::new(
                        "E_IO",
                        format!("failed canonicalizing file {}: {e}", p.display()),
                    )
                })?;
                if file_canon.starts_with(root_canon) && file_canon == p {
                    out.push(file_canon);
                }
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Rewrites exact 64-hex `#<from_hex>` references at unquoted non-comment `call #<hash>`,
/// `|> #<hash>`, and `slice.map #<hash>` sites on a single physical `.nssa` line (`R45-P2-3`,
/// `R46-P2-2`, `R47-P2-4`, `R48-P1-2`):
/// - Whole-line `#` comments (`line.trim_start().starts_with('#')`) are returned unchanged.
/// - Quoted string literals (`"..."` supporting `\"` / `\\` escapes, e.g. nominal type salts) are
///   skipped verbatim so quoted text is NEVER rewritten and `//` or `#` inside quotes never starts
///   a comment.
/// - Scanning matches `noble_ssa::nssa_module`'s exact tokenizer:
///   - Any unquoted `//` starts a line comment to EOL.
///   - Any unquoted `#` NOT immediately followed by a nonempty, entirely ASCII-hexadecimal token
///     (terminated by EOF, whitespace, `( ) { } , : = ;`, `->`, `=>`, `|>`, or `//`) starts an
///     inline `#` comment to EOL and preserves the remainder verbatim!
/// - `R48-P1-2`: Exact 64-hex matches are rewritten to `#<to_hex>`. Any abbreviated `8..64`-hex
///   token that matches a prefix of `from_hex` FAILS CLOSED with `E_PROPAGATE_ABBREVIATED_HASH`
///   rather than guessing. Distinct full 64-hex hashes and `< 8` / `> 64` hex tokens are untouched.
fn rewrite_line_hash_sites(
    line: &str,
    line_no: u32,
    from_hex: &str,
    to_hex: &str,
) -> Result<(String, Vec<FileSiteDiff>, Option<FileLineDiff>), RefinementError> {
    if line.trim_start().starts_with('#') {
        return Ok((line.to_string(), Vec::new(), None));
    }

    let bytes = line.as_bytes();
    let mut i = 0usize;
    let mut prev_tok = String::new();
    let mut new_code = String::with_capacity(line.len());
    let mut last_copied = 0usize;
    let mut diffs: Vec<FileSiteDiff> = Vec::new();

    while i < bytes.len() {
        let b = bytes[i];
        if b == b'"' {
            // Skip quoted string literal (`"..."` with `\"` / `\\` escapes) verbatim.
            let start = i;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' && i + 1 < bytes.len() && bytes[i + 1].is_ascii() {
                    i += 2;
                    continue;
                }
                if bytes[i] == b'"' {
                    i += 1;
                    break;
                }
                i += 1;
            }
            prev_tok = line[start..i].to_string();
            continue;
        }
        if bytes[i..].starts_with(b"//") {
            // First unquoted `//` line comment; preserve the entire comment suffix verbatim.
            break;
        }
        let ch = b as char;
        if ch.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if bytes[i..].starts_with(b"|>") {
            prev_tok = "|>".to_string();
            i += 2;
            continue;
        }
        if bytes[i..].starts_with(b"->")
            || bytes[i..].starts_with(b"=>")
            || bytes[i..].starts_with(b"::")
        {
            prev_tok = line[i..i + 2].to_string();
            i += 2;
            continue;
        }
        if matches!(ch, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';') {
            prev_tok = ch.to_string();
            i += 1;
            continue;
        }
        if b == b'#' {
            // R46-P2-2: Exact NSSA tokenizer alignment (`nssa_module.rs:132-165`):
            // scan until token boundary; if the suffix after `#` is empty or contains ANY non-hex
            // byte, this `#` begins an inline `#` comment to EOL -> STOP immediately!
            let hash_start = i + 1;
            let mut end = hash_start;
            while end < bytes.len() {
                let c = bytes[end];
                if c.is_ascii_whitespace()
                    || matches!(c, b'(' | b')' | b'{' | b'}' | b',' | b':' | b'=' | b';')
                {
                    break;
                }
                if bytes[end..].starts_with(b"->")
                    || bytes[end..].starts_with(b"=>")
                    || bytes[end..].starts_with(b"|>")
                    || bytes[end..].starts_with(b"//")
                {
                    break;
                }
                end += line[end..].chars().next().map_or(1, char::len_utf8);
            }
            let site_hex_raw = &line[hash_start..end];
            if site_hex_raw.is_empty() || !site_hex_raw.bytes().all(|hb| hb.is_ascii_hexdigit()) {
                // Inline `#` comment to EOL; copy the remainder verbatim without rewriting.
                break;
            }

            let kind = match prev_tok.as_str() {
                "call" => Some("call"),
                "|>" => Some("pipe"),
                "slice.map" => Some("slice.map"),
                _ => None,
            };
            if let Some(site_kind) = kind {
                let site_hex_lower = site_hex_raw.to_ascii_lowercase();
                let hex_len = site_hex_lower.len();
                // R47-P2-4 + R48-P1-2:
                // - Exact 64-hex match is rewritten to `#<to_hex>`.
                // - Abbreviated `8..64`-hex token matching prefix of `from_hex` fails closed with
                //   `E_PROPAGATE_ABBREVIATED_HASH` (never guess which function an abbreviation
                //   targets!).
                // - Distinct full 64-hex hashes and `< 8` / `> 64` hex tokens remain untouched!
                if hex_len == 64 {
                    if site_hex_lower == from_hex && site_hex_lower != to_hex {
                        let old_ref = format!("#{site_hex_raw}");
                        let new_ref = format!("#{to_hex}");
                        if old_ref != new_ref {
                            new_code.push_str(&line[last_copied..i]);
                            new_code.push_str(&new_ref);
                            last_copied = end;
                            diffs.push(FileSiteDiff {
                                line: line_no,
                                col: (i + 1) as u32,
                                kind: site_kind.to_string(),
                                old_ref,
                                new_ref,
                            });
                        }
                    }
                } else if (8..64).contains(&hex_len) && from_hex.starts_with(&site_hex_lower) {
                    return Err(RefinementError::new(
                        E_PROPAGATE_ABBREVIATED_HASH,
                        format!(
                            "line {line_no} col {}: abbreviated {site_kind} hash reference `#{site_hex_raw}` ({hex_len} hex chars) matches prefix of --from `{from_hex}`; refusing to guess whether it aliases --from or another function",
                            i + 1
                        ),
                    ));
                }
            }
            prev_tok = line[i..end].to_string();
            i = end;
            continue;
        }

        // General identifier / number / keyword token
        let start = i;
        while i < bytes.len() {
            let c = bytes[i] as char;
            if c.is_ascii_whitespace()
                || matches!(c, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';' | '#' | '"')
            {
                break;
            }
            if bytes[i..].starts_with(b"|>")
                || bytes[i..].starts_with(b"->")
                || bytes[i..].starts_with(b"=>")
                || bytes[i..].starts_with(b"//")
            {
                break;
            }
            i += 1;
        }
        prev_tok = line[start..i].to_string();
    }

    if diffs.is_empty() {
        return Ok((line.to_string(), diffs, None));
    }

    new_code.push_str(&line[last_copied..]);
    // R47-P2-6: Store each modified line's `old_line`/`new_line` ONCE (`O(L + k)` linear storage).
    let columns: Vec<u32> = diffs.iter().map(|d| d.col).collect();
    let line_diff = FileLineDiff {
        line: line_no,
        columns,
        site_count: diffs.len(),
        old_line: line.to_string(),
        new_line: new_code.clone(),
    };
    Ok((new_code, diffs, Some(line_diff)))
}

fn rewrite_nssa_source(
    src: &str,
    from_hex: &str,
    to_hex: &str,
) -> Result<(String, Vec<FileSiteDiff>, Vec<FileLineDiff>), RefinementError> {
    let from_norm = normalize_propagate_exact_64hex(from_hex, "from")?;
    let to_norm = normalize_propagate_exact_64hex(to_hex, "to")?;

    let mut out = String::with_capacity(src.len());
    let mut all_diffs = Vec::new();
    let mut modified_lines = Vec::new();

    for (line_no, segment) in (1u32..).zip(src.split_inclusive('\n')) {
        let (body, ending) = if let Some(b) = segment.strip_suffix("\r\n") {
            (b, "\r\n")
        } else if let Some(b) = segment.strip_suffix('\n') {
            (b, "\n")
        } else {
            (segment, "")
        };
        let (rewritten, diffs, line_diff) =
            rewrite_line_hash_sites(body, line_no, &from_norm, &to_norm)?;
        out.push_str(&rewritten);
        out.push_str(ending);
        all_diffs.extend(diffs);
        if let Some(ld) = line_diff {
            modified_lines.push(ld);
        }
    }

    Ok((out, all_diffs, modified_lines))
}

struct PendingSourceWrite {
    bound: BoundRegularFile,
    orig: String,
    orig_dest_blake3: String,
    rewritten: String,
    rewritten_dest_blake3: String,
}

struct WrittenSourceRollback<'a> {
    bound: &'a BoundRegularFile,
    orig_bytes: &'a [u8],
    orig_perms: std::fs::Permissions,
    new_identity: Option<(u64, u64)>,
    #[cfg(unix)]
    expected_mode: u32,
    written_dest_blake3: &'a str,
}

/// Rolls back previously written `.nssa` source files in reverse order without discarding any
/// rollback failures (`R46-P2-1`), attaching structured `rollback_attempted`, `rollback_succeeded`,
/// and `rollback_errors` fields to `original_err.details` and summarizing any rollback failures in
/// `original_err.message`.
fn rollback_written_sources(
    written_sources: &[WrittenSourceRollback<'_>],
    root_canon: &Path,
    mut original_err: RefinementError,
) -> RefinementError {
    if written_sources.is_empty() {
        return original_err;
    }

    let mut rollback_errors: Vec<String> = Vec::new();
    for rb in written_sources.iter().rev() {
        #[cfg(unix)]
        let rb_expected_mode = Some(rb.expected_mode);
        #[cfg(not(unix))]
        let rb_expected_mode = None;
        if let Err(rb_err) = write_regular_file_atomic_no_symlink(
            &rb.bound.bound_path,
            Some(root_canon),
            rb.orig_bytes,
            Some(&rb.orig_perms),
            rb.new_identity,
            rb_expected_mode,
            Some(rb.written_dest_blake3),
        ) {
            rollback_errors.push(format!(
                "{}: {}: {}",
                rb.bound.bound_path.display(),
                rb_err.code,
                rb_err.message
            ));
        }
    }

    let rollback_succeeded = rollback_errors.is_empty();
    if !rollback_succeeded {
        original_err.message = format!(
            "{}; ROLLBACK FAILED for {} file(s): {}",
            original_err.message,
            rollback_errors.len(),
            rollback_errors.join("; ")
        );
    }

    let details_obj = match original_err.details.take() {
        Some(Value::Object(mut map)) => {
            map.insert("rollback_attempted".to_string(), json!(true));
            map.insert("rollback_succeeded".to_string(), json!(rollback_succeeded));
            map.insert("rollback_errors".to_string(), json!(rollback_errors));
            Value::Object(map)
        }
        Some(other) => json!({
            "cause_details": other,
            "rollback_attempted": true,
            "rollback_succeeded": rollback_succeeded,
            "rollback_errors": rollback_errors,
        }),
        None => json!({
            "rollback_attempted": true,
            "rollback_succeeded": rollback_succeeded,
            "rollback_errors": rollback_errors,
        }),
    };
    original_err.details = Some(details_obj);
    original_err
}

/// Propagates a hash update (`from_hash -> to_hash`) across a mutable `noble-ns.json`
/// namespace manifest (preserving old hashes in append-only `history[]`) and all `.nssa`
/// files under `<DIR>`, returning a deterministic dry-run/apply diff and `propagation_blake3` receipt.
pub fn run_propagate_hash(args: &PropagateHashArgs) -> Result<Value, RefinementError> {
    // R48-P1-2: Require exact 64-character ASCII hex BLAKE3 digests for both `--from` and `--to`
    // (never guess ambiguous prefixes!).
    let from_hex = normalize_propagate_exact_64hex(&args.from_hash, "from")?;
    let to_hex = normalize_propagate_exact_64hex(&args.to_hash, "to")?;

    // R48-P1-3: On non-Unix platforms, fail closed immediately on `--apply` because pure safe Rust
    // cannot preserve native ACLs/DACLs via fd-bound permissions.
    #[cfg(not(unix))]
    if args.apply {
        return Err(RefinementError::new(
            E_PROPAGATE_UNSUPPORTED_PLATFORM,
            "propagate-hash --apply requires Unix owner-only fd-bound permission preservation; non-Unix mutation is refused fail-closed because safe Rust cannot preserve native ACLs/DACLs",
        ));
    }

    // R46-P1-1, R46-P2-1, R46-P2-3, R48-P1-1, R50-P1-1:
    // Obtain effective UID UP FRONT, canonicalize and verify BOTH `ns_parent_canon` AND
    // `root_canon` (`--dir`) BEFORE acquiring any lock.
    // On `--apply`:
    // 1. Require `ns_parent_canon == root_canon` (`E_PROPAGATE_NS_OUTSIDE_WORKSPACE`),
    // 2. Acquire ONE single canonical workspace lock (`root_canon/.noble-propagate-workspace.noble-store.lock`)
    //    via atomic `O_CREAT|O_EXCL` BEFORE reading/planning/writing ANY file,
    // 3. Immediately run Dekker's ancestor/descendant overlap check (`E_PROPAGATE_OVERLAPPING_WORKSPACE`)
    //    while holding `_workspace_lock` across the ENTIRE
    //    `[overlap check -> read manifest -> discover/read sources -> plan -> preflight -> write sources -> write manifest / rollback]`
    //    critical section!
    let my_uid = current_propagate_effective_uid()?;
    let ns_parent_raw = args.ns_path.parent().ok_or_else(|| {
        RefinementError::new(
            "E_IO",
            format!(
                "namespace manifest path {} has no parent directory",
                args.ns_path.display()
            ),
        )
    })?;
    let ns_parent = if ns_parent_raw.as_os_str().is_empty() {
        Path::new(".")
    } else {
        ns_parent_raw
    };
    let ns_parent_canon = std::fs::canonicalize(ns_parent).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "failed canonicalizing namespace manifest parent directory {}: {e}",
                ns_parent.display()
            ),
        )
    })?;
    let ns_file_name = args
        .ns_path
        .file_name()
        .ok_or_else(|| {
            RefinementError::new(
                "E_IO",
                format!(
                    "namespace manifest path {} has no file name",
                    args.ns_path.display()
                ),
            )
        })?
        .to_os_string();
    #[cfg(unix)]
    verify_safe_parent_dir_chain(&ns_parent_canon, Some(&ns_parent_canon), Some(my_uid))?;
    let ns_canonical_target = ns_parent_canon.join(&ns_file_name);

    let root_canon = canonicalize_propagate_root_dir(&args.dir_path)?;
    #[cfg(unix)]
    verify_safe_parent_dir_chain(&root_canon, Some(&root_canon), Some(my_uid))?;

    let _workspace_lock = if args.apply {
        if ns_parent_canon != root_canon {
            return Err(RefinementError::new(
                E_PROPAGATE_NS_OUTSIDE_WORKSPACE,
                format!(
                    "refusing propagate-hash --apply: namespace manifest parent {} must equal canonical workspace directory {}",
                    ns_parent_canon.display(),
                    root_canon.display()
                ),
            ));
        }
        let lock =
            acquire_propagate_workspace_lock(&root_canon, 100, Duration::from_millis(20))?;
        check_no_overlapping_workspace_locks(&root_canon)?;
        Some(lock)
    } else {
        None
    };

    // Bind `noble-ns.json` ONCE via safe `O_NOFOLLOW` descriptor read against the locked canonical
    // target before parsing JSON — never re-resolve raw `args.ns_path`!
    let ns_required_root = if args.apply {
        Some(root_canon.as_path())
    } else {
        None
    };
    let ns_bound =
        open_bound_regular_file_no_symlink(&ns_canonical_target, ns_required_root, Some(my_uid))?;
    if ns_bound.bound_path != ns_canonical_target {
        return Err(RefinementError::new(
            E_PROPAGATE_SYMLINK_FORBIDDEN,
            format!(
                "bound namespace path {} disagrees with locked canonical target {}",
                ns_bound.bound_path.display(),
                ns_canonical_target.display()
            ),
        ));
    }
    let ns_orig_dest_blake3 = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &ns_bound.bytes);
    #[cfg(unix)]
    verify_safe_parent_dir_chain(
        &ns_bound.parent_canon,
        Some(&ns_bound.parent_canon),
        Some(my_uid),
    )?;

    let ns_raw = String::from_utf8(ns_bound.bytes.clone()).map_err(|e| {
        RefinementError::new(
            "E_IO",
            format!(
                "namespace manifest {} is not valid UTF-8: {e}",
                ns_bound.bound_path.display()
            ),
        )
    })?;
    let mut manifest = parse_strict_namespace_manifest(&ns_raw, &ns_bound.bound_path)?;
    // R48-P2-1: Reject any unsupported namespace manifest schema fail-closed!
    if manifest.schema != NAMESPACE_MANIFEST_SCHEMA {
        return Err(RefinementError::new(
            E_NS_SCHEMA_UNSUPPORTED,
            format!(
                "unsupported namespace manifest schema `{}` in {} (expected `{NAMESPACE_MANIFEST_SCHEMA}`)",
                manifest.schema,
                ns_bound.bound_path.display()
            ),
        ));
    }

    let mut namespace_updates: Vec<NamespaceDiff> = Vec::new();
    for (name, binding) in &mut manifest.bindings {
        let cur_norm = binding
            .hash
            .trim()
            .strip_prefix('#')
            .unwrap_or(binding.hash.trim())
            .to_ascii_lowercase();
        if cur_norm.bytes().all(|b| b.is_ascii_hexdigit()) {
            if cur_norm.len() == 64 {
                if cur_norm == from_hex && cur_norm != to_hex {
                    let old_hash = binding.hash.clone();
                    let had_prefix = old_hash.trim().starts_with('#');
                    let new_hash = if had_prefix {
                        format!("#{to_hex}")
                    } else {
                        to_hex.clone()
                    };
                    binding.history.push(old_hash.clone());
                    binding.hash = new_hash.clone();
                    namespace_updates.push(NamespaceDiff {
                        name: name.clone(),
                        old_hash,
                        new_hash,
                        history_len_after: binding.history.len(),
                    });
                }
            } else if (8..64).contains(&cur_norm.len()) && from_hex.starts_with(&cur_norm) {
                return Err(RefinementError::new(
                    E_PROPAGATE_ABBREVIATED_HASH,
                    format!(
                        "namespace binding `{name}` uses abbreviated hash `{}` ({} hex chars) matching prefix of --from `{from_hex}`; refusing to guess whether it aliases --from or another function",
                        binding.hash,
                        cur_norm.len()
                    ),
                ));
            }
        }
    }

    let nssa_files = collect_nssa_files_sorted(&root_canon, args.apply)?;
    let mut file_diffs: Vec<FileDiff> = Vec::new();
    let mut pending_writes: Vec<PendingSourceWrite> = Vec::new();

    // R46-P2-3 & R47-P2-5: Confine source reads in BOTH `--dry-run` AND `--apply` modes via
    // `open_bound_regular_file_no_symlink` (`verify_safe_parent_dir_chain` + `O_NOFOLLOW` +
    // `(dev, ino)` verification BEFORE reading bytes) and enforce strictly injective canonical
    // relative receipt paths!
    for file_path in &nssa_files {
        let bound = open_bound_regular_file_no_symlink(file_path, Some(&root_canon), Some(my_uid))?;
        let rel_path = canonical_relative_receipt_path(&root_canon, &bound.bound_path)?;
        let orig = String::from_utf8(bound.bytes.clone()).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!(
                    "source file {} is not valid UTF-8: {e}",
                    bound.bound_path.display()
                ),
            )
        })?;
        let (rewritten, replacements, modified_lines) =
            rewrite_nssa_source(&orig, &from_hex, &to_hex)?;
        if !replacements.is_empty() {
            let old_blake3 = blake3_domain("noble-nssa-file/v1", orig.as_bytes());
            let new_blake3 = blake3_domain("noble-nssa-file/v1", rewritten.as_bytes());
            let orig_dest_blake3 = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes);
            let rewritten_dest_blake3 =
                blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, rewritten.as_bytes());
            file_diffs.push(FileDiff {
                path: rel_path,
                old_blake3,
                new_blake3,
                replacements,
                modified_lines,
            });
            pending_writes.push(PendingSourceWrite {
                bound,
                orig,
                orig_dest_blake3,
                rewritten,
                rewritten_dest_blake3,
            });
        }
    }

    let total_site_replacements: usize = file_diffs.iter().map(|f| f.replacements.len()).sum();
    let total_changes = namespace_updates.len() + total_site_replacements;

    if args.apply && total_changes > 0 {
        // R43-P2-4, R45-P1-1, R46-P1-1, R47-P1-1, R47-P1-2, R47-P2-1, R48-P1-1, R50-P1-1:
        // While holding `_workspace_lock`, preflight ALL bound source targets AND the bound
        // namespace manifest (owner UID, non-group/world-writable, non-setgid parent dir chain,
        // and strictly owner-only `(mode & 0o077) == 0` target mode) BEFORE modifying ANY file!
        for pending in &pending_writes {
            if pending.bound.parent_canon.join(&pending.bound.file_name) != pending.bound.bound_path
            {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "bound source path {} disagrees with canonical parent/basename",
                        pending.bound.bound_path.display()
                    ),
                ));
            }
            verify_no_symlink_components_under_root(&root_canon, &pending.bound.bound_path)?;
            #[cfg(unix)]
            {
                verify_safe_parent_dir_chain(
                    &pending.bound.parent_canon,
                    Some(&root_canon),
                    Some(my_uid),
                )?;
                verify_regular_file_mode_and_owner_safe(
                    &pending.bound.bound_path,
                    pending.bound.uid,
                    pending.bound.mode,
                    my_uid,
                )?;
            }
        }
        let rendered_manifest = if !namespace_updates.is_empty() {
            if ns_bound.parent_canon.join(&ns_bound.file_name) != ns_bound.bound_path {
                return Err(RefinementError::new(
                    E_PROPAGATE_SYMLINK_FORBIDDEN,
                    format!(
                        "bound namespace path {} disagrees with canonical parent/basename",
                        ns_bound.bound_path.display()
                    ),
                ));
            }
            verify_no_symlink_components_under_root(&ns_bound.parent_canon, &ns_bound.bound_path)?;
            #[cfg(unix)]
            {
                verify_safe_parent_dir_chain(
                    &ns_bound.parent_canon,
                    Some(&ns_bound.parent_canon),
                    Some(my_uid),
                )?;
                verify_regular_file_mode_and_owner_safe(
                    &ns_bound.bound_path,
                    ns_bound.uid,
                    ns_bound.mode,
                    my_uid,
                )?;
            }
            let mut rendered = serde_json::to_string_pretty(&manifest).map_err(|e| {
                RefinementError::new(
                    "E_IO",
                    format!("failed serializing namespace manifest: {e}"),
                )
            })?;
            rendered.push('\n');
            Some(rendered)
        } else {
            None
        };

        let mut written_sources: Vec<WrittenSourceRollback<'_>> =
            Vec::with_capacity(pending_writes.len());
        for pending in &pending_writes {
            #[cfg(unix)]
            let expected_id = Some((pending.bound.dev, pending.bound.ino));
            #[cfg(not(unix))]
            let expected_id = None;
            #[cfg(unix)]
            let expected_mode = Some(pending.bound.mode & 0o7777);
            #[cfg(not(unix))]
            let expected_mode = None;
            match write_regular_file_atomic_no_symlink(
                &pending.bound.bound_path,
                Some(&root_canon),
                pending.rewritten.as_bytes(),
                Some(&pending.bound.perms),
                expected_id,
                expected_mode,
                Some(pending.orig_dest_blake3.as_str()),
            ) {
                Ok(outcome) => {
                    written_sources.push(WrittenSourceRollback {
                        bound: &pending.bound,
                        orig_bytes: pending.orig.as_bytes(),
                        orig_perms: outcome.orig_perms,
                        new_identity: outcome.new_identity,
                        #[cfg(unix)]
                        expected_mode: pending.bound.mode & 0o7777,
                        written_dest_blake3: pending.rewritten_dest_blake3.as_str(),
                    });
                }
                Err(err) => {
                    return Err(rollback_written_sources(&written_sources, &root_canon, err));
                }
            }
        }

        if let Some(rendered_ns) = rendered_manifest {
            #[cfg(unix)]
            let ns_expected_id = Some((ns_bound.dev, ns_bound.ino));
            #[cfg(not(unix))]
            let ns_expected_id = None;
            #[cfg(unix)]
            let ns_expected_mode = Some(ns_bound.mode & 0o7777);
            #[cfg(not(unix))]
            let ns_expected_mode = None;
            if let Err(err) = write_regular_file_atomic_no_symlink(
                &ns_bound.bound_path,
                Some(&ns_bound.parent_canon),
                rendered_ns.as_bytes(),
                Some(&ns_bound.perms),
                ns_expected_id,
                ns_expected_mode,
                Some(ns_orig_dest_blake3.as_str()),
            ) {
                return Err(rollback_written_sources(&written_sources, &root_canon, err));
            }
        }
    }
    drop(_workspace_lock);

    // Deterministic BLAKE3 propagation receipt (identical between dry-run and `--apply`!)
    let receipt_payload = json!({
        "schema": PROPAGATION_RECEIPT_SCHEMA,
        "from_hash": from_hex,
        "to_hash": to_hex,
        "namespace_updates": namespace_updates,
        "file_diffs": file_diffs,
    });
    let receipt_bytes = serde_json::to_vec(&receipt_payload).unwrap_or_default();
    let propagation_blake3 = blake3_domain(PROPAGATION_RECEIPT_DOMAIN, &receipt_bytes);

    Ok(json!({
        "status": "ok",
        "schema": PROPAGATION_RECEIPT_SCHEMA,
        "confinement_model": PROPAGATE_CONFINEMENT_MODEL,
        "writer_serialization": PROPAGATE_WRITER_SERIALIZATION,
        "mode": if args.apply { "apply" } else { "dry-run" },
        "applied": args.apply && total_changes > 0,
        "idempotent_noop": total_changes == 0,
        "from_hash": from_hex,
        "to_hash": to_hex,
        "files_scanned": nssa_files.len(),
        "files_modified": file_diffs.len(),
        "namespace_updates_count": namespace_updates.len(),
        "site_replacements_count": total_site_replacements,
        "total_changes": total_changes,
        "namespace_updates": namespace_updates,
        "file_diffs": file_diffs,
        "propagation_blake3": propagation_blake3,
    }))
}

// ---------------------------------------------------------------------------
// Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use noble_ssa::ir::X86_64_TRIPLE;

    fn set_mode_0600(path: &Path) {
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o600)).unwrap();
        }
        #[cfg(not(unix))]
        {
            let _ = path;
        }
    }

    fn assert_conditional_numeric_preflight_ok(res: &Value) {
        assert_eq!(res["status"], "ok");
        assert_eq!(res["verified"], true);
        assert_eq!(res["numeric_preflight_ok"], true);
        assert_eq!(res["admission_status"], "conditional_numeric_preflight_ok");
        assert_eq!(res["call_admitted"], false);
        assert_eq!(res["unconditional_call_admitted"], false);
        let obligations = res["residual_caller_obligations"]
            .as_array()
            .expect("residual_caller_obligations MUST be a non-empty array");
        assert_eq!(obligations.len(), 4);
        assert!(obligations
            .iter()
            .any(|v| v.as_str().is_some_and(|s| s.contains("live_readable_llvm_object"))));
        assert!(obligations
            .iter()
            .any(|v| v.as_str().is_some_and(|s| s.contains("live_writable_llvm_object"))));
        assert!(obligations
            .iter()
            .any(|v| v.as_str().is_some_and(|s| s.contains("live_writable_stack_frame"))));
        assert!(obligations
            .iter()
            .any(|v| v.as_str().is_some_and(|s| s.contains("host_cpu_isa_and_xcr0_verified"))));
    }

    fn sample_opt_sha() -> String {
        PINNED_LLVM21_OPT_SHA256
            .map(str::to_string)
            .unwrap_or_else(|| "44".repeat(32))
    }

    fn sample_alive_sha() -> String {
        PINNED_ALIVE2_BINARY_SHA256
            .map(str::to_string)
            .unwrap_or_else(|| "55".repeat(32))
    }

    fn write_store_atomic(path: &Path, store: &RefinementStore) -> Result<(), RefinementError> {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                std::fs::create_dir_all(parent).map_err(|e| {
                    RefinementError::new(
                        "E_IO",
                        format!("failed creating store parent dir {}: {e}", parent.display()),
                    )
                })?;
            }
        }
        let mut rendered = serde_json::to_string_pretty(store)
            .map_err(|e| RefinementError::new("E_IO", format!("failed serializing store: {e}")))?;
        rendered.push('\n');
        let tmp_path = path.with_extension(format!(
            "json.tmp.{}.{}",
            std::process::id(),
            TMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::write(&tmp_path, rendered.as_bytes()).map_err(|e| {
            RefinementError::new(
                "E_IO",
                format!("failed writing temp store {}: {e}", tmp_path.display()),
            )
        })?;
        std::fs::rename(&tmp_path, path).map_err(|e| {
            let _ = std::fs::remove_file(&tmp_path);
            RefinementError::new(
                "E_IO",
                format!("failed finalizing store {}: {e}", path.display()),
            )
        })?;
        Ok(())
    }

    fn sample_record(ref_h: &str, fast_h: &str, cpu: &str) -> RefinementRecord {
        let opt_sha = sample_opt_sha();
        let alive_sha = sample_alive_sha();
        let mut rec = RefinementRecord {
            fn_name: "rwkv_poly".to_string(),
            target_ref_hash: ref_h.to_string(),
            impl_fast_hash: fast_h.to_string(),
            direction: REFINEMENT_DIRECTION_REFINES.to_string(),
            prover: DEFAULT_PROVER.to_string(),
            prover_version: "Alive2 21.0-pinned-test".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_cpu: cpu.to_string(),
            fast_math: false,
            preconditions: DEFAULT_PRECONDITIONS
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            alive2_summary: "Transformation seems to be correct! | 1 correct transformations | 0 incorrect transformations".to_string(),
            ref_o3_llvm_blake3: "11".repeat(32),
            impl_o3_llvm_blake3: "22".repeat(32),
            alive2_cfg_coverage: Alive2CfgCoverage::LoopFreeBothSides,
            proof_blake3: "33".repeat(32),
            assurance_tier: None,
            pcc_proof_cache_key: None,
            proof_scope: None,
            stmt_blake3: None,
            required_out_bytes: None,
            call_admission_contract: RefinementCallAdmissionContract::RefinementOnly,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
            prover_binary_path: Some(DEFAULT_ALIVE2_BIN.to_string()),
            prover_binary_sha256: Some(alive_sha),
            prover_version_observed: Some("Alive2 21.0-pinned-test".to_string()),
            opt_binary_path: Some(format!("{DEFAULT_LLVM21_BIN_DIR}/opt")),
            opt_binary_sha256: Some(opt_sha),
            opt_version_observed: Some("LLVM version 21.1.8".to_string()),
            prover_pinned: true,
            trust_model: Some(TRUST_MODEL_PINNED_PROVER.to_string()),
            record_blake3: String::new(),
        };
        rec.record_blake3 = compute_record_blake3(&rec);
        rec
    }

    fn sample_policy_for_store(store_path: &Path) -> TrustedRefinementStorePolicy {
        let store = load_and_verify_store(store_path).unwrap();
        TrustedRefinementStorePolicy {
            expected_store_blake3: store.store_blake3,
            pinned_prover_sha256: sample_alive_sha(),
            pinned_opt_sha256: sample_opt_sha(),
        }
    }

    fn sample_legacy_unattested_record(ref_h: &str, fast_h: &str, cpu: &str) -> RefinementRecord {
        let mut rec = RefinementRecord {
            fn_name: "rwkv_poly".to_string(),
            target_ref_hash: ref_h.to_string(),
            impl_fast_hash: fast_h.to_string(),
            direction: REFINEMENT_DIRECTION_REFINES.to_string(),
            prover: DEFAULT_PROVER.to_string(),
            prover_version: DEFAULT_PROVER_VERSION.to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_cpu: cpu.to_string(),
            fast_math: false,
            preconditions: DEFAULT_PRECONDITIONS
                .iter()
                .map(|s| (*s).to_string())
                .collect(),
            alive2_summary: "Transformation seems to be correct! | 1 correct transformations | 0 incorrect transformations".to_string(),
            ref_o3_llvm_blake3: "11".repeat(32),
            impl_o3_llvm_blake3: "22".repeat(32),
            alive2_cfg_coverage: Alive2CfgCoverage::LoopFreeBothSides,
            proof_blake3: "33".repeat(32),
            assurance_tier: None,
            pcc_proof_cache_key: None,
            proof_scope: Some(ProofScope::LoopFree),
            stmt_blake3: None,
            required_out_bytes: None,
            call_admission_contract: RefinementCallAdmissionContract::RefinementOnly,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
            prover_binary_path: None,
            prover_binary_sha256: None,
            prover_version_observed: None,
            opt_binary_path: None,
            opt_binary_sha256: None,
            opt_version_observed: None,
            prover_pinned: false,
            trust_model: None,
            record_blake3: String::new(),
        };
        rec.record_blake3 = compute_record_blake3(&rec);
        rec
    }

    fn sample_scoped_record(
        ref_h: &str,
        fast_h: &str,
        scope: ProofScope,
    ) -> RefinementRecord {
        let mut rec = sample_record(ref_h, fast_h, "native");
        rec.proof_scope = Some(scope);
        rec.record_blake3 = compute_record_blake3(&rec);
        rec
    }

    fn sample_native_pcc_record(
        ref_h: &str,
        fast_h: &str,
        fn_name: &str,
        scope: ProofScope,
        required_out_bytes: u64,
        required_stack_bytes: u64,
    ) -> RefinementRecord {
        let mut rec = sample_scoped_record(ref_h, fast_h, scope);
        rec.fn_name = fn_name.to_string();
        let stmt_b3 = blake3_domain("noble-test-native-stmt/v1", format!("{fn_name}:{ref_h}:{fast_h}").as_bytes());
        let code_b3 = blake3_domain("noble-test-native-code/v1", format!("{fn_name}:{required_stack_bytes}").as_bytes());
        let export_b3 = blake3_domain("noble-test-native-export/v1", format!("{fn_name}:{ref_h}:{fast_h}").as_bytes());
        let raw_ssa_b3 = blake3_domain("noble-test-native-raw-ssa/v1", format!("{fn_name}:{fast_h}").as_bytes());
        let sem_b3 = ANCHORED_SOURCE_CLOSURE.unwrap().to_string();
        rec.stmt_blake3 = Some(stmt_b3.clone());
        rec.required_out_bytes = Some(required_out_bytes);
        rec.call_admission_contract = RefinementCallAdmissionContract::NativePccFixedOut {
            code_blake3: code_b3.into_boxed_str(),
            stmt_blake3: stmt_b3.into_boxed_str(),
            semantics_blake3: sem_b3.into_boxed_str(),
            export_blake3: export_b3.into_boxed_str(),
            certified_impl_entry_hash: fast_h.to_string().into_boxed_str(),
            certified_raw_ssa_blake3: raw_ssa_b3.into_boxed_str(),
            native_max_admissible_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            required_out_bytes,
            required_stack_bytes,
            rdi_align_bytes: 1,
            rsi_align_bytes: 8,
            ref_required_in_bytes: 0,
            ref_required_out_bytes: required_out_bytes,
            ref_max_n: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
            independent_kernel_verified: true,
        };
        rec.record_blake3 = compute_record_blake3(&rec);
        rec
    }

    #[cfg(unix)]
    fn write_executable_script_atomic(path: &Path, body: &str) {
        use std::os::unix::fs::PermissionsExt as _;

        let mut tmp_name = path
            .file_name()
            .expect("script path must have file_name")
            .to_os_string();
        tmp_name.push(".tmp");
        let tmp_path = path.with_file_name(tmp_name);
        std::fs::write(&tmp_path, body).unwrap();
        std::fs::set_permissions(&tmp_path, std::fs::Permissions::from_mode(0o755)).unwrap();
        std::fs::rename(&tmp_path, path).unwrap();
    }

    #[cfg(unix)]
    fn write_fake_unpinned_tools(dir: &Path, marker_path: &Path) -> (PathBuf, PathBuf) {
        let fake_opt = dir.join("opt");
        let fake_opt_body = format!(
            "#!/bin/sh\n\
             if [ \"$1\" = \"--version\" ]; then\n\
               echo \"fake-opt 99.1-unpinned-test\"\n\
               exit 0\n\
             fi\n\
             echo executed >> \"{}\"\n\
             in_file=\"\"\n\
             out_file=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               if [ \"$1\" = \"-o\" ]; then\n\
                 out_file=\"$2\"\n\
                 shift 2\n\
               elif [ \"$1\" = \"-S\" ]; then\n\
                 in_file=\"$2\"\n\
                 shift 2\n\
               else\n\
                 shift\n\
               fi\n\
             done\n\
             while IFS= read -r line || [ -n \"$line\" ]; do\n\
               printf '%s\\n' \"$line\"\n\
             done < \"$in_file\" > \"$out_file\"\n",
            marker_path.display()
        );
        write_executable_script_atomic(&fake_opt, &fake_opt_body);

        let fake_alive = dir.join("alive-tv");
        let fake_alive_body = format!(
            "#!/bin/sh\n\
             echo executed >> \"{}\"\n\
             if [ \"$1\" = \"--version\" ]; then\n\
               echo \"fake-alive2 9.9.9-unpinned-test\"\n\
               exit 0\n\
             fi\n\
             echo \"Transformation seems to be correct!\"\n\
             echo \"  1 correct transformations\"\n\
             echo \"  0 incorrect transformations\"\n\
             echo \"  0 failed-to-prove transformations\"\n\
             echo \"  0 Alive2 errors\"\n",
            marker_path.display()
        );
        write_executable_script_atomic(&fake_alive, &fake_alive_body);

        (fake_opt, fake_alive)
    }

    fn build_pinned_mem_manifest_for_test(
        dir: &Path,
        name: &str,
        entries: Vec<PinnedMemProofEntry>,
    ) -> PinnedMemProofManifest {
        use crate::pcc_report::{PinnedMemProofManifestFile, PCC_MEM_MANIFEST_SCHEMA};

        let path = dir.join(format!("{name}.json"));
        let file = PinnedMemProofManifestFile {
            schema: PCC_MEM_MANIFEST_SCHEMA.to_string(),
            entries,
        };
        let bytes = serde_json::to_vec_pretty(&file).unwrap();
        let pin = blake3::hash(&bytes).to_hex().to_string();
        std::fs::write(&path, &bytes).unwrap();
        PinnedMemProofManifest::load_pinned(&path, &pin)
            .expect("test pinned mem manifest must load cleanly")
    }

    fn mem_manifest_entry_from_receipt(
        receipt: &VerifyMemPccReceipt,
        ssa_source: &str,
    ) -> PinnedMemProofEntry {
        let export_blake3 = receipt
            .independent_kernel_recheck
            .as_ref()
            .map(|ind| ind.export_blake3.clone());
        PinnedMemProofEntry {
            fn_name: receipt.fn_name.clone(),
            ssa_source: ssa_source.to_string(),
            proof_mode: receipt.proof_mode,
            fuel: receipt.fuel,
            text_blake3: receipt.text_blake3.clone(),
            stmt_blake3: receipt.stmt_blake3.clone(),
            semantics_blake3: receipt.semantics_blake3.clone(),
            independent_kernel_verified: export_blake3.is_some(),
            export_blake3,
        }
    }

    fn build_verified_mem_receipt_for_test(
        ssa_src: &str,
        fn_name: &str,
        code_bytes: &[u8],
        proof_mode: ProofMode,
        dual_kernel: bool,
    ) -> VerifyMemPccReceipt {
        use crate::pcc_mem::{
            render_avx2_unbounded_mem_btv_lean_module_with_nonce,
            render_avx512_unbounded_mem_btv_lean_module_with_nonce,
            render_unbounded_mem_btv_lean_module_with_nonce,
        };
        use noble_ssa::pcc_ssa::bytes_to_hex;

        let nonce = "0123456789abcdef0123456789abcdef";
        let ssa_fn = parse_pcc_mem_ssa_function(ssa_src, fn_name).unwrap();
        let (stmt_blake3, semantics_blake3, proof_scope) = match proof_mode {
            ProofMode::Unbounded => {
                let (_, stmt_b3) =
                    render_unbounded_mem_btv_lean_module_with_nonce(code_bytes, &ssa_fn, nonce)
                        .unwrap();
                (
                    stmt_b3,
                    ANCHORED_SOURCE_CLOSURE.unwrap().to_string(),
                    ProofScope::default_unbounded(),
                )
            }
            ProofMode::Avx2Unbounded => {
                let (_, stmt_b3) =
                    render_avx2_unbounded_mem_btv_lean_module_with_nonce(code_bytes, &ssa_fn, nonce)
                        .unwrap();
                (
                    stmt_b3,
                    ANCHORED_AVX2_SOURCE_CLOSURE.unwrap().to_string(),
                    ProofScope::default_unbounded(),
                )
            }
            ProofMode::Avx512Unbounded => {
                let (_, stmt_b3) = render_avx512_unbounded_mem_btv_lean_module_with_nonce(
                    code_bytes, &ssa_fn, nonce,
                )
                .unwrap();
                (
                    stmt_b3,
                    ANCHORED_AVX512_SOURCE_CLOSURE.unwrap().to_string(),
                    ProofScope::default_unbounded(),
                )
            }
            ProofMode::RespIndexAvx512 => (
                blake3_domain("noble-test-resp-stmt/v1", code_bytes),
                crate::pcc_report::PINNED_RESP_INDEX_AVX512_SEMANTICS_BLAKE3.to_string(),
                ProofScope::default_unbounded(),
            ),
            ProofMode::Bounded => (
                blake3_domain("noble-test-bounded-stmt/v1", code_bytes),
                crate::pcc_mem::PINNED_BOUNDED_MEM_SEMANTICS_BLAKE3.to_string(),
                ProofScope::Bounded {
                    lengths: vec![0, 1, 2, 4],
                },
            ),
        };
        let text_hex = bytes_to_hex(code_bytes);
        let text_blake3 = hash_pcc_text_bytes(code_bytes);
        let ssa_blake3 = hash_pcc_ssa_source(ssa_src);
        let ind = if dual_kernel {
            Some(IndependentKernelRecheckReport {
                nanoda_passed: true,
                nanoda_ms: 12,
                nanoda_declarations_checked: 64,
                nanoda_stack_size_bytes: REQUIRED_NANODA_STACK_BYTES,
                leanchecker_paranoid_passed: true,
                leanchecker_paranoid_ms: 34,
                leanexport_ms: 8,
                exported_bytes: 1024,
                export_blake3: blake3_domain("noble-test-mem-export/v1", code_bytes),
                export_format_version: "3.1.2".to_string(),
                axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
                leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_string(),
                nanoda_sha256: PINNED_NANODA_435_SHA256.to_string(),
                leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_string(),
            })
        } else {
            None
        };
        VerifyMemPccReceipt {
            status: "verified".to_string(),
            verified: true,
            schema: PCC_MEM_PROOF_SCHEMA_V3.to_string(),
            proof_mode,
            proof_scope: proof_scope.clone(),
            max_admissible_len_str: proof_scope.max_admissible_len_str(),
            error_code: None,
            error: None,
            fn_name: fn_name.to_string(),
            elf_path: "test_kernel.so".to_string(),
            text_section: ".text".to_string(),
            text_file_offset: 0x1000,
            text_size_bytes: code_bytes.len(),
            text_bytes_hex: text_hex.clone(),
            verified_text_bytes_hex: text_hex,
            text_blake3,
            ssa_blake3,
            semantics_blake3,
            proof_cache_key: blake3_domain("noble-test-cache-key/v1", code_bytes),
            assurance_tier: "Tier A".to_string(),
            bounded_lengths: vec![],
            max_unroll: 0,
            fuel: 0,
            symbolic_step_bound: proof_mode.proved_symbolic_step_bound().map(str::to_string),
            writable_buf_params: ssa_fn.writable_buf_param_names(),
            frame_condition_proved: true,
            requires_avx2_popcnt: proof_mode.requires_avx2_popcnt(),
            requires_avx512bw: proof_mode.requires_avx512bw(),
            lean_version: "Lean 4.35.0".to_string(),
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_string(),
            libleanshared_sha256: String::new(),
            libinit_shared_sha256: String::new(),
            nix_store_anchored: true,
            source_closure_anchored: true,
            olean_manifest_pinned: true,
            olean_module_blake3: BTreeMap::new(),
            lean_ms: 42,
            axioms: vec!["propext".to_string(), "Quot.sound".to_string()],
            standard_axioms_count: 2,
            consumer_native_axioms_count: 0,
            library_native_axioms_count: 0,
            total_axioms_count: 2,
            audit_nonce: nonce.to_string(),
            stmt_blake3,
            olean_cache_mode: "pinned".to_string(),
            independent_kernel_recheck: ind,
            tcb_disclosure: crate::pcc_elf::build_mem_tcb_disclosure(
                "Lean 4.35.0",
                PINNED_LEAN_435_BINARY_SHA256,
                "",
                "",
                true,
                true,
                true,
                false,
                proof_mode.is_unbounded(),
                proof_mode == ProofMode::Avx2Unbounded,
                proof_mode.requires_avx512bw(),
                dual_kernel,
            ),
            trust_model: if dual_kernel {
                PCC_TRUST_MODEL_DUAL_KERNEL.to_string()
            } else {
                PCC_TRUST_MODEL_LEAN_ONLY.to_string()
            },
        }
    }

    fn write_sample_store(dir: &Path, recs: Vec<RefinementRecord>) -> PathBuf {
        let store_path = dir.join("refinements.json");
        let schema = REFINEMENT_STORE_SCHEMA.to_string();
        let store_blake3 = compute_store_blake3(&schema, &recs);
        let store = RefinementStore {
            schema,
            records: recs,
            store_blake3,
        };
        write_store_atomic(&store_path, &store).unwrap();
        store_path
    }

    #[test]
    fn refinement_store_directionality_target_and_tamper_controls() {
        let tmp = TempDirGuard::new("noble_ref_unit").unwrap();
        let h_ref = "a".repeat(64);
        let h_fast = "b".repeat(64);
        let store_path =
            write_sample_store(&tmp.path, vec![sample_record(&h_ref, &h_fast, "native")]);
        let policy = sample_policy_for_store(&store_path);

        // Forward resolution (#H_fast ⊑ #H_ref) succeeds with authenticated TrustedRefinementStorePolicy
        let ok = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path: store_path.clone(),
                ref_hash: format!("#{h_ref}"),
                pin: Some(format!("#{h_fast}")),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: None,
            },
            &policy,
        )
        .unwrap();
        assert_eq!(ok["verified"], true);
        assert_eq!(ok["store_authenticated"], true);
        assert_eq!(ok["direction"], "refines");
        assert_eq!(ok["impl_fast_hash"], h_fast);

        // Reverse direction (#H_ref ⊑ #H_fast) MUST fail closed with E_REFINEMENT_DIRECTION!
        let rev_err = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path: store_path.clone(),
                ref_hash: h_fast.clone(),
                pin: Some(h_ref.clone()),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(rev_err.code, "E_REFINEMENT_DIRECTION");

        // Wrong target CPU MUST fail closed with E_TARGET_MISMATCH!
        let cpu_err = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path: store_path.clone(),
                ref_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: None,
                target_cpu: "skylake".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(cpu_err.code, "E_TARGET_MISMATCH");

        // Tampering 1 byte in store JSON MUST fail closed with E_STORE_TAMPERED!
        let mut raw = std::fs::read_to_string(&store_path).unwrap();
        let pos = raw.find("rwkv_poly").unwrap();
        raw.replace_range(pos..pos + 1, "R");
        let tampered_path = tmp.path.join("tampered.json");
        std::fs::write(&tampered_path, raw).unwrap();
        let tamper_err = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path: tampered_path,
                ref_hash: h_ref,
                pin: Some(h_fast),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(tamper_err.code, "E_STORE_TAMPERED");
    }

    #[test]
    fn proof_scope_enforced_fail_closed_on_resolve_pinned() {
        let tmp = TempDirGuard::new("noble_scope_unit").unwrap();
        let h_ref_b = "1".repeat(64);
        let h_fast_b = "2".repeat(64);
        let h_ref_u = "3".repeat(64);
        let h_fast_u = "4".repeat(64);

        let rec_bounded = sample_scoped_record(
            &h_ref_b,
            &h_fast_b,
            ProofScope::Bounded {
                lengths: vec![0, 1, 2, 4],
            },
        );
        let rec_unbounded = sample_scoped_record(
            &h_ref_u,
            &h_fast_u,
            ProofScope::default_unbounded(),
        );
        let store_path = write_sample_store(&tmp.path, vec![rec_bounded, rec_unbounded]);
        let policy = sample_policy_for_store(&store_path);

        // Bounded [0,1,2,4]: lengths 0, 2, 4 MUST pass; 3 and 1_048_576 MUST fail closed!
        for ok_len in [0u64, 1, 2, 4] {
            let res = run_resolve_pinned_with_policy(
                &ResolvePinnedArgs {
                    store_path: store_path.clone(),
                    ref_hash: h_ref_b.clone(),
                    pin: Some(h_fast_b.clone()),
                    fn_name: None,
                    target_cpu: "native".to_string(),
                    target_triple: X86_64_TRIPLE.to_string(),
                    call_len: Some(ok_len),
                },
                &policy,
            )
            .unwrap();
            assert_eq!(res["verified"], true);
            assert!(res["relation"].as_str().unwrap().contains("⊑[n∈{0,1,2,4}]"));
        }
        for bad_len in [3u64, 5, 1_048_576] {
            let err = run_resolve_pinned_with_policy(
                &ResolvePinnedArgs {
                    store_path: store_path.clone(),
                    ref_hash: h_ref_b.clone(),
                    pin: Some(h_fast_b.clone()),
                    fn_name: None,
                    target_cpu: "native".to_string(),
                    target_triple: X86_64_TRIPLE.to_string(),
                    call_len: Some(bad_len),
                },
                &policy,
            )
            .unwrap_err();
            assert_eq!(err.code, "E_REFINEMENT_SCOPE_EXCEEDED");
        }

        // Unbounded: 0, 3, 5, 1_048_576 MUST pass; > max_admissible_len MUST fail closed!
        for ok_len in [0u64, 3, 5, 1_048_576, DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN] {
            let res = run_resolve_pinned_with_policy(
                &ResolvePinnedArgs {
                    store_path: store_path.clone(),
                    ref_hash: h_ref_u.clone(),
                    pin: Some(h_fast_u.clone()),
                    fn_name: None,
                    target_cpu: "native".to_string(),
                    target_triple: X86_64_TRIPLE.to_string(),
                    call_len: Some(ok_len),
                },
                &policy,
            )
            .unwrap();
            assert_eq!(res["verified"], true);
            assert!(res["relation"].as_str().unwrap().contains("⊑[∀n≤"));
        }
        let over_err = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path: store_path.clone(),
                ref_hash: h_ref_u.clone(),
                pin: Some(h_fast_u.clone()),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: Some(DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN + 1),
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(over_err.code, "E_REFINEMENT_SCOPE_EXCEEDED");

        // CLI parser roundtrip
        assert_eq!(
            ProofScope::parse_cli("unbounded").unwrap(),
            ProofScope::default_unbounded()
        );
        assert_eq!(
            ProofScope::parse_cli("bounded:0,1,2,4").unwrap(),
            ProofScope::Bounded {
                lengths: vec![0, 1, 2, 4]
            }
        );
        assert_eq!(
            ProofScope::parse_cli("loop-free").unwrap(),
            ProofScope::LoopFree
        );
        assert!(ProofScope::parse_cli("bogus").is_err());
    }

    #[test]
    fn propagate_hash_dry_run_apply_history_and_idempotency() {
        let tmp = TempDirGuard::new("noble_prop_unit").unwrap();
        let h_old = "11223344556677889900aabbccddeeff11223344556677889900aabbccddeeff";
        let h_new = "ffeeddccbbaa00998877665544332211ffeeddccbbaa00998877665544332211";

        let ns_path = tmp.path.join("noble-ns.json");
        let ns_json = json!({
            "schema": NAMESPACE_MANIFEST_SCHEMA,
            "bindings": {
                "rwkv_poly": {
                    "hash": h_old,
                    "history": []
                }
            }
        });
        std::fs::write(&ns_path, serde_json::to_string_pretty(&ns_json).unwrap()).unwrap();

        let f1 = tmp.path.join("caller_a.nssa");
        let f2 = tmp.path.join("caller_b.nssa");
        std::fs::write(
            &f1,
            format!(
                "# comment mentioning #{h_old} must stay untouched\n\
fn caller_a(%a: i64, %b: i64) -> i64 {{\n\
  %r = call #{h_old}(%a, %b) // inline comment #{h_old}\n\
  ret %r\n\
}}\n"
            ),
        )
        .unwrap();
        std::fs::write(
            &f2,
            format!(
                "fn caller_b(%x: i64, %y: i64) -> i64 {{\n\
  %r = call #{h_old}(%x, %y)\n\
  ret %r\n\
}}\n"
            ),
        )
        .unwrap();

        // Dry-run must NOT modify files (and works on default 0o644 repo files!)
        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: tmp.path.clone(),
            apply: false,
        })
        .unwrap();
        assert_eq!(dry["mode"], "dry-run");
        assert_eq!(dry["applied"], false);
        assert_eq!(dry["namespace_updates_count"], 1);
        assert_eq!(dry["site_replacements_count"], 2);
        assert!(std::fs::read_to_string(&f1)
            .unwrap()
            .contains(&format!("call #{h_old}")));

        // R47-P1-1: `--apply` requires strictly owner-only permissions (`0o600`).
        set_mode_0600(&ns_path);
        set_mode_0600(&f1);
        set_mode_0600(&f2);

        #[cfg(unix)]
        {
            // Apply must match dry-run receipt bit-for-bit and update files + history[]
            let applied = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: tmp.path.clone(),
                apply: true,
            })
            .unwrap();
            assert_eq!(applied["mode"], "apply");
            assert_eq!(applied["applied"], true);
            assert_eq!(dry["propagation_blake3"], applied["propagation_blake3"]);

            let f1_after = std::fs::read_to_string(&f1).unwrap();
            assert!(f1_after.contains(&format!("call #{h_new}(%a, %b)")));
            assert!(f1_after.contains(&format!("# comment mentioning #{h_old}")));
            assert!(f1_after.contains(&format!("// inline comment #{h_old}")));

            let f2_after = std::fs::read_to_string(&f2).unwrap();
            assert!(f2_after.contains(&format!("call #{h_new}(%x, %y)")));

            let ns_after: NamespaceManifest =
                serde_json::from_str(&std::fs::read_to_string(&ns_path).unwrap()).unwrap();
            assert_eq!(ns_after.bindings["rwkv_poly"].hash, h_new);
            assert_eq!(
                ns_after.bindings["rwkv_poly"].history,
                vec![h_old.to_string()]
            );

            // Re-running MUST be idempotent (0 diffs)
            let rerun = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: tmp.path.clone(),
                apply: true,
            })
            .unwrap();
            assert_eq!(rerun["total_changes"], 0);
            assert_eq!(rerun["idempotent_noop"], true);
        }
        #[cfg(not(unix))]
        {
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: tmp.path.clone(),
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[test]
    fn proof_scope_exact_u64_string_and_resolve_and_check_call_5_preconditions() {
        // 1. Exact decimal string serialization avoids JS Float64 rounding (2^62 - 1 -> 2^62)
        let scope = ProofScope::default_unbounded();
        let serialized = serde_json::to_value(&scope).unwrap();
        assert_eq!(serialized["kind"], "unbounded");
        assert_eq!(
            serialized["max_admissible_len_str"],
            "4611686018427387903"
        );
        let roundtrip: ProofScope = serde_json::from_value(serialized).unwrap();
        assert_eq!(roundtrip, scope);

        // Mismatched float64-rounded u64 vs string MUST fail deserialization!
        let bad_scope_json = json!({
            "kind": "unbounded",
            "max_admissible_len": 4611686018427387904u64,
            "max_admissible_len_str": "4611686018427387903"
        });
        assert!(serde_json::from_value::<ProofScope>(bad_scope_json).is_err());

        // 2. Build store with Bounded + Unbounded native PCC records (with stmt_blake3 & required_out_bytes)
        let tmp = TempDirGuard::new("noble_call_contract_unit").unwrap();
        let h_ref_u = blake3_domain("noble-test-ref/v1", b"unbounded_ref");
        let h_fast_u = blake3_domain("noble-test-fast/v1", b"unbounded_fast");
        let h_ref_b = blake3_domain("noble-test-ref/v1", b"bounded_ref");
        let h_fast_b = blake3_domain("noble-test-fast/v1", b"bounded_fast");

        let rec_u = sample_native_pcc_record(
            &h_ref_u,
            &h_fast_u,
            "rwkv_poly",
            ProofScope::default_unbounded(),
            16,
            0,
        );
        let stmt_h = rec_u.stmt_blake3.clone().unwrap();

        let rec_b = sample_native_pcc_record(
            &h_ref_b,
            &h_fast_b,
            "rwkv_poly",
            ProofScope::Bounded {
                lengths: vec![0, 1, 2, 4],
            },
            8,
            0,
        );

        let store_path = write_sample_store(&tmp.path, vec![rec_u, rec_b]);
        let policy = sample_policy_for_store(&store_path);

        // Valid call at exact boundary rdx_len = 2^62 - 1 (4611686018427387903) MUST pass with authenticated policy!
        let ok_max = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref_u.clone(),
                pin: Some(h_fast_u.clone()),
                fn_name: "rwkv_poly".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x5000_0000_0000_0000,
                rdx_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x7fff_ffff_0000_0000,
                stack_bytes: DEFAULT_CALL_STACK_BYTES,
                expected_stmt_blake3: Some(stmt_h.clone()),
                expected_store_blake3: None,
            },
            &policy,
        )
        .unwrap();
        assert_conditional_numeric_preflight_ok(&ok_max);
        assert_eq!(ok_max["max_admissible_len_str"], "4611686018427387903");
        assert_eq!(ok_max["call_contract"]["rdx_len_str"], "4611686018427387903");

        // Precondition 2: rdx_len = 2^62 (4611686018427387904) MUST fail with E_REFINEMENT_SCOPE_EXCEEDED!
        let err_2_62 = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref_u.clone(),
                pin: Some(h_fast_u.clone()),
                fn_name: "rwkv_poly".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x5000_0000_0000_0000,
                rdx_len: DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN + 1,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x7fff_ffff_0000_0000,
                stack_bytes: DEFAULT_CALL_STACK_BYTES,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(err_2_62.code, "E_REFINEMENT_SCOPE_EXCEEDED");

        // Precondition 3: out_bytes < required_out_bytes (8 < 16) -> E_CALL_PRECOND_OUT_BYTES
        let err_out = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref_u.clone(),
                pin: Some(h_fast_u.clone()),
                fn_name: "rwkv_poly".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 1024,
                out_bytes: 8,
                required_out_bytes: None,
                rsp: 0x7fff_0000,
                stack_bytes: 4096,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(err_out.code, "E_CALL_PRECOND_OUT_BYTES");

        // Precondition 4: address wrap (rdi + rdx_len overflows u64) -> E_CALL_PRECOND_WRAP
        let err_wrap = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref_u.clone(),
                pin: Some(h_fast_u.clone()),
                fn_name: "rwkv_poly".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: u64::MAX - 10,
                rsi: 0x2000_0000,
                rdx_len: 64,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x7fff_0000,
                stack_bytes: 4096,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(err_wrap.code, "E_CALL_PRECOND_WRAP");

        // Precondition 5a: rdi/rsi aliasing -> E_CALL_PRECOND_ALIASING
        let err_alias = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref_u.clone(),
                pin: Some(h_fast_u.clone()),
                fn_name: "rwkv_poly".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x1000_0100,
                rdx_len: 1024,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x7fff_0000,
                stack_bytes: 4096,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(err_alias.code, "E_CALL_PRECOND_ALIASING");

        // Precondition 5b: stack overlaps output buffer -> E_CALL_PRECOND_STACK_OVERLAP
        let err_stk = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref_u.clone(),
                pin: Some(h_fast_u.clone()),
                fn_name: "rwkv_poly".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x7fff_f800,
                rdx_len: 1024,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 4096,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(err_stk.code, "E_CALL_PRECOND_STACK_OVERLAP");

        // Precondition 1: hand-editing Bounded -> Unbounded in store JSON MUST fail with E_REFINEMENT_TAMPERED!
        let mut raw_store = std::fs::read_to_string(&store_path).unwrap();
        let needle = "\"kind\": \"bounded\"";
        assert!(raw_store.contains(needle));
        raw_store = raw_store.replacen(
            "\"kind\": \"bounded\",\n        \"lengths\": [\n          0,\n          1,\n          2,\n          4\n        ]",
            "\"kind\": \"unbounded\",\n        \"max_admissible_len\": 4611686018427387903,\n        \"max_admissible_len_str\": \"4611686018427387903\"",
            1,
        );
        let forged_store = tmp.path.join("forged_unbounded.json");
        std::fs::write(&forged_store, raw_store).unwrap();
        let err_tamper = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: forged_store,
                target_hash: h_ref_b,
                pin: Some(h_fast_b),
                fn_name: "rwkv_poly".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 1_048_576,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x7fff_0000,
                stack_bytes: 4096,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(err_tamper.code, "E_REFINEMENT_TAMPERED");
    }

    #[test]
    fn bounded_unroll_precondition_cannot_be_widened_by_proof_scope_and_in_memory_snapshot_has_no_toctou() {
        let tmp = TempDirGuard::new("noble_ref_unroll_toctou").unwrap();
        let h_ref = "c1".repeat(32);
        let h_fast = "d2".repeat(32);

        // 1. A record checked under `--src-unroll=16` claiming `ProofScope::Unbounded` MUST fail closed!
        let mut rec_widened = sample_record(&h_ref, &h_fast, "native");
        rec_widened.preconditions.push("--src-unroll=16".to_string());
        rec_widened.preconditions.push("--tgt-unroll=16".to_string());
        rec_widened.proof_scope = Some(ProofScope::default_unbounded());
        rec_widened.record_blake3 = compute_record_blake3(&rec_widened);
        let widened_store = write_sample_store(&tmp.path, vec![rec_widened]);
        let widened_policy = sample_policy_for_store(&widened_store);

        let err_widened = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path: widened_store.clone(),
                ref_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: Some(4), // Even for n <= 16, widened ProofScope::Unbounded MUST fail closed!
            },
            &widened_policy,
        )
        .unwrap_err();
        assert_eq!(err_widened.code, "E_REFINEMENT_SCOPE_EXCEEDED");

        let err_widened_none = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path: widened_store,
                ref_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: None,
            },
            &widened_policy,
        )
        .unwrap_err();
        assert_eq!(err_widened_none.code, "E_REFINEMENT_SCOPE_EXCEEDED");

        // 2. A record with `--src-unroll=16` and `ProofScope::Bounded { lengths: [4, 32] }` MUST fail closed!
        let mut rec_excess_bounded = sample_record(&h_ref, &h_fast, "native");
        rec_excess_bounded.preconditions.push("--src-unroll=16".to_string());
        rec_excess_bounded.proof_scope = Some(ProofScope::Bounded {
            lengths: vec![4, 32],
        });
        rec_excess_bounded.record_blake3 = compute_record_blake3(&rec_excess_bounded);
        let excess_store = write_sample_store(&tmp.path, vec![rec_excess_bounded]);
        let excess_policy = sample_policy_for_store(&excess_store);
        let err_excess = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path: excess_store,
                ref_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: Some(4),
            },
            &excess_policy,
        )
        .unwrap_err();
        assert_eq!(err_excess.code, "E_REFINEMENT_SCOPE_EXCEEDED");

        // 3. A consistent bounded record (`--src-unroll=16` + `Bounded { [0, 4, 16] }`) admits 16 and rejects 17.
        let mut rec_ok = sample_record(&h_ref, &h_fast, "native");
        rec_ok.preconditions.push("--src-unroll=16".to_string());
        rec_ok.preconditions.push("--tgt-unroll=16".to_string());
        rec_ok.proof_scope = Some(ProofScope::Bounded {
            lengths: vec![0, 4, 16],
        });
        rec_ok.record_blake3 = compute_record_blake3(&rec_ok);
        let ok_store_path = write_sample_store(&tmp.path, vec![rec_ok]);
        let ok_policy = sample_policy_for_store(&ok_store_path);
        let loaded_store = load_and_verify_store(&ok_store_path).unwrap();

        // Delete the file on disk after loading: `resolve_pinned_in_store_with_policy` MUST resolve
        // strictly from the in-memory verified snapshot without touching disk (zero TOCTOU)!
        std::fs::remove_file(&ok_store_path).unwrap();
        let (val_ok, resolved_rec) = resolve_pinned_in_store_with_policy(
            &loaded_store,
            &ResolvePinnedArgs {
                store_path: ok_store_path.clone(),
                ref_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: Some(16),
            },
            &ok_policy,
        )
        .expect("in-memory snapshot resolves without re-reading deleted file");
        assert_eq!(val_ok["verified"], true);
        assert_eq!(resolved_rec.impl_fast_hash, h_fast);

        let err_gt = resolve_pinned_in_store_with_policy(
            &loaded_store,
            &ResolvePinnedArgs {
                store_path: ok_store_path,
                ref_hash: h_ref,
                pin: Some(h_fast),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: Some(17),
            },
            &ok_policy,
        )
        .unwrap_err();
        assert_eq!(err_gt.code, "E_REFINEMENT_SCOPE_EXCEEDED");
    }

    #[cfg(unix)]
    #[test]
    fn unpinned_prover_fails_closed_by_default_and_downgrades_with_explicit_opt_in() {
        let tmp = TempDirGuard::new("noble_ref_prover_pin").unwrap();
        let ref_nssa = tmp.path.join("ref.nssa");
        let impl_nssa = tmp.path.join("impl.nssa");
        let store_path = tmp.path.join("refinements.json");
        let marker_path = tmp.path.join("fake_prover_was_executed");

        let nssa_src = "\
fn rwkv7_offset_poly(%a: i64, %b: i64) -> i64 {
  %m = i64.mul %b, 26
  %s = i64.add %a, %m
  %r = i64.mul %s, 65536
  ret %r
}
";
        std::fs::write(&ref_nssa, nssa_src).unwrap();
        std::fs::write(&impl_nssa, nssa_src).unwrap();

        // Create a fake unpinned `opt` and `alive-tv` script in temp dir atomically
        // (pure POSIX builtins so it runs cleanly with `.env_clear()` and zero ETXTBSY!).
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        let expected_opt_sha = crate::pcc_elf::hash_file_sha256_hex(&fake_opt).unwrap();
        let expected_alive_sha = crate::pcc_elf::hash_file_sha256_hex(&fake_alive).unwrap();

        // R18 P1 #2: Public `measure_prover_binary` MUST refuse to spawn `--version` on an
        // unpinned binary BEFORE executing it, while pure read-only `inspect_prover_binary_digest`
        // hashes it without spawning any subprocess!
        let err_measure_opt = measure_prover_binary(&fake_opt).unwrap_err();
        assert_eq!(err_measure_opt.code, E_REFINEMENT_UNPINNED_PROVER);
        let err_measure_alive = measure_prover_binary(&fake_alive).unwrap_err();
        assert_eq!(err_measure_alive.code, E_REFINEMENT_UNPINNED_PROVER);
        assert!(
            !marker_path.exists(),
            "measure_prover_binary MUST NOT execute `--version` on unpinned binaries!"
        );
        let digest_alive = inspect_prover_binary_digest(&fake_alive)
            .expect("read-only digest inspection must succeed without spawning subprocess");
        assert_eq!(digest_alive.sha256, expected_alive_sha);
        assert!(!digest_alive.pinned);
        assert!(!marker_path.exists());

        // Also test real pinned LLVM 21.1.8 opt if present on this host
        let real_opt_path = PathBuf::from(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
        if real_opt_path.exists() {
            let measured_real_opt = measure_prover_binary(&real_opt_path)
                .expect("measuring pinned LLVM 21.1.8 opt must succeed");
            assert_eq!(
                Some(measured_real_opt.sha256.as_str()),
                PINNED_LLVM21_OPT_SHA256
            );
            assert!(measured_real_opt.nix_store_anchored);
            assert!(measured_real_opt.pinned_sha256_matched);
            assert!(measured_real_opt.pinned);
            assert!(measured_real_opt.version_observed.contains("21.1.8"));
        }

        let reg_args = RegisterRefinementArgs {
            store_path: store_path.clone(),
            ref_path: ref_nssa,
            impl_path: impl_nssa,
            fn_name: "rwkv7_offset_poly".to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            unroll: None,
            assurance_tier: None,
            pcc_proof_cache_key: None,
            proof_scope: Some(ProofScope::LoopFree),
            stmt_blake3: None,
            required_out_bytes: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
            expected_prior_store_blake3: ExpectedManifestPin::Absent,
        };

        // (a) Fake/unpinned prover executable MUST fail closed by default (E_REFINEMENT_UNPINNED_PROVER)
        //     and MUST NOT execute the unpinned binary or create the store file!
        let err_unpinned = run_register_refinement_with_options(
            &reg_args,
            &RegisterRefinementOptions {
                allow_unpinned_prover: false,
                opt_bin_override: Some(fake_opt.clone()),
                alive_bin_override: Some(fake_alive.clone()),
                native_pcc_binding: None,
            },
        )
        .unwrap_err();
        assert_eq!(err_unpinned.code, E_REFINEMENT_UNPINNED_PROVER);
        assert!(
            !marker_path.exists(),
            "fail-closed rejection MUST occur BEFORE executing unpinned prover/opt binaries!"
        );
        assert!(
            !store_path.exists(),
            "fail-closed rejection MUST NOT create or modify the refinement store"
        );

        // (b) Even with pinned real `opt` (if installed) and fake `alive-tv`, default MUST fail closed!
        if real_opt_path.exists() {
            let err_unpinned_alive = run_register_refinement_with_options(
                &reg_args,
                &RegisterRefinementOptions {
                    allow_unpinned_prover: false,
                    opt_bin_override: None,
                    alive_bin_override: Some(fake_alive.clone()),
                    native_pcc_binding: None,
                },
            )
            .unwrap_err();
            assert_eq!(err_unpinned_alive.code, E_REFINEMENT_UNPINNED_PROVER);
            assert!(!marker_path.exists());
        }

        // (c) With explicit diagnostic opt-in (`allow_unpinned_prover: true`), it runs and records
        //     the ACTUAL measured binary SHA-256 and observed `--version` (NEVER hardcoded "21.0")
        //     with `prover_pinned == false` and `trust_model == "unpinned-dev"`!
        let res = run_register_refinement_with_options(
            &reg_args,
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt.clone()),
                alive_bin_override: Some(fake_alive.clone()),
                native_pcc_binding: None,
            },
        )
        .expect("explicit diagnostic opt-in must succeed on fake prover");

        assert_eq!(res["verified"], false);
        assert_eq!(res["diagnostic_only"], true);
        assert_eq!(res["admissible_for_pinned_resolution"], false);
        assert_eq!(res["prover_pinned"], false);
        assert_eq!(res["trust_model"], TRUST_MODEL_UNPINNED_DEV);
        assert_eq!(res["prover_binary_sha256"], expected_alive_sha);
        assert_eq!(
            res["prover_version_observed"],
            "fake-alive2 9.9.9-unpinned-test"
        );
        assert_eq!(res["opt_binary_sha256"], expected_opt_sha);
        assert_eq!(res["opt_version_observed"], "fake-opt 99.1-unpinned-test");

        let loaded = load_and_verify_store(&store_path).expect("saved store must verify cleanly");
        assert_eq!(loaded.records.len(), 1);
        let rec = &loaded.records[0];
        assert!(!rec.prover_pinned);
        assert_eq!(rec.trust_model.as_deref(), Some(TRUST_MODEL_UNPINNED_DEV));
        assert_eq!(
            rec.prover_binary_sha256.as_deref(),
            Some(expected_alive_sha.as_str())
        );
        assert_eq!(
            rec.prover_version_observed.as_deref(),
            Some("fake-alive2 9.9.9-unpinned-test")
        );
        assert_eq!(
            rec.prover_version, "fake-alive2 9.9.9-unpinned-test",
            "prover_version MUST reflect observed output, NEVER hardcoded 21.0"
        );
        assert_ne!(rec.prover_version, DEFAULT_PROVER_VERSION);
        assert_eq!(
            rec.opt_binary_sha256.as_deref(),
            Some(expected_opt_sha.as_str())
        );
        assert_eq!(
            rec.opt_version_observed.as_deref(),
            Some("fake-opt 99.1-unpinned-test")
        );

        // (c2) R18 P1 #2: A diagnostic `unpinned-dev` record MUST be rejected fail-closed at
        //      ordinary `run_resolve_pinned` (with and without `--pin`) AND `resolve_and_check_call`!
        let err_res_pinned = run_resolve_pinned(&ResolvePinnedArgs {
            store_path: store_path.clone(),
            ref_hash: rec.target_ref_hash.clone(),
            pin: Some(rec.impl_fast_hash.clone()),
            fn_name: None,
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            call_len: None,
        })
        .unwrap_err();
        assert_eq!(err_res_pinned.code, E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE);
        assert_eq!(err_res_pinned.to_json()["verified"], false);
        assert_eq!(err_res_pinned.to_json()["call_admitted"], false);

        let err_res_unpinned_no_pin = run_resolve_pinned(&ResolvePinnedArgs {
            store_path: store_path.clone(),
            ref_hash: rec.target_ref_hash.clone(),
            pin: None,
            fn_name: None,
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            call_len: None,
        })
        .unwrap_err();
        assert_eq!(
            err_res_unpinned_no_pin.code,
            E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE
        );

        let err_call = resolve_and_check_call(&ResolveAndCheckCallArgs {
            store_path: store_path.clone(),
            target_hash: rec.target_ref_hash.clone(),
            pin: Some(rec.impl_fast_hash.clone()),
            fn_name: rec.fn_name.clone(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_caps: TargetCpuCapabilities::default(),
            rdi: 0x1000_0000,
            rsi: 0x2000_0000,
            rdx_len: 16,
            out_bytes: 16,
            required_out_bytes: None,
            rsp: 0x7fff_0000,
            stack_bytes: 4096,
            expected_stmt_blake3: None,
            expected_store_blake3: Some(loaded.store_blake3.clone()),
        })
        .unwrap_err();
        assert_eq!(err_call.code, E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE);
        assert_eq!(err_call.to_json()["verified"], false);
        assert_eq!(err_call.to_json()["call_admitted"], false);

        // Diagnostic-only inspection helper can read the diagnostic record, but NEVER sets
        // `verified: true` or `call_admitted: true`!
        let diag_view = resolve_diagnostic_refinement(&ResolvePinnedArgs {
            store_path: store_path.clone(),
            ref_hash: rec.target_ref_hash.clone(),
            pin: Some(rec.impl_fast_hash.clone()),
            fn_name: None,
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            call_len: None,
        })
        .expect("resolve_diagnostic_refinement may inspect diagnostic records");
        assert_eq!(diag_view["diagnostic_only"], true);
        assert_eq!(diag_view["verified"], false);
        assert_eq!(diag_view["call_admitted"], false);
        assert_eq!(diag_view["prover_pinned"], false);
        assert_eq!(diag_view["trust_model"], TRUST_MODEL_UNPINNED_DEV);

        // (d) Tampering `prover_pinned: false -> true` or `trust_model: "unpinned-dev" -> "pinned-prover"`
        //     in store JSON MUST fail closed with E_STORE_TAMPERED!
        let raw_json = std::fs::read_to_string(&store_path).unwrap();
        let tampered_pinned = raw_json.replacen("\"prover_pinned\": false", "\"prover_pinned\": true", 1);
        let tampered_path = tmp.path.join("tampered_pinned.json");
        std::fs::write(&tampered_path, tampered_pinned).unwrap();
        let err_tamper = load_and_verify_store(&tampered_path).unwrap_err();
        assert_eq!(err_tamper.code, "E_STORE_TAMPERED");

        let tampered_tm = raw_json.replacen(TRUST_MODEL_UNPINNED_DEV, TRUST_MODEL_PINNED_PROVER, 1);
        let tampered_tm_path = tmp.path.join("tampered_tm.json");
        std::fs::write(&tampered_tm_path, tampered_tm).unwrap();
        let err_tamper_tm = load_and_verify_store(&tampered_tm_path).unwrap_err();
        assert_eq!(err_tamper_tm.code, "E_STORE_TAMPERED");
    }

    #[test]
    fn r18_p1_2_legacy_unattested_and_unpinned_opt_records_rejected_at_resolution_and_call_admission()
    {
        let tmp = TempDirGuard::new("noble_r18_p1_2_legacy").unwrap();
        let h_ref = "e1".repeat(32);
        let h_fast = "f2".repeat(32);

        // (a) Legacy record lacking `prover_pinned == true` / `trust_model == "pinned-prover"`
        let legacy_rec = sample_legacy_unattested_record(&h_ref, &h_fast, "native");
        let legacy_store = write_sample_store(&tmp.path, vec![legacy_rec]);

        let err_res = run_resolve_pinned(&ResolvePinnedArgs {
            store_path: legacy_store.clone(),
            ref_hash: h_ref.clone(),
            pin: Some(h_fast.clone()),
            fn_name: None,
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            call_len: Some(4),
        })
        .unwrap_err();
        assert_eq!(err_res.code, E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE);
        assert_eq!(err_res.to_json()["verified"], false);
        assert_eq!(err_res.to_json()["call_admitted"], false);

        let legacy_store_b3 = load_and_verify_store(&legacy_store).unwrap().store_blake3;
        let err_call = resolve_and_check_call(&ResolveAndCheckCallArgs {
            store_path: legacy_store.clone(),
            target_hash: h_ref.clone(),
            pin: Some(h_fast.clone()),
            fn_name: "rwkv_poly".to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_caps: TargetCpuCapabilities::default(),
            rdi: 0x1000_0000,
            rsi: 0x2000_0000,
            rdx_len: 16,
            out_bytes: 16,
            required_out_bytes: None,
            rsp: 0x7fff_0000,
            stack_bytes: 4096,
            expected_stmt_blake3: None,
            expected_store_blake3: Some(legacy_store_b3),
        })
        .unwrap_err();
        assert_eq!(err_call.code, E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE);
        assert_eq!(err_call.to_json()["verified"], false);
        assert_eq!(err_call.to_json()["call_admitted"], false);

        // Diagnostic inspection still works for debugging and NEVER admits a call!
        let diag = resolve_diagnostic_refinement(&ResolvePinnedArgs {
            store_path: legacy_store,
            ref_hash: h_ref.clone(),
            pin: Some(h_fast.clone()),
            fn_name: None,
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            call_len: Some(4),
        })
        .expect("diagnostic helper may inspect legacy record");
        assert_eq!(diag["diagnostic_only"], true);
        assert_eq!(diag["verified"], false);
        assert_eq!(diag["call_admitted"], false);

        // (b) Forged record claiming `prover_pinned: true` + `trust_model: "pinned-prover"`
        //     but with an `opt_binary_sha256` that does NOT match compiled-in `PINNED_LLVM21_OPT_SHA256`
        //     MUST ALSO fail closed with `E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE`!
        let mut wrong_opt_pin = sample_record(&h_ref, &h_fast, "native");
        wrong_opt_pin.opt_binary_sha256 = Some("00".repeat(32));
        wrong_opt_pin.record_blake3 = compute_record_blake3(&wrong_opt_pin);
        let wrong_pin_store = write_sample_store(&tmp.path, vec![wrong_opt_pin]);

        let err_wrong_opt = run_resolve_pinned(&ResolvePinnedArgs {
            store_path: wrong_pin_store.clone(),
            ref_hash: h_ref.clone(),
            pin: Some(h_fast.clone()),
            fn_name: None,
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            call_len: None,
        })
        .unwrap_err();
        assert_eq!(err_wrong_opt.code, E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE);

        let wrong_pin_store_b3 = load_and_verify_store(&wrong_pin_store).unwrap().store_blake3;
        let err_wrong_opt_call = resolve_and_check_call(&ResolveAndCheckCallArgs {
            store_path: wrong_pin_store,
            target_hash: h_ref,
            pin: Some(h_fast),
            fn_name: "rwkv_poly".to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_caps: TargetCpuCapabilities::default(),
            rdi: 0x1000_0000,
            rsi: 0x2000_0000,
            rdx_len: 16,
            out_bytes: 16,
            required_out_bytes: None,
            rsp: 0x7fff_0000,
            stack_bytes: 4096,
            expected_stmt_blake3: None,
            expected_store_blake3: Some(wrong_pin_store_b3),
        })
        .unwrap_err();
        assert_eq!(
            err_wrong_opt_call.code,
            E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE
        );
    }

    #[test]
    fn r18_p1_4_rejects_non_x86_64_target_triple_before_lowering() {
        let tmp = TempDirGuard::new("noble_r18_p1_4_target").unwrap();
        let store_path = tmp.path.join("refinements.json");
        // Deliberately point ref/impl to nonexistent files: target validation MUST fire BEFORE
        // reading or lowering `.nssa` files!
        let missing_nssa = tmp.path.join("does_not_exist.nssa");

        for bad_triple in [
            "x86_64-unknown-none-elf",
            "x86_64-pc-linux-gnu",
            "aarch64-unknown-linux-gnu",
            "wasm32-unknown-unknown",
            "riscv64gc-unknown-none-elf",
            "",
        ] {
            let err = run_register_refinement_with_options(
                &RegisterRefinementArgs {
                    store_path: store_path.clone(),
                    ref_path: missing_nssa.clone(),
                    impl_path: missing_nssa.clone(),
                    fn_name: "rwkv7_offset_poly".to_string(),
                    target_cpu: "native".to_string(),
                    target_triple: bad_triple.to_string(),
                    unroll: None,
                    assurance_tier: None,
                    pcc_proof_cache_key: None,
                    proof_scope: Some(ProofScope::LoopFree),
                    stmt_blake3: None,
                    required_out_bytes: None,
                    requires_avx2_popcnt: None,
                    requires_avx512bw: None,
                    expected_prior_store_blake3: ExpectedManifestPin::Absent,
                },
                &RegisterRefinementOptions {
                    allow_unpinned_prover: true,
                    opt_bin_override: None,
                    alive_bin_override: None,
                    native_pcc_binding: None,
                },
            )
            .unwrap_err();
            assert_eq!(
                err.code, E_REFINEMENT_UNSUPPORTED_TARGET,
                "expected E_REFINEMENT_UNSUPPORTED_TARGET for `{bad_triple}`, got `{}`",
                err.code
            );
            assert!(
                !store_path.exists(),
                "rejected target triple MUST NOT create store"
            );
        }

        // Also verify pre-populated store records carrying unsupported triples (including
        // `x86_64-unknown-none-elf` and `aarch64-unknown-linux-gnu`) cannot be admitted!
        let h_ref = "ab".repeat(32);
        let h_fast = "cd".repeat(32);
        for bad_triple in ["aarch64-unknown-linux-gnu", "x86_64-unknown-none-elf"] {
            let mut bad_rec = sample_record(&h_ref, &h_fast, "native");
            bad_rec.target_triple = bad_triple.to_string();
            bad_rec.record_blake3 = compute_record_blake3(&bad_rec);
            let bad_store = write_sample_store(&tmp.path, vec![bad_rec]);
            let bad_policy = sample_policy_for_store(&bad_store);

            let err_default = run_resolve_pinned(&ResolvePinnedArgs {
                store_path: bad_store.clone(),
                ref_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: bad_triple.to_string(),
                call_len: None,
            })
            .unwrap_err();
            assert_eq!(err_default.code, E_REFINEMENT_UNSUPPORTED_TARGET);

            let err_policy = run_resolve_pinned_with_policy(
                &ResolvePinnedArgs {
                    store_path: bad_store,
                    ref_hash: h_ref.clone(),
                    pin: Some(h_fast.clone()),
                    fn_name: None,
                    target_cpu: "native".to_string(),
                    target_triple: bad_triple.to_string(),
                    call_len: None,
                },
                &bad_policy,
            )
            .unwrap_err();
            assert_eq!(err_policy.code, E_REFINEMENT_UNSUPPORTED_TARGET);
        }
        assert_eq!(
            SUPPORTED_REFINEMENT_TARGET_TRIPLES,
            &["x86_64-unknown-linux-gnu"]
        );
    }

    #[test]
    fn r19_p0_2_absent_prover_pin_fails_closed_at_default_resolution_and_call_admission_and_policy_authenticates()
    {
        assert!(
            PINNED_ALIVE2_BINARY_SHA256.is_none(),
            "this test asserts fail-closed behavior when compiled-in PINNED_ALIVE2_BINARY_SHA256 is None"
        );
        let tmp = TempDirGuard::new("noble_r19_p0_2_pin").unwrap();
        let h_ref = blake3_domain("noble-test-ref/v1", b"r19_p0_2_ref");
        let h_fast = blake3_domain("noble-test-fast/v1", b"r19_p0_2_fast");
        let rec = sample_native_pcc_record(
            &h_ref,
            &h_fast,
            "rwkv_poly",
            ProofScope::default_unbounded(),
            16,
            0,
        );
        let store_path = write_sample_store(&tmp.path, vec![rec]);
        let valid_policy = sample_policy_for_store(&store_path);

        // (a) Default `run_resolve_pinned` (with and without `--pin`) MUST fail closed with
        //     `E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED` (`verified: false`, `call_admitted: false`)!
        for pin_opt in [Some(h_fast.clone()), None] {
            let err = run_resolve_pinned(&ResolvePinnedArgs {
                store_path: store_path.clone(),
                ref_hash: h_ref.clone(),
                pin: pin_opt,
                fn_name: None,
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: Some(64),
            })
            .unwrap_err();
            assert_eq!(err.code, E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED);
            let err_json = err.to_json();
            assert_eq!(err_json["verified"], false);
            assert_eq!(err_json["call_admitted"], false);
        }

        // (b0) Default `resolve_and_check_call` WITHOUT `expected_store_blake3` MUST fail closed
        //      with `E_CALL_STORE_PIN_REQUIRED` (`verified: false`, `call_admitted: false`)!
        let call_args_no_pin = ResolveAndCheckCallArgs {
            store_path: store_path.clone(),
            target_hash: h_ref.clone(),
            pin: Some(h_fast.clone()),
            fn_name: "rwkv_poly".to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_caps: TargetCpuCapabilities::default(),
            rdi: 0x1000_0000,
            rsi: 0x2000_0000,
            rdx_len: 64,
            out_bytes: 16,
            required_out_bytes: None,
            rsp: 0x7fff_0000,
            stack_bytes: 4096,
            expected_stmt_blake3: None,
            expected_store_blake3: None,
        };
        let err_no_pin = resolve_and_check_call(&call_args_no_pin).unwrap_err();
        assert_eq!(err_no_pin.code, E_CALL_STORE_PIN_REQUIRED);
        assert_eq!(err_no_pin.to_json()["verified"], false);
        assert_eq!(err_no_pin.to_json()["call_admitted"], false);

        // (b) Default `resolve_and_check_call` WITH external `expected_store_blake3` MUST fail
        //     closed with `E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED` (`verified: false`,
        //     `call_admitted: false`) while compiled-in `PINNED_ALIVE2_BINARY_SHA256` is None!
        let mut call_args = call_args_no_pin;
        call_args.expected_store_blake3 = Some(valid_policy.expected_store_blake3.clone());
        let err_call = resolve_and_check_call(&call_args).unwrap_err();
        assert_eq!(err_call.code, E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED);
        let err_call_json = err_call.to_json();
        assert_eq!(err_call_json["verified"], false);
        assert_eq!(err_call_json["call_admitted"], false);
        call_args.expected_store_blake3 = None;

        // (c) Consumer-authenticated `TrustedRefinementStorePolicy` with exact `store_blake3`,
        //     `pinned_prover_sha256`, and `pinned_opt_sha256` succeeds cleanly!
        let resolve_args = ResolvePinnedArgs {
            store_path: store_path.clone(),
            ref_hash: h_ref.clone(),
            pin: Some(h_fast.clone()),
            fn_name: Some("rwkv_poly".to_string()),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            call_len: Some(64),
        };
        let ok_res = run_resolve_pinned_with_policy(&resolve_args, &valid_policy).unwrap();
        assert_eq!(ok_res["verified"], true);
        assert_eq!(ok_res["store_authenticated"], true);

        let ok_call = resolve_and_check_call_with_policy(&call_args, &valid_policy).unwrap();
        assert_conditional_numeric_preflight_ok(&ok_call);

        // (d) Wrong `expected_store_blake3` MUST fail closed (`E_STORE_TAMPERED` / `E_REFINEMENT_TAMPERED`)!
        let wrong_store_policy = TrustedRefinementStorePolicy {
            expected_store_blake3: "ff".repeat(32),
            ..valid_policy.clone()
        };
        let err_bad_store_res =
            run_resolve_pinned_with_policy(&resolve_args, &wrong_store_policy).unwrap_err();
        assert_eq!(err_bad_store_res.code, "E_STORE_TAMPERED");
        assert_eq!(err_bad_store_res.to_json()["verified"], false);
        assert_eq!(err_bad_store_res.to_json()["call_admitted"], false);

        let err_bad_store_call =
            resolve_and_check_call_with_policy(&call_args, &wrong_store_policy).unwrap_err();
        assert_eq!(err_bad_store_call.code, "E_REFINEMENT_TAMPERED");
        assert_eq!(err_bad_store_call.to_json()["verified"], false);
        assert_eq!(err_bad_store_call.to_json()["call_admitted"], false);

        // (e) Wrong `pinned_prover_sha256` MUST fail closed (`E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE`)!
        let wrong_prover_policy = TrustedRefinementStorePolicy {
            pinned_prover_sha256: "ee".repeat(32),
            ..valid_policy.clone()
        };
        let err_bad_prover_res =
            run_resolve_pinned_with_policy(&resolve_args, &wrong_prover_policy).unwrap_err();
        assert_eq!(
            err_bad_prover_res.code,
            E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE
        );
        assert_eq!(err_bad_prover_res.to_json()["verified"], false);

        let err_bad_prover_call =
            resolve_and_check_call_with_policy(&call_args, &wrong_prover_policy).unwrap_err();
        assert_eq!(
            err_bad_prover_call.code,
            E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE
        );
        assert_eq!(err_bad_prover_call.to_json()["call_admitted"], false);

        // (f) Wrong `pinned_opt_sha256` MUST fail closed (`E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE`)!
        let wrong_opt_policy = TrustedRefinementStorePolicy {
            pinned_opt_sha256: "dd".repeat(32),
            ..valid_policy.clone()
        };
        let err_bad_opt_call =
            resolve_and_check_call_with_policy(&call_args, &wrong_opt_policy).unwrap_err();
        assert_eq!(
            err_bad_opt_call.code,
            E_REFINEMENT_DIAGNOSTIC_NOT_ADMISSIBLE
        );

        // (g) Empty/invalid `pinned_prover_sha256` in policy MUST fail closed (`E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED`)!
        let empty_prover_policy = TrustedRefinementStorePolicy {
            pinned_prover_sha256: String::new(),
            ..valid_policy
        };
        let err_empty_pin =
            resolve_and_check_call_with_policy(&call_args, &empty_prover_policy).unwrap_err();
        assert_eq!(err_empty_pin.code, E_REFINEMENT_PROVER_PIN_NOT_CONFIGURED);
    }

    #[cfg(unix)]
    #[test]
    fn r19_p2_2_run_cmd_capture_scrubs_ambient_environment() {
        let tmp = TempDirGuard::new("noble_r19_p2_2_env").unwrap();
        let probe = tmp.path.join("probe_env.sh");
        write_executable_script_atomic(
            &probe,
            "#!/bin/sh\nprintf 'HOME=[%s]\\nUSER=[%s]\\nPATH=[%s]\\nLD_PRELOAD=[%s]\\n' \"$HOME\" \"$USER\" \"$PATH\" \"$LD_PRELOAD\"\n",
        );

        let (rc, stdout, _stderr) =
            run_cmd_capture(probe.to_str().unwrap(), &[]).expect("probe script must run");
        assert_eq!(rc, 0);
        assert!(
            stdout.contains("HOME=[]\n"),
            "ambient HOME must be scrubbed by env_clear(), got: {stdout}"
        );
        assert!(
            stdout.contains("USER=[]\n"),
            "ambient USER must be scrubbed by env_clear(), got: {stdout}"
        );
        assert!(
            stdout.contains("LD_PRELOAD=[]\n"),
            "ambient LD_PRELOAD must be scrubbed by env_clear(), got: {stdout}"
        );
        if let Ok(parent_path) = std::env::var("PATH") {
            if !parent_path.is_empty() {
                assert!(
                    !stdout.contains(&format!("PATH=[{parent_path}]")),
                    "ambient PATH must not be inherited by prover subprocesses, got: {stdout}"
                );
            }
        }
    }

    #[cfg(unix)]
    #[test]
    fn r18_p1_6_temp_dir_exclusive_private_0700_rejects_preexisting_collision() {
        use std::os::unix::fs::PermissionsExt as _;

        let parent = TempDirGuard::new("noble_r18_p1_6_parent").unwrap();
        let parent_meta = std::fs::symlink_metadata(&parent.path).unwrap();
        assert!(parent_meta.is_dir());
        assert!(!parent_meta.file_type().is_symlink());
        assert_eq!(
            parent_meta.permissions().mode() & 0o777,
            0o700,
            "TempDirGuard::new MUST create private 0o700 scratch directories"
        );

        // Pre-create a colliding directory with wider 0o755 permissions: exclusive creation MUST
        // fail closed instead of silently reusing it!
        let colliding = parent.path.join("preexisting_collision");
        std::fs::create_dir(&colliding).unwrap();
        std::fs::set_permissions(&colliding, std::fs::Permissions::from_mode(0o755)).unwrap();

        let err = TempDirGuard::create_exclusive_private_dir(&colliding)
            .err()
            .expect("exclusive creation MUST fail closed on pre-existing path collision");
        assert_eq!(err.code, "E_IO");
        // Verify the pre-existing directory was NOT modified or removed.
        assert_eq!(
            std::fs::symlink_metadata(&colliding)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );

        // Fresh non-colliding path MUST succeed with exact 0o700 permissions.
        let fresh = parent.path.join("fresh_private_dir");
        let guard = TempDirGuard::create_exclusive_private_dir(&fresh)
            .expect("fresh path must create exclusive private 0700 dir");
        let fresh_meta = std::fs::symlink_metadata(&guard.path).unwrap();
        assert!(fresh_meta.is_dir());
        assert!(!fresh_meta.file_type().is_symlink());
        assert_eq!(fresh_meta.permissions().mode() & 0o777, 0o700);
        drop(guard);
        assert!(!fresh.exists());
    }

    #[test]
    fn r18_p2_4_normalize_observed_version_utf8_safe_truncation() {
        // Byte 512 falls inside a 4-byte UTF-8 character (`🦀` starts at byte 511, ends at 515)
        let mut crossing_4b = "a".repeat(511);
        crossing_4b.push_str("🦀🦀🦀");
        let out_4b = normalize_observed_version(&crossing_4b, "");
        assert_eq!(out_4b.len(), 511);
        assert_eq!(out_4b, "a".repeat(511));

        // 2-byte UTF-8 characters (`é` = 2 bytes; 300 chars = 600 bytes)
        let two_byte = "é".repeat(300);
        let out_2b = normalize_observed_version(&two_byte, "");
        assert!(out_2b.len() <= 512);
        assert_eq!(out_2b.len(), 512);
        assert_eq!(out_2b, "é".repeat(256));

        // 3-byte UTF-8 characters (`日` = 3 bytes; 200 chars = 600 bytes; 170 * 3 = 510 <= 512)
        let three_byte = "日".repeat(200);
        let out_3b = normalize_observed_version("", &three_byte);
        assert!(out_3b.len() <= 512);
        assert_eq!(out_3b.len(), 510);
        assert_eq!(out_3b, "日".repeat(170));
    }

    #[test]
    fn r37_p1_1_call_admission_protects_saved_return_address_slot() {
        let tmp = TempDirGuard::new("noble_r37_p1_1_ret_slot").unwrap();
        let h_ref = blake3_domain("noble-test-ref/v1", b"r37_p1_1_ref");
        let h_fast = blake3_domain("noble-test-fast/v1", b"r37_p1_1_fast");
        let rec = sample_native_pcc_record(
            &h_ref,
            &h_fast,
            "rwkv_poly",
            ProofScope::default_unbounded(),
            16,
            0,
        );
        let store_path = write_sample_store(&tmp.path, vec![rec]);
        let policy = sample_policy_for_store(&store_path);

        let make_call = |rdi: u64, rsi: u64, rdx_len: u64, out_bytes: u64, rsp: u64, stack_bytes: u64| {
            ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: "rwkv_poly".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi,
                rsi,
                rdx_len,
                out_bytes,
                required_out_bytes: None,
                rsp,
                stack_bytes,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            }
        };

        let rsp = 0x8000_0000u64;

        // (a1) Output buffer overlapping `[rsp, rsp + 8)` (exact start at `rsp` AND last byte `rsp + 7`)
        //      MUST fail closed with `E_CALL_PRECOND_STACK_OVERLAP`, even when `stack_bytes == 0`.
        for (rsi, stack_bytes) in [(rsp, 4096), (rsp + 7, 4096), (rsp, 0), (rsp + 4, 0)] {
            let err = resolve_and_check_call_with_policy(
                &make_call(0x1000_0000, rsi, 64, 16, rsp, stack_bytes),
                &policy,
            )
            .expect_err("output buffer overlapping saved return-address slot [rsp, rsp+8) MUST fail closed");
            assert_eq!(err.code, "E_CALL_PRECOND_STACK_OVERLAP");
        }

        // (a2) Input buffer overlapping `[rsp, rsp + 8)` MUST also fail closed with `E_CALL_PRECOND_STACK_OVERLAP`.
        for (rdi, stack_bytes) in [(rsp, 4096), (rsp + 7, 4096), (rsp, 0)] {
            let err = resolve_and_check_call_with_policy(
                &make_call(rdi, 0x2000_0000, 64, 16, rsp, stack_bytes),
                &policy,
            )
            .expect_err("input buffer overlapping saved return-address slot [rsp, rsp+8) MUST fail closed");
            assert_eq!(err.code, "E_CALL_PRECOND_STACK_OVERLAP");
        }

        // (b) `rsp > u64::MAX - 8` wraps `rsp + 8` (saved return-address slot + post-ret RSP) ->
        //     MUST fail closed with `E_CALL_PRECOND_WRAP`.
        for bad_rsp in [u64::MAX - 7, u64::MAX - 6, u64::MAX - 1, u64::MAX] {
            let err = resolve_and_check_call_with_policy(
                &make_call(0x1000_0000, 0x2000_0000, 64, 16, bad_rsp, 4096),
                &policy,
            )
            .expect_err("rsp > u64::MAX - 8 MUST fail closed with E_CALL_PRECOND_WRAP");
            assert_eq!(err.code, "E_CALL_PRECOND_WRAP");
        }

        // (c) Disjoint buffers starting exactly at `rsp + 8` pass cleanly, as does exact boundary `rsp = u64::MAX - 8`.
        let ok_adj = resolve_and_check_call_with_policy(
            &make_call(rsp + 8 + 16, rsp + 8, 64, 16, rsp, 4096),
            &policy,
        )
        .expect("disjoint buffers starting at rsp + 8 must pass cleanly");
        assert_conditional_numeric_preflight_ok(&ok_adj);
        assert_eq!(
            ok_adj["preconditions_verified"]["saved_return_address_slot_disjoint"],
            true
        );
        assert_eq!(
            ok_adj["call_contract"]["stack_hi_str"],
            (rsp + 8).to_string()
        );

        let ok_max_rsp = resolve_and_check_call_with_policy(
            &make_call(0x1000_0000, 0x2000_0000, 64, 16, u64::MAX - 8, 4096),
            &policy,
        )
        .expect("exact non-wrapping boundary rsp = u64::MAX - 8 with disjoint buffers must pass");
        assert_conditional_numeric_preflight_ok(&ok_max_rsp);
        assert_eq!(ok_max_rsp["call_contract"]["stack_hi_str"], u64::MAX.to_string());
    }

    #[test]
    fn r38_p1_2_required_stack_bytes_and_call_admission_contract_enforced_and_tamper_checked() {
        let tmp = TempDirGuard::new("noble_r38_p1_2_stack_and_contract").unwrap();
        let h_ref_fixed = blake3_domain("noble-test-ref/v1", b"r38_p1_2_fixed_ref");
        let h_fast_fixed = blake3_domain("noble-test-fast/v1", b"r38_p1_2_fixed_fast");
        let h_ref_only = blake3_domain("noble-test-ref/v1", b"r38_p1_2_only_ref");
        let h_fast_only = blake3_domain("noble-test-fast/v1", b"r38_p1_2_only_fast");

        let rec_fixed = sample_native_pcc_record(
            &h_ref_fixed,
            &h_fast_fixed,
            "rwkv_poly",
            ProofScope::default_unbounded(),
            16,
            64,
        );

        let mut rec_ref_only =
            sample_scoped_record(&h_ref_only, &h_fast_only, ProofScope::default_unbounded());
        rec_ref_only.fn_name = "resp_index_lf_avx512".to_string();
        rec_ref_only.call_admission_contract = RefinementCallAdmissionContract::RefinementOnly;
        rec_ref_only.record_blake3 = compute_record_blake3(&rec_ref_only);

        let store_path =
            write_sample_store(&tmp.path, vec![rec_fixed.clone(), rec_ref_only.clone()]);
        let policy = sample_policy_for_store(&store_path);

        let make_call =
            |target: &str, pin: &str, fn_name: &str, rdi: u64, rsi: u64, rsp: u64, stack_bytes: u64| {
                ResolveAndCheckCallArgs {
                    store_path: store_path.clone(),
                    target_hash: target.to_string(),
                    pin: Some(pin.to_string()),
                    fn_name: fn_name.to_string(),
                    target_cpu: "native".to_string(),
                    target_triple: X86_64_TRIPLE.to_string(),
                    target_caps: TargetCpuCapabilities::default(),
                    rdi,
                    rsi,
                    rdx_len: 64,
                    out_bytes: 16,
                    required_out_bytes: None,
                    rsp,
                    stack_bytes,
                    expected_stmt_blake3: None,
                    expected_store_blake3: None,
                }
            };

        let rsp = 0x8000_0000u64;

        // 1. args.stack_bytes < contract.required_stack_bytes (0 < 64 and 63 < 64) MUST fail closed
        //    with `E_CALL_PRECOND_STACK_UNDERFLOW` and exact details.
        for supplied in [0u64, 1, 63] {
            let err = resolve_and_check_call_with_policy(
                &make_call(
                    &h_ref_fixed,
                    &h_fast_fixed,
                    "rwkv_poly",
                    0x1000_0000,
                    0x2000_0000,
                    rsp,
                    supplied,
                ),
                &policy,
            )
            .expect_err("caller stack_bytes < required_stack_bytes MUST fail closed");
            assert_eq!(err.code, "E_CALL_PRECOND_STACK_UNDERFLOW");
            let details = err.details.expect("underflow details must be present");
            assert_eq!(details["required_stack_bytes"], 64);
            assert_eq!(details["supplied_stack_bytes"], supplied);
        }

        // 2. args.stack_bytes == required_stack_bytes (64) AND > (128, 4096) MUST succeed,
        //    and `[rsp - stack_bytes, rsp + 8)` is protected against both `[rdi, in_end)` and `[rsi, out_end)`.
        for supplied in [64u64, 128, 4096] {
            let ok = resolve_and_check_call_with_policy(
                &make_call(
                    &h_ref_fixed,
                    &h_fast_fixed,
                    "rwkv_poly",
                    0x1000_0000,
                    0x2000_0000,
                    rsp,
                    supplied,
                ),
                &policy,
            )
            .expect("stack_bytes >= required_stack_bytes with disjoint buffers must pass");
            assert_conditional_numeric_preflight_ok(&ok);
            assert_eq!(ok["preconditions_verified"]["call_contract_mode_supported"], true);
            assert_eq!(ok["preconditions_verified"]["required_stack_bytes_satisfied"], true);
            assert_eq!(ok["call_contract"]["required_stack_bytes_str"], "64");
            assert_eq!(ok["call_contract"]["stack_bytes_str"], supplied.to_string());
        }

        // Overlap with the required stack region `[rsp - 64, rsp + 8)` MUST fail closed.
        let err_ov_in = resolve_and_check_call_with_policy(
            &make_call(
                &h_ref_fixed,
                &h_fast_fixed,
                "rwkv_poly",
                rsp - 64,
                0x2000_0000,
                rsp,
                64,
            ),
            &policy,
        )
        .expect_err("input overlapping required stack region MUST fail closed");
        assert_eq!(err_ov_in.code, "E_CALL_PRECOND_STACK_OVERLAP");

        let err_ov_out = resolve_and_check_call_with_policy(
            &make_call(
                &h_ref_fixed,
                &h_fast_fixed,
                "rwkv_poly",
                0x1000_0000,
                rsp - 16,
                rsp,
                64,
            ),
            &policy,
        )
        .expect_err("output overlapping required stack region MUST fail closed");
        assert_eq!(err_ov_out.code, "E_CALL_PRECOND_STACK_OVERLAP");

        // 3. RefinementOnly record MUST fail closed on `resolve_and_check_call` with
        //    `E_CALL_NOT_NATIVE_PCC_ADMISSIBLE` (even with generous stack_bytes and disjoint buffers).
        let err_mode = resolve_and_check_call_with_policy(
            &make_call(
                &h_ref_only,
                &h_fast_only,
                "resp_index_lf_avx512",
                0x1000_0000,
                0x2000_0000,
                rsp,
                4096,
            ),
            &policy,
        )
        .expect_err("RefinementOnly record MUST fail closed with E_CALL_NOT_NATIVE_PCC_ADMISSIBLE");
        assert_eq!(err_mode.code, E_CALL_NOT_NATIVE_PCC_ADMISSIBLE);
        assert_eq!(err_mode.to_json()["call_admitted"], false);

        // 4. Tampering ANY field of `call_admission_contract` breaks `record_blake3` integrity!
        let mut tampered_stack = rec_fixed.clone();
        if let RefinementCallAdmissionContract::NativePccFixedOut {
            required_stack_bytes,
            code_blake3: _,
            stmt_blake3: _,
            semantics_blake3: _,
            export_blake3: _,
            certified_impl_entry_hash: _,
            certified_raw_ssa_blake3: _,
            native_max_admissible_len: _,
            required_out_bytes: _,
            rdi_align_bytes: _,
            rsi_align_bytes: _,
            ref_required_in_bytes: _,
            ref_required_out_bytes: _,
            ref_max_n: _,
            independent_kernel_verified: _,
        } = &mut tampered_stack.call_admission_contract
        {
            *required_stack_bytes = 0;
        }
        assert_ne!(
            compute_record_blake3(&tampered_stack),
            rec_fixed.record_blake3,
            "mutating required_stack_bytes inside call_admission_contract MUST change record_blake3"
        );

        let mut tampered_kind = rec_ref_only.clone();
        tampered_kind.call_admission_contract = rec_fixed.call_admission_contract.clone();
        assert_ne!(
            compute_record_blake3(&tampered_kind),
            rec_ref_only.record_blake3,
            "mutating call_admission_contract variant MUST change record_blake3"
        );

        let raw_json = std::fs::read_to_string(&store_path).unwrap();
        let tamper_stack_path = tmp.path.join("tampered_stack.json");
        std::fs::write(
            &tamper_stack_path,
            raw_json.replacen("\"required_stack_bytes\": 64", "\"required_stack_bytes\": 0", 1),
        )
        .unwrap();
        assert_eq!(
            load_and_verify_store(&tamper_stack_path).unwrap_err().code,
            "E_STORE_TAMPERED"
        );

        // 5. Omitting required `call_admission_contract` in JSON MUST fail deserialization (no #[serde(default)]).
        let mut missing_contract_val = serde_json::to_value(&rec_fixed).unwrap();
        missing_contract_val
            .as_object_mut()
            .unwrap()
            .remove("call_admission_contract");
        assert!(
            serde_json::from_value::<RefinementRecord>(missing_contract_val).is_err(),
            "RefinementRecord missing call_admission_contract MUST fail deserialization"
        );
    }

    #[cfg(unix)]
    #[test]
    fn r40_p1_1_alive2_only_registration_produces_refinement_only_and_rejects_native_call_admission() {
        let tmp = TempDirGuard::new("noble_r40_p1_1_ref_only").unwrap();
        let store_path = tmp.path.join("refinements.json");
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        // Register TWO functions with totally different names (including `resp_index_lf_avx512`
        // AND an ordinary scalar name `rwkv7_offset_poly`) via Alive2-only registration:
        // NEITHER may fabricate `4096` stack bytes or guess `FixedOutBytes` / `DynamicRespMaxOff`
        // from `fn_name` — BOTH MUST produce `RefinementCallAdmissionContract::RefinementOnly`!
        let mut next_prior_pin = ExpectedManifestPin::Absent;
        for fn_name in ["rwkv7_offset_poly", "resp_index_lf_avx512"] {
            let ref_nssa = tmp.path.join(format!("{fn_name}_ref.nssa"));
            let impl_nssa = tmp.path.join(format!("{fn_name}_impl.nssa"));
            let src = format!(
                "fn {fn_name}(%a: i64, %b: i64) -> i64 {{\n  %s = i64.add %a, %b\n  ret %s\n}}\n"
            );
            std::fs::write(&ref_nssa, &src).unwrap();
            std::fs::write(&impl_nssa, &src).unwrap();

            let res = run_register_refinement_with_options(
                &RegisterRefinementArgs {
                    store_path: store_path.clone(),
                    ref_path: ref_nssa,
                    impl_path: impl_nssa,
                    fn_name: fn_name.to_string(),
                    target_cpu: "native".to_string(),
                    target_triple: X86_64_TRIPLE.to_string(),
                    unroll: None,
                    assurance_tier: None,
                    pcc_proof_cache_key: None,
                    proof_scope: Some(ProofScope::LoopFree),
                    stmt_blake3: None,
                    required_out_bytes: Some(8),
                    requires_avx2_popcnt: None,
                    requires_avx512bw: None,
                    expected_prior_store_blake3: next_prior_pin.clone(),
                },
                &RegisterRefinementOptions {
                    allow_unpinned_prover: true,
                    opt_bin_override: Some(fake_opt.clone()),
                    alive_bin_override: Some(fake_alive.clone()),
                    native_pcc_binding: None,
                },
            )
            .expect("Alive2-only diagnostic registration must succeed");
            assert_eq!(res["native_pcc_call_admissible"], false);
            assert_eq!(res["call_admission_contract"]["kind"], "refinement_only");
            let new_pin = res["store_blake3"].as_str().unwrap();
            next_prior_pin = crate::pcc_leaf::parse_expected_manifest_pin(
                new_pin,
                "--expected-prior-store-blake3",
                "E_USAGE",
            )
            .unwrap();
        }

        let store = load_and_verify_store(&store_path).unwrap();
        assert_eq!(store.records.len(), 2);
        for rec in &store.records {
            assert_eq!(
                rec.call_admission_contract,
                RefinementCallAdmissionContract::RefinementOnly,
                "Alive2-only registration for `{}` MUST produce RefinementOnly",
                rec.fn_name
            );
        }

        // Even when a `RefinementOnly` record has pinned prover provenance + consumer-trusted
        // policy, `resolve_and_check_call_with_policy` MUST FAIL CLOSED with
        // `E_CALL_NOT_NATIVE_PCC_ADMISSIBLE` (`call_admitted: false`)!
        let mut pinned_recs = Vec::new();
        for mut rec in store.records {
            rec.prover_pinned = true;
            rec.trust_model = Some(TRUST_MODEL_PINNED_PROVER.to_string());
            rec.prover_binary_path = Some(DEFAULT_ALIVE2_BIN.to_string());
            rec.prover_binary_sha256 = Some(sample_alive_sha());
            rec.opt_binary_path = Some(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
            rec.opt_binary_sha256 = Some(sample_opt_sha());
            rec.record_blake3 = compute_record_blake3(&rec);
            pinned_recs.push(rec);
        }
        let pinned_store_path = write_sample_store(&tmp.path, pinned_recs.clone());
        let policy = sample_policy_for_store(&pinned_store_path);

        for rec in &pinned_recs {
            let err = resolve_and_check_call_with_policy(
                &ResolveAndCheckCallArgs {
                    store_path: pinned_store_path.clone(),
                    target_hash: rec.target_ref_hash.clone(),
                    pin: Some(rec.impl_fast_hash.clone()),
                    fn_name: rec.fn_name.clone(),
                    target_cpu: "native".to_string(),
                    target_triple: X86_64_TRIPLE.to_string(),
                    target_caps: TargetCpuCapabilities::default(),
                    rdi: 0x1000_0000,
                    rsi: 0x2000_0000,
                    rdx_len: 64,
                    out_bytes: 64,
                    required_out_bytes: None,
                    rsp: 0x8000_0000,
                    stack_bytes: 4096,
                    expected_stmt_blake3: None,
                    expected_store_blake3: None,
                },
                &policy,
            )
            .expect_err("RefinementOnly record MUST fail closed on resolve_and_check_call");
            assert_eq!(err.code, E_CALL_NOT_NATIVE_PCC_ADMISSIBLE);
            assert_eq!(err.to_json()["call_admitted"], false);
            assert_eq!(err.to_json()["verified"], false);
        }
    }

    #[cfg(unix)]
    #[test]
    fn r40_p1_1_native_pcc_binding_from_verified_mem_receipt_enforces_contract_and_rejects_resp() {
        let tmp = TempDirGuard::new("noble_r40_p1_1_native_pcc").unwrap();
        let store_path = tmp.path.join("refinements.json");
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        let ssa_src = r#"
fn scan_sigil_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %next = i64.add %acc, %is_bulk
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        // `push rbx; sub rsp, 56; add rsp, 56; pop rbx; ret` => exact 8 + 56 = 64 stack bytes (NOT 4096!)
        let code_64_stack: &[u8] = &[
            0x53, 0x48, 0x83, 0xec, 0x38, 0x48, 0x83, 0xc4, 0x38, 0x5b, 0xc3,
        ];
        let empty_manifest = build_pinned_mem_manifest_for_test(&tmp.path, "empty_manifest", vec![]);

        // 1. RESP (`ProofMode::RespIndexAvx512`) and `ProofMode::Bounded` receipts MUST FAIL CLOSED
        //    with `E_CALL_CONTRACT_MODE_UNSUPPORTED` and CANNOT register as `NativePccFixedOut`!
        let resp_receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_64_stack,
            ProofMode::RespIndexAvx512,
            true,
        );
        let err_resp = NativePccContractBinding::from_verified_mem_receipt(
            &resp_receipt,
            ssa_src,
            &empty_manifest,
        )
        .expect_err("RespIndexAvx512 receipt MUST fail closed with E_CALL_CONTRACT_MODE_UNSUPPORTED");
        assert_eq!(err_resp.code, E_CALL_CONTRACT_MODE_UNSUPPORTED);
        assert_eq!(err_resp.to_json()["call_admitted"], false);

        let bounded_receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_64_stack,
            ProofMode::Bounded,
            true,
        );
        let err_bounded = NativePccContractBinding::from_verified_mem_receipt(
            &bounded_receipt,
            ssa_src,
            &empty_manifest,
        )
        .expect_err("Bounded receipt MUST fail closed with E_CALL_CONTRACT_MODE_UNSUPPORTED");
        assert_eq!(err_bounded.code, E_CALL_CONTRACT_MODE_UNSUPPORTED);

        // 2. Dual-kernel `ProofMode::Unbounded` receipt authenticated against a hash-pinned
        //    `PinnedMemProofManifest` derives exact `required_stack_bytes == 64`,
        //    `required_out_bytes == 8`, authentic `code_blake3`, `stmt_blake3`, `semantics_blake3`,
        //    `export_blake3`, `certified_impl_entry_hash`, `native_max_admissible_len`, and
        //    `independent_kernel_verified == true`!
        let dual_receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_64_stack,
            ProofMode::Unbounded,
            true,
        );
        let dual_manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "dual_manifest",
            vec![mem_manifest_entry_from_receipt(&dual_receipt, ssa_src)],
        );
        let binding = NativePccContractBinding::from_verified_mem_receipt(
            &dual_receipt,
            ssa_src,
            &dual_manifest,
        )
        .expect("authentic dual-kernel unbounded mem receipt pinned in manifest must construct binding");
        assert_eq!(binding.required_stack_bytes(), 64);
        assert_eq!(binding.required_out_bytes(), 8);
        assert_eq!(
            binding.native_max_admissible_len(),
            DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN
        );
        assert_eq!(
            binding.export_blake3(),
            dual_receipt
                .independent_kernel_recheck
                .as_ref()
                .unwrap()
                .export_blake3
        );
        assert!(binding.contract().is_native_pcc_call_admissible());

        let ref_nssa = tmp.path.join("scan_ref.nssa");
        let impl_nssa = tmp.path.join("scan_impl.nssa");
        std::fs::write(&ref_nssa, ssa_src).unwrap();
        std::fs::write(&impl_nssa, ssa_src).unwrap();

        let reg_res = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path: ref_nssa,
                impl_path: impl_nssa,
                fn_name: "scan_sigil_u8".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt),
                alive_bin_override: Some(fake_alive),
                native_pcc_binding: Some(binding.clone()),
            },
        )
        .expect("registration with authenticated native PCC binding must succeed");
        // P2: Diagnostic/unpinned registration (`prover_pinned == false`) MUST NEVER emit
        // `native_pcc_call_admissible: true`!
        assert_eq!(reg_res["prover_pinned"], false);
        assert_eq!(reg_res["native_pcc_call_admissible"], false);

        let loaded = load_and_verify_store(&store_path).unwrap();
        assert_eq!(loaded.records.len(), 1);
        let mut rec = loaded.records[0].clone();
        assert_eq!(rec.call_admission_contract, *binding.contract());
        assert_eq!(rec.stmt_blake3.as_deref(), Some(binding.stmt_blake3()));

        // Promote prover provenance to pinned test policy to exercise `resolve_and_check_call_with_policy`.
        rec.prover_pinned = true;
        rec.trust_model = Some(TRUST_MODEL_PINNED_PROVER.to_string());
        rec.prover_binary_path = Some(DEFAULT_ALIVE2_BIN.to_string());
        rec.prover_binary_sha256 = Some(sample_alive_sha());
        rec.opt_binary_path = Some(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
        rec.opt_binary_sha256 = Some(sample_opt_sha());
        rec.record_blake3 = compute_record_blake3(&rec);
        let pinned_store = write_sample_store(&tmp.path, vec![rec.clone()]);
        let policy = sample_policy_for_store(&pinned_store);

        let base_call = |out_bytes: u64, stack_bytes: u64, rdi: u64, rsi: u64| ResolveAndCheckCallArgs {
            store_path: pinned_store.clone(),
            target_hash: rec.target_ref_hash.clone(),
            pin: Some(rec.impl_fast_hash.clone()),
            fn_name: "scan_sigil_u8".to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_caps: TargetCpuCapabilities::default(),
            rdi,
            rsi,
            rdx_len: 128,
            out_bytes,
            required_out_bytes: None,
            rsp: 0x8000_0000,
            stack_bytes,
            expected_stmt_blake3: Some(binding.stmt_blake3().to_string()),
            expected_store_blake3: None,
        };

        // Valid exact boundary (`out_bytes == 8`, `stack_bytes == 64`, disjoint `[rsp-64, rsp+8)`).
        let ok = resolve_and_check_call_with_policy(&base_call(8, 64, 0x1000_0000, 0x2000_0000), &policy)
            .expect("exact native PCC bounds must pass numeric preflight");
        assert_conditional_numeric_preflight_ok(&ok);
        assert_eq!(ok["call_contract"]["required_stack_bytes_str"], "64");
        assert_eq!(ok["call_contract"]["required_out_bytes_str"], "8");
        assert_eq!(ok["call_contract"]["export_blake3"], binding.export_blake3());

        // Stack underflow (`63 < 64`) -> `E_CALL_PRECOND_STACK_UNDERFLOW`
        assert_eq!(
            resolve_and_check_call_with_policy(&base_call(8, 63, 0x1000_0000, 0x2000_0000), &policy)
                .unwrap_err()
                .code,
            "E_CALL_PRECOND_STACK_UNDERFLOW"
        );
        // Output too small (`7 < 8`) -> `E_CALL_PRECOND_OUT_BYTES`
        assert_eq!(
            resolve_and_check_call_with_policy(&base_call(7, 64, 0x1000_0000, 0x2000_0000), &policy)
                .unwrap_err()
                .code,
            "E_CALL_PRECOND_OUT_BYTES"
        );
        // Stack + ret-slot overlap `[rsp - 64, rsp + 8)` against input AND output -> `E_CALL_PRECOND_STACK_OVERLAP`
        assert_eq!(
            resolve_and_check_call_with_policy(
                &base_call(8, 64, 0x8000_0000 - 64, 0x2000_0000),
                &policy
            )
            .unwrap_err()
            .code,
            "E_CALL_PRECOND_STACK_OVERLAP"
        );
        assert_eq!(
            resolve_and_check_call_with_policy(
                &base_call(8, 64, 0x1000_0000, 0x8000_0004),
                &policy
            )
            .unwrap_err()
            .code,
            "E_CALL_PRECOND_STACK_OVERLAP"
        );

        // 3. `lean4.35-only` receipt (`independent_kernel_verified == false`) MUST FAIL CLOSED at
        //    `from_verified_mem_receipt` with `E_CALL_NATIVE_PROOF_UNPINNED` AND any store record
        //    carrying `independent_kernel_verified == false` MUST FAIL CLOSED with
        //    `E_CALL_NOT_NATIVE_PCC_ADMISSIBLE`!
        let lean_only_receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_64_stack,
            ProofMode::Unbounded,
            false,
        );
        let lean_only_manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "lean_only_manifest",
            vec![mem_manifest_entry_from_receipt(&lean_only_receipt, ssa_src)],
        );
        let err_lean_only_bind = NativePccContractBinding::from_verified_mem_receipt(
            &lean_only_receipt,
            ssa_src,
            &lean_only_manifest,
        )
        .expect_err("lean-only receipt with independent_kernel_verified=false MUST fail closed");
        assert_eq!(err_lean_only_bind.code, E_CALL_NATIVE_PROOF_UNPINNED);

        let mut rec_lean_only = rec.clone();
        if let RefinementCallAdmissionContract::NativePccFixedOut {
            code_blake3: _,
            stmt_blake3: _,
            semantics_blake3: _,
            export_blake3: _,
            certified_impl_entry_hash: _,
            certified_raw_ssa_blake3: _,
            native_max_admissible_len: _,
            required_out_bytes: _,
            required_stack_bytes: _,
            rdi_align_bytes: _,
            rsi_align_bytes: _,
            ref_required_in_bytes: _,
            ref_required_out_bytes: _,
            ref_max_n: _,
            independent_kernel_verified,
        } = &mut rec_lean_only.call_admission_contract
        {
            *independent_kernel_verified = false;
        }
        rec_lean_only.record_blake3 = compute_record_blake3(&rec_lean_only);
        let lean_only_store = write_sample_store(&tmp.path, vec![rec_lean_only]);
        let lean_only_policy = sample_policy_for_store(&lean_only_store);
        let mut call_lean_only = base_call(8, 64, 0x1000_0000, 0x2000_0000);
        call_lean_only.store_path = lean_only_store;
        assert_eq!(
            resolve_and_check_call_with_policy(&call_lean_only, &lean_only_policy)
                .unwrap_err()
                .code,
            E_CALL_NOT_NATIVE_PCC_ADMISSIBLE
        );

        // 4. Mismatched `rec.stmt_blake3` vs `NativePccFixedOut.stmt_blake3` MUST FAIL CLOSED with
        //    `E_CALL_NOT_NATIVE_PCC_ADMISSIBLE`!
        let mut rec_stmt_mismatch = rec.clone();
        rec_stmt_mismatch.stmt_blake3 =
            Some(blake3_domain("noble-test-other-stmt/v1", b"different"));
        rec_stmt_mismatch.record_blake3 = compute_record_blake3(&rec_stmt_mismatch);
        let mismatch_store = write_sample_store(&tmp.path, vec![rec_stmt_mismatch]);
        let mismatch_policy = sample_policy_for_store(&mismatch_store);
        let mut call_mismatch = base_call(8, 64, 0x1000_0000, 0x2000_0000);
        call_mismatch.store_path = mismatch_store;
        call_mismatch.expected_stmt_blake3 = None;
        assert_eq!(
            resolve_and_check_call_with_policy(&call_mismatch, &mismatch_policy)
                .unwrap_err()
                .code,
            E_CALL_NOT_NATIVE_PCC_ADMISSIBLE
        );
    }

    #[cfg(unix)]
    #[test]
    fn r40_p1_2_multi_function_module_binds_entry_identity_and_resolves_both_independently() {
        let tmp = TempDirGuard::new("noble_r40_p1_2_multi_fn").unwrap();
        let store_path = tmp.path.join("refinements.json");
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        // A single multi-function `.nssa` module pair containing TWO distinct entries `fn_a` and `fn_b`.
        let multi_ref_src = r#"
fn fn_a(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 36
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}

fn fn_b(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 43
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %sum
  buf.store %out_stats, 1, %sum
  ret %sum
}
"#;
        let multi_impl_src = r#"
fn fn_a(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 36
    %hit2 = i64.add %hit, 0
    %next = i64.add %acc, %hit2
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}

fn fn_b(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 43
    %hit2 = i64.add %hit, 0
    %next = i64.add %acc, %hit2
    yield %next
  }
  buf.store %out_stats, 0, %sum
  buf.store %out_stats, 1, %sum
  ret %sum
}
"#;

        let ref_path = tmp.path.join("multi_ref.nssa");
        let impl_path = tmp.path.join("multi_impl.nssa");
        std::fs::write(&ref_path, multi_ref_src).unwrap();
        std::fs::write(&impl_path, multi_impl_src).unwrap();

        // Build distinct authentic native PCC contracts for `fn_a` (out=8, stack=16) and
        // `fn_b` (out=16, stack=64) directly from the SAME `multi_impl_src` module being lowered!
        // `push rbx; sub rsp, 8; add rsp, 8; pop rbx; ret` => 16 bytes
        let code_a: &[u8] = &[0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0xc3];
        // `push rbx; sub rsp, 56; add rsp, 56; pop rbx; ret` => 64 bytes
        let code_b: &[u8] = &[0x53, 0x48, 0x83, 0xec, 0x38, 0x48, 0x83, 0xc4, 0x38, 0x5b, 0xc3];

        let receipt_a = build_verified_mem_receipt_for_test(
            multi_impl_src,
            "fn_a",
            code_a,
            ProofMode::Unbounded,
            true,
        );
        let receipt_b = build_verified_mem_receipt_for_test(
            multi_impl_src,
            "fn_b",
            code_b,
            ProofMode::Unbounded,
            true,
        );
        let multi_manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "multi_manifest",
            vec![
                mem_manifest_entry_from_receipt(&receipt_a, multi_impl_src),
                mem_manifest_entry_from_receipt(&receipt_b, multi_impl_src),
            ],
        );

        let binding_a = NativePccContractBinding::from_verified_mem_receipt(
            &receipt_a,
            multi_impl_src,
            &multi_manifest,
        )
        .unwrap();
        let binding_b = NativePccContractBinding::from_verified_mem_receipt(
            &receipt_b,
            multi_impl_src,
            &multi_manifest,
        )
        .unwrap();
        assert_eq!(binding_a.required_out_bytes(), 8);
        assert_eq!(binding_a.required_stack_bytes(), 16);
        assert_eq!(binding_b.required_out_bytes(), 16);
        assert_eq!(binding_b.required_stack_bytes(), 64);

        // Register `fn_a` and `fn_b` from the EXACT SAME multi-function file pair!
        let res_a = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path: ref_path.clone(),
                impl_path: impl_path.clone(),
                fn_name: "fn_a".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt.clone()),
                alive_bin_override: Some(fake_alive.clone()),
                native_pcc_binding: Some(binding_a.clone()),
            },
        )
        .expect("registering fn_a from multi-function module must succeed");
        assert_eq!(res_a["store_record_count"], 1);
        assert_eq!(res_a["deduplicated"], false);
        assert_eq!(res_a["ref_lowering_backend"], "nssa_module");
        assert_eq!(res_a["impl_lowering_backend"], "nssa_module");
        let pin_after_a = crate::pcc_leaf::parse_expected_manifest_pin(
            res_a["store_blake3"].as_str().unwrap(),
            "--expected-prior-store-blake3",
            "E_USAGE",
        )
        .unwrap();

        let res_b = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path: ref_path.clone(),
                impl_path: impl_path.clone(),
                fn_name: "fn_b".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: pin_after_a,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt.clone()),
                alive_bin_override: Some(fake_alive.clone()),
                native_pcc_binding: Some(binding_b.clone()),
            },
        )
        .expect("registering fn_b from SAME multi-function module must succeed without overwriting fn_a");
        assert_eq!(res_b["store_record_count"], 2);
        assert_eq!(res_b["deduplicated"], false);
        let pin_after_b = crate::pcc_leaf::parse_expected_manifest_pin(
            res_b["store_blake3"].as_str().unwrap(),
            "--expected-prior-store-blake3",
            "E_USAGE",
        )
        .unwrap();

        // Re-registering `fn_a` deduplicates ONLY `fn_a` (store_record_count stays 2, `fn_b` untouched).
        let res_a_again = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path,
                impl_path,
                fn_name: "fn_a".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: pin_after_b,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt),
                alive_bin_override: Some(fake_alive),
                native_pcc_binding: Some(binding_a),
            },
        )
        .expect("re-registering fn_a must deduplicate cleanly");
        assert_eq!(res_a_again["store_record_count"], 2);
        assert_eq!(res_a_again["deduplicated"], true);

        let loaded = load_and_verify_store(&store_path).unwrap();
        assert_eq!(loaded.records.len(), 2);

        let rec_a = loaded.records.iter().find(|r| r.fn_name == "fn_a").unwrap();
        let rec_b = loaded.records.iter().find(|r| r.fn_name == "fn_b").unwrap();

        // Assert STRICTLY DISTINCT module-aware entry identities (`compute_module_entry_ir_hash`,
        // `R41-P1-1`, `R42-P1-D`), NEVER stripping `#hex` via `alpha_normalize_ssa`!
        let ref_mod_art =
            lower_nssa_module_to_llvm(multi_ref_src, "fn_a", "multi_ref.nssa", ".", false)
                .unwrap();
        let impl_mod_art =
            lower_nssa_module_to_llvm(multi_impl_src, "fn_a", "multi_impl.nssa", ".", false)
                .unwrap();
        let ref_params_a = ref_mod_art.fn_ordered_params.get("fn_a").unwrap();
        let impl_params_a = impl_mod_art.fn_ordered_params.get("fn_a").unwrap();
        let ref_params_b = ref_mod_art.fn_ordered_params.get("fn_b").unwrap();
        let impl_params_b = impl_mod_art.fn_ordered_params.get("fn_b").unwrap();
        assert_eq!(
            rec_a.target_ref_hash,
            compute_module_entry_ir_hash(&ref_mod_art.llvm_x86_64_ir, "fn_a", ref_params_a)
        );
        assert_eq!(
            rec_a.impl_fast_hash,
            compute_module_entry_ir_hash(&impl_mod_art.llvm_x86_64_ir, "fn_a", impl_params_a)
        );
        assert_eq!(
            rec_b.target_ref_hash,
            compute_module_entry_ir_hash(&ref_mod_art.llvm_x86_64_ir, "fn_b", ref_params_b)
        );
        assert_eq!(
            rec_b.impl_fast_hash,
            compute_module_entry_ir_hash(&impl_mod_art.llvm_x86_64_ir, "fn_b", impl_params_b)
        );
        assert_ne!(rec_a.target_ref_hash, rec_b.target_ref_hash);
        assert_ne!(rec_a.impl_fast_hash, rec_b.impl_fast_hash);
        // Because `fake_opt` did NOT run real LLVM O3 folding on `%hit2 = add %hit, 0`, the two
        // loop-containing IRs differed -> `UnrolledDiagnosticOnly` was honestly recorded!
        assert_eq!(
            rec_a.alive2_cfg_coverage,
            Alive2CfgCoverage::UnrolledDiagnosticOnly { unroll_factor: None }
        );

        // Promote provenance + identical post-O3 IR coverage (simulating real `opt -O3` folding
        // `add %hit, 0`) for consumer-trusted policy resolution & call admission checks.
        let pinned_recs: Vec<RefinementRecord> = loaded
            .records
            .into_iter()
            .map(|mut r| {
                r.prover_pinned = true;
                r.trust_model = Some(TRUST_MODEL_PINNED_PROVER.to_string());
                r.prover_binary_path = Some(DEFAULT_ALIVE2_BIN.to_string());
                r.prover_binary_sha256 = Some(sample_alive_sha());
                r.opt_binary_path = Some(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
                r.opt_binary_sha256 = Some(sample_opt_sha());
                r.impl_o3_llvm_blake3 = r.ref_o3_llvm_blake3.clone();
                r.alive2_cfg_coverage = Alive2CfgCoverage::IdenticalOptimizedIr;
                r.record_blake3 = compute_record_blake3(&r);
                r
            })
            .collect();
        let rec_a = pinned_recs
            .iter()
            .find(|r| r.fn_name == "fn_a")
            .unwrap()
            .clone();
        let rec_b = pinned_recs
            .iter()
            .find(|r| r.fn_name == "fn_b")
            .unwrap()
            .clone();
        let pinned_store = write_sample_store(&tmp.path, pinned_recs);
        let policy = sample_policy_for_store(&pinned_store);

        // BOTH entries resolve independently to their own distinct contracts!
        let call_a_ok = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: pinned_store.clone(),
                target_hash: rec_a.target_ref_hash.clone(),
                pin: Some(rec_a.impl_fast_hash.clone()),
                fn_name: "fn_a".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 128,
                out_bytes: 8,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 16,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .expect("fn_a must pass numeric preflight for out_bytes=8, stack_bytes=16");
        assert_conditional_numeric_preflight_ok(&call_a_ok);
        assert_eq!(call_a_ok["fn_name"], "fn_a");
        assert_eq!(call_a_ok["call_contract"]["required_out_bytes_str"], "8");
        assert_eq!(call_a_ok["call_contract"]["required_stack_bytes_str"], "16");

        // `fn_b` requires `out_bytes >= 16` and `stack_bytes >= 64` (distinct from `fn_a`!).
        let call_b_small_out = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: pinned_store.clone(),
                target_hash: rec_b.target_ref_hash.clone(),
                pin: Some(rec_b.impl_fast_hash.clone()),
                fn_name: "fn_b".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 128,
                out_bytes: 8,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 64,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .unwrap_err();
        assert_eq!(call_b_small_out.code, "E_CALL_PRECOND_OUT_BYTES");

        let call_b_ok = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: pinned_store.clone(),
                target_hash: rec_b.target_ref_hash.clone(),
                pin: Some(rec_b.impl_fast_hash.clone()),
                fn_name: "fn_b".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 128,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 64,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .expect("fn_b must pass numeric preflight for out_bytes=16, stack_bytes=64");
        assert_conditional_numeric_preflight_ok(&call_b_ok);
        assert_eq!(call_b_ok["fn_name"], "fn_b");
        assert_eq!(call_b_ok["call_contract"]["required_out_bytes_str"], "16");
        assert_eq!(call_b_ok["call_contract"]["required_stack_bytes_str"], "64");

        // Querying `fn_a`'s hashes with `fn_name = "fn_b"` (and vice versa) MUST FAIL CLOSED
        // with `E_REFINEMENT_ENTRY_MISMATCH` (`call_admitted: false`)!
        let cross_a_as_b = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: pinned_store.clone(),
                target_hash: rec_a.target_ref_hash.clone(),
                pin: Some(rec_a.impl_fast_hash.clone()),
                fn_name: "fn_b".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 128,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 64,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .expect_err("querying fn_a hashes with fn_name=fn_b MUST fail closed");
        assert_eq!(cross_a_as_b.code, E_REFINEMENT_ENTRY_MISMATCH);
        assert_eq!(cross_a_as_b.to_json()["call_admitted"], false);

        let cross_b_as_a = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: pinned_store,
                target_hash: rec_b.target_ref_hash,
                pin: Some(rec_b.impl_fast_hash),
                fn_name: "fn_a".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 128,
                out_bytes: 16,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 64,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .expect_err("querying fn_b hashes with fn_name=fn_a MUST fail closed");
        assert_eq!(cross_b_as_a.code, E_REFINEMENT_ENTRY_MISMATCH);
        assert_eq!(cross_b_as_a.to_json()["call_admitted"], false);
    }

    #[cfg(unix)]
    #[test]
    fn r41_p1_1_unpinned_or_tampered_native_mem_receipt_fails_closed() {
        let tmp = TempDirGuard::new("noble_r41_p1_1_pinned_mem").unwrap();
        let ssa_src = r#"
fn scan_sigil_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %next = i64.add %acc, %is_bulk
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let code_64_stack: &[u8] = &[
            0x53, 0x48, 0x83, 0xec, 0x38, 0x48, 0x83, 0xc4, 0x38, 0x5b, 0xc3,
        ];
        let dual_receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_64_stack,
            ProofMode::Unbounded,
            true,
        );

        // 1. Raw/synthetic `VerifyMemPccReceipt` with NO matching entry in `PinnedMemProofManifest`
        //    MUST fail closed with `E_CALL_NATIVE_PROOF_UNPINNED`!
        let empty_manifest = build_pinned_mem_manifest_for_test(&tmp.path, "empty", vec![]);
        let err_absent = NativePccContractBinding::from_verified_mem_receipt(
            &dual_receipt,
            ssa_src,
            &empty_manifest,
        )
        .expect_err("raw receipt without matching pinned manifest entry MUST fail closed");
        assert_eq!(err_absent.code, E_CALL_NATIVE_PROOF_UNPINNED);

        // 2. Matching entry with `independent_kernel_verified: false` (and `export_blake3: None`)
        //    MUST fail closed with `E_CALL_NATIVE_PROOF_UNPINNED`!
        let mut unverified_entry = mem_manifest_entry_from_receipt(&dual_receipt, ssa_src);
        unverified_entry.independent_kernel_verified = false;
        unverified_entry.export_blake3 = None;
        let unverified_manifest =
            build_pinned_mem_manifest_for_test(&tmp.path, "unverified_entry", vec![unverified_entry]);
        let err_ind_false = NativePccContractBinding::from_verified_mem_receipt(
            &dual_receipt,
            ssa_src,
            &unverified_manifest,
        )
        .expect_err("manifest entry with independent_kernel_verified=false MUST fail closed");
        assert_eq!(err_ind_false.code, E_CALL_NATIVE_PROOF_UNPINNED);

        // 3. Matching manifest entry with pinned `export_blake3`, but receipt carries wrong
        //    `export_blake3` -> MUST fail closed with `E_CALL_NATIVE_EXPORT_MISMATCH`!
        let valid_manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "valid",
            vec![mem_manifest_entry_from_receipt(&dual_receipt, ssa_src)],
        );
        let mut wrong_export_receipt = dual_receipt.clone();
        wrong_export_receipt
            .independent_kernel_recheck
            .as_mut()
            .unwrap()
            .export_blake3 = blake3_domain("noble-test-wrong-export/v1", b"tampered");
        let err_wrong_export = NativePccContractBinding::from_verified_mem_receipt(
            &wrong_export_receipt,
            ssa_src,
            &valid_manifest,
        )
        .expect_err("receipt with wrong export_blake3 MUST fail closed");
        assert_eq!(err_wrong_export.code, E_CALL_NATIVE_EXPORT_MISMATCH);

        // 3b. Matching manifest entry with pinned `export_blake3`, but receipt omits
        //     `independent_kernel_recheck` -> MUST fail closed with `E_CALL_NATIVE_EXPORT_MISMATCH`!
        let mut no_ind_receipt = dual_receipt.clone();
        no_ind_receipt.independent_kernel_recheck = None;
        no_ind_receipt.trust_model = PCC_TRUST_MODEL_LEAN_ONLY.to_string();
        let err_missing_ind = NativePccContractBinding::from_verified_mem_receipt(
            &no_ind_receipt,
            ssa_src,
            &valid_manifest,
        )
        .expect_err("receipt missing independent_kernel_recheck against pinned export MUST fail closed");
        assert_eq!(err_missing_ind.code, E_CALL_NATIVE_EXPORT_MISMATCH);

        // 4. Forged matching `stmt_blake3` on BOTH receipt and manifest that disagrees with
        //    consumer-recomputed Lean `stmt_blake3` -> MUST fail closed with `E_CALL_NATIVE_STMT_MISMATCH`!
        let forged_stmt = blake3_domain("noble-test-forged-stmt/v1", b"not-recomputed");
        let mut forged_receipt = dual_receipt.clone();
        forged_receipt.stmt_blake3 = forged_stmt.clone();
        let mut forged_entry = mem_manifest_entry_from_receipt(&dual_receipt, ssa_src);
        forged_entry.stmt_blake3 = forged_stmt;
        let forged_manifest =
            build_pinned_mem_manifest_for_test(&tmp.path, "forged_stmt", vec![forged_entry]);
        let err_stmt = NativePccContractBinding::from_verified_mem_receipt(
            &forged_receipt,
            ssa_src,
            &forged_manifest,
        )
        .expect_err("forged stmt_blake3 disagreeing with consumer recomputation MUST fail closed");
        assert_eq!(err_stmt.code, E_CALL_NATIVE_STMT_MISMATCH);

        // 5. Placeholder `export_blake3` inside store JSON MUST fail closed on load (`E_STORE_TAMPERED`)!
        let h_ref = blake3_domain("noble-test-ref/v1", b"r41_p1_1_ref");
        let h_fast = blake3_domain("noble-test-fast/v1", b"r41_p1_1_fast");
        let mut bad_export_rec = sample_native_pcc_record(
            &h_ref,
            &h_fast,
            "scan_sigil_u8",
            ProofScope::default_unbounded(),
            8,
            64,
        );
        if let RefinementCallAdmissionContract::NativePccFixedOut {
            export_blake3,
            code_blake3: _,
            stmt_blake3: _,
            semantics_blake3: _,
            certified_impl_entry_hash: _,
            certified_raw_ssa_blake3: _,
            native_max_admissible_len: _,
            required_out_bytes: _,
            required_stack_bytes: _,
            rdi_align_bytes: _,
            rsi_align_bytes: _,
            ref_required_in_bytes: _,
            ref_required_out_bytes: _,
            ref_max_n: _,
            independent_kernel_verified: _,
        } = &mut bad_export_rec.call_admission_contract
        {
            *export_blake3 = "00".repeat(32).into_boxed_str();
        }
        assert!(!bad_export_rec
            .call_admission_contract
            .is_native_pcc_call_admissible());
        bad_export_rec.record_blake3 = compute_record_blake3(&bad_export_rec);
        let bad_store = write_sample_store(&tmp.path, vec![bad_export_rec]);
        assert_eq!(
            load_and_verify_store(&bad_store).unwrap_err().code,
            "E_STORE_TAMPERED"
        );
    }

    #[cfg(unix)]
    #[test]
    fn r41_p1_2_native_binding_for_body_a_attached_to_body_b_fails_closed() {
        let tmp = TempDirGuard::new("noble_r41_p1_2_impl_mismatch").unwrap();
        let store_path = tmp.path.join("refinements.json");
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        let body_a = r#"
fn foo(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 36
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let body_b = r#"
fn foo(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 43
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let code_a: &[u8] = &[0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0xc3];
        let receipt_a =
            build_verified_mem_receipt_for_test(body_a, "foo", code_a, ProofMode::Unbounded, true);
        let manifest_a = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "manifest_a",
            vec![mem_manifest_entry_from_receipt(&receipt_a, body_a)],
        );
        let binding_a =
            NativePccContractBinding::from_verified_mem_receipt(&receipt_a, body_a, &manifest_a)
                .expect("valid pinned binding for body A");

        let ref_path = tmp.path.join("foo_ref.nssa");
        let impl_b_path = tmp.path.join("foo_impl_b.nssa");
        std::fs::write(&ref_path, body_b).unwrap();
        std::fs::write(&impl_b_path, body_b).unwrap();

        // Attaching valid pinned binding for body A to different body B during registration
        // MUST FAIL CLOSED with `E_CALL_NATIVE_IMPL_MISMATCH` without creating/modifying store!
        let err_reg = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path,
                impl_path: impl_b_path,
                fn_name: "foo".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt),
                alive_bin_override: Some(fake_alive),
                native_pcc_binding: Some(binding_a),
            },
        )
        .expect_err("binding for body A attached to body B MUST fail closed");
        assert_eq!(err_reg.code, E_CALL_NATIVE_IMPL_MISMATCH);
        assert!(
            !store_path.exists(),
            "rejected impl mismatch MUST NOT create or touch the store"
        );
        assert!(
            !marker_path.exists(),
            "rejected impl mismatch MUST fail BEFORE spawning opt/alive-tv"
        );

        // Also verify `resolve_and_check_call_with_policy` fails closed with
        // `E_CALL_NATIVE_IMPL_MISMATCH` if a store record's `certified_impl_entry_hash`
        // disagrees with `rec.impl_fast_hash`!
        let h_ref = blake3_domain("noble-test-ref/v1", b"r41_p1_2_ref");
        let h_fast = blake3_domain("noble-test-fast/v1", b"r41_p1_2_fast");
        let mut mismatched_rec = sample_native_pcc_record(
            &h_ref,
            &h_fast,
            "foo",
            ProofScope::default_unbounded(),
            8,
            16,
        );
        if let RefinementCallAdmissionContract::NativePccFixedOut {
            certified_impl_entry_hash,
            certified_raw_ssa_blake3: _,
            code_blake3: _,
            stmt_blake3: _,
            semantics_blake3: _,
            export_blake3: _,
            native_max_admissible_len: _,
            required_out_bytes: _,
            required_stack_bytes: _,
            rdi_align_bytes: _,
            rsi_align_bytes: _,
            ref_required_in_bytes: _,
            ref_required_out_bytes: _,
            ref_max_n: _,
            independent_kernel_verified: _,
        } = &mut mismatched_rec.call_admission_contract
        {
            *certified_impl_entry_hash =
                blake3_domain("noble-test-other-impl/v1", b"different-body").into_boxed_str();
        }
        mismatched_rec.record_blake3 = compute_record_blake3(&mismatched_rec);
        let mismatched_store = write_sample_store(&tmp.path, vec![mismatched_rec]);
        let policy = sample_policy_for_store(&mismatched_store);
        let err_call = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: mismatched_store,
                target_hash: h_ref,
                pin: Some(h_fast),
                fn_name: "foo".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 64,
                out_bytes: 8,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 16,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .expect_err("certified_impl_entry_hash != impl_fast_hash MUST fail closed");
        assert_eq!(err_call.code, E_CALL_NATIVE_IMPL_MISMATCH);
    }

    #[cfg(unix)]
    #[test]
    fn r41_p1_3_native_max_admissible_len_intersection_enforced_even_with_loop_free_proof_scope() {
        let tmp = TempDirGuard::new("noble_r41_p1_3_native_scope").unwrap();
        let store_path = tmp.path.join("refinements.json");
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        let ssa_src = r#"
fn scan_sigil_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %next = i64.add %acc, %is_bulk
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let code_16_stack: &[u8] = &[0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0xc3];
        let receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_16_stack,
            ProofMode::Unbounded,
            true,
        );
        let manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "manifest",
            vec![mem_manifest_entry_from_receipt(&receipt, ssa_src)],
        );
        let binding =
            NativePccContractBinding::from_verified_mem_receipt(&receipt, ssa_src, &manifest)
                .unwrap();

        let ref_path = tmp.path.join("ref.nssa");
        let impl_path = tmp.path.join("impl.nssa");
        std::fs::write(&ref_path, ssa_src).unwrap();
        std::fs::write(&impl_path, ssa_src).unwrap();

        // Register passing caller `args.proof_scope = Some(ProofScope::LoopFree)`:
        // `NativePccFixedOut.native_max_admissible_len` MUST remain `2^62 - 1` (NEVER overwritten!).
        run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path,
                impl_path,
                fn_name: "scan_sigil_u8".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::LoopFree),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt),
                alive_bin_override: Some(fake_alive),
                native_pcc_binding: Some(binding),
            },
        )
        .expect("registration with LoopFree caller scope and unbounded native binding must succeed");

        let mut rec = load_and_verify_store(&store_path).unwrap().records[0].clone();
        assert_eq!(rec.proof_scope, Some(ProofScope::LoopFree));
        rec.prover_pinned = true;
        rec.trust_model = Some(TRUST_MODEL_PINNED_PROVER.to_string());
        rec.prover_binary_path = Some(DEFAULT_ALIVE2_BIN.to_string());
        rec.prover_binary_sha256 = Some(sample_alive_sha());
        rec.opt_binary_path = Some(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
        rec.opt_binary_sha256 = Some(sample_opt_sha());
        rec.record_blake3 = compute_record_blake3(&rec);
        let pinned_store = write_sample_store(&tmp.path, vec![rec.clone()]);
        let policy = sample_policy_for_store(&pinned_store);

        let make_call = |rdx_len: u64| ResolveAndCheckCallArgs {
            store_path: pinned_store.clone(),
            target_hash: rec.target_ref_hash.clone(),
            pin: Some(rec.impl_fast_hash.clone()),
            fn_name: "scan_sigil_u8".to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_caps: TargetCpuCapabilities::default(),
            rdi: 0x1000_0000,
            rsi: 0x5000_0000_0000_0000,
            rdx_len,
            out_bytes: 8,
            required_out_bytes: None,
            rsp: 0x7fff_ffff_0000_0000,
            stack_bytes: 16,
            expected_stmt_blake3: None,
            expected_store_blake3: None,
        };

        // Exact max `rdx_len = (1u64 << 62) - 1` with non-wrapping disjoint buffers PASSES!
        let ok_max = resolve_and_check_call_with_policy(
            &make_call((1u64 << 62) - 1),
            &policy,
        )
        .expect("exact max (2^62 - 1) must pass numeric preflight");
        assert_conditional_numeric_preflight_ok(&ok_max);
        assert_eq!(
            ok_max["call_contract"]["native_max_admissible_len_str"],
            DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN_STR
        );

        // Exact successor `rdx_len = 1u64 << 62` MUST FAIL CLOSED with
        // `E_CALL_PRECOND_LEN_OUT_OF_NATIVE_SCOPE` even when `record.proof_scope` is `LoopFree`!
        let err_over = resolve_and_check_call_with_policy(&make_call(1u64 << 62), &policy)
            .expect_err("rdx_len = 2^62 MUST fail closed even when record.proof_scope is LoopFree");
        assert_eq!(err_over.code, E_CALL_PRECOND_LEN_OUT_OF_NATIVE_SCOPE);
        assert_eq!(err_over.to_json()["call_admitted"], false);
        assert_eq!(err_over.to_json()["verified"], false);
    }

    #[test]
    fn r41_p1_5_target_cpu_isa_and_xcr0_capabilities_enforced_fail_closed() {
        let tmp = TempDirGuard::new("noble_r41_p1_5_isa_caps").unwrap();
        let h_ref_avx2 = blake3_domain("noble-test-ref/v1", b"r41_p1_5_avx2_ref");
        let h_fast_avx2 = blake3_domain("noble-test-fast/v1", b"r41_p1_5_avx2_fast");
        let h_ref_avx512 = blake3_domain("noble-test-ref/v1", b"r41_p1_5_avx512_ref");
        let h_fast_avx512 = blake3_domain("noble-test-fast/v1", b"r41_p1_5_avx512_fast");

        let mut rec_avx2 = sample_native_pcc_record(
            &h_ref_avx2,
            &h_fast_avx2,
            "scan_avx2",
            ProofScope::default_unbounded(),
            8,
            64,
        );
        rec_avx2.requires_avx2_popcnt = Some(true);
        if let RefinementCallAdmissionContract::NativePccFixedOut {
            semantics_blake3,
            code_blake3: _,
            stmt_blake3: _,
            export_blake3: _,
            certified_impl_entry_hash: _,
            certified_raw_ssa_blake3: _,
            native_max_admissible_len: _,
            required_out_bytes: _,
            required_stack_bytes: _,
            rdi_align_bytes: _,
            rsi_align_bytes: _,
            ref_required_in_bytes: _,
            ref_required_out_bytes: _,
            ref_max_n: _,
            independent_kernel_verified: _,
        } = &mut rec_avx2.call_admission_contract
        {
            *semantics_blake3 = ANCHORED_AVX2_SOURCE_CLOSURE
                .unwrap()
                .to_string()
                .into_boxed_str();
        }
        rec_avx2.record_blake3 = compute_record_blake3(&rec_avx2);

        let mut rec_avx512 = sample_native_pcc_record(
            &h_ref_avx512,
            &h_fast_avx512,
            "scan_avx512",
            ProofScope::default_unbounded(),
            8,
            64,
        );
        rec_avx512.requires_avx512bw = Some(true);
        if let RefinementCallAdmissionContract::NativePccFixedOut {
            semantics_blake3,
            code_blake3: _,
            stmt_blake3: _,
            export_blake3: _,
            certified_impl_entry_hash: _,
            certified_raw_ssa_blake3: _,
            native_max_admissible_len: _,
            required_out_bytes: _,
            required_stack_bytes: _,
            rdi_align_bytes: _,
            rsi_align_bytes: _,
            ref_required_in_bytes: _,
            ref_required_out_bytes: _,
            ref_max_n: _,
            independent_kernel_verified: _,
        } = &mut rec_avx512.call_admission_contract
        {
            *semantics_blake3 = ANCHORED_AVX512_SOURCE_CLOSURE
                .unwrap()
                .to_string()
                .into_boxed_str();
        }
        rec_avx512.record_blake3 = compute_record_blake3(&rec_avx512);

        let store_path = write_sample_store(&tmp.path, vec![rec_avx2, rec_avx512]);
        let policy = sample_policy_for_store(&store_path);

        let make_call =
            |target: &str, pin: &str, fn_name: &str, caps: TargetCpuCapabilities| {
                ResolveAndCheckCallArgs {
                    store_path: store_path.clone(),
                    target_hash: target.to_string(),
                    pin: Some(pin.to_string()),
                    fn_name: fn_name.to_string(),
                    target_cpu: "native".to_string(),
                    target_triple: X86_64_TRIPLE.to_string(),
                    target_caps: caps,
                    rdi: 0x1000_0000,
                    rsi: 0x2000_0000,
                    rdx_len: 128,
                    out_bytes: 8,
                    required_out_bytes: None,
                    rsp: 0x8000_0000,
                    stack_bytes: 64,
                    expected_stmt_blake3: None,
                    expected_store_blake3: None,
                }
            };

        // AVX2 record: MUST fail closed when target_caps lacks `has_avx2`, `has_popcnt`, OR
        // `xcr0_ymm_enabled` (even when EVERY other bit including AVX-512 is true!).
        for bad_caps in [
            TargetCpuCapabilities::default(),
            TargetCpuCapabilities {
                has_avx2: true,
                has_popcnt: false,
                has_avx512bw: true,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            },
            TargetCpuCapabilities {
                has_avx2: false,
                has_popcnt: true,
                has_avx512bw: true,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            },
            TargetCpuCapabilities {
                has_avx2: true,
                has_popcnt: true,
                has_avx512bw: true,
                xcr0_ymm_enabled: false,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            },
        ] {
            let err = resolve_and_check_call_with_policy(
                &make_call(&h_ref_avx2, &h_fast_avx2, "scan_avx2", bad_caps),
                &policy,
            )
            .expect_err("AVX2 record with missing CPUID/XCR0 caps MUST fail closed");
            assert_eq!(err.code, E_CALL_PRECOND_ISA_UNSUPPORTED);
            assert_eq!(err.to_json()["call_admitted"], false);
        }

        // AVX2 record succeeds when ALL 3 required bits (`has_avx2`, `has_popcnt`, `xcr0_ymm_enabled`) are enabled.
        let ok_avx2 = resolve_and_check_call_with_policy(
            &make_call(
                &h_ref_avx2,
                &h_fast_avx2,
                "scan_avx2",
                TargetCpuCapabilities {
                    has_avx2: true,
                    has_popcnt: true,
                    has_avx512bw: false,
                    xcr0_ymm_enabled: true,
                    xcr0_zmm_enabled: false,
                    xcr0_opmask_enabled: false,
                },
            ),
            &policy,
        )
        .expect("AVX2 record with required CPUID+XCR0 bits must pass numeric preflight");
        assert_conditional_numeric_preflight_ok(&ok_avx2);
        assert_eq!(
            ok_avx2["preconditions_verified"]["target_isa_capabilities_satisfied"],
            true
        );

        // AVX-512 record (`R41-P1-2`, `R42-P1-A`): MUST fail closed when ANY of the 6 required
        // bits (`has_avx512bw`, `has_avx2`, `has_popcnt`, `xcr0_ymm`, `xcr0_zmm`, `xcr0_opmask`)
        // is independently absent while every other bit is true!
        for bad_caps in [
            TargetCpuCapabilities::default(),
            TargetCpuCapabilities {
                has_avx2: false,
                has_popcnt: true,
                has_avx512bw: true,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            },
            TargetCpuCapabilities {
                has_avx2: true,
                has_popcnt: false,
                has_avx512bw: true,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            },
            TargetCpuCapabilities {
                has_avx2: true,
                has_popcnt: true,
                has_avx512bw: false,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            },
            TargetCpuCapabilities {
                has_avx2: true,
                has_popcnt: true,
                has_avx512bw: true,
                xcr0_ymm_enabled: false,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: true,
            },
            TargetCpuCapabilities {
                has_avx2: true,
                has_popcnt: true,
                has_avx512bw: true,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: false,
                xcr0_opmask_enabled: true,
            },
            TargetCpuCapabilities {
                has_avx2: true,
                has_popcnt: true,
                has_avx512bw: true,
                xcr0_ymm_enabled: true,
                xcr0_zmm_enabled: true,
                xcr0_opmask_enabled: false,
            },
        ] {
            let err = resolve_and_check_call_with_policy(
                &make_call(&h_ref_avx512, &h_fast_avx512, "scan_avx512", bad_caps),
                &policy,
            )
            .expect_err("AVX-512 record with missing CPUID/AVX2/POPCNT/XCR0 caps MUST fail closed");
            assert_eq!(err.code, E_CALL_PRECOND_ISA_UNSUPPORTED);
            assert_eq!(err.to_json()["call_admitted"], false);
        }

        // AVX-512 record succeeds ONLY when ALL 6 required bits (`has_avx512bw`, `has_avx2`,
        // `has_popcnt`, `xcr0_ymm_enabled`, `xcr0_zmm_enabled`, `xcr0_opmask_enabled`) are enabled!
        let ok_avx512 = resolve_and_check_call_with_policy(
            &make_call(
                &h_ref_avx512,
                &h_fast_avx512,
                "scan_avx512",
                TargetCpuCapabilities {
                    has_avx2: true,
                    has_popcnt: true,
                    has_avx512bw: true,
                    xcr0_ymm_enabled: true,
                    xcr0_zmm_enabled: true,
                    xcr0_opmask_enabled: true,
                },
            ),
            &policy,
        )
        .expect("AVX-512 record with all 6 CPUID+AVX2+POPCNT+XCR0 bits must pass numeric preflight");
        assert_conditional_numeric_preflight_ok(&ok_avx512);
        assert_eq!(
            ok_avx512["preconditions_verified"]["target_isa_capabilities_satisfied"],
            true
        );
    }

    #[cfg(unix)]
    #[test]
    fn r42_p1_1_module_inline_hash_callee_changes_entry_identity() {
        let tmp = TempDirGuard::new("noble_r42_p1_1_inline_hash").unwrap();
        let base_helpers = r#"
fn helper_a(%x: i64) -> i64 {
  %r = i64.add %x, 1
  ret %r
}

fn helper_b(%x: i64) -> i64 {
  %r = i64.add %x, 2
  ret %r
}
"#;
        let report = noble_ssa::nssa_merkle::hash_nssa_source(base_helpers).unwrap();
        let hash_a = report
            .functions
            .iter()
            .find(|f| f.name == "helper_a")
            .unwrap()
            .merkle_hash
            .clone();
        let hash_b = report
            .functions
            .iter()
            .find(|f| f.name == "helper_b")
            .unwrap()
            .merkle_hash
            .clone();
        assert_ne!(hash_a, hash_b);

        // Two multi-function `.nssa` modules differing ONLY in an inline `#<merkle_hash>` callee
        // reference! Under old `alpha_normalize_ssa`, everything from `#` to EOL was stripped and
        // both modules collided to the EXACT SAME hash!
        let mod_calls_a = format!(
            "{base_helpers}\nfn entry(%x: i64) -> i64 {{\n  %y = call #{hash_a}(%x)\n  ret %y\n}}\n"
        );
        let mod_calls_b = format!(
            "{base_helpers}\nfn entry(%x: i64) -> i64 {{\n  %y = call #{hash_b}(%x)\n  ret %y\n}}\n"
        );
        let path_a = tmp.path.join("mod_a.nssa");
        let path_b = tmp.path.join("mod_b.nssa");
        std::fs::write(&path_a, &mod_calls_a).unwrap();
        std::fs::write(&path_b, &mod_calls_b).unwrap();

        let lowered_a =
            lower_nssa_for_refinement(&path_a, "entry", X86_64_TRIPLE, "reference").unwrap();
        let lowered_b =
            lower_nssa_for_refinement(&path_b, "entry", X86_64_TRIPLE, "implementation").unwrap();
        assert_eq!(lowered_a.lowering_backend, "nssa_module");
        assert_eq!(lowered_b.lowering_backend, "nssa_module");
        assert_ne!(
            lowered_a.content_hash, lowered_b.content_hash,
            "multi-function modules differing ONLY in inline `#hex` callee MUST produce DISTINCT entry identities!"
        );

        // Also register (mod_a vs mod_b) and confirm distinct `target_ref_hash` vs `impl_fast_hash`.
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);
        let store_path = tmp.path.join("inline_hash_store.json");
        let reg = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path: path_a,
                impl_path: path_b,
                fn_name: "entry".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::LoopFree),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt.clone()),
                alive_bin_override: Some(fake_alive.clone()),
                native_pcc_binding: None,
            },
        )
        .expect("registration of inline #hex callee modules must succeed");
        assert_ne!(
            reg["record"]["target_ref_hash"],
            reg["record"]["impl_fast_hash"],
            "registered target_ref_hash and impl_fast_hash MUST be distinct when inline #hex callee differs"
        );

        // Verify `certified_raw_ssa_blake3` comparison on `run_register_refinement_with_options`:
        // Even an alpha-equivalent renamed `.nssa` file has a different raw `hash_pcc_ssa_source`
        // digest and MUST FAIL CLOSED with `E_CALL_NATIVE_IMPL_MISMATCH`!
        let ssa_orig = r#"
fn scan_sigil_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 36
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let ssa_renamed = ssa_orig.replace("%input", "%in_buf");
        let code_16: &[u8] = &[0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0xc3];
        let receipt = build_verified_mem_receipt_for_test(
            ssa_orig,
            "scan_sigil_u8",
            code_16,
            ProofMode::Unbounded,
            true,
        );
        let manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "raw_ssa_manifest",
            vec![mem_manifest_entry_from_receipt(&receipt, ssa_orig)],
        );
        let binding =
            NativePccContractBinding::from_verified_mem_receipt(&receipt, ssa_orig, &manifest)
                .unwrap();
        assert_eq!(
            binding.certified_raw_ssa_blake3(),
            hash_pcc_ssa_source(ssa_orig)
        );
        let orig_path = tmp.path.join("orig.nssa");
        let renamed_path = tmp.path.join("renamed.nssa");
        std::fs::write(&orig_path, ssa_orig).unwrap();
        std::fs::write(&renamed_path, &ssa_renamed).unwrap();
        let err_raw = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: tmp.path.join("raw_mismatch.json"),
                ref_path: orig_path,
                impl_path: renamed_path,
                fn_name: "scan_sigil_u8".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt),
                alive_bin_override: Some(fake_alive),
                native_pcc_binding: Some(binding),
            },
        )
        .expect_err("raw SSA digest mismatch against certified_raw_ssa_blake3 MUST fail closed");
        assert_eq!(err_raw.code, E_CALL_NATIVE_IMPL_MISMATCH);
    }

    #[cfg(unix)]
    #[test]
    fn r42_p1_3_alive2_cfg_coverage_rejects_unrolled_loops_and_admits_loop_free_or_identical() {
        // 1. Direct unit checks on deterministic LLVM IR CFG cycle/back-edge checker:
        let acyclic_ir = r#"
define i64 @dag(i64 %x) {
entry:
  %c = icmp eq i64 %x, 0
  br i1 %c, label %then, label %else
then:
  br label %join
else:
  br label %join
join:
  ret i64 %x
}
"#;
        assert!(llvm_ir_function_is_loop_free(acyclic_ir, "dag").unwrap());

        let back_edge_ir = r#"
define i64 @looped(i64 %n) {
entry:
  br label %hdr
hdr:
  %c = icmp eq i64 %n, 0
  br i1 %c, label %exit, label %body
body:
  br label %hdr
exit:
  ret i64 %n
}
"#;
        assert!(!llvm_ir_function_is_loop_free(back_edge_ir, "looped").unwrap());

        let self_loop_ir = r#"
define i64 @selfloop(i64 %n) {
entry:
  br label %spin
spin:
  br label %spin
}
"#;
        assert!(!llvm_ir_function_is_loop_free(self_loop_ir, "selfloop").unwrap());

        let indirect_ir = r#"
define i64 @ind(ptr %p) {
entry:
  indirectbr ptr %p, [label %done]
done:
  ret i64 0
}
"#;
        assert!(!llvm_ir_function_is_loop_free(indirect_ir, "ind").unwrap());

        // 2. End-to-end: two differing looped `.nssa` files registered WITH `--unroll 8` MUST
        //    record `UnrolledDiagnosticOnly { unroll_factor: Some(8) }` and FAIL CLOSED on
        //    `resolve_and_check_call_with_policy` with `E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED`
        //    EVEN when `rdx_len = 4 <= 8`!
        let tmp = TempDirGuard::new("noble_r42_p1_3_cfg_cov").unwrap();
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        let loop_ref = r#"
fn scan_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 36
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let loop_impl = r#"
fn scan_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 36
    %hit2 = i64.add %hit, 0
    %next = i64.add %acc, %hit2
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let code_16: &[u8] = &[0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0xc3];
        let receipt = build_verified_mem_receipt_for_test(
            loop_impl,
            "scan_u8",
            code_16,
            ProofMode::Unbounded,
            true,
        );
        let manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "loop_manifest",
            vec![mem_manifest_entry_from_receipt(&receipt, loop_impl)],
        );
        let binding =
            NativePccContractBinding::from_verified_mem_receipt(&receipt, loop_impl, &manifest)
                .unwrap();

        let ref_path = tmp.path.join("loop_ref.nssa");
        let impl_path = tmp.path.join("loop_impl.nssa");
        std::fs::write(&ref_path, loop_ref).unwrap();
        std::fs::write(&impl_path, loop_impl).unwrap();
        let store_path = tmp.path.join("loop_store.json");

        let reg = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path,
                impl_path: impl_path.clone(),
                fn_name: "scan_u8".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: Some(8),
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::Bounded {
                    lengths: vec![0, 4, 8],
                }),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt.clone()),
                alive_bin_override: Some(fake_alive.clone()),
                native_pcc_binding: Some(binding.clone()),
            },
        )
        .expect("diagnostic unrolled registration must succeed and classify UnrolledDiagnosticOnly");
        assert_eq!(reg["native_pcc_call_admissible"], false);
        assert_eq!(reg["alive2_cfg_coverage"]["kind"], "unrolled_diagnostic_only");
        assert_eq!(reg["alive2_cfg_coverage"]["unroll_factor"], 8);

        let mut rec = load_and_verify_store(&store_path).unwrap().records[0].clone();
        assert_eq!(
            rec.alive2_cfg_coverage,
            Alive2CfgCoverage::UnrolledDiagnosticOnly {
                unroll_factor: Some(8)
            }
        );
        // Even after promoting prover provenance to pinned, `resolve_and_check_call` MUST FAIL
        // CLOSED with `E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED` for `rdx_len = 4 <= 8`!
        rec.prover_pinned = true;
        rec.trust_model = Some(TRUST_MODEL_PINNED_PROVER.to_string());
        rec.prover_binary_path = Some(DEFAULT_ALIVE2_BIN.to_string());
        rec.prover_binary_sha256 = Some(sample_alive_sha());
        rec.opt_binary_path = Some(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
        rec.opt_binary_sha256 = Some(sample_opt_sha());
        rec.record_blake3 = compute_record_blake3(&rec);
        let unrolled_store = write_sample_store(&tmp.path, vec![rec.clone()]);
        let unrolled_policy = sample_policy_for_store(&unrolled_store);

        let err_unrolled = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: unrolled_store,
                target_hash: rec.target_ref_hash.clone(),
                pin: Some(rec.impl_fast_hash.clone()),
                fn_name: "scan_u8".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 4,
                out_bytes: 8,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 16,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &unrolled_policy,
        )
        .expect_err("UnrolledDiagnosticOnly MUST fail closed even when rdx_len <= unroll_factor!");
        assert_eq!(err_unrolled.code, E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED);
        assert_eq!(err_unrolled.to_json()["call_admitted"], false);

        // 3. Forging `IdenticalOptimizedIr` when `ref_o3_llvm_blake3 != impl_o3_llvm_blake3`
        //    MUST fail closed on store load (`E_STORE_TAMPERED`)!
        let mut forged_ident = rec.clone();
        forged_ident.alive2_cfg_coverage = Alive2CfgCoverage::IdenticalOptimizedIr;
        forged_ident.record_blake3 = compute_record_blake3(&forged_ident);
        let forged_store = write_sample_store(&tmp.path, vec![forged_ident]);
        assert_eq!(
            load_and_verify_store(&forged_store).unwrap_err().code,
            "E_STORE_TAMPERED"
        );

        // 4. Genuine `IdenticalOptimizedIr` (loop_impl vs loop_impl) AND `LoopFreeBothSides` BOTH pass!
        let ident_store_path = tmp.path.join("ident_store.json");
        let reg_ident = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: ident_store_path.clone(),
                ref_path: impl_path.clone(),
                impl_path,
                fn_name: "scan_u8".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt),
                alive_bin_override: Some(fake_alive),
                native_pcc_binding: Some(binding),
            },
        )
        .expect("identical looped IR registration must succeed");
        assert_eq!(reg_ident["alive2_cfg_coverage"]["kind"], "identical_optimized_ir");
        let mut rec_ident = load_and_verify_store(&ident_store_path).unwrap().records[0].clone();
        rec_ident.prover_pinned = true;
        rec_ident.trust_model = Some(TRUST_MODEL_PINNED_PROVER.to_string());
        rec_ident.prover_binary_path = Some(DEFAULT_ALIVE2_BIN.to_string());
        rec_ident.prover_binary_sha256 = Some(sample_alive_sha());
        rec_ident.opt_binary_path = Some(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
        rec_ident.opt_binary_sha256 = Some(sample_opt_sha());
        rec_ident.record_blake3 = compute_record_blake3(&rec_ident);
        let ident_pinned_store = write_sample_store(&tmp.path, vec![rec_ident.clone()]);
        let ident_policy = sample_policy_for_store(&ident_pinned_store);
        let ok_ident = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: ident_pinned_store,
                target_hash: rec_ident.target_ref_hash,
                pin: Some(rec_ident.impl_fast_hash),
                fn_name: "scan_u8".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 1024,
                out_bytes: 8,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 16,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &ident_policy,
        )
        .expect("IdenticalOptimizedIr must pass numeric preflight cleanly");
        assert_conditional_numeric_preflight_ok(&ok_ident);
        assert_eq!(ok_ident["preconditions_verified"]["alive2_cfg_coverage_complete"], true);
    }

    #[test]
    fn r42_p1_4_and_p1_5_ordered_abi_parity_and_pointer_alignment_enforced() {
        // 1. Interleaved scalar-before-buffer signatures MUST FAIL CLOSED with `E_CALL_ABI_SIGNATURE_MISMATCH`!
        let bad_interleaved_1 = r#"
fn bad(%n: i64, %in: buf.u8, %out: buf) -> i64 {
  ret %n
}
"#;
        let bad_interleaved_2 = r#"
fn bad(%n: i64, buf.u8 %in, buf %out) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %in, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;
        for bad_src in [bad_interleaved_1, bad_interleaved_2] {
            let err_pcc = validate_fixed_unbounded_abi_and_alignments(bad_src, "bad")
                .expect_err("interleaved signature MUST fail closed with E_CALL_ABI_SIGNATURE_MISMATCH");
            assert_eq!(err_pcc.code, E_CALL_ABI_SIGNATURE_MISMATCH);
            if let Ok(lowered) =
                lower_nssa_src_for_refinement(bad_src, "bad", "bad.nssa", ".", X86_64_TRIPLE, "test")
            {
                let err_ast =
                    validate_ordered_params_fixed_unbounded_abi(&lowered.ordered_params, "bad")
                        .expect_err("interleaved AST ordered_params MUST fail closed");
                assert_eq!(err_ast.code, E_CALL_ABI_SIGNATURE_MISMATCH);
            }
        }

        // Valid fixed 3-arg `(buf.u8, buf, i64)` derives `(rdi_align = 1, rsi_align = 8)`.
        let good_src = r#"
fn good(buf.u8 %in, buf %out, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %in, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;
        let good_abi = validate_fixed_unbounded_abi_and_alignments(good_src, "good").unwrap();
        assert_eq!(
            good_abi,
            VerifiedFixedAbiProfile {
                rdi_align_bytes: 1,
                rsi_align_bytes: 8,
            }
        );

        // LLVM IR cross-check rejects stronger `align 16` or wrong param order `(i64, ptr, ptr)`.
        let bad_ir_align = "define i64 @good(ptr noundef %a, ptr noundef align 16 %b, i64 %c) {\nentry:\n  ret i64 %c\n}\n";
        assert_eq!(
            verify_llvm_ir_fixed_unbounded_abi(bad_ir_align, "good", good_abi, "test")
                .unwrap_err()
                .code,
            E_CALL_ABI_SIGNATURE_MISMATCH
        );
        let bad_ir_order = "define i64 @good(i64 %c, ptr noundef %a, ptr noundef align 8 %b) {\nentry:\n  ret i64 %c\n}\n";
        assert_eq!(
            verify_llvm_ir_fixed_unbounded_abi(bad_ir_order, "good", good_abi, "test")
                .unwrap_err()
                .code,
            E_CALL_ABI_SIGNATURE_MISMATCH
        );
        let ok_ir = "define i64 @good(ptr noundef %a, ptr noundef align 8 %b, i64 %c) {\nentry:\n  ret i64 %c\n}\n";
        verify_llvm_ir_fixed_unbounded_abi(ok_ir, "good", good_abi, "test").unwrap();

        // 2. Call admission alignment enforcement (`E_CALL_PRECOND_ALIGNMENT`):
        //    `rsi_align_bytes == 8`: unaligned `rsi = 0x2000_0004` MUST fail closed with
        //    `E_CALL_PRECOND_ALIGNMENT`, while aligned `rsi = 0x2000_0008` PASSES!
        let tmp = TempDirGuard::new("noble_r42_p1_5_align").unwrap();
        let h_ref = blake3_domain("noble-test-ref/v1", b"r42_p1_5_ref");
        let h_fast = blake3_domain("noble-test-fast/v1", b"r42_p1_5_fast");
        let rec = sample_native_pcc_record(
            &h_ref,
            &h_fast,
            "good",
            ProofScope::default_unbounded(),
            8,
            64,
        );
        let store_path = write_sample_store(&tmp.path, vec![rec]);
        let policy = sample_policy_for_store(&store_path);

        let make_call = |rdi: u64, rsi: u64| ResolveAndCheckCallArgs {
            store_path: store_path.clone(),
            target_hash: h_ref.clone(),
            pin: Some(h_fast.clone()),
            fn_name: "good".to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_caps: TargetCpuCapabilities::default(),
            rdi,
            rsi,
            rdx_len: 128,
            out_bytes: 8,
            required_out_bytes: None,
            rsp: 0x8000_0000,
            stack_bytes: 64,
            expected_stmt_blake3: None,
            expected_store_blake3: None,
        };

        let err_unaligned = resolve_and_check_call_with_policy(
            &make_call(0x1000_0001, 0x2000_0004),
            &policy,
        )
        .expect_err("unaligned rsi = 0x2000_0004 MUST fail closed with E_CALL_PRECOND_ALIGNMENT");
        assert_eq!(err_unaligned.code, E_CALL_PRECOND_ALIGNMENT);
        assert_eq!(err_unaligned.to_json()["call_admitted"], false);

        let ok_aligned = resolve_and_check_call_with_policy(
            &make_call(0x1000_0001, 0x2000_0008),
            &policy,
        )
        .expect("aligned rsi = 0x2000_0008 with rdi_align=1 MUST pass");
        assert_conditional_numeric_preflight_ok(&ok_aligned);
        assert_eq!(ok_aligned["preconditions_verified"]["buffer_pointer_alignment"], true);
        assert_eq!(ok_aligned["call_contract"]["rdi_align_bytes"], 1);
        assert_eq!(ok_aligned["call_contract"]["rsi_align_bytes"], 8);
    }

    #[cfg(unix)]
    #[test]
    fn r42_p2_4_locked_predecessor_pin_chain_and_fail_closed_controls() {
        let tmp = TempDirGuard::new("noble_r42_p2_4_prior_pin").unwrap();
        let store_path = tmp.path.join("chain_store.json");
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        let fn1_path = tmp.path.join("fn1.nssa");
        let fn2_path = tmp.path.join("fn2.nssa");
        std::fs::write(&fn1_path, "fn f1(%x: i64) -> i64 {\n  %r = i64.add %x, 1\n  ret %r\n}\n").unwrap();
        std::fs::write(&fn2_path, "fn f2(%x: i64) -> i64 {\n  %r = i64.add %x, 2\n  ret %r\n}\n").unwrap();

        let opts = RegisterRefinementOptions {
            allow_unpinned_prover: true,
            opt_bin_override: Some(fake_opt),
            alive_bin_override: Some(fake_alive),
            native_pcc_binding: None,
        };
        let make_args = |path: &Path, fn_name: &str, prior: ExpectedManifestPin| RegisterRefinementArgs {
            store_path: store_path.clone(),
            ref_path: path.to_path_buf(),
            impl_path: path.to_path_buf(),
            fn_name: fn_name.to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            unroll: None,
            assurance_tier: None,
            pcc_proof_cache_key: None,
            proof_scope: Some(ProofScope::LoopFree),
            stmt_blake3: None,
            required_out_bytes: None,
            requires_avx2_popcnt: None,
            requires_avx512bw: None,
            expected_prior_store_blake3: prior,
        };

        // 1. Wrong digest pin when store is absent -> `E_REFINEMENT_STORE_PRIOR_PIN_MISMATCH`.
        let wrong_pin = crate::pcc_leaf::parse_expected_manifest_pin(
            &"ab".repeat(32),
            "--expected-prior-store-blake3",
            "E_USAGE",
        )
        .unwrap();
        let err_missing =
            run_register_refinement_with_options(&make_args(&fn1_path, "f1", wrong_pin.clone()), &opts)
                .expect_err("Digest pin on absent store MUST fail closed");
        assert_eq!(err_missing.code, E_REFINEMENT_STORE_PRIOR_PIN_MISMATCH);
        assert!(!store_path.exists());

        // 2. Valid `absent` creates store -> yields `pin1`.
        let res1 = run_register_refinement_with_options(
            &make_args(&fn1_path, "f1", ExpectedManifestPin::Absent),
            &opts,
        )
        .expect("absent pin must create new store");
        let pin1_hex = res1["store_blake3"].as_str().unwrap().to_string();
        assert_eq!(res1["store_record_count"], 1);

        // 3. Reusing `absent` on existing store -> `E_REFINEMENT_STORE_UNEXPECTED_EXISTING`.
        let err_existing = run_register_refinement_with_options(
            &make_args(&fn2_path, "f2", ExpectedManifestPin::Absent),
            &opts,
        )
        .expect_err("absent pin on existing store MUST fail closed");
        assert_eq!(err_existing.code, E_REFINEMENT_STORE_UNEXPECTED_EXISTING);
        assert_eq!(load_and_verify_store(&store_path).unwrap().store_blake3, pin1_hex);

        // 4. Wrong prior pin on existing store -> `E_REFINEMENT_STORE_PRIOR_PIN_MISMATCH`.
        let err_wrong_prior =
            run_register_refinement_with_options(&make_args(&fn2_path, "f2", wrong_pin), &opts)
                .expect_err("wrong prior pin on existing store MUST fail closed");
        assert_eq!(err_wrong_prior.code, E_REFINEMENT_STORE_PRIOR_PIN_MISMATCH);
        assert_eq!(load_and_verify_store(&store_path).unwrap().store_blake3, pin1_hex);

        // 5. Valid `pin1` appends `f2` -> yields `pin2`, and `pin2` deduplicates `f1` cleanly!
        let pin1 = crate::pcc_leaf::parse_expected_manifest_pin(
            &pin1_hex,
            "--expected-prior-store-blake3",
            "E_USAGE",
        )
        .unwrap();
        let res2 = run_register_refinement_with_options(&make_args(&fn2_path, "f2", pin1), &opts)
            .expect("matching prior pin1 must append cleanly");
        let pin2_hex = res2["store_blake3"].as_str().unwrap().to_string();
        assert_ne!(pin2_hex, pin1_hex);
        assert_eq!(res2["store_record_count"], 2);

        let pin2 = crate::pcc_leaf::parse_expected_manifest_pin(
            &pin2_hex,
            "--expected-prior-store-blake3",
            "E_USAGE",
        )
        .unwrap();
        let res3 = run_register_refinement_with_options(&make_args(&fn1_path, "f1", pin2), &opts)
            .expect("matching prior pin2 must deduplicate cleanly");
        assert_eq!(res3["store_record_count"], 2);
        assert_eq!(res3["deduplicated"], true);
    }

    #[test]
    fn r43_p1_b_llvm_cfg_checker_rejects_helper_calls_indirect_asm_and_malformed_blocks() {
        // 1. Acyclic wrapper calling a surviving helper `@helper_loop` MUST return Ok(false)!
        let wrapper_calling_helper = r#"
define i64 @wrapper(i64 %x) {
entry:
  %r = call i64 @helper_loop(i64 %x)
  ret i64 %r
}
"#;
        assert!(
            !llvm_ir_function_is_loop_free(wrapper_calling_helper, "wrapper").unwrap(),
            "surviving user helper call MUST fail closed to non-loop-free"
        );

        let tail_helper = r#"
define i64 @wrapper(i64 %x) {
entry:
  %r = tail call i64 @helper_loop(i64 %x)
  ret i64 %r
}
"#;
        assert!(!llvm_ir_function_is_loop_free(tail_helper, "wrapper").unwrap());

        // Spoofing an allowlisted intrinsic in argument position MUST fail closed!
        let spoof_arg = r#"
define i64 @wrapper(i64 %x) {
entry:
  %r = call i64 @helper_loop(ptr @llvm.ctpop.i64)
  ret i64 %r
}
"#;
        assert!(!llvm_ir_function_is_loop_free(spoof_arg, "wrapper").unwrap());

        // 2. Indirect call `%fp(...)` and inline `asm` MUST return Ok(false)!
        let indirect_call = r#"
define i64 @ind_call(ptr %fp, i64 %x) {
entry:
  %r = call i64 %fp(i64 %x)
  ret i64 %r
}
"#;
        assert!(!llvm_ir_function_is_loop_free(indirect_call, "ind_call").unwrap());

        let inline_asm = r#"
define i64 @asm_fn(i64 %x) {
entry:
  %r = call i64 asm sideeffect "nop", "=r"()
  ret i64 %r
}
"#;
        assert!(!llvm_ir_function_is_loop_free(inline_asm, "asm_fn").unwrap());

        let invoke_ir = r#"
define i64 @inv_fn(i64 %x) {
entry:
  %r = invoke i64 @llvm.ctpop.i64(i64 %x) to label %ok unwind label %bad
ok:
  ret i64 %r
bad:
  unreachable
}
"#;
        assert!(!llvm_ir_function_is_loop_free(invoke_ir, "inv_fn").unwrap());

        // 3. Allowlisted pure intrinsic (`@llvm.ctpop.i64`, `@llvm.umin.i64`, `@llvm.assume`,
        //    `@llvm.vector.reduce.add.v4i64`) AND SSA var named `%call` MUST return Ok(true)!
        let pure_intrinsic_ir = r#"
define i64 @pop(i64 %x) {
entry:
  %call = add i64 %x, 1
  %c = tail call noundef range(i64 0, 65) i64 @llvm.ctpop.i64(i64 %call)
  %m = call i64 @llvm.umin.i64(i64 %c, i64 64)
  %ok = icmp ule i64 %m, 64
  call void @llvm.assume(i1 %ok)
  ret i64 %m
}
"#;
        assert!(llvm_ir_function_is_loop_free(pure_intrinsic_ir, "pop").unwrap());

        // Non-allowlisted LLVM intrinsic (`@llvm.memcpy.p0.p0.i64`) MUST fail closed!
        let disallowed_intrinsic = r#"
define i64 @bad_intr(i64 %x) {
entry:
  %r = call i64 @llvm.assume.evil(i64 %x)
  ret i64 %r
}
"#;
        assert!(!llvm_ir_function_is_loop_free(disallowed_intrinsic, "bad_intr").unwrap());

        // 4. Multi-line `switch` table: acyclic passes, cyclic fails closed!
        let acyclic_switch = r#"
define i64 @sw_ok(i64 %x) {
entry:
  switch i64 %x, label %def [
    i64 0, label %b0 ; comment
    i64 1, label %b1
  ]
b0:
  ret i64 10
b1:
  ret i64 20
def:
  ret i64 30
}
"#;
        assert!(llvm_ir_function_is_loop_free(acyclic_switch, "sw_ok").unwrap());

        let cyclic_switch = r#"
define i64 @sw_loop(i64 %x) {
entry:
  br label %hdr
hdr:
  switch i64 %x, label %exit [
    i64 0, label %hdr
  ]
exit:
  ret i64 0
}
"#;
        assert!(!llvm_ir_function_is_loop_free(cyclic_switch, "sw_loop").unwrap());

        // 5. Missing explicit basic block terminator MUST fail closed!
        let missing_term = r#"
define i64 @no_term(i64 %x) {
entry:
  %y = add i64 %x, 1
next:
  ret i64 %y
}
"#;
        assert!(!llvm_ir_function_is_loop_free(missing_term, "no_term").unwrap());

        let trailing_unterminated = r#"
define i64 @no_term_end(i64 %x) {
entry:
  %y = add i64 %x, 1
}
"#;
        assert!(!llvm_ir_function_is_loop_free(trailing_unterminated, "no_term_end").unwrap());

        // 6. `;` inside a quoted basic block label MUST NOT truncate the label or hide a back-edge!
        let quoted_semicolon_acyclic = r#"
define i64 @q_ok(i64 %x) {
entry:
  br label %"bb;next" ; real comment
"bb;next": ; preds = %entry
  ret i64 %x
}
"#;
        assert!(llvm_ir_function_is_loop_free(quoted_semicolon_acyclic, "q_ok").unwrap());

        let quoted_semicolon_cyclic = r#"
define i64 @q_loop(i64 %x) {
entry:
  br label %"hdr;1"
"hdr;1": ; preds = %entry, %"hdr;1"
  %c = icmp eq i64 %x, 0
  br i1 %c, label %exit, label %"hdr;1"
exit:
  ret i64 %x
}
"#;
        assert!(
            !llvm_ir_function_is_loop_free(quoted_semicolon_cyclic, "q_loop").unwrap(),
            "quoted label containing `;` MUST NOT hide back-edge cycle"
        );
    }

    #[cfg(unix)]
    #[test]
    fn r43_p1_c_resolve_pinned_and_register_reject_unrolled_diagnostic_as_verified() {
        let tmp = TempDirGuard::new("noble_r43_p1_c_cfg_res").unwrap();
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);

        let loop_ref = r#"
fn scan_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 36
    %next = i64.add %acc, %hit
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let loop_impl = r#"
fn scan_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %hit = i64.eq %b, 36
    %hit2 = i64.add %hit, 0
    %next = i64.add %acc, %hit2
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let ref_path = tmp.path.join("ref.nssa");
        let impl_path = tmp.path.join("impl.nssa");
        std::fs::write(&ref_path, loop_ref).unwrap();
        std::fs::write(&impl_path, loop_impl).unwrap();
        let store_path = tmp.path.join("store.json");

        // 1. Registration of `UnrolledDiagnosticOnly` MUST report `verified: false`,
        //    `diagnostic_only: true`, `admissible_for_pinned_resolution: false`, and
        //    `outcome: "registered_diagnostic_only"`.
        let reg = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: store_path.clone(),
                ref_path,
                impl_path,
                fn_name: "scan_u8".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: Some(8),
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::Bounded {
                    lengths: vec![0, 4, 8],
                }),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt),
                alive_bin_override: Some(fake_alive),
                native_pcc_binding: None,
            },
        )
        .expect("diagnostic unrolled registration succeeds with honest diagnostic flags");
        assert_eq!(reg["verified"], false);
        assert_eq!(reg["diagnostic_only"], true);
        assert_eq!(reg["admissible_for_pinned_resolution"], false);
        assert_eq!(reg["outcome"], "registered_diagnostic_only");
        assert_eq!(reg["alive2_cfg_coverage"]["kind"], "unrolled_diagnostic_only");

        // 2. Even if prover provenance is pinned, BOTH pinned resolution branches (with `--pin`
        //    and without `--pin`) MUST FAIL CLOSED with `E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED`
        //    and NEVER emit `verified: true` / `diagnostic_only: false` / `scope_admitted: true`!
        let mut rec = load_and_verify_store(&store_path).unwrap().records[0].clone();
        rec.prover_pinned = true;
        rec.trust_model = Some(TRUST_MODEL_PINNED_PROVER.to_string());
        rec.prover_binary_path = Some(DEFAULT_ALIVE2_BIN.to_string());
        rec.prover_binary_sha256 = Some(sample_alive_sha());
        rec.opt_binary_path = Some(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
        rec.opt_binary_sha256 = Some(sample_opt_sha());
        rec.record_blake3 = compute_record_blake3(&rec);
        let pinned_store = write_sample_store(&tmp.path, vec![rec.clone()]);
        let policy = sample_policy_for_store(&pinned_store);

        for pin_opt in [Some(rec.impl_fast_hash.clone()), None] {
            let err = run_resolve_pinned_with_policy(
                &ResolvePinnedArgs {
                    store_path: pinned_store.clone(),
                    ref_hash: rec.target_ref_hash.clone(),
                    pin: pin_opt,
                    fn_name: Some("scan_u8".to_string()),
                    target_cpu: "native".to_string(),
                    target_triple: X86_64_TRIPLE.to_string(),
                    call_len: Some(4),
                },
                &policy,
            )
            .expect_err("UnrolledDiagnosticOnly MUST NOT resolve as verified via run_resolve_pinned_with_policy");
            assert_eq!(err.code, E_CALL_ALIVE2_LOOP_COVERAGE_UNPROVED);
            assert_eq!(err.to_json()["verified"], false);
        }

        // 3. Explicit diagnostic inspection STILL works and stays honestly diagnostic-only!
        let diag = resolve_diagnostic_refinement(&ResolvePinnedArgs {
            store_path: pinned_store,
            ref_hash: rec.target_ref_hash,
            pin: Some(rec.impl_fast_hash),
            fn_name: Some("scan_u8".to_string()),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            call_len: Some(4),
        })
        .expect("resolve_diagnostic_refinement may inspect UnrolledDiagnosticOnly records");
        assert_eq!(diag["verified"], false);
        assert_eq!(diag["diagnostic_only"], true);
        assert_eq!(diag["scope_admitted"], false);
        assert_eq!(diag["call_admitted"], false);
    }

    #[cfg(unix)]
    #[test]
    fn r43_p1_d_ast_ordered_params_and_comment_immune_entry_hash() {
        // 1. Interleaved scalar-before-buffer parameters (`%n: i64, buf.u8 %in, buf %out`) are
        //    now rejected fail-closed at parse/lowering time (`E_ABI_INTERLEAVED_PARAMS`), even
        //    when preceded by a `#`-commented fake buffers-first header + multi-byte UTF-8!
        let spoofed_interleaved_ref = r#"
# fn target(buf.u8 %in, buf %out, %n: i64) -> i64 { ret %n } — UTF-8: λ∀∃⊑🚀
// Also UTF-8 in slash comment: αβγδ
fn helper(%x: i64) -> i64 {
  %r = i64.add %x, 0
  ret %r
}

fn target(%n: i64, buf.u8 %in, buf %out) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %in, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;
        let clean_ordered_mod = r#"
# UTF-8 comment: λ∀∃⊑🚀
fn helper(%x: i64) -> i64 {
  %r = i64.add %x, 0
  ret %r
}

fn target(buf.u8 %in, buf %out, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %in, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;
        // Buffers-first mixed-kind permutation `(buf %out, buf.u8 %in, %n: i64)` preceded by a
        // `#`-commented spoof header `(buf.u8 %in, buf %out, %n: i64)` + UTF-8!
        let swapped_buf_kinds_mod = r#"
# fn target(buf.u8 %in, buf %out, %n: i64) -> i64 { ret %n } — UTF-8: λ∀∃⊑🚀
fn helper(%x: i64) -> i64 {
  %r = i64.add %x, 0
  ret %r
}

fn target(buf %out, buf.u8 %in, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %in, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;

        let err_interleaved = lower_nssa_src_for_refinement(
            spoofed_interleaved_ref,
            "target",
            "spoof.nssa",
            ".",
            X86_64_TRIPLE,
            "reference",
        )
        .expect_err("interleaved scalar-before-buffer params MUST fail closed at lowering");
        assert_eq!(err_interleaved.code, "E_LOWER_FAILED");
        assert!(
            err_interleaved.message.contains("E_ABI_INTERLEAVED_PARAMS"),
            "expected E_ABI_INTERLEAVED_PARAMS in lowering error, got: {}",
            err_interleaved.message
        );

        let lowered_ordered = lower_nssa_src_for_refinement(
            clean_ordered_mod,
            "target",
            "ordered.nssa",
            ".",
            X86_64_TRIPLE,
            "reference",
        )
        .unwrap();
        let lowered_swapped = lower_nssa_src_for_refinement(
            swapped_buf_kinds_mod,
            "target",
            "swapped.nssa",
            ".",
            X86_64_TRIPLE,
            "reference",
        )
        .unwrap();

        // Clean ordered module passes AST ABI check with `(rdi_align=1, rsi_align=8)`.
        let ok_abi =
            validate_ordered_params_fixed_unbounded_abi(&lowered_ordered.ordered_params, "target")
                .unwrap();
        assert_eq!(
            ok_abi,
            VerifiedFixedAbiProfile {
                rdi_align_bytes: 1,
                rsi_align_bytes: 8,
            }
        );

        // Swapped buffers-first permutation produces `(rdi_align=8, rsi_align=1)` (immune to `#` comment spoof!).
        let swapped_abi =
            validate_ordered_params_fixed_unbounded_abi(&lowered_swapped.ordered_params, "target")
                .unwrap();
        assert_eq!(
            swapped_abi,
            VerifiedFixedAbiProfile {
                rdi_align_bytes: 8,
                rsi_align_bytes: 1,
            }
        );

        // 2. Two buffers-first multi-function modules differing in buffer parameter kinds MUST
        //    produce STRICTLY DISTINCT `compute_module_entry_ir_hash` digests!
        assert_eq!(lowered_ordered.lowering_backend, "nssa_module");
        assert_eq!(lowered_swapped.lowering_backend, "nssa_module");
        assert_ne!(
            lowered_ordered.content_hash, lowered_swapped.content_hash,
            "buffers-first mixed-kind permutations MUST produce distinct module entry hashes"
        );

        // 3. End-to-end registration with native PCC binding rejects BOTH `spoofed_interleaved_ref`
        //    (`E_LOWER_FAILED` containing `E_ABI_INTERLEAVED_PARAMS`) AND `swapped_buf_kinds_mod`
        //    (`E_CALL_ABI_SIGNATURE_MISMATCH`) fail-closed!
        let tmp = TempDirGuard::new("noble_r43_p1_d_e2e").unwrap();
        let marker_path = tmp.path.join("marker");
        let (fake_opt, fake_alive) = write_fake_unpinned_tools(&tmp.path, &marker_path);
        let impl_src = r#"
fn target(buf.u8 %in, buf %out, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %in, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;
        let code_16: &[u8] = &[0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0xc3];
        let receipt = build_verified_mem_receipt_for_test(
            impl_src,
            "target",
            code_16,
            ProofMode::Unbounded,
            true,
        );
        let manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "r43_p1_d_manifest",
            vec![mem_manifest_entry_from_receipt(&receipt, impl_src)],
        );
        let binding =
            NativePccContractBinding::from_verified_mem_receipt(&receipt, impl_src, &manifest)
                .unwrap();
        let ref_path = tmp.path.join("spoof_ref.nssa");
        let impl_path = tmp.path.join("impl.nssa");
        std::fs::write(&ref_path, spoofed_interleaved_ref).unwrap();
        std::fs::write(&impl_path, impl_src).unwrap();
        let err_reg = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: tmp.path.join("store.json"),
                ref_path,
                impl_path: impl_path.clone(),
                fn_name: "target".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt.clone()),
                alive_bin_override: Some(fake_alive.clone()),
                native_pcc_binding: Some(binding.clone()),
            },
        )
        .expect_err("interleaved reference with #-commented fake header MUST fail closed at lowering");
        assert_eq!(err_reg.code, "E_LOWER_FAILED");
        assert!(
            err_reg.message.contains("E_ABI_INTERLEAVED_PARAMS"),
            "expected E_ABI_INTERLEAVED_PARAMS, got: {}",
            err_reg.message
        );

        let swapped_ref_path = tmp.path.join("swapped_ref.nssa");
        std::fs::write(&swapped_ref_path, swapped_buf_kinds_mod).unwrap();
        let err_swapped = run_register_refinement_with_options(
            &RegisterRefinementArgs {
                store_path: tmp.path.join("store.json"),
                ref_path: swapped_ref_path,
                impl_path,
                fn_name: "target".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                unroll: None,
                assurance_tier: None,
                pcc_proof_cache_key: None,
                proof_scope: Some(ProofScope::default_unbounded()),
                stmt_blake3: None,
                required_out_bytes: None,
                requires_avx2_popcnt: None,
                requires_avx512bw: None,
                expected_prior_store_blake3: ExpectedManifestPin::Absent,
            },
            &RegisterRefinementOptions {
                allow_unpinned_prover: true,
                opt_bin_override: Some(fake_opt),
                alive_bin_override: Some(fake_alive),
                native_pcc_binding: Some(binding),
            },
        )
        .expect_err("swapped buffer kinds with #-commented spoof header MUST fail closed");
        assert_eq!(err_swapped.code, E_CALL_ABI_SIGNATURE_MISMATCH);
    }

    #[test]
    fn r43_p1_e_pcc_and_llvm_slice_view_negative_len_parity() {
        use noble_ssa::pcc_ssa::{PccMemBinOp, PccMemOperand, PccMemStmt};

        fn eval_pcc_scalar_stmts(
            stmts: &[PccMemStmt],
            ret: &PccMemOperand,
            initial_vars: &[(usize, i64)],
        ) -> i64 {
            let mut env: BTreeMap<usize, i64> = initial_vars.iter().copied().collect();
            let eval_op = |op: &PccMemOperand, env: &BTreeMap<usize, i64>| -> i64 {
                match op {
                    PccMemOperand::Var(id) => *env.get(id).expect("defined var"),
                    PccMemOperand::Imm(v) => *v,
                }
            };
            fn run_block(
                stmts: &[PccMemStmt],
                env: &mut BTreeMap<usize, i64>,
                eval_op: &dyn Fn(&PccMemOperand, &BTreeMap<usize, i64>) -> i64,
            ) {
                for stmt in stmts {
                    match stmt {
                        PccMemStmt::Bin { dst, op, lhs, rhs } => {
                            let l = eval_op(lhs, env);
                            let r = eval_op(rhs, env);
                            let v = match op {
                                PccMemBinOp::Add => l.wrapping_add(r),
                                PccMemBinOp::Sub => l.wrapping_sub(r),
                                PccMemBinOp::Lt => i64::from(l < r),
                                other => panic!("unexpected bin op {other:?} in parity test"),
                            };
                            env.insert(*dst, v);
                        }
                        PccMemStmt::Ite {
                            dst,
                            cond,
                            then_stmts,
                            then_yield,
                            else_stmts,
                            else_yield,
                        } => {
                            let c = eval_op(cond, env);
                            let val = if c != 0 {
                                run_block(then_stmts, env, eval_op);
                                eval_op(then_yield, env)
                            } else {
                                run_block(else_stmts, env, eval_op);
                                eval_op(else_yield, env)
                            };
                            env.insert(*dst, val);
                        }
                        other => panic!("unexpected stmt {other:?} in parity test"),
                    }
                }
            }
            run_block(stmts, &mut env, &eval_op);
            eval_op(ret, &env)
        }

        // 1. Constant negative length: `slice.view.u8 %in, 0, -1; slice.len.u8` -> clamped `0`
        //    on BOTH PCC (`parse_pcc_mem_ssa_function`) AND LLVM (`lower_nssa_module_to_llvm`)!
        let neg_src = r#"
fn neg_slice(buf.u8 %in, buf %out, %n: i64) -> i64 {
  %s = slice.view.u8 %in, 0, -1
  %l = slice.len.u8 %s
  ret %l
}
"#;
        let pcc_neg = parse_pcc_mem_ssa_function(neg_src, "neg_slice").unwrap();
        let llvm_neg =
            lower_nssa_module_to_llvm(neg_src, "neg_slice", "neg_slice.nssa", ".", false).unwrap();
        for n in [-100i64, -1, 0, 1, 7, 1024] {
            let pcc_val = eval_pcc_scalar_stmts(&pcc_neg.stmts, &pcc_neg.ret, &[(2, n)]);
            assert_eq!(pcc_val, 0, "PCC neg_slice must clamp -1 -> 0 for n={n}");
        }
        assert!(llvm_neg.llvm_x86_64_ir.contains("icmp slt i64 -1, 0"));
        assert!(llvm_neg.llvm_x86_64_ir.contains("select i1 "));
        assert!(llvm_neg.llvm_x86_64_ir.contains(", i64 0, i64 -1"));

        // 2. Dynamic `%n` length: `slice.view.u8 %in, 0, %n; slice.len.u8` -> `max(0, %n)`
        //    on BOTH PCC AND LLVM!
        let dyn_src = r#"
fn dyn_slice(buf.u8 %in, buf %out, %n: i64) -> i64 {
  %s = slice.view.u8 %in, 0, %n
  %l = slice.len.u8 %s
  ret %l
}
"#;
        let pcc_dyn = parse_pcc_mem_ssa_function(dyn_src, "dyn_slice").unwrap();
        let llvm_dyn =
            lower_nssa_module_to_llvm(dyn_src, "dyn_slice", "dyn_slice.nssa", ".", false).unwrap();
        for n in [-100i64, -1, 0, 1, 7, 1024] {
            let pcc_val = eval_pcc_scalar_stmts(&pcc_dyn.stmts, &pcc_dyn.ret, &[(2, n)]);
            let expected = n.max(0);
            assert_eq!(
                pcc_val, expected,
                "PCC dyn_slice must clamp negative n -> 0 and preserve non-negative n={n}"
            );
        }
        let (dyn_header, _dyn_body) =
            extract_llvm_fn_header_and_body(&llvm_dyn.llvm_x86_64_ir, "dyn_slice", "E_TEST")
                .unwrap();
        let dyn_n_ir_name = dyn_header
            .split(')')
            .next()
            .unwrap()
            .split(',')
            .next_back()
            .unwrap()
            .split_whitespace()
            .next_back()
            .unwrap();
        assert!(
            llvm_dyn
                .llvm_x86_64_ir
                .contains(&format!("icmp slt i64 {dyn_n_ir_name}, 0")),
            "LLVM dyn_slice must test `{dyn_n_ir_name} < 0`, got:\n{}",
            llvm_dyn.llvm_x86_64_ir
        );
        assert!(
            llvm_dyn
                .llvm_x86_64_ir
                .contains(&format!(", i64 0, i64 {dyn_n_ir_name}")),
            "LLVM dyn_slice must clamp negative `{dyn_n_ir_name}` -> 0, got:\n{}",
            llvm_dyn.llvm_x86_64_ir
        );

        // If pinned LLVM 21 `opt` is present on host, also verify `-passes=default<O3>` folds
        // `neg_slice` directly to `ret i64 0` AND `dyn_slice` to `smax(n, 0)`!
        let pinned_opt = PathBuf::from(format!("{DEFAULT_LLVM21_BIN_DIR}/opt"));
        if pinned_opt.exists() {
            let tmp = TempDirGuard::new("noble_r43_p1_e_opt").unwrap();
            let raw_ll = tmp.path.join("neg.raw.ll");
            let o3_ll = tmp.path.join("neg.o3.ll");
            std::fs::write(&raw_ll, &llvm_neg.llvm_x86_64_ir).unwrap();
            let (rc, _out, err) = run_cmd_capture(
                &pinned_opt.to_string_lossy(),
                &[
                    "-passes=default<O3>",
                    "-S",
                    &raw_ll.to_string_lossy(),
                    "-o",
                    &o3_ll.to_string_lossy(),
                ],
            )
            .unwrap();
            assert_eq!(rc, 0, "pinned opt failed: {err}");
            let o3_ir = std::fs::read_to_string(&o3_ll).unwrap();
            assert!(
                o3_ir.contains("ret i64 0"),
                "LLVM O3 neg_slice must fold to `ret i64 0`, got:\n{o3_ir}"
            );

            let dyn_raw_ll = tmp.path.join("dyn.raw.ll");
            let dyn_o3_ll = tmp.path.join("dyn.o3.ll");
            std::fs::write(&dyn_raw_ll, &llvm_dyn.llvm_x86_64_ir).unwrap();
            let (rc2, _out2, err2) = run_cmd_capture(
                &pinned_opt.to_string_lossy(),
                &[
                    "-passes=default<O3>",
                    "-S",
                    &dyn_raw_ll.to_string_lossy(),
                    "-o",
                    &dyn_o3_ll.to_string_lossy(),
                ],
            )
            .unwrap();
            assert_eq!(rc2, 0, "pinned opt failed on dyn_slice: {err2}");
            let dyn_o3_ir = std::fs::read_to_string(&dyn_o3_ll).unwrap();
            assert!(
                dyn_o3_ir.contains("@llvm.smax.i64(")
                    || (dyn_o3_ir.contains("icmp slt i64 ") && dyn_o3_ir.contains("select i1 ")),
                "LLVM O3 dyn_slice must preserve signed-max(n, 0) clamping, got:\n{dyn_o3_ir}"
            );
            // Also confirm our upgraded CFG checker accepts the LLVM O3 output containing `@llvm.smax.i64`!
            assert!(
                llvm_ir_function_is_loop_free(&dyn_o3_ir, "dyn_slice").unwrap(),
                "LLVM O3 dyn_slice with @llvm.smax.i64 must be classified loop-free"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn r43_p2_d_propagate_hash_apply_confined_to_src_dir_no_symlink_escape() {
        use std::os::unix::fs::symlink;

        let tmp = TempDirGuard::new("noble_r43_p2_d_confined").unwrap();
        let src_dir = tmp.path.join("src");
        let outside_dir = tmp.path.join("outside");
        std::fs::create_dir_all(&src_dir).unwrap();
        std::fs::create_dir_all(&outside_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        let ns_json = json!({
            "schema": NAMESPACE_MANIFEST_SCHEMA,
            "bindings": {
                "target_fn": { "hash": h_old, "history": [] }
            }
        });
        std::fs::write(&ns_path, serde_json::to_string_pretty(&ns_json).unwrap()).unwrap();
        set_mode_0600(&ns_path);

        // In-tree regular file (with UTF-8 comment too!) MUST be updated cleanly.
        let in_tree_file = src_dir.join("in_tree.nssa");
        let in_tree_orig = format!(
            "// UTF-8 comment λ∀∃🚀\nfn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n"
        );
        std::fs::write(&in_tree_file, &in_tree_orig).unwrap();
        set_mode_0600(&in_tree_file);

        // Outside files referenced via (a) symlinked `.nssa` file AND (b) symlinked subdirectory!
        let outside_file = outside_dir.join("secret_outside.nssa");
        let outside_sub_dir = outside_dir.join("sub");
        std::fs::create_dir_all(&outside_sub_dir).unwrap();
        let outside_sub_file = outside_sub_dir.join("nested_outside.nssa");
        let outside_orig = format!("fn ext(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&outside_file, &outside_orig).unwrap();
        std::fs::write(&outside_sub_file, &outside_orig).unwrap();

        symlink(&outside_file, src_dir.join("escape_file.nssa")).unwrap();
        symlink(&outside_sub_dir, src_dir.join("escape_dir")).unwrap();

        let res = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect("propagate-hash --apply must succeed on in-tree files while skipping symlinks");
        assert_eq!(res["applied"], true);
        assert_eq!(res["site_replacements_count"], 1);
        assert_eq!(res["files_modified"], 1);
        assert_eq!(res["files_scanned"], 1);

        // In-tree regular file updated!
        let in_tree_after = std::fs::read_to_string(&in_tree_file).unwrap();
        assert!(in_tree_after.contains(&format!("call #{h_new}(%x)")));

        // BOTH outside files (symlinked file AND symlinked directory target) MUST be 100% UNMODIFIED!
        assert_eq!(
            std::fs::read_to_string(&outside_file).unwrap(),
            outside_orig,
            "symlinked outside .nssa file MUST NOT be modified"
        );
        assert_eq!(
            std::fs::read_to_string(&outside_sub_file).unwrap(),
            outside_orig,
            "outside .nssa file inside symlinked subdirectory MUST NOT be modified"
        );

        // Symlinked `--ns` target inside workspace MUST fail closed with `E_PROPAGATE_SYMLINK_FORBIDDEN`!
        let outside_ns = outside_dir.join("outside-ns.json");
        std::fs::write(&outside_ns, serde_json::to_string_pretty(&ns_json).unwrap()).unwrap();
        let sym_ns = src_dir.join("sym-ns.json");
        symlink(&outside_ns, &sym_ns).unwrap();
        let err_ns = run_propagate_hash(&PropagateHashArgs {
            ns_path: sym_ns,
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect_err("symlinked --ns manifest MUST fail closed");
        assert_eq!(err_ns.code, E_PROPAGATE_SYMLINK_FORBIDDEN);
    }

    #[test]
    fn r44_p1_1_llvm_extractor_rejects_quoted_symbol_spoof_and_duplicate_defines() {
        // 1. An earlier acyclic `define i64 @"spoof @target("(i64 %x) { entry: ret i64 %x }`
        //    MUST NOT steal CFG classification for the real cyclic `define i64 @target(i64 %x)`!
        let spoof_then_cyclic_ir = r#"
define i64 @"spoof @target("(i64 %x) { entry: ret i64 %x }

define i64 @target(i64 %x) {
entry:
  br label %loop
loop:
  %i = phi i64 [ 0, %entry ], [ %next, %loop ]
  %next = add i64 %i, 1
  %cond = icmp slt i64 %next, %x
  br i1 %cond, label %loop, label %exit
exit:
  ret i64 %next
}
"#;
        assert_eq!(
            parse_llvm_define_global_name(
                r#"define i64 @"spoof @target("(i64 %x)"#
            )
            .as_deref(),
            Some(r#"@"spoof @target(""#)
        );
        assert_eq!(
            parse_llvm_define_global_name("define range(i64 0, 256) i64 @target(i64 %x)").as_deref(),
            Some("@target")
        );
        assert!(
            !llvm_ir_function_is_loop_free(spoof_then_cyclic_ir, "target").unwrap(),
            "quoted spoof symbol MUST NOT mask real cyclic @target definition"
        );

        // 2. Quoted `}` inside an earlier helper body MUST NOT desync block boundaries!
        let quoted_brace_helper_ir = r#"
define i64 @"helper } @target("(i64 %x) {
entry:
  %p = bitcast ptr @"str } fake" to ptr
  ret i64 %x
}

define range(i64 0, 256) i64 @target(ptr %a, ptr %b, i64 %n) {
entry:
  br label %loop
loop:
  br label %loop
}
"#;
        assert!(
            !llvm_ir_function_is_loop_free(quoted_brace_helper_ir, "target").unwrap(),
            "quoted `}}` in earlier define MUST NOT desync extraction of real cyclic @target"
        );

        // 3. Duplicate `define i64 @target(...)` MUST fail closed!
        let duplicate_ir = r#"
define i64 @target(i64 %x) {
entry:
  ret i64 %x
}

define i64 @target(i64 %x) {
entry:
  ret i64 %x
}
"#;
        let err_dup = extract_llvm_fn_header_and_body(duplicate_ir, "target", "E_DUP_TEST")
            .expect_err("duplicate @target definitions MUST fail closed");
        assert_eq!(err_dup.code, "E_DUP_TEST");
        assert!(err_dup.message.contains("duplicate"));

        // 4. Non-ASCII / malformed fn_name MUST fail closed!
        let err_ident = extract_llvm_fn_header_and_body(
            "define i64 @target(i64 %x) {\nentry:\n  ret i64 %x\n}\n",
            "spoof @target",
            "E_IDENT_TEST",
        )
        .expect_err("non-ident fn_name MUST fail closed");
        assert_eq!(err_ident.code, "E_IDENT_TEST");
    }

    #[cfg(unix)]
    #[test]
    fn r44_p1_4_ref_definedness_rejects_inbounds_overflow_fptosi_and_oob_ref() {
        let tmp = TempDirGuard::new("noble_r44_p1_4_ref_def").unwrap();
        let code_16: &[u8] = &[0x53, 0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc4, 0x08, 0x5b, 0xc3];

        // (A) BufWord64 input binding (`rdi_align=8, rsi_align=8, out=8`)
        let impl_w64 = r#"
fn target_w64(buf %in, buf %out, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %next = i64.add %acc, %i
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;
        let receipt_w64 = build_verified_mem_receipt_for_test(
            impl_w64,
            "target_w64",
            code_16,
            ProofMode::Unbounded,
            true,
        );
        let manifest_w64 = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "r44_p1_4_w64",
            vec![mem_manifest_entry_from_receipt(&receipt_w64, impl_w64)],
        );
        let binding_w64 =
            NativePccContractBinding::from_verified_mem_receipt(&receipt_w64, impl_w64, &manifest_w64)
                .unwrap();

        // 1. Word displacement scaling overflow (`buf.load %in, 0x2000000000000000`) MUST fail closed!
        let ref_gep_overflow = r#"
fn target_w64(buf %in, buf %out, %n: i64) -> i64 {
  %v = buf.load %in, 0x2000000000000000
  buf.store %out, 0, %v
  ret %v
}
"#;
        let err_ovf =
            verify_and_derive_ref_definedness_bounds(ref_gep_overflow, "target_w64", &binding_w64)
                .expect_err("GEP word-displacement scaling overflow MUST fail closed");
        assert_eq!(err_ovf.code, E_CALL_REF_DEFINEDNESS_UNPROVED);

        // 2. Reference with `fptosi` (internal poison) MUST fail closed!
        let ref_fptosi = r#"
fn target_w64(buf %in, buf %out, %n: i64) -> i64 {
  %f = f64.from_i64 %n
  %k = i64.fptosi %f
  buf.store %out, 0, %k
  ret %k
}
"#;
        let err_fp =
            verify_and_derive_ref_definedness_bounds(ref_fptosi, "target_w64", &binding_w64)
                .expect_err("reference with fptosi MUST fail closed");
        assert_eq!(err_fp.code, E_CALL_REF_DEFINEDNESS_UNPROVED);

        // 3. BufWord64 input loop indexed by %rdx (`8 * rdx_len > rdx_len` bytes) MUST fail closed!
        let ref_w64_rdx_loop = r#"
fn target_w64(buf %in, buf %out, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %w = buf.load %in, %i
    %next = i64.add %acc, %w
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;
        let err_w64_loop =
            verify_and_derive_ref_definedness_bounds(ref_w64_rdx_loop, "target_w64", &binding_w64)
                .expect_err("BufWord64 %rdx-indexed loop exceeds byte rdx_len and MUST fail closed");
        assert_eq!(err_w64_loop.code, E_CALL_REF_DEFINEDNESS_UNPROVED);

        // (B) BufU8 input binding (`rdi_align=1, rsi_align=8, out=8`)
        let impl_u8 = r#"
fn target_u8(buf.u8 %in, buf %out, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %in, %i
    %next = i64.add %acc, %b
    yield %next
  }
  buf.store %out, 0, %sum
  ret %sum
}
"#;
        let receipt_u8 = build_verified_mem_receipt_for_test(
            impl_u8,
            "target_u8",
            code_16,
            ProofMode::Unbounded,
            true,
        );
        let manifest_u8 = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "r44_p1_4_u8",
            vec![mem_manifest_entry_from_receipt(&receipt_u8, impl_u8)],
        );
        let binding_u8 =
            NativePccContractBinding::from_verified_mem_receipt(&receipt_u8, impl_u8, &manifest_u8)
                .unwrap();

        // 4. Reference accessing `%out` beyond `required_out_bytes` (`buf.store %out, 1` -> 16 > 8) MUST fail closed!
        let ref_oob_out = r#"
fn target_u8(buf.u8 %in, buf %out, %n: i64) -> i64 {
  buf.store %out, 1, %n
  ret %n
}
"#;
        let err_out =
            verify_and_derive_ref_definedness_bounds(ref_oob_out, "target_u8", &binding_u8)
                .expect_err("reference writing beyond required_out_bytes MUST fail closed");
        assert_eq!(err_out.code, E_CALL_REF_DEFINEDNESS_UNPROVED);

        // 5. Reference reading static index 3 (`ref_required_in_bytes = 4`) derives exact bounds
        //    and fails closed at call admission when `rdx_len = 2` and passes when `rdx_len >= 4`!
        let ref_min_in_4 = r#"
fn target_u8(buf.u8 %in, buf %out, %n: i64) -> i64 {
  %b3 = buf.load.u8 %in, 3
  buf.store %out, 0, %b3
  ret %b3
}
"#;
        let bounds =
            verify_and_derive_ref_definedness_bounds(ref_min_in_4, "target_u8", &binding_u8)
                .expect("statically bounded reference must derive exact RefDefinednessBounds");
        assert_eq!(bounds.ref_required_in_bytes, 4);
        assert_eq!(bounds.ref_required_out_bytes, 8);
        assert_eq!(bounds.ref_max_n, DEFAULT_UNBOUNDED_MAX_ADMISSIBLE_LEN);

        let contract = binding_u8.contract_with_ref_bounds(bounds).unwrap();
        let h_ref = blake3_domain("noble-test-ref/v1", b"r44_p1_4_min4");
        let h_fast = binding_u8.certified_impl_entry_hash().to_string();
        let mut rec = sample_native_pcc_record(
            &h_ref,
            &h_fast,
            "target_u8",
            ProofScope::default_unbounded(),
            8,
            16,
        );
        rec.stmt_blake3 = Some(binding_u8.stmt_blake3().to_string());
        rec.call_admission_contract = contract;
        rec.record_blake3 = compute_record_blake3(&rec);
        let store_path = write_sample_store(&tmp.path, vec![rec]);
        let policy = sample_policy_for_store(&store_path);

        let make_call = |rdx_len: u64| ResolveAndCheckCallArgs {
            store_path: store_path.clone(),
            target_hash: h_ref.clone(),
            pin: Some(h_fast.clone()),
            fn_name: "target_u8".to_string(),
            target_cpu: "native".to_string(),
            target_triple: X86_64_TRIPLE.to_string(),
            target_caps: TargetCpuCapabilities::default(),
            rdi: 0x1000_0000,
            rsi: 0x2000_0000,
            rdx_len,
            out_bytes: 8,
            required_out_bytes: None,
            rsp: 0x8000_0000,
            stack_bytes: 64,
            expected_stmt_blake3: None,
            expected_store_blake3: None,
        };

        let err_short = resolve_and_check_call_with_policy(&make_call(2), &policy)
            .expect_err("rdx_len=2 < ref_required_in_bytes=4 MUST fail closed");
        assert_eq!(err_short.code, E_CALL_REF_DEFINEDNESS_UNPROVED);

        let ok_call = resolve_and_check_call_with_policy(&make_call(4), &policy)
            .expect("rdx_len=4 >= ref_required_in_bytes=4 must pass numeric preflight");
        assert_conditional_numeric_preflight_ok(&ok_call);
        assert_eq!(ok_call["call_contract"]["ref_required_in_bytes"], 4);
        assert_eq!(ok_call["call_contract"]["ref_required_out_bytes"], 8);
        assert_eq!(
            ok_call["preconditions_verified"]["ref_definedness_bounds_satisfied"],
            true
        );
    }

    #[test]
    fn r44_p2_1_closed_intrinsic_grammar_and_strict_cfg_opcodes() {
        // 1. Exact closed LLVM intrinsic grammar: valid intrinsics pass, suffix-mangled fail!
        assert!(is_allowed_pure_llvm_intrinsic("@llvm.assume"));
        assert!(is_allowed_pure_llvm_intrinsic("@llvm.ctpop.i64"));
        assert!(is_allowed_pure_llvm_intrinsic("@llvm.ctpop.v4i64"));
        assert!(is_allowed_pure_llvm_intrinsic("@llvm.vector.reduce.add.v4i64"));
        assert!(is_allowed_pure_llvm_intrinsic("@llvm.scmp.i64.i64"));
        assert!(!is_allowed_pure_llvm_intrinsic("@llvm.ctpop.i64_evil"));
        assert!(!is_allowed_pure_llvm_intrinsic("@llvm.ctpop.i64.evil"));
        assert!(!is_allowed_pure_llvm_intrinsic("@llvm.ctpop."));
        assert!(!is_allowed_pure_llvm_intrinsic("@llvm.assume.evil"));
        assert!(!is_allowed_pure_llvm_intrinsic("@llvm.vector.reduce.evil.v4i64"));
        assert!(!is_allowed_pure_llvm_intrinsic("@llvm.vector.reduce.add.v4i64_evil"));

        // 2. Suffix-mangled intrinsic inside IR MUST return Ok(false)!
        let evil_intrinsic_ir = r#"
define i64 @evil_intr(i64 %x) {
entry:
  %r = call i64 @llvm.ctpop.i64_evil(i64 %x)
  ret i64 %r
}
"#;
        assert!(
            !llvm_ir_function_is_loop_free(evil_intrinsic_ir, "evil_intr").unwrap(),
            "@llvm.ctpop.i64_evil MUST fail closed in CFG checker"
        );

        // 3. Unrecognized bogus opcode inside IR MUST return Ok(false)!
        let bogus_opcode_ir = r#"
define i64 @bogus_op(i64 %x) {
entry:
  %r = secret_magic_loop i64 %x, 1
  ret i64 %r
}
"#;
        assert!(
            !llvm_ir_function_is_loop_free(bogus_opcode_ir, "bogus_op").unwrap(),
            "unrecognized bogus opcode MUST fail closed"
        );

        // 4. Malformed terminators (`ret` without operand, `unreachable extra`) fail closed!
        let bad_ret_ir = "define i64 @bad_ret(i64 %x) {\nentry:\n  ret\n}\n";
        assert!(!llvm_ir_function_is_loop_free(bad_ret_ir, "bad_ret").unwrap());

        let bad_unreach_ir = "define void @bad_u() {\nentry:\n  unreachable bogus\n}\n";
        assert!(!llvm_ir_function_is_loop_free(bad_unreach_ir, "bad_u").unwrap());

        // 5. Valid `ret void` and valid `unreachable` pass!
        let ok_void_ir = "define void @ok_void() {\nentry:\n  ret void\n}\n";
        assert!(llvm_ir_function_is_loop_free(ok_void_ir, "ok_void").unwrap());
    }

    #[test]
    fn r44_p2_2_inline_hash_token_ignores_line_initial_hash_comments() {
        let base_src = r#"
fn add_one(%x: i64) -> i64 {
  %r = i64.add %x, 1
  ret %r
}
"#;
        let commented_src = r#"
# deadbeef comment with hex-like token
  #deadbeef indented comment
fn add_one(%x: i64) -> i64 {
  # cafebabe1234 comment inside body
  %r = i64.add %x, 1
  ret %r
}
"#;
        assert!(
            !contains_inline_hash_callee_token(commented_src),
            "line-initial `#` comments MUST NOT trigger contains_inline_hash_callee_token"
        );
        assert!(
            contains_inline_hash_callee_token("fn f(%x: i64) -> i64 {\n  %r = call #deadbeef(%x)\n  ret %r\n}\n"),
            "real inline call `#deadbeef` MUST still be detected"
        );

        let lowered_base = lower_nssa_src_for_refinement(
            base_src,
            "add_one",
            "base.nssa",
            ".",
            X86_64_TRIPLE,
            "reference",
        )
        .unwrap();
        let lowered_commented = lower_nssa_src_for_refinement(
            commented_src,
            "add_one",
            "commented.nssa",
            ".",
            X86_64_TRIPLE,
            "reference",
        )
        .unwrap();
        assert_eq!(lowered_base.lowering_backend, "ssa_surface");
        assert_eq!(lowered_commented.lowering_backend, "ssa_surface");
        assert_eq!(
            lowered_base.content_hash, lowered_commented.content_hash,
            "adding `# deadbeef comment` to surface-compatible fn MUST preserve exact entry identity"
        );
    }

    #[cfg(unix)]
    #[test]
    fn r44_p2_4_propagate_hash_source_first_rollback_and_confinement_model() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r44_p2_4_prop_rollback").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1111111111111111111111111111111111111111111111111111111111111111";
        let h_new = "2222222222222222222222222222222222222222222222222222222222222222";

        let ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_orig).unwrap();
        set_mode_0600(&ns_path);

        let sub_dir = src_dir.join("z_sub");
        std::fs::create_dir_all(&sub_dir).unwrap();
        let file_a = src_dir.join("a.nssa");
        let file_b = sub_dir.join("b.nssa");
        let orig_a = format!("fn a(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        let orig_b = format!("fn b(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&file_a, &orig_a).unwrap();
        std::fs::write(&file_b, &orig_b).unwrap();
        set_mode_0600(&file_a);
        set_mode_0600(&file_b);

        // 1. Dry-run exposes honest confinement_model + writer_serialization!
        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .unwrap();
        assert_eq!(dry["confinement_model"], PROPAGATE_CONFINEMENT_MODEL);
        assert_eq!(dry["writer_serialization"], PROPAGATE_WRITER_SERIALIZATION);

        // 2. Make `z_sub` read-only (0o555) so `a.nssa` writes FIRST while holding the advisory
        //    manifest lock, then `z_sub/b.nssa` temp-file creation fails -> `a.nssa` MUST roll
        //    back cleanly to `orig_a` and `noble-ns.json` MUST remain untouched!
        std::fs::set_permissions(&sub_dir, std::fs::Permissions::from_mode(0o555)).unwrap();
        let res_fail = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        });
        // Restore permissions immediately so TempDirGuard cleans up cleanly even on assertion failure!
        std::fs::set_permissions(&sub_dir, std::fs::Permissions::from_mode(0o755)).unwrap();

        let err = res_fail.expect_err("read-only source subdir MUST fail apply and roll back");
        assert_eq!(err.code, "E_IO");
        assert_eq!(
            std::fs::read_to_string(&file_a).unwrap(),
            orig_a,
            "a.nssa MUST be rolled back when later source write fails"
        );
        assert_eq!(
            std::fs::read_to_string(&file_b).unwrap(),
            orig_b,
            "z_sub/b.nssa MUST remain untouched on failure"
        );
        assert_eq!(
            std::fs::read_to_string(&ns_path).unwrap(),
            ns_orig,
            "noble-ns.json MUST remain untouched on failure"
        );

        // 3. With writable `z_sub`, `--apply` succeeds and exposes `confinement_model` +
        //    `writer_serialization`!
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .unwrap();
        assert_eq!(ok["applied"], true);
        assert_eq!(ok["confinement_model"], PROPAGATE_CONFINEMENT_MODEL);
        assert_eq!(ok["writer_serialization"], PROPAGATE_WRITER_SERIALIZATION);
        assert!(std::fs::read_to_string(&file_a).unwrap().contains(h_new));
        assert!(std::fs::read_to_string(&file_b).unwrap().contains(h_new));
        assert!(std::fs::read_to_string(&ns_path).unwrap().contains(h_new));
    }

    #[test]
    fn r44_p2_5_unified_proof_mode_isa_disclosure_and_admission() {
        let tmp = TempDirGuard::new("noble_r44_p2_5_isa").unwrap();
        let h_ref = blake3_domain("noble-test-ref/v1", b"r44_p2_5_avx512");
        let h_fast = blake3_domain("noble-test-fast/v1", b"r44_p2_5_avx512");

        // Record carries ONLY `requires_avx512bw = Some(true)` and `ANCHORED_AVX512_SOURCE_CLOSURE`
        // (`requires_avx2_popcnt: None`) — unified `ProofMode::required_isa()` MUST disclose
        // `requires_avx2: true`, `requires_popcnt: true`, `requires_avx2_popcnt: true`, AND
        // `requires_avx512bw: true` consistently across BOTH `resolve-and-check-call` AND `resolve-pinned`!
        let mut rec = sample_native_pcc_record(
            &h_ref,
            &h_fast,
            "scan_avx512_unified",
            ProofScope::default_unbounded(),
            8,
            64,
        );
        rec.requires_avx2_popcnt = None;
        rec.requires_avx512bw = Some(true);
        if let RefinementCallAdmissionContract::NativePccFixedOut {
            semantics_blake3,
            code_blake3: _,
            stmt_blake3: _,
            export_blake3: _,
            certified_impl_entry_hash: _,
            certified_raw_ssa_blake3: _,
            native_max_admissible_len: _,
            required_out_bytes: _,
            required_stack_bytes: _,
            rdi_align_bytes: _,
            rsi_align_bytes: _,
            ref_required_in_bytes: _,
            ref_required_out_bytes: _,
            ref_max_n: _,
            independent_kernel_verified: _,
        } = &mut rec.call_admission_contract
        {
            *semantics_blake3 = ANCHORED_AVX512_SOURCE_CLOSURE
                .unwrap()
                .to_string()
                .into_boxed_str();
        }
        rec.record_blake3 = compute_record_blake3(&rec);

        let store_path = write_sample_store(&tmp.path, vec![rec]);
        let policy = sample_policy_for_store(&store_path);

        let ok = resolve_and_check_call_with_policy(
            &ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: "scan_avx512_unified".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities {
                    has_avx2: true,
                    has_popcnt: true,
                    has_avx512bw: true,
                    xcr0_ymm_enabled: true,
                    xcr0_zmm_enabled: true,
                    xcr0_opmask_enabled: true,
                },
                rdi: 0x1000_0000,
                rsi: 0x2000_0000,
                rdx_len: 128,
                out_bytes: 8,
                required_out_bytes: None,
                rsp: 0x8000_0000,
                stack_bytes: 64,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            },
            &policy,
        )
        .expect("AVX-512 call with all 6 caps must succeed");
        assert_conditional_numeric_preflight_ok(&ok);
        assert_eq!(ok["requires_avx2"], true);
        assert_eq!(ok["requires_popcnt"], true);
        assert_eq!(ok["requires_avx2_popcnt"], true);
        assert_eq!(ok["requires_avx512bw"], true);

        let resolved = run_resolve_pinned_with_policy(
            &ResolvePinnedArgs {
                store_path,
                ref_hash: h_ref,
                pin: Some(h_fast),
                fn_name: Some("scan_avx512_unified".to_string()),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                call_len: Some(128),
            },
            &policy,
        )
        .expect("resolve-pinned must succeed");
        assert_eq!(resolved["requires_avx2"], true);
        assert_eq!(resolved["requires_popcnt"], true);
        assert_eq!(resolved["requires_avx2_popcnt"], true);
        assert_eq!(resolved["requires_avx512bw"], true);
    }

    #[test]
    fn r45_p1_numeric_preflight_rejects_null_pointers_and_never_claims_unconditional_admission() {
        let tmp = TempDirGuard::new("noble_r45_p1_null_and_conditional").unwrap();
        let h_ref = blake3_domain("noble-test-ref/v1", b"r45_p1_ref");
        let h_fast = blake3_domain("noble-test-fast/v1", b"r45_p1_fast");
        let rec = sample_native_pcc_record(
            &h_ref,
            &h_fast,
            "scan_null_check",
            ProofScope::default_unbounded(),
            8,
            64,
        );
        let store_path = write_sample_store(&tmp.path, vec![rec]);
        let policy = sample_policy_for_store(&store_path);

        let make_call = |rdi: u64, rsi: u64, rdx_len: u64, out_bytes: u64, rsp: u64, stack_bytes: u64| {
            ResolveAndCheckCallArgs {
                store_path: store_path.clone(),
                target_hash: h_ref.clone(),
                pin: Some(h_fast.clone()),
                fn_name: "scan_null_check".to_string(),
                target_cpu: "native".to_string(),
                target_triple: X86_64_TRIPLE.to_string(),
                target_caps: TargetCpuCapabilities::default(),
                rdi,
                rsi,
                rdx_len,
                out_bytes,
                required_out_bytes: None,
                rsp,
                stack_bytes,
                expected_stmt_blake3: None,
                expected_store_blake3: None,
            }
        };

        // 1. Astra's exact counterexample: null `rsi == 0` with `out_bytes == 8` MUST fail closed
        //    with `E_CALL_PRECOND_NULL_POINTER`!
        let err_null_rsi = resolve_and_check_call_with_policy(
            &make_call(0x1000_0000, 0, 128, 8, 0x8000_0000, 64),
            &policy,
        )
        .expect_err("rsi == 0 with out_bytes == 8 MUST fail closed with E_CALL_PRECOND_NULL_POINTER");
        assert_eq!(err_null_rsi.code, E_CALL_PRECOND_NULL_POINTER);
        let err_rsi_json = err_null_rsi.to_json();
        assert_eq!(err_rsi_json["admission_status"], "rejected");
        assert_eq!(err_rsi_json["numeric_preflight_ok"], false);
        assert_eq!(err_rsi_json["call_admitted"], false);
        assert_eq!(err_rsi_json["unconditional_call_admitted"], false);

        // 2. Null `rdi == 0` (both `rdx_len > 0` and `rdx_len == 0`) MUST fail closed with
        //    `E_CALL_PRECOND_NULL_POINTER`!
        for rdx_len in [128u64, 0] {
            let err_null_rdi = resolve_and_check_call_with_policy(
                &make_call(0, 0x2000_0000, rdx_len, 8, 0x8000_0000, 64),
                &policy,
            )
            .expect_err("rdi == 0 MUST fail closed with E_CALL_PRECOND_NULL_POINTER");
            assert_eq!(err_null_rdi.code, E_CALL_PRECOND_NULL_POINTER);
            assert_eq!(err_null_rdi.to_json()["call_admitted"], false);
            assert_eq!(err_null_rdi.to_json()["numeric_preflight_ok"], false);
        }

        // 3. Null `rsp == 0`, `stack_lo == 0` (`rsp == stack_bytes`), and `rsp < stack_bytes`
        //    MUST ALL fail closed with `E_CALL_PRECOND_NULL_POINTER`!
        for (rsp, stack_bytes) in [(0u64, 64u64), (64, 64), (32, 64)] {
            let err_null_rsp = resolve_and_check_call_with_policy(
                &make_call(0x1000_0000, 0x2000_0000, 128, 8, rsp, stack_bytes),
                &policy,
            )
            .expect_err("rsp == 0 or rsp <= stack_bytes MUST fail closed with E_CALL_PRECOND_NULL_POINTER");
            assert_eq!(err_null_rsp.code, E_CALL_PRECOND_NULL_POINTER);
            assert_eq!(err_null_rsp.to_json()["call_admitted"], false);
            assert_eq!(err_null_rsp.to_json()["numeric_preflight_ok"], false);
            assert_eq!(err_null_rsp.to_json()["admission_status"], "rejected");
        }

        // 4. Valid non-null call returns honest conditional numeric preflight verdict (NEVER
        //    unconditional `call_admitted: true`!) naming all 4 residual caller obligations.
        let ok = resolve_and_check_call_with_policy(
            &make_call(0x1000_0000, 0x2000_0000, 128, 8, 0x8000_0000, 64),
            &policy,
        )
        .expect("valid non-null call must pass numeric preflight");
        assert_conditional_numeric_preflight_ok(&ok);
        assert_eq!(ok["preconditions_verified"]["non_null_pointers"], true);
        assert_eq!(
            ok["residual_caller_obligations"],
            json!([
                "live_readable_llvm_object(rdi, rdx_len): [rdi, rdi + rdx_len) must point to a live, readable, non-freed allocation for the call duration",
                "live_writable_llvm_object(rsi, out_bytes): [rsi, rsi + out_bytes) must point to a live, writable, non-aliasing allocation for the call duration",
                "live_writable_stack_frame(rsp - stack_bytes, stack_bytes + 8): stack frame must be live, writable, and satisfy System V ABI 16-byte entry alignment",
                "host_cpu_isa_and_xcr0_verified: runtime host CPU hardware must actually support the caller-asserted ISA and XCR0 capabilities",
            ])
        );
    }

    #[test]
    fn r45_p2_1_bare_define_line_and_multi_instruction_physical_line_rejected() {
        // 1. Bare `define` line without header on the same line MUST fail closed (`Err`) rather
        //    than being silently skipped!
        let bare_define_ir = "define\n  i64 @target(i64 %x) {\nentry:\n  ret i64 %x\n}\n";
        assert!(
            extract_llvm_fn_header_and_body(bare_define_ir, "target", "E_BARE_DEFINE").is_err(),
            "bare `define` line MUST fail closed in extract_llvm_fn_header_and_body"
        );
        assert!(
            llvm_ir_function_is_loop_free(bare_define_ir, "target").is_err(),
            "bare `define` line MUST fail closed in llvm_ir_function_is_loop_free"
        );

        let bare_define_with_comment_ir =
            "define ; comment\n  i64 @target(i64 %x) {\nentry:\n  ret i64 %x\n}\n";
        assert!(
            extract_llvm_fn_header_and_body(bare_define_with_comment_ir, "target", "E_BARE_DEFINE")
                .is_err(),
            "bare `define ; comment` line MUST fail closed"
        );

        // 2. Two instructions on one physical line (second `=` SSA assignment OR embedded
        //    terminator / call keyword outside quotes) MUST fail closed (`Ok(false)`)!
        let multi_insn_cases = [
            "define i64 @t(i64 %x) {\nentry:\n  %a = add i64 %x, 1 %b = add i64 %a, 2\n  ret i64 %b\n}\n",
            "define i64 @t(i64 %x) {\nentry:\n  %a = add i64 %x, 1 br label %entry\n  ret i64 %a\n}\n",
            "define i64 @t(ptr %p, i64 %x) {\nentry:\n  store i64 %x, ptr %p ret i64 %x\n}\n",
            "define i64 @t(i64 %x) {\nentry:\n  ret i64 %x br label %entry\n}\n",
            "define i64 @t(i64 %x) {\nentry:\n  %a = add i64 %x, 1 unreachable\n  ret i64 %a\n}\n",
            "define i64 @t(i64 %x) {\nentry:\n  %a = add i64 %x, 1 resume i64 %a\n  ret i64 %a\n}\n",
            "define i64 @t(i64 %x) {\nentry:\n  %a = add i64 %x, 1 invoke void @foo() to label %entry unwind label %entry\n  ret i64 %a\n}\n",
            "define i64 @t(i64 %x) {\nentry:\n  %a = add i64 %x, 1 switch i64 %a, label %entry []\n  ret i64 %a\n}\n",
            "define i64 @t(i64 %x) {\nentry:\n  %a = call i64 @llvm.ctpop.i64(i64 %x) call void @evil()\n  ret i64 %a\n}\n",
            "define i64 @t(i64 %x) {\nentry:\n  switch i64 %x, label %exit [ i64 0, label %exit ] br label %entry\nexit:\n  ret i64 %x\n}\n",
            "define i64 @t(ptr %p) {\nentry:\n  store i64 0, ptr %p store i64 1, ptr %p\n  ret i64 0\n}\n",
            "define i64 @t() {\nentry:\n  fence seq_cst fence seq_cst\n  ret i64 0\n}\n",
        ];
        for ir in multi_insn_cases {
            assert!(
                !llvm_ir_function_is_loop_free(ir, "t").unwrap(),
                "multi-instruction physical line MUST fail closed: {ir}"
            );
        }

        // 3. Control: canonical one-instruction-per-line IR with SSA values/labels named `%ret`,
        //    `%br`, `%store`, `%fence`, quoted `"a=b"`, and single `store`/`fence` lines MUST still pass!
        let valid_ir = r#"
define i64 @t(i64 %ret, i64 %br, ptr %store, i64 %fence) {
entry:
  %"a=b" = add i64 %ret, %br
  store i64 %fence, ptr %store
  fence seq_cst
  br label %ret
ret:
  %out = tail call i64 @llvm.ctpop.i64(i64 %"a=b")
  ret i64 %out
}
"#;
        assert!(
            llvm_ir_function_is_loop_free(valid_ir, "t").unwrap(),
            "canonical single-instruction-per-line IR with %ret/%br/%store/%fence/quoted names must pass"
        );
    }

    #[cfg(unix)]
    #[test]
    fn r45_p2_5_propagate_hash_preserves_0600_file_permissions() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r45_p2_5_perms").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "secret_fn": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_orig).unwrap();
        std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();

        let f = src_dir.join("a_secret.nssa");
        let orig_src = format!(
            "fn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n"
        );
        std::fs::write(&f, &orig_src).unwrap();
        std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o600)).unwrap();
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o600
        );

        let ro_sub = src_dir.join("z_ro_sub");
        std::fs::create_dir_all(&ro_sub).unwrap();
        let f_sub = ro_sub.join("b.nssa");
        std::fs::write(&f_sub, &orig_src).unwrap();
        std::fs::set_permissions(&f_sub, std::fs::Permissions::from_mode(0o600)).unwrap();

        // 1. Rollback path (read-only `z_ro_sub` fails AFTER `a_secret.nssa` is written while
        //    holding the manifest lock) MUST restore BOTH original bytes AND `0o600` mode!
        std::fs::set_permissions(&ro_sub, std::fs::Permissions::from_mode(0o555)).unwrap();
        let err = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect_err("read-only z_ro_sub MUST trigger rollback");
        std::fs::set_permissions(&ro_sub, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(err.code, "E_IO");
        assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o600,
            "rolled-back .nssa file MUST preserve 0o600 permissions"
        );

        // 2. Successful `propagate-hash --apply` MUST preserve `0o600` permissions on BOTH `.nssa`
        //    and `noble-ns.json`!
        let applied = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .unwrap();
        assert_eq!(applied["applied"], true);
        assert!(std::fs::read_to_string(&f).unwrap().contains(h_new));
        assert!(std::fs::read_to_string(&ns_path).unwrap().contains(h_new));
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o600,
            "propagate-hash --apply MUST preserve 0o600 permissions on .nssa file"
        );
        assert_eq!(
            std::fs::symlink_metadata(&ns_path)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o600,
            "propagate-hash --apply MUST preserve 0o600 permissions on noble-ns.json"
        );
    }

    #[cfg(unix)]
    #[test]
    fn r46_p1_1_propagate_hash_refuses_group_or_world_writable_parent_dir() {
        use std::os::unix::fs::PermissionsExt as _;

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        for unsafe_mode in [0o777u32, 0o775u32] {
            let tmp = TempDirGuard::new("noble_r46_p1_1_unsafe_dir").unwrap();
            let dir = tmp.path.join("shared");
            std::fs::create_dir_all(&dir).unwrap();

            let ns_path = dir.join("noble-ns.json");
            let ns_orig = format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            );
            std::fs::write(&ns_path, &ns_orig).unwrap();
            std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();

            let nssa_path = dir.join("caller.nssa");
            let nssa_orig = format!(
                "fn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n"
            );
            std::fs::write(&nssa_path, &nssa_orig).unwrap();
            std::fs::set_permissions(&nssa_path, std::fs::Permissions::from_mode(0o600)).unwrap();

            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(unsafe_mode)).unwrap();

            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: dir.clone(),
                apply: true,
            })
            .expect_err("group/world-writable parent directory MUST fail closed on apply");

            // Restore safe permissions before assertions so TempDirGuard always cleans up cleanly.
            std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(0o700)).unwrap();

            assert_eq!(
                err.code, E_PROPAGATE_UNSAFE_PARENT_DIR,
                "mode {:04o} MUST fail closed with E_PROPAGATE_UNSAFE_PARENT_DIR",
                unsafe_mode
            );
            assert_eq!(
                std::fs::read_to_string(&nssa_path).unwrap(),
                nssa_orig,
                "caller.nssa MUST remain unmodified when parent dir is unsafe"
            );
            assert_eq!(
                std::fs::read_to_string(&ns_path).unwrap(),
                ns_orig,
                "noble-ns.json MUST remain unmodified when parent dir is unsafe"
            );
            assert_eq!(
                std::fs::symlink_metadata(&nssa_path)
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o600,
                "caller.nssa permissions MUST remain unmodified"
            );
            assert_eq!(
                std::fs::symlink_metadata(&ns_path)
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o600,
                "noble-ns.json permissions MUST remain unmodified"
            );
        }

        // Also verify direct `write_regular_file_atomic_no_symlink` (used on rollback as well as
        // apply) refuses a `0o775` / `0o777` parent directory AND a non-sticky `0o777` ancestor!
        let tmp = TempDirGuard::new("noble_r46_p1_1_ancestor").unwrap();
        let outer = tmp.path.join("outer_writable");
        let inner = outer.join("inner_private");
        std::fs::create_dir_all(&inner).unwrap();
        let f = inner.join("a.nssa");
        std::fs::write(&f, "orig\n").unwrap();
        set_mode_0600(&f);
        std::fs::set_permissions(&inner, std::fs::Permissions::from_mode(0o700)).unwrap();
        std::fs::set_permissions(&outer, std::fs::Permissions::from_mode(0o777)).unwrap();

        let err_anc =
            write_regular_file_atomic_no_symlink(&f, Some(&inner), b"new\n", None, None, Some(0o600), None)
                .unwrap_err();
        std::fs::set_permissions(&outer, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert_eq!(err_anc.code, E_PROPAGATE_UNSAFE_PARENT_DIR);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), "orig\n");
    }

    #[test]
    fn r46_p2_2_native_binding_rejects_contradictory_isa_disclosure() {
        let tmp = TempDirGuard::new("noble_r46_p2_2_isa").unwrap();
        let ssa_src = r#"
fn scan_sigil_u8(buf.u8 %input, buf %out_stats, %n: i64) -> i64 {
  %sum = iterate %n (%i, %acc = 0) {
    %b = buf.load.u8 %input, %i
    %is_bulk = i64.eq %b, 36
    %next = i64.add %acc, %is_bulk
    yield %next
  }
  buf.store %out_stats, 0, %sum
  ret %sum
}
"#;
        let code_64_stack: &[u8] = &[
            0x53, 0x48, 0x83, 0xec, 0x38, 0x48, 0x83, 0xc4, 0x38, 0x5b, 0xc3,
        ];

        // 1. Avx2Unbounded: consistent receipt succeeds; `requires_avx2_popcnt: false` fails closed
        //    with `E_PCC_REPORT_ISA_MISMATCH`!
        let avx2_receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_64_stack,
            ProofMode::Avx2Unbounded,
            true,
        );
        let avx2_manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "avx2_manifest",
            vec![mem_manifest_entry_from_receipt(&avx2_receipt, ssa_src)],
        );
        let ok_avx2 = NativePccContractBinding::from_verified_mem_receipt(
            &avx2_receipt,
            ssa_src,
            &avx2_manifest,
        )
        .expect("consistent Avx2Unbounded receipt must succeed");
        assert!(ok_avx2.requires_avx2_popcnt());
        assert!(!ok_avx2.requires_avx512bw());

        let mut bad_avx2 = avx2_receipt.clone();
        bad_avx2.requires_avx2_popcnt = false;
        let err_avx2 = NativePccContractBinding::from_verified_mem_receipt(
            &bad_avx2,
            ssa_src,
            &avx2_manifest,
        )
        .expect_err("Avx2Unbounded with requires_avx2_popcnt=false MUST fail closed");
        assert_eq!(err_avx2.code, "E_PCC_REPORT_ISA_MISMATCH");

        // 2. Avx512Unbounded: consistent receipt succeeds; either `requires_avx2_popcnt: false` OR
        //    `requires_avx512bw: false` fails closed with `E_PCC_REPORT_ISA_MISMATCH`!
        let avx512_receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_64_stack,
            ProofMode::Avx512Unbounded,
            true,
        );
        let avx512_manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "avx512_manifest",
            vec![mem_manifest_entry_from_receipt(&avx512_receipt, ssa_src)],
        );
        let ok_avx512 = NativePccContractBinding::from_verified_mem_receipt(
            &avx512_receipt,
            ssa_src,
            &avx512_manifest,
        )
        .expect("consistent Avx512Unbounded receipt must succeed");
        assert!(ok_avx512.requires_avx2_popcnt());
        assert!(ok_avx512.requires_avx512bw());

        let mut bad_avx512_a = avx512_receipt.clone();
        bad_avx512_a.requires_avx2_popcnt = false;
        let err_avx512_a = NativePccContractBinding::from_verified_mem_receipt(
            &bad_avx512_a,
            ssa_src,
            &avx512_manifest,
        )
        .expect_err("Avx512Unbounded with requires_avx2_popcnt=false MUST fail closed");
        assert_eq!(err_avx512_a.code, "E_PCC_REPORT_ISA_MISMATCH");

        let mut bad_avx512_b = avx512_receipt.clone();
        bad_avx512_b.requires_avx512bw = false;
        let err_avx512_b = NativePccContractBinding::from_verified_mem_receipt(
            &bad_avx512_b,
            ssa_src,
            &avx512_manifest,
        )
        .expect_err("Avx512Unbounded with requires_avx512bw=false MUST fail closed");
        assert_eq!(err_avx512_b.code, "E_PCC_REPORT_ISA_MISMATCH");

        // 3. Unbounded (scalar): falsely claiming `requires_avx2_popcnt: true` also fails closed!
        let scalar_receipt = build_verified_mem_receipt_for_test(
            ssa_src,
            "scan_sigil_u8",
            code_64_stack,
            ProofMode::Unbounded,
            true,
        );
        let scalar_manifest = build_pinned_mem_manifest_for_test(
            &tmp.path,
            "scalar_manifest",
            vec![mem_manifest_entry_from_receipt(&scalar_receipt, ssa_src)],
        );
        let mut bad_scalar = scalar_receipt;
        bad_scalar.requires_avx2_popcnt = true;
        let err_scalar = NativePccContractBinding::from_verified_mem_receipt(
            &bad_scalar,
            ssa_src,
            &scalar_manifest,
        )
        .expect_err("Unbounded scalar receipt with requires_avx2_popcnt=true MUST fail closed");
        assert_eq!(err_scalar.code, "E_PCC_REPORT_ISA_MISMATCH");
    }

    #[test]
    fn r46_p2_3_propagate_hash_never_rewrites_quoted_nominal_salt_or_comments() {
        let tmp = TempDirGuard::new("noble_r46_p2_3_quotes").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "target_fn": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        let salt_line = format!(
            "type Tag = \" call #{h_old} |> #{h_old} slice.map #{h_old} \\\" call #{h_old} \\\" \" i64"
        );
        let slash_comment_line = format!("// call #{h_old} |> #{h_old}");
        let hash_comment_line = format!("  # call #{h_old} |> #{h_old}");
        let call_line_before = format!("  %r = call #{h_old}(%x) // call #{h_old}");
        let call_line_after = format!("  %r = call #{h_new}(%x) // call #{h_old}");

        let orig_src = format!(
            "{salt_line}\n{slash_comment_line}\n{hash_comment_line}\nfn caller(%x: i64) -> i64 {{\n{call_line_before}\n  ret %r\n}}\n"
        );
        let expected_src = format!(
            "{salt_line}\n{slash_comment_line}\n{hash_comment_line}\nfn caller(%x: i64) -> i64 {{\n{call_line_after}\n  ret %r\n}}\n"
        );

        let f = src_dir.join("nominal.nssa");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("propagate-hash dry-run must succeed");
        assert_eq!(dry["applied"], false);
        assert_eq!(
            dry["site_replacements_count"], 1,
            "ONLY the single real unquoted call site MUST be rewritten"
        );
        assert_eq!(
            dry["file_diffs"][0]["modified_lines"][0]["new_line"],
            call_line_after
        );
        assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);

        #[cfg(unix)]
        {
            let res = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect("propagate-hash --apply must succeed");

            assert_eq!(res["applied"], true);
            assert_eq!(
                res["site_replacements_count"], 1,
                "ONLY the single real unquoted call site MUST be rewritten"
            );
            assert_eq!(
                std::fs::read_to_string(&f).unwrap(),
                expected_src,
                "quoted nominal type salt and // / # comments MUST be preserved byte-for-byte"
            );
        }
        #[cfg(not(unix))]
        {
            let _ = expected_src;
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[cfg(unix)]
    #[test]
    fn r47_p1_1_propagate_hash_binds_ns_once_and_rejects_dest_identity_change() {
        use std::os::unix::fs::{symlink, MetadataExt as _, PermissionsExt as _};

        let tmp = TempDirGuard::new("noble_r47_p1_1_bind").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let real_ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&real_ns_path, &ns_orig).unwrap();
        std::fs::set_permissions(&real_ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();

        let src_file = src_dir.join("a.nssa");
        let orig_src =
            format!("fn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&src_file, &orig_src).unwrap();
        std::fs::set_permissions(&src_file, std::fs::Permissions::from_mode(0o600)).unwrap();

        let my_uid = current_propagate_effective_uid().unwrap();

        // 1. `open_bound_regular_file_no_symlink` binds canonical parent, basename, `(dev, ino)`,
        //    and reads bytes from the single `O_NOFOLLOW` descriptor; symlink target fails closed!
        let bound = open_bound_regular_file_no_symlink(&src_file, Some(&src_dir), Some(my_uid))
            .expect("binding regular in-tree file must succeed");
        assert_eq!(bound.bound_path, bound.parent_canon.join(&bound.file_name));
        assert_eq!(bound.bytes, orig_src.as_bytes());
        assert_eq!(bound.uid, my_uid);

        let sym_file = src_dir.join("sym.nssa");
        symlink(&src_file, &sym_file).unwrap();
        let err_sym = open_bound_regular_file_no_symlink(&sym_file, Some(&src_dir), Some(my_uid))
            .expect_err("symlinked file MUST fail closed with E_PROPAGATE_SYMLINK_FORBIDDEN");
        assert_eq!(err_sym.code, E_PROPAGATE_SYMLINK_FORBIDDEN);
        std::fs::remove_file(&sym_file).unwrap();

        // 2. Swapping destination inode before atomic replacement MUST fail closed with
        //    `E_PROPAGATE_DEST_IDENTITY_CHANGED` without modifying the swapped file!
        let swap_tmp = src_dir.join("a_swapped.tmp");
        std::fs::write(&swap_tmp, "swapped-content\n").unwrap();
        std::fs::set_permissions(&swap_tmp, std::fs::Permissions::from_mode(0o600)).unwrap();
        std::fs::rename(&swap_tmp, &src_file).unwrap();
        let new_meta = std::fs::symlink_metadata(&src_file).unwrap();
        assert_ne!((new_meta.dev(), new_meta.ino()), (bound.dev, bound.ino));

        let err_id = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            b"should-not-overwrite\n",
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes)),
        )
        .expect_err("swapped destination inode MUST fail closed");
        assert_eq!(err_id.code, E_PROPAGATE_DEST_IDENTITY_CHANGED);
        assert_eq!(
            std::fs::read_to_string(&src_file).unwrap(),
            "swapped-content\n",
            "swapped destination file MUST remain untouched"
        );

        // Restore `src_file` and verify symlinked parent to `--ns` binds once to canonical
        // workspace `src_dir` and updates cleanly!
        std::fs::write(&src_file, &orig_src).unwrap();
        std::fs::set_permissions(&src_file, std::fs::Permissions::from_mode(0o600)).unwrap();
        let sym_ns_dir = tmp.path.join("link_ns");
        symlink(&src_dir, &sym_ns_dir).unwrap();
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: sym_ns_dir.join("noble-ns.json"),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect("bound namespace parent MUST succeed");
        assert_eq!(ok["applied"], true);
        assert!(std::fs::read_to_string(&real_ns_path)
            .unwrap()
            .contains(h_new));
    }

    #[cfg(unix)]
    #[test]
    fn r47_p1_2_propagate_hash_rejects_group_exclusive_0640_and_setgid_dir() {
        use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        // 1. Unit check of `verify_regular_file_mode_and_owner_safe`:
        let p = Path::new("/tmp/check.nssa");
        // Rejects mismatched owner UID and special bits (`0o7000`) with
        // `E_PROPAGATE_GROUP_ACCESS_WIDENING`.
        for (uid, mode, exp_uid) in [
            (1001, 0o600, 1000),
            (1000, 0o4600, 1000),
            (1000, 0o2644, 1000),
            (1000, 0o1644, 1000),
        ] {
            let err = verify_regular_file_mode_and_owner_safe(p, uid, mode, exp_uid)
                .expect_err("unsafe owner/special mode MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_GROUP_ACCESS_WIDENING);
        }
        // R47-P1-1: Rejects ALL non-owner-accessible modes (`(mode & 0o077) != 0`, including
        // `0o644`, `0o640`, `0o664`, `0o666`, `0o646`, `0o750`, `0o755`, `0o604`) with
        // `E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN`!
        for mode in [0o644u32, 0o640, 0o664, 0o666, 0o646, 0o750, 0o755, 0o604] {
            let err = verify_regular_file_mode_and_owner_safe(p, 1000, mode, 1000)
                .expect_err("non-owner-accessible mode MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN);
        }
        // Allows strictly owner-only modes (`0o600`, `0o400`, `0o700`).
        for mode in [0o600u32, 0o400, 0o700] {
            verify_regular_file_mode_and_owner_safe(p, 1000, mode, 1000).unwrap();
        }

        // 2. Both `0o640` AND `0o644` `.nssa` / `noble-ns.json` files MUST fail closed with
        //    `E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN` in preflight BEFORE modifying ANY file!
        let tmp = TempDirGuard::new("noble_r47_p1_2_0640").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_orig).unwrap();
        std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();

        let f_ok = src_dir.join("a_owner_only.nssa");
        let f_bad = src_dir.join("b_non_owner.nssa");
        let orig_a = format!("fn a(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        let orig_b = format!("fn b(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f_ok, &orig_a).unwrap();
        std::fs::write(&f_bad, &orig_b).unwrap();
        std::fs::set_permissions(&f_ok, std::fs::Permissions::from_mode(0o600)).unwrap();

        for bad_mode in [0o640u32, 0o644] {
            std::fs::set_permissions(&f_bad, std::fs::Permissions::from_mode(bad_mode)).unwrap();
            let err_bad = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("non-owner .nssa file MUST fail closed before touching any file");
            assert_eq!(err_bad.code, E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN);
            assert_eq!(std::fs::read_to_string(&f_ok).unwrap(), orig_a);
            assert_eq!(std::fs::read_to_string(&f_bad).unwrap(), orig_b);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_orig);
        }

        // Also test `0o640` and `0o644` on `noble-ns.json` itself!
        std::fs::set_permissions(&f_bad, std::fs::Permissions::from_mode(0o600)).unwrap();
        for bad_mode in [0o640u32, 0o644] {
            std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(bad_mode)).unwrap();
            let err_ns = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("non-owner noble-ns.json MUST fail closed before touching any .nssa file");
            assert_eq!(err_ns.code, E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN);
            assert_eq!(std::fs::read_to_string(&f_ok).unwrap(), orig_a);
            assert_eq!(std::fs::read_to_string(&f_bad).unwrap(), orig_b);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_orig);
        }

        // 3. A `0o2755` (setgid) parent directory MUST fail closed BEFORE touching any file!
        std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o600)).unwrap();
        std::fs::set_permissions(&src_dir, std::fs::Permissions::from_mode(0o2755)).unwrap();
        let dir_mode = std::fs::symlink_metadata(&src_dir).unwrap().mode() & 0o7777;
        assert_eq!(
            dir_mode, 0o2755,
            "test precondition: setgid bit 0o2000 must be set on src_dir"
        );
        let err_setgid = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect_err("2755 setgid parent dir MUST fail closed");
        std::fs::set_permissions(&src_dir, std::fs::Permissions::from_mode(0o755)).unwrap();
        assert_eq!(err_setgid.code, E_PROPAGATE_UNSAFE_PARENT_DIR);
        assert_eq!(std::fs::read_to_string(&f_ok).unwrap(), orig_a);
        assert_eq!(std::fs::read_to_string(&f_bad).unwrap(), orig_b);
        assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_orig);

        // 4. Strictly owner-only (`0o600` and `0o400`) regular files in an owner-only `0o755`/`0o700`
        //    directory MUST succeed and preserve their exact modes!
        std::fs::set_permissions(&f_bad, std::fs::Permissions::from_mode(0o400)).unwrap();
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect("0o600 and 0o400 owner-only files in safe dirs MUST succeed");
        assert_eq!(ok["applied"], true);
        assert_eq!(
            std::fs::symlink_metadata(&f_ok)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o600
        );
        assert_eq!(
            std::fs::symlink_metadata(&f_bad)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o400
        );
        assert_eq!(
            std::fs::symlink_metadata(&ns_path)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o600
        );
    }

    #[cfg(unix)]
    #[test]
    fn r47_p2_1_propagate_hash_surfaces_rollback_status_and_failures() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r47_p2_1_rollback").unwrap();
        let src_dir = tmp.path.join("src");
        let ro_sub = src_dir.join("z_ro_sub");
        std::fs::create_dir_all(&ro_sub).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        let f = src_dir.join("a.nssa");
        let f_sub = ro_sub.join("b.nssa");
        let orig = format!("fn a(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &orig).unwrap();
        std::fs::write(&f_sub, &orig).unwrap();
        set_mode_0600(&f);
        set_mode_0600(&f_sub);

        // 1. Clean rollback (triggered when `z_ro_sub` is `0o555` AFTER `a.nssa` is written while
        //    holding the advisory manifest lock) surfaces `rollback_attempted: true`,
        //    `rollback_succeeded: true`, `rollback_errors: []` in structured error details.
        std::fs::set_permissions(&ro_sub, std::fs::Permissions::from_mode(0o555)).unwrap();
        let err_ok_rb = run_propagate_hash(&PropagateHashArgs {
            ns_path,
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect_err("read-only z_ro_sub MUST trigger rollback");
        std::fs::set_permissions(&ro_sub, std::fs::Permissions::from_mode(0o755)).unwrap();
        let details = err_ok_rb
            .details
            .as_ref()
            .expect("rollback error MUST attach structured details");
        assert_eq!(details["rollback_attempted"], true);
        assert_eq!(details["rollback_succeeded"], true);
        assert_eq!(details["rollback_errors"], json!([]));

        // 2. Failed rollback (e.g. destination inode swapped or parent became read-only) MUST
        //    NEVER be silently discarded: surfaces `rollback_succeeded: false`, non-empty
        //    `rollback_errors`, and explicit `"ROLLBACK FAILED"` summary in `err.message`!
        let my_uid = current_propagate_effective_uid().unwrap();
        let bound = open_bound_regular_file_no_symlink(&f, Some(&src_dir), Some(my_uid)).unwrap();
        let orig_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes);
        let updated_bytes = b"updated\n";
        let updated_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, updated_bytes);
        let outcome = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            updated_bytes,
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&orig_digest),
        )
        .unwrap();

        // Swap the inode so rollback fails closed with `E_PROPAGATE_DEST_IDENTITY_CHANGED`!
        let swapped = src_dir.join("swap.tmp");
        std::fs::write(&swapped, "external-write\n").unwrap();
        set_mode_0600(&swapped);
        std::fs::rename(&swapped, &f).unwrap();

        let written = vec![WrittenSourceRollback {
            bound: &bound,
            orig_bytes: orig.as_bytes(),
            orig_perms: outcome.orig_perms,
            new_identity: outcome.new_identity,
            expected_mode: bound.mode & 0o7777,
            written_dest_blake3: &updated_digest,
        }];
        let err_failed_rb = rollback_written_sources(
            &written,
            &src_dir,
            RefinementError::new("E_IO", "simulated manifest publish failure"),
        );
        assert!(
            err_failed_rb.message.contains("ROLLBACK FAILED"),
            "failed rollback MUST summarize failure in error message: {}",
            err_failed_rb.message
        );
        let rb_details = err_failed_rb.details.as_ref().unwrap();
        assert_eq!(rb_details["rollback_attempted"], true);
        assert_eq!(rb_details["rollback_succeeded"], false);
        let rb_errs = rb_details["rollback_errors"].as_array().unwrap();
        assert_eq!(rb_errs.len(), 1);
        assert!(
            rb_errs[0]
                .as_str()
                .unwrap()
                .contains(E_PROPAGATE_DEST_IDENTITY_CHANGED),
            "rollback_errors MUST surface the exact rollback error code: {:?}",
            rb_errs
        );
    }

    #[test]
    fn r47_p2_2_inline_hash_comment_after_call_is_never_rewritten() {
        let tmp = TempDirGuard::new("noble_r47_p2_2_inline_hash").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "target_fn": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        // Astra's exact example (`fn call # note: call #<old_hash>`) plus additional non-hex
        // inline `#` comment forms (`#note:`, `#deadbeef_foo`, `#dead!`, `|> # note:`,
        // `slice.map # note:`) alongside ONE real `call #<old_hash>(%x)`!
        let line_astra = format!("fn call # note: call #{h_old}");
        let line_nonhex = format!("  %a = call #note: call #{h_old}(%x)");
        let line_underscore = format!("  %b = call #deadbeef_note: call #{h_old}(%x)");
        let line_punct = format!("  %c = call #dead! call #{h_old}(%x)");
        let line_pipe_comment = format!("  %d = %x |> # note: |> #{h_old}");
        let line_map_comment = format!("  %e = slice.map # note: slice.map #{h_old}");
        let line_real_before = format!("  %r = call #{h_old}(%x) # trailing call #{h_old}");
        let line_real_after = format!("  %r = call #{h_new}(%x) # trailing call #{h_old}");

        let orig_src = format!(
            "{line_astra}\n{line_nonhex}\n{line_underscore}\n{line_punct}\n{line_pipe_comment}\n{line_map_comment}\n{line_real_before}\n  ret %r\n}}\n"
        );
        let expected_src = format!(
            "{line_astra}\n{line_nonhex}\n{line_underscore}\n{line_punct}\n{line_pipe_comment}\n{line_map_comment}\n{line_real_after}\n  ret %r\n}}\n"
        );

        let f = src_dir.join("inline_hash.nssa");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("propagate-hash dry-run must succeed");
        assert_eq!(dry["applied"], false);
        assert_eq!(
            dry["site_replacements_count"], 1,
            "ONLY the single real unquoted call site MUST be rewritten"
        );
        assert_eq!(
            dry["file_diffs"][0]["modified_lines"][0]["new_line"],
            line_real_after
        );
        assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);

        #[cfg(unix)]
        {
            let res = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect("propagate-hash --apply must succeed");

            assert_eq!(res["applied"], true);
            assert_eq!(
                res["site_replacements_count"], 1,
                "ONLY the single real unquoted call site MUST be rewritten"
            );
            assert_eq!(
                std::fs::read_to_string(&f).unwrap(),
                expected_src,
                "inline `# note: call #<old_hash>` and all non-hex `#` comments MUST be preserved verbatim"
            );
        }
        #[cfg(not(unix))]
        {
            let _ = expected_src;
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[cfg(unix)]
    #[test]
    fn r47_p2_3_dry_run_confines_source_reads_and_rejects_unsafe_parent_or_symlink() {
        use std::os::unix::fs::{symlink, PermissionsExt as _};

        let tmp = TempDirGuard::new("noble_r47_p2_3_dry_run").unwrap();
        let src_dir = tmp.path.join("src");
        let sub_dir = src_dir.join("unsafe_sub");
        std::fs::create_dir_all(&sub_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = tmp.path.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();

        let nested_file = sub_dir.join("nested.nssa");
        let orig = format!("fn f(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&nested_file, &orig).unwrap();

        // 1. Dry-run MUST reject a group/world-writable or setgid source subdirectory!
        for unsafe_mode in [0o775u32, 0o777u32, 0o2755u32] {
            std::fs::set_permissions(&sub_dir, std::fs::Permissions::from_mode(unsafe_mode))
                .unwrap();
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: false,
            })
            .expect_err("dry-run MUST fail closed on unsafe source subdirectory");
            std::fs::set_permissions(&sub_dir, std::fs::Permissions::from_mode(0o755)).unwrap();
            assert_eq!(
                err.code, E_PROPAGATE_UNSAFE_PARENT_DIR,
                "dry-run mode {:04o} MUST return E_PROPAGATE_UNSAFE_PARENT_DIR",
                unsafe_mode
            );
        }

        // 2. Dry-run MUST reject a symlinked `--ns` manifest!
        let sym_ns = tmp.path.join("sym-ns.json");
        symlink(&ns_path, &sym_ns).unwrap();
        let err_sym_ns = run_propagate_hash(&PropagateHashArgs {
            ns_path: sym_ns,
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect_err("dry-run MUST reject symlinked --ns");
        assert_eq!(err_sym_ns.code, E_PROPAGATE_SYMLINK_FORBIDDEN);

        // 3. Direct `open_bound_regular_file_no_symlink` rejects symlinked subdirectory beneath root!
        let my_uid = current_propagate_effective_uid().unwrap();
        let sym_sub = src_dir.join("sym_sub");
        symlink(&sub_dir, &sym_sub).unwrap();
        let err_sym_sub = open_bound_regular_file_no_symlink(
            &sym_sub.join("nested.nssa"),
            Some(&src_dir),
            Some(my_uid),
        )
        .expect_err("file reached through symlinked subdirectory under root MUST fail closed");
        assert_eq!(err_sym_sub.code, E_PROPAGATE_SYMLINK_FORBIDDEN);
    }

    #[cfg(unix)]
    #[test]
    fn r48_p1_1_propagate_hash_rejects_non_owner_0644_and_0640_modes() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r48_p1_1_owner_only").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        let ns_orig = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_orig).unwrap();

        let f_src = src_dir.join("caller.nssa");
        let orig_src = format!("fn caller(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f_src, &orig_src).unwrap();

        // 1. `--dry-run` STILL succeeds on normal `0o644` files (no file replacement!).
        std::fs::set_permissions(&ns_path, std::fs::Permissions::from_mode(0o644)).unwrap();
        std::fs::set_permissions(&f_src, std::fs::Permissions::from_mode(0o644)).unwrap();
        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("dry-run on 0o644 repo files must succeed");
        assert_eq!(dry["applied"], false);
        assert_eq!(dry["site_replacements_count"], 1);

        // 2. `--apply` MUST fail closed with `E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN` on BOTH
        //    `0o644` AND `0o640` (and `0o664`, `0o755`) before touching ANY file!
        set_mode_0600(&ns_path);
        for forbidden_mode in [0o644u32, 0o640, 0o664, 0o755] {
            std::fs::set_permissions(&f_src, std::fs::Permissions::from_mode(forbidden_mode))
                .unwrap();
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("non-owner target mode MUST fail closed on apply");
            assert_eq!(
                err.code, E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN,
                "mode {:04o} MUST return E_PROPAGATE_NON_OWNER_MODE_FORBIDDEN",
                forbidden_mode
            );
            assert_eq!(std::fs::read_to_string(&f_src).unwrap(), orig_src);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_orig);
        }

        // 3. Restricting to `0o600` succeeds and stays `0o600`!
        set_mode_0600(&f_src);
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect("0o600 owner-only targets MUST succeed on apply");
        assert_eq!(ok["applied"], true);
        assert_eq!(
            std::fs::symlink_metadata(&f_src).unwrap().permissions().mode() & 0o777,
            0o600
        );
        assert_eq!(
            std::fs::symlink_metadata(&ns_path).unwrap().permissions().mode() & 0o777,
            0o600
        );
    }

    #[cfg(unix)]
    #[test]
    fn r48_p1_2_propagate_hash_rejects_destination_permission_drift() {
        use std::os::unix::fs::PermissionsExt as _;

        let tmp = TempDirGuard::new("noble_r48_p1_2_perm_drift").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let f = src_dir.join("a.nssa");
        let orig = "fn a(%x: i64) -> i64 { ret %x }\n";
        std::fs::write(&f, orig).unwrap();
        set_mode_0600(&f);

        let my_uid = current_propagate_effective_uid().unwrap();
        let bound = open_bound_regular_file_no_symlink(&f, Some(&src_dir), Some(my_uid)).unwrap();
        let orig_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes);

        // 1. Tighten destination inode from `0o600` to `0o400` between bind and apply ->
        //    MUST fail closed with `E_PROPAGATE_DEST_PERMS_CHANGED` leaving `0o400` file untouched!
        std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o400)).unwrap();
        let err_drift = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            b"overwritten\n",
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&orig_digest),
        )
        .expect_err("destination mode drift 0o600 -> 0o400 MUST fail closed");
        assert_eq!(err_drift.code, E_PROPAGATE_DEST_PERMS_CHANGED);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), orig);
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o400,
            "tightened 0o400 permissions MUST remain untouched"
        );

        // 2. Rollback permission drift: apply succeeds at `0o600`, then destination is tightened
        //    to `0o400` before rollback -> rollback MUST fail closed with
        //    `E_PROPAGATE_DEST_PERMS_CHANGED` instead of widening back to `0o600`!
        set_mode_0600(&f);
        let new_bytes = b"updated-apply\n";
        let new_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, new_bytes);
        let outcome = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            new_bytes,
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&orig_digest),
        )
        .expect("matching 0o600 apply must succeed");

        std::fs::set_permissions(&f, std::fs::Permissions::from_mode(0o400)).unwrap();
        let written = vec![WrittenSourceRollback {
            bound: &bound,
            orig_bytes: orig.as_bytes(),
            orig_perms: outcome.orig_perms,
            new_identity: outcome.new_identity,
            expected_mode: bound.mode & 0o7777,
            written_dest_blake3: &new_digest,
        }];
        let rb_err = rollback_written_sources(
            &written,
            &src_dir,
            RefinementError::new("E_IO", "simulated failure"),
        );
        let details = rb_err.details.as_ref().unwrap();
        assert_eq!(details["rollback_succeeded"], false);
        let rb_errs = details["rollback_errors"].as_array().unwrap();
        assert!(
            rb_errs[0]
                .as_str()
                .unwrap()
                .contains(E_PROPAGATE_DEST_PERMS_CHANGED),
            "rollback MUST fail closed on permission drift: {:?}",
            rb_errs
        );
        assert_eq!(
            std::fs::symlink_metadata(&f).unwrap().permissions().mode() & 0o777,
            0o400
        );
        assert_eq!(std::fs::read(&f).unwrap(), new_bytes);
    }

    #[cfg(unix)]
    #[test]
    fn r48_p2_1_propagate_hash_advisory_lock_content_digest_and_serialization_disclosure() {
        let tmp = TempDirGuard::new("noble_r48_p2_1_lock_digest").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        let f = src_dir.join("a.nssa");
        let orig = format!("fn a(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &orig).unwrap();
        set_mode_0600(&f);

        // 1. In-place edit (SAME inode `(dev, ino)` AND SAME `0o600` mode!) between bind and
        //    staging MUST fail closed with `E_PROPAGATE_DEST_CONTENT_CHANGED`!
        let my_uid = current_propagate_effective_uid().unwrap();
        let bound = open_bound_regular_file_no_symlink(&f, Some(&src_dir), Some(my_uid)).unwrap();
        let orig_digest = blake3_domain(PROPAGATE_DEST_BYTES_DOMAIN, &bound.bytes);

        // Truncate/overwrite IN PLACE (preserves dev/ino and mode!).
        let edited_in_place = "fn a(%x: i64) -> i64 { /* concurrent edit */ ret %x }\n";
        std::fs::write(&f, edited_in_place).unwrap();
        let err_content = write_regular_file_atomic_no_symlink(
            &bound.bound_path,
            Some(&src_dir),
            b"stale-plan-output\n",
            Some(&bound.perms),
            Some((bound.dev, bound.ino)),
            Some(bound.mode & 0o7777),
            Some(&orig_digest),
        )
        .expect_err("in-place content edit MUST fail closed with E_PROPAGATE_DEST_CONTENT_CHANGED");
        assert_eq!(err_content.code, E_PROPAGATE_DEST_CONTENT_CHANGED);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), edited_in_place);

        // Restore `f` and verify cooperating writers serialize via canonical workspace lock and
        // disclose `writer_serialization` honestly in the receipt JSON!
        std::fs::write(&f, &orig).unwrap();
        let lock = acquire_propagate_workspace_lock(&src_dir, 5, Duration::from_millis(10))
            .expect("acquiring workspace lock in test");
        let ns_clone = ns_path.clone();
        let dir_clone = src_dir.clone();
        let handle = std::thread::spawn(move || {
            run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_clone,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: dir_clone,
                apply: true,
            })
        });
        // Hold the lock briefly so `run_propagate_hash` observes contention, then release!
        std::thread::sleep(Duration::from_millis(80));
        drop(lock);
        let res = handle
            .join()
            .expect("worker thread must not panic")
            .expect("apply must succeed once manifest lock is released");
        assert_eq!(res["applied"], true);
        assert_eq!(res["writer_serialization"], PROPAGATE_WRITER_SERIALIZATION);
    }

    #[cfg(unix)]
    #[test]
    fn r48_p2_2_nofollow_none_fails_closed() {
        let err = unix_o_nofollow_from_opt(None)
            .expect_err("missing O_NOFOLLOW constant MUST fail closed");
        assert_eq!(err.code, E_PROPAGATE_NOFOLLOW_UNSUPPORTED);
        match UNIX_O_NOFOLLOW {
            Some(expected_flag) => {
                let flag = unix_o_nofollow_required()
                    .expect("supported Unix target must provide non-zero O_NOFOLLOW");
                assert_eq!(flag, expected_flag);
                assert_ne!(flag, 0);
            }
            None => {
                let err = unix_o_nofollow_required()
                    .expect_err("unsupported Unix target without O_NOFOLLOW MUST fail closed");
                assert_eq!(err.code, E_PROPAGATE_NOFOLLOW_UNSUPPORTED);
            }
        }
    }

    #[test]
    fn r48_p2_4_overlong_65_hex_token_is_not_rewritten() {
        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";
        let h_overlong = format!("{h_old}a"); // 65 hex chars — invalid hash token!
        assert_eq!(h_overlong.len(), 65);
        let h_short7 = &h_old[..7]; // 7 hex chars — below 8-char minimum!

        let src = format!(
            "fn caller(%x: i64) -> i64 {{\n\
  %bad1 = call #{h_overlong}(%x)\n\
  %bad2 = %x |> #{h_overlong}\n\
  %bad3 = slice.map #{h_overlong}(%x)\n\
  %bad4 = call #{h_short7}(%x)\n\
  %ok1 = call #{h_old}(%x)\n\
  %ok2 = %ok1 |> #{h_old}\n\
  ret %ok2\n\
}}\n"
        );
        let (rewritten, diffs, mod_lines) =
            rewrite_nssa_source(&src, h_old, h_new).expect("exact 64-hex rewrite must succeed");
        assert_eq!(diffs.len(), 2, "ONLY exact 64-hex sites may be rewritten");
        assert_eq!(mod_lines.len(), 2);
        assert!(rewritten.contains(&format!("call #{h_overlong}(%x)")));
        assert!(rewritten.contains(&format!("|> #{h_overlong}")));
        assert!(rewritten.contains(&format!("slice.map #{h_overlong}(%x)")));
        assert!(rewritten.contains(&format!("call #{h_short7}(%x)")));
        assert!(rewritten.contains(&format!("call #{h_new}(%x)")));
        assert!(rewritten.contains(&format!("|> #{h_new}")));
    }

    #[cfg(unix)]
    #[test]
    fn r48_p2_5_rejects_ambiguous_backslash_and_non_utf8_paths() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt as _;

        let tmp = TempDirGuard::new("noble_r48_p2_5_ambiguous_path").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        // 1. Literal backslash inside a Unix filename (`foo\bar.nssa`) MUST fail closed with
        //    `E_PROPAGATE_AMBIGUOUS_PATH` so it can NEVER collide with `foo/bar.nssa`!
        let bs_file = src_dir.join(r"foo\bar.nssa");
        std::fs::write(
            &bs_file,
            format!("fn f(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n"),
        )
        .unwrap();
        set_mode_0600(&bs_file);

        for apply in [false, true] {
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply,
            })
            .expect_err("literal backslash in filename MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_AMBIGUOUS_PATH);
        }

        // 2. Non-UTF-8 filename component MUST fail closed with `E_PROPAGATE_AMBIGUOUS_PATH`!
        let non_utf8_path = src_dir.join(OsStr::from_bytes(b"bad_\xff.nssa"));
        let err_utf8 = canonical_relative_receipt_path(&src_dir, &non_utf8_path)
            .expect_err("non-UTF-8 path component MUST fail closed");
        assert_eq!(err_utf8.code, E_PROPAGATE_AMBIGUOUS_PATH);

        // 3. Valid nested UTF-8 path maps cleanly to `/`-delimited canonical relative path.
        let valid_nested = src_dir.join("sub").join("ok.nssa");
        assert_eq!(
            canonical_relative_receipt_path(&src_dir, &valid_nested).unwrap(),
            "sub/ok.nssa"
        );
    }

    #[test]
    fn r48_p2_6_linear_diff_storage_stores_each_modified_line_once() {
        let tmp = TempDirGuard::new("noble_r48_p2_6_linear_diff").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";

        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            ),
        )
        .unwrap();
        set_mode_0600(&ns_path);

        // Build ONE physical line containing 50 `call #<h_old>(%x)` sites!
        let many_calls: String = (0..50)
            .map(|idx| format!("%r{idx} = call #{h_old}(%x);"))
            .collect::<Vec<_>>()
            .join(" ");
        let single_line_len = many_calls.len();
        let orig_src = format!("fn dense(%x: i64) -> i64 {{\n  {many_calls}\n  ret %r0\n}}\n");

        let f = src_dir.join("dense.nssa");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let check_linear_receipt = |res: &Value| {
            assert_eq!(res["site_replacements_count"], 50);
            let file_diffs = res["file_diffs"].as_array().unwrap();
            assert_eq!(file_diffs.len(), 1);
            let replacements = file_diffs[0]["replacements"].as_array().unwrap();
            let modified_lines = file_diffs[0]["modified_lines"].as_array().unwrap();
            assert_eq!(replacements.len(), 50);
            assert_eq!(
                modified_lines.len(),
                1,
                "modified line text MUST be stored EXACTLY ONCE (O(L + k), NOT 50 copies!)"
            );
            assert_eq!(modified_lines[0]["site_count"], 50);
            assert_eq!(modified_lines[0]["columns"].as_array().unwrap().len(), 50);
            assert_eq!(modified_lines[0]["line"], 2);
            // Individual site entries MUST NOT duplicate `old_line` / `new_line`!
            for site in replacements {
                assert!(site.get("old_line").is_none());
                assert!(site.get("new_line").is_none());
            }
            // Receipt JSON size MUST be linear O(L + k) (far smaller than quadratic 50 * 2 * L)!
            let serialized = serde_json::to_string(res).unwrap();
            assert!(
                serialized.len() < single_line_len * 8,
                "serialized receipt size {} MUST be linear in line length {} (not quadratic O(kL))",
                serialized.len(),
                single_line_len
            );
        };

        let dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("50-site single-line dry-run propagation must succeed");
        check_linear_receipt(&dry);

        #[cfg(unix)]
        {
            let res = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect("50-site single-line apply propagation must succeed");
            check_linear_receipt(&res);
            assert_eq!(res["propagation_blake3"], dry["propagation_blake3"]);
        }
        #[cfg(not(unix))]
        {
            let err = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[cfg(unix)]
    #[test]
    fn r49_p1_1_propagate_hash_apply_acquires_lock_before_reading_or_planning() {
        let tmp = TempDirGuard::new("noble_r49_p1_1_lock_before_plan").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_x = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_y = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        let h_z = "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc";

        let ns_path = src_dir.join("noble-ns.json");
        let invalid_ns = "{ invalid json that must NOT be parsed while workspace lock is held";
        std::fs::write(&ns_path, invalid_ns).unwrap();
        set_mode_0600(&ns_path);

        let f = src_dir.join("caller.nssa");
        let src_x = format!("fn c(%x: i64) -> i64 {{\n  %r = call #{h_x}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &src_x).unwrap();
        set_mode_0600(&f);

        // 1. Hold workspace lock BEFORE calling `run_propagate_hash(..., apply: true)`.
        //    Even though `noble-ns.json` contains invalid JSON (which would fail with
        //    `E_NAMESPACE_INVALID` if read first), `--apply` MUST fail closed on lock contention
        //    (`E_PCC_MANIFEST_LOCK_BUSY`) BEFORE reading the manifest or scanning/modifying files!
        let lock = acquire_propagate_workspace_lock(&src_dir, 5, Duration::from_millis(10))
            .expect("test workspace lock acquisition must succeed");
        let err_busy = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_x.to_string(),
            to_hash: h_y.to_string(),
            dir_path: src_dir.clone(),
            apply: true,
        })
        .expect_err("propagate-hash --apply MUST fail on lock contention before reading/planning");
        assert_eq!(
            err_busy.code, "E_PCC_MANIFEST_LOCK_BUSY",
            "expected lock contention BEFORE manifest read/parse, got: {}: {}",
            err_busy.code, err_busy.message
        );
        assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), invalid_ns);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), src_x);
        drop(lock);

        // 2. Concurrent `X->Y` + `Y->Z` race serialization:
        //    Writer A holds the lock while files are still at `X`. Writer B (`Y->Z`, `apply: true`)
        //    starts while the lock is held and MUST block BEFORE reading `X`. Once Writer A
        //    publishes `Y` and drops the lock, Writer B reads authoritative `Y` and transitions
        //    BOTH manifest AND source to `Z` (never torn `Y`/`Z` or stale no-op!).
        let ns_x = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_x, "history": [] } }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_x).unwrap();
        set_mode_0600(&ns_path);

        let writer_a_lock =
            acquire_propagate_workspace_lock(&src_dir, 5, Duration::from_millis(10))
                .expect("writer A workspace lock acquisition must succeed");
        let ns_b = ns_path.clone();
        let dir_b = src_dir.clone();
        let writer_b = std::thread::spawn(move || {
            run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_b,
                from_hash: h_y.to_string(),
                to_hash: h_z.to_string(),
                dir_path: dir_b,
                apply: true,
            })
        });

        // Give Writer B time to enter `run_propagate_hash` and block on workspace lock acquisition.
        std::thread::sleep(Duration::from_millis(80));
        let ns_y = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_y, "history": [h_x] } }
            }))
            .unwrap()
        );
        let src_y = format!("fn c(%x: i64) -> i64 {{\n  %r = call #{h_y}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &src_y).unwrap();
        set_mode_0600(&f);
        std::fs::write(&ns_path, &ns_y).unwrap();
        set_mode_0600(&ns_path);
        drop(writer_a_lock);

        let res_b = writer_b
            .join()
            .expect("writer B thread must not panic")
            .expect("writer B must succeed after writer A releases lock");
        assert_eq!(res_b["applied"], true);
        assert_eq!(res_b["namespace_updates_count"], 1);
        assert_eq!(res_b["site_replacements_count"], 1);
        let ns_final: NamespaceManifest =
            serde_json::from_str(&std::fs::read_to_string(&ns_path).unwrap()).unwrap();
        assert_eq!(ns_final.bindings["k"].hash, h_z);
        assert_eq!(
            ns_final.bindings["k"].history,
            vec![h_x.to_string(), h_y.to_string()]
        );
        assert!(std::fs::read_to_string(&f)
            .unwrap()
            .contains(&format!("call #{h_z}(%x)")));
    }

    #[test]
    fn r49_p1_2_propagate_hash_requires_exact_64hex_and_rejects_prefix_ambiguity() {
        let tmp = TempDirGuard::new("noble_r49_p1_2_exact_64hex").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let shared_prefix_32 = "abcdef0123456789abcdef0123456789";
        let h_from = format!("{shared_prefix_32}00000000000000000000000000000001");
        let h_sibling = format!("{shared_prefix_32}ffffffffffffffffffffffffffffffff");
        let h_to = "1111111122222222333333334444444455555555666666667777777788888888";
        assert_eq!(h_from.len(), 64);
        assert_eq!(h_sibling.len(), 64);
        assert_eq!(h_to.len(), 64);
        assert_ne!(h_from, h_sibling);

        let ns_path = src_dir.join("noble-ns.json");
        let ns_valid = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": {
                    "fn_target": { "hash": h_from, "history": [] },
                    "fn_sibling": { "hash": h_sibling, "history": [] }
                }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_valid).unwrap();
        set_mode_0600(&ns_path);

        let f = src_dir.join("caller.nssa");
        let src_both = format!(
            "fn caller(%x: i64) -> i64 {{\n\
  %a = call #{h_from}(%x)\n\
  %b = call #{h_sibling}(%a)\n\
  %c = %b |> #{h_from}\n\
  %d = slice.map #{h_sibling}(%c)\n\
  ret %d\n\
}}\n"
        );
        std::fs::write(&f, &src_both).unwrap();
        set_mode_0600(&f);

        // 1. Abbreviated 8-hex and 16-hex `--from` or `--to` MUST fail closed with
        //    `E_PROPAGATE_ABBREVIATED_HASH` on ALL platforms (checked before platform apply gate)
        //    without touching any file!
        for (bad_from, bad_to) in [
            (&h_from[..8], h_to),
            (&h_from[..16], h_to),
            (h_from.as_str(), &h_to[..8]),
            (h_from.as_str(), &h_to[..16]),
        ] {
            for apply in [false, true] {
                let err = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: bad_from.to_string(),
                    to_hash: bad_to.to_string(),
                    dir_path: src_dir.clone(),
                    apply,
                })
                .expect_err("abbreviated --from/--to MUST fail closed");
                assert_eq!(err.code, E_PROPAGATE_ABBREVIATED_HASH);
            }
        }
        assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_valid);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), src_both);

        // 2. Abbreviated `#<16-hex>` call/pipe/slice.map site matching prefix of `--from` MUST
        //    fail closed with `E_PROPAGATE_ABBREVIATED_HASH` without modifying any file!
        for abbrev_site in [
            format!("  %r = call #{}(%x)\n", &h_from[..16]),
            format!("  %r = %x |> #{}\n", &h_from[..16]),
            format!("  %r = slice.map #{}(%x)\n", &h_from[..16]),
        ] {
            let src_abbrev = format!("fn c(%x: i64) -> i64 {{\n{abbrev_site}  ret %r\n}}\n");
            std::fs::write(&f, &src_abbrev).unwrap();
            set_mode_0600(&f);
            let err_dry = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_from.clone(),
                to_hash: h_to.to_string(),
                dir_path: src_dir.clone(),
                apply: false,
            })
            .expect_err("abbreviated source call-site prefix match MUST fail closed in dry-run");
            assert_eq!(err_dry.code, E_PROPAGATE_ABBREVIATED_HASH);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_valid);
            assert_eq!(std::fs::read_to_string(&f).unwrap(), src_abbrev);

            #[cfg(unix)]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_from.clone(),
                    to_hash: h_to.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err("abbreviated source call-site prefix match MUST fail closed in apply");
                assert_eq!(err_apply.code, E_PROPAGATE_ABBREVIATED_HASH);
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_valid);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), src_abbrev);
            }
            #[cfg(not(unix))]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_from.clone(),
                    to_hash: h_to.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err("non-Unix --apply MUST fail closed");
                assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
            }
        }

        // 3. Abbreviated `<16-hex>` manifest binding matching prefix of `--from` MUST fail closed
        //    with `E_PROPAGATE_ABBREVIATED_HASH` without modifying any file!
        std::fs::write(&f, &src_both).unwrap();
        set_mode_0600(&f);
        let ns_abbrev = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": {
                    "fn_abbrev": { "hash": &h_from[..16], "history": [] }
                }
            }))
            .unwrap()
        );
        std::fs::write(&ns_path, &ns_abbrev).unwrap();
        set_mode_0600(&ns_path);
        let err_dry = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_from.clone(),
            to_hash: h_to.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect_err("abbreviated manifest binding matching --from prefix MUST fail closed in dry-run");
        assert_eq!(err_dry.code, E_PROPAGATE_ABBREVIATED_HASH);
        assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_abbrev);
        assert_eq!(std::fs::read_to_string(&f).unwrap(), src_both);

        #[cfg(unix)]
        {
            let err_apply = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_from.clone(),
                to_hash: h_to.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("abbreviated manifest binding matching --from prefix MUST fail closed in apply");
            assert_eq!(err_apply.code, E_PROPAGATE_ABBREVIATED_HASH);
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), ns_abbrev);
            assert_eq!(std::fs::read_to_string(&f).unwrap(), src_both);
        }
        #[cfg(not(unix))]
        {
            let err_apply = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_from.clone(),
                to_hash: h_to.to_string(),
                dir_path: src_dir.clone(),
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }

        // 4. Two distinct 64-hex hashes sharing their first 32 hex chars:
        //    ONLY exact `h_from` is rewritten to `h_to`; `h_sibling` is 100% UNTOUCHED in BOTH
        //    `noble-ns.json` AND `.nssa`!
        std::fs::write(&ns_path, &ns_valid).unwrap();
        set_mode_0600(&ns_path);
        let dry_ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_path.clone(),
            from_hash: h_from.clone(),
            to_hash: h_to.to_string(),
            dir_path: src_dir.clone(),
            apply: false,
        })
        .expect("exact 64-hex dry-run propagation with 32-char-shared sibling MUST succeed");
        assert_eq!(dry_ok["applied"], false);
        assert_eq!(dry_ok["namespace_updates_count"], 1);
        assert_eq!(dry_ok["site_replacements_count"], 2);

        #[cfg(unix)]
        {
            let applied = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_from.clone(),
                to_hash: h_to.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect("exact 64-hex propagation with 32-char-shared sibling MUST succeed");
            assert_eq!(applied["applied"], true);
            assert_eq!(applied["namespace_updates_count"], 1);
            assert_eq!(applied["site_replacements_count"], 2);

            let ns_after: NamespaceManifest =
                serde_json::from_str(&std::fs::read_to_string(&ns_path).unwrap()).unwrap();
            assert_eq!(ns_after.bindings["fn_target"].hash, h_to);
            assert_eq!(ns_after.bindings["fn_target"].history, vec![h_from.clone()]);
            assert_eq!(
                ns_after.bindings["fn_sibling"].hash, h_sibling,
                "distinct 64-hex sibling sharing 32-char prefix MUST remain 100% untouched"
            );
            assert!(ns_after.bindings["fn_sibling"].history.is_empty());

            let src_after = std::fs::read_to_string(&f).unwrap();
            assert!(src_after.contains(&format!("call #{h_to}(%x)")));
            assert!(src_after.contains(&format!("|> #{h_to}")));
            assert!(src_after.contains(&format!("call #{h_sibling}(%a)")));
            assert!(src_after.contains(&format!("slice.map #{h_sibling}(%c)")));
            assert!(!src_after.contains(&h_from));
        }
        #[cfg(not(unix))]
        {
            let err_apply = run_propagate_hash(&PropagateHashArgs {
                ns_path,
                from_hash: h_from,
                to_hash: h_to.to_string(),
                dir_path: src_dir,
                apply: true,
            })
            .expect_err("non-Unix --apply MUST fail closed");
            assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
        }
    }

    #[test]
    fn r49_p2_1_namespace_manifest_rejects_unknown_fields_and_wrong_schema() {
        let tmp = TempDirGuard::new("noble_r49_p2_1_ns_schema").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let f = src_dir.join("caller.nssa");
        let orig_src = format!("fn c(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let ns_path = src_dir.join("noble-ns.json");

        let assert_rejected = |raw_ns: &str, expected_code: &str, desc: &str| {
            std::fs::write(&ns_path, raw_ns).unwrap();
            set_mode_0600(&ns_path);

            let err_dry = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: false,
            })
            .expect_err(desc);
            assert_eq!(err_dry.code, expected_code, "dry-run: {desc}");
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
            assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);

            #[cfg(unix)]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_old.to_string(),
                    to_hash: h_new.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err(desc);
                assert_eq!(err_apply.code, expected_code, "unix apply: {desc}");
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
            }
            #[cfg(not(unix))]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_old.to_string(),
                    to_hash: h_new.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err("non-Unix --apply MUST fail closed");
                assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
            }
        };

        // 1. Unknown top-level field MUST fail closed with `E_NAMESPACE_INVALID`.
        let unknown_top = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": { "k": { "hash": h_old, "history": [] } },
                "unexpected_top_field": true
            }))
            .unwrap()
        );
        assert_rejected(
            &unknown_top,
            "E_NAMESPACE_INVALID",
            "unknown top-level field in noble-ns.json MUST fail closed",
        );

        // 2. Unknown field inside `NamespaceBinding` MUST fail closed with `E_NAMESPACE_INVALID`.
        let unknown_binding = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "schema": NAMESPACE_MANIFEST_SCHEMA,
                "bindings": {
                    "k": { "hash": h_old, "history": [], "unexpected_binding_field": 42 }
                }
            }))
            .unwrap()
        );
        assert_rejected(
            &unknown_binding,
            "E_NAMESPACE_INVALID",
            "unknown binding field in noble-ns.json MUST fail closed",
        );

        // 3. Missing `schema` MUST fail closed with `E_NAMESPACE_INVALID`.
        let missing_schema = format!(
            "{}\n",
            serde_json::to_string_pretty(&json!({
                "bindings": { "k": { "hash": h_old, "history": [] } }
            }))
            .unwrap()
        );
        assert_rejected(
            &missing_schema,
            "E_NAMESPACE_INVALID",
            "missing schema in noble-ns.json MUST fail closed",
        );

        // 4. Wrong/unsupported `schema` MUST fail closed with `E_NS_SCHEMA_UNSUPPORTED`.
        for bad_schema in ["noble-namespace/v2", "noble-namespace/v0", ""] {
            let wrong_schema = format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": bad_schema,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            );
            assert_rejected(
                &wrong_schema,
                E_NS_SCHEMA_UNSUPPORTED,
                "unsupported namespace manifest schema MUST fail closed",
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn r50_p1_1_workspace_lock_blocks_distinct_manifests_and_overlapping_subtrees() {
        let tmp = TempDirGuard::new("noble_r50_p1_1_ws_lock").unwrap();
        let ws = tmp.path.join("ws");
        let sub = ws.join("sub");
        let deep = sub.join("deep");
        let outside_dir = tmp.path.join("outside");
        std::fs::create_dir_all(&deep).unwrap();
        std::fs::create_dir_all(&outside_dir).unwrap();

        let ws_canon = std::fs::canonicalize(&ws).unwrap();
        let sub_canon = std::fs::canonicalize(&sub).unwrap();
        let deep_canon = std::fs::canonicalize(&deep).unwrap();

        // Confirm `PROPAGATE_WORKSPACE_LOCK_SENTINEL` maps via `canonical_store_lock_path` to the
        // EXACT `PROPAGATE_WORKSPACE_LOCK_FILENAME` used by Dekker's overlap checks!
        let (_, derived_lock_path) = noble_ssa::nssa_call_ir::canonical_store_lock_path(
            &ws_canon.join(PROPAGATE_WORKSPACE_LOCK_SENTINEL),
        )
        .unwrap();
        assert_eq!(
            derived_lock_path,
            ws_canon.join(PROPAGATE_WORKSPACE_LOCK_FILENAME)
        );

        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

        let make_ns = |path: &Path| {
            let content = format!(
                "{}\n",
                serde_json::to_string_pretty(&json!({
                    "schema": NAMESPACE_MANIFEST_SCHEMA,
                    "bindings": { "k": { "hash": h_old, "history": [] } }
                }))
                .unwrap()
            );
            std::fs::write(path, &content).unwrap();
            set_mode_0600(path);
            content
        };
        let make_src = |path: &Path| {
            let content =
                format!("fn f(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
            std::fs::write(path, &content).unwrap();
            set_mode_0600(path);
            content
        };

        let ns_a = ws.join("a.json");
        let ns_b = ws.join("b.json");
        let ns_sub = sub.join("noble-ns.json");
        let ns_outside = outside_dir.join("outside-ns.json");
        let ns_parent = tmp.path.join("parent-ns.json");
        let ns_a_orig = make_ns(&ns_a);
        let ns_b_orig = make_ns(&ns_b);
        let ns_sub_orig = make_ns(&ns_sub);
        let _ = make_ns(&ns_outside);
        let _ = make_ns(&ns_parent);

        let src_ws = ws.join("root_caller.nssa");
        let src_sub = sub.join("sub_caller.nssa");
        let src_ws_orig = make_src(&src_ws);
        let src_sub_orig = make_src(&src_sub);

        // 1. Manifest outside `--dir` (sibling dir, parent dir, or child dir) MUST fail closed
        //    with `E_PROPAGATE_NS_OUTSIDE_WORKSPACE` on `--apply`!
        for outside_ns in [&ns_outside, &ns_parent, &ns_sub] {
            let err_out = run_propagate_hash(&PropagateHashArgs {
                ns_path: outside_ns.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: ws.clone(),
                apply: true,
            })
            .expect_err("manifest outside --dir MUST fail closed on --apply");
            assert_eq!(err_out.code, E_PROPAGATE_NS_OUTSIDE_WORKSPACE);
        }
        assert_eq!(std::fs::read_to_string(&src_ws).unwrap(), src_ws_orig);
        assert_eq!(std::fs::read_to_string(&src_sub).unwrap(), src_sub_orig);

        // 2. Two distinct manifests (`a.json` and `b.json`) targeting the SAME `--dir` serialize
        //    on the SINGLE canonical workspace lock (`ws/.noble-propagate-workspace.noble-store.lock`):
        //    while the workspace lock is held (simulating `a.json`'s active apply), an apply
        //    invocation naming `b.json` MUST fail closed with `E_PCC_MANIFEST_LOCK_BUSY`!
        let ws_lock = acquire_propagate_workspace_lock(&ws_canon, 5, Duration::from_millis(10))
            .expect("acquiring workspace lock on ws must succeed");
        let err_distinct_ns = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_b.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: ws.clone(),
            apply: true,
        })
        .expect_err("distinct manifest b.json on locked --dir MUST fail closed with lock contention");
        assert_eq!(err_distinct_ns.code, "E_PCC_MANIFEST_LOCK_BUSY");
        assert_eq!(std::fs::read_to_string(&ns_a).unwrap(), ns_a_orig);
        assert_eq!(std::fs::read_to_string(&ns_b).unwrap(), ns_b_orig);
        assert_eq!(std::fs::read_to_string(&src_ws).unwrap(), src_ws_orig);

        // 3. Ancestor overlap (Dekker): while `ws` holds its workspace lock, `--apply` targeting
        //    descendant `ws/sub` MUST fail closed with `E_PROPAGATE_OVERLAPPING_WORKSPACE` AND
        //    clean up `ws/sub`'s lockfile on unwind!
        let err_anc = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_sub.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: sub.clone(),
            apply: true,
        })
        .expect_err("descendant --apply while ancestor workspace is locked MUST fail closed");
        assert_eq!(err_anc.code, E_PROPAGATE_OVERLAPPING_WORKSPACE);
        assert!(
            std::fs::symlink_metadata(sub_canon.join(PROPAGATE_WORKSPACE_LOCK_FILENAME)).is_err(),
            "aborted descendant apply MUST release its own workspace lock"
        );
        assert_eq!(std::fs::read_to_string(&ns_sub).unwrap(), ns_sub_orig);
        assert_eq!(std::fs::read_to_string(&src_sub).unwrap(), src_sub_orig);
        drop(ws_lock);

        // 4. Descendant overlap (Dekker): while direct child `ws/sub` OR nested grandchild
        //    `ws/sub/deep` holds a workspace lock, `--apply` targeting ancestor `ws` MUST fail
        //    closed with `E_PROPAGATE_OVERLAPPING_WORKSPACE` AND clean up `ws`'s lockfile!
        for desc_dir in [&sub_canon, &deep_canon] {
            let desc_lock =
                acquire_propagate_workspace_lock(desc_dir, 5, Duration::from_millis(10))
                    .expect("acquiring descendant workspace lock must succeed");
            let err_desc = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_a.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: ws.clone(),
                apply: true,
            })
            .expect_err("ancestor --apply while descendant workspace is locked MUST fail closed");
            assert_eq!(err_desc.code, E_PROPAGATE_OVERLAPPING_WORKSPACE);
            assert!(
                std::fs::symlink_metadata(ws_canon.join(PROPAGATE_WORKSPACE_LOCK_FILENAME))
                    .is_err(),
                "aborted ancestor apply MUST release its own workspace lock"
            );
            assert_eq!(std::fs::read_to_string(&ns_a).unwrap(), ns_a_orig);
            assert_eq!(std::fs::read_to_string(&src_ws).unwrap(), src_ws_orig);
            assert_eq!(std::fs::read_to_string(&src_sub).unwrap(), src_sub_orig);
            drop(desc_lock);
        }

        // 5. Once no overlapping locks exist, `--apply` on `ws` with `a.json` succeeds cleanly and
        //    releases its workspace lock!
        let ok = run_propagate_hash(&PropagateHashArgs {
            ns_path: ns_a.clone(),
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: ws,
            apply: true,
        })
        .expect("uncontended workspace --apply must succeed");
        assert_eq!(ok["applied"], true);
        assert_eq!(ok["namespace_updates_count"], 1);
        assert_eq!(ok["site_replacements_count"], 2);
        assert!(
            std::fs::symlink_metadata(ws_canon.join(PROPAGATE_WORKSPACE_LOCK_FILENAME)).is_err(),
            "completed workspace apply MUST release its workspace lock"
        );
    }

    #[test]
    fn r50_p1_2_and_p2_3_namespace_rejects_duplicate_binding_keys_and_positional_arrays() {
        let tmp = TempDirGuard::new("noble_r50_p1_2_p2_3_strict_ns").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();

        let h_old = "1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";
        let h_new = "fedcba0987654321fedcba0987654321fedcba0987654321fedcba0987654321";
        let h_old_prefix16 = &h_old[..16];

        let f = src_dir.join("caller.nssa");
        let orig_src = format!("fn c(%x: i64) -> i64 {{\n  %r = call #{h_old}(%x)\n  ret %r\n}}\n");
        std::fs::write(&f, &orig_src).unwrap();
        set_mode_0600(&f);

        let ns_path = src_dir.join("noble-ns.json");

        let assert_ns_rejected = |raw_ns: &str, expected_code: &str, desc: &str| {
            std::fs::write(&ns_path, raw_ns).unwrap();
            set_mode_0600(&ns_path);

            let err_dry = run_propagate_hash(&PropagateHashArgs {
                ns_path: ns_path.clone(),
                from_hash: h_old.to_string(),
                to_hash: h_new.to_string(),
                dir_path: src_dir.clone(),
                apply: false,
            })
            .expect_err(desc);
            assert_eq!(err_dry.code, expected_code, "dry-run: {desc}");
            assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
            assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);

            #[cfg(unix)]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_old.to_string(),
                    to_hash: h_new.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err(desc);
                assert_eq!(err_apply.code, expected_code, "unix apply: {desc}");
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
            }
            #[cfg(not(unix))]
            {
                let err_apply = run_propagate_hash(&PropagateHashArgs {
                    ns_path: ns_path.clone(),
                    from_hash: h_old.to_string(),
                    to_hash: h_new.to_string(),
                    dir_path: src_dir.clone(),
                    apply: true,
                })
                .expect_err("non-Unix --apply MUST fail closed");
                assert_eq!(err_apply.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
                assert_eq!(std::fs::read_to_string(&ns_path).unwrap(), raw_ns);
                assert_eq!(std::fs::read_to_string(&f).unwrap(), orig_src);
            }
        };

        // 1. Duplicate binding key where earlier entry has abbreviated prefix and later entry has
        //    exact 64-hex `--from` -> MUST fail closed with `E_PCC_DUPLICATE_JSON_KEY` (zero
        //    history erased, zero prefix refusal bypassed!).
        let dup_binding_raw = format!(
            "{{\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"f\":{{\"hash\":\"{h_old_prefix16}\",\"history\":[\"0000000000000000000000000000000000000000000000000000000000000000\"]}},\"f\":{{\"hash\":\"{h_old}\",\"history\":[]}}}}}}\n"
        );
        assert_ns_rejected(
            &dup_binding_raw,
            "E_PCC_DUPLICATE_JSON_KEY",
            "duplicate binding key MUST fail closed with E_PCC_DUPLICATE_JSON_KEY",
        );

        // 2. Duplicate top-level key (`"schema"` duplicated) -> `E_PCC_DUPLICATE_JSON_KEY`.
        let dup_top_raw = format!(
            "{{\"schema\":\"noble-namespace/v0\",\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"f\":{{\"hash\":\"{h_old}\",\"history\":[]}}}}}}\n"
        );
        assert_ns_rejected(
            &dup_top_raw,
            "E_PCC_DUPLICATE_JSON_KEY",
            "duplicate top-level key MUST fail closed with E_PCC_DUPLICATE_JSON_KEY",
        );

        // 3. Duplicate key inside a binding (`"hash"` duplicated) -> `E_PCC_DUPLICATE_JSON_KEY`.
        let dup_inner_raw = format!(
            "{{\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"f\":{{\"hash\":\"{h_old_prefix16}\",\"hash\":\"{h_old}\",\"history\":[]}}}}}}\n"
        );
        assert_ns_rejected(
            &dup_inner_raw,
            "E_PCC_DUPLICATE_JSON_KEY",
            "duplicate key inside binding MUST fail closed with E_PCC_DUPLICATE_JSON_KEY",
        );

        // 4. Positional JSON array manifest `["noble-namespace/v1", {}]` -> `E_NAMESPACE_INVALID`.
        let positional_manifest = format!("[\"{NAMESPACE_MANIFEST_SCHEMA}\", {{}}]\n");
        assert_ns_rejected(
            &positional_manifest,
            "E_NAMESPACE_INVALID",
            "positional JSON array manifest MUST fail closed with E_NAMESPACE_INVALID",
        );

        // 5. Positional JSON array binding `{"schema":"noble-namespace/v1","bindings":{"f":["<64hex>",[]]}}` -> `E_NAMESPACE_INVALID`.
        let positional_binding = format!(
            "{{\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"f\":[\"{h_old}\",[]]}}}}\n"
        );
        assert_ns_rejected(
            &positional_binding,
            "E_NAMESPACE_INVALID",
            "positional JSON array binding MUST fail closed with E_NAMESPACE_INVALID",
        );
    }

    #[cfg(not(unix))]
    #[test]
    fn r50_p2_2_non_unix_propagate_hash_apply_fails_closed() {
        let tmp = TempDirGuard::new("noble_r50_p2_2_non_unix").unwrap();
        let src_dir = tmp.path.join("src");
        std::fs::create_dir_all(&src_dir).unwrap();
        let h_old = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let h_new = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        let ns_path = src_dir.join("noble-ns.json");
        std::fs::write(
            &ns_path,
            format!(
                "{{\"schema\":\"{NAMESPACE_MANIFEST_SCHEMA}\",\"bindings\":{{\"k\":{{\"hash\":\"{h_old}\",\"history\":[]}}}}}}\n"
            ),
        )
        .unwrap();
        let err = run_propagate_hash(&PropagateHashArgs {
            ns_path,
            from_hash: h_old.to_string(),
            to_hash: h_new.to_string(),
            dir_path: src_dir,
            apply: true,
        })
        .expect_err("non-Unix propagate-hash --apply MUST fail closed");
        assert_eq!(err.code, E_PROPAGATE_UNSUPPORTED_PLATFORM);
    }
}
