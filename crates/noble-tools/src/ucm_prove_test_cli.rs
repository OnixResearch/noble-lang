#![forbid(unsafe_code)]
//! One-command CLI handlers for `noble ucm test`, `noble ucm prove`, `noble ucm gc`, and
//! `noble ucm compile`.
//!
//! Strictly outside Noble's TCB (`#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//! ZERO `#[cfg(test)]`, ZERO `..` struct wildcards, ZERO panics/unwraps).
//!
//! Honest boundary:
//! - `noble ucm test` deterministically evaluates a stored `NFD1` `StoreWorldSsaProgram` over
//!   zero memory regions with exact arity checking, pinned host-AST `checker_id`/`isa_tag`, and
//!   O(1) `NPC1` `PureTest` cache lookup + atomic root updates.
//! - `noble ucm prove` ingests a `.npkg` v3 + `NLD1` proof artifact into the `NPC1` proof cache
//!   and atomically updates `TermBinding.npkg_v3_blob` across all sibling aliases sharing
//!   `dag_root` under the canonical 4-lock hierarchy (`StoreWriteBarrier` -> `WorldStoreLock` ->
//!   `ProofCacheRootLock` -> `UcmBranchHeadLock`). In structural mode it records a
//!   `StructuralUnadmitted` Pareto candidate; with `--admit-policy` + `--lms-pubkey` +
//!   `--base-ndjson`, it runs live `#![no_std]` `NoStdLeanKernel` CIC replay + ProductionRelease
//!   LMS signature verification via Gate 17 (`verify_npkg_v3_embed_admitted`) and promotes to
//!   `ProofAdmitted` (while `NPC1` and Pareto metrics remain caller-supplied metadata).
//! - `noble ucm gc` runs unified fail-closed store GC across `world_root.hex`, `ucm-branches/`,
//!   `ucm-proof-cache.root`, and `LocalOfflineStore` roots with optional `--keep-last <N>`
//!   compaction and strictly read-only `--dry-run`.
//! - `noble ucm compile` lowers a stored `NFD1` term via untrusted `noble-lower` x86-64 regalloc
//!   and atomically writes raw `.text` bytes without admitting them for execution.
//! - All four commands ALWAYS report `"execution_admitted": false`. Live OS RX sealing remains
//!   strictly gated by typed Gate 17 `.npkg` v3 admission (`SpecHandle` /
//!   `AdmittedStoreWorldRuntime`).

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use noble_embed::npkg_v3::verify_npkg_v3_embed_admitted;
use noble_lower::flat_eval::eval_store_world_ast_flat_regions;
use noble_lower::store_world_regalloc::{
    compile_store_world_ssa_regalloc, RegallocStoreWorldArtifact,
};
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::{
    cic_verify_v3_ast_ops_stack, wc_v3_sym_binding, MAX_KL_SYMS, MAX_V3_OPS,
};
use noble_pcc_elf_core::tcb_parsers::wc_pin_ssa_core::extract_v3_sig_hex_span_core;
use noble_pcc_elf_core::tcb_parsers::witness_verify_core::{
    parse_v3_admission_policy_json, V3AstOp, V3PolicySymEntry,
};
use noble_ssa_ast::builtins::BuiltinCalleeResolver;
use noble_ssa_ast::parser::parse_store_world_ssa_with_resolver;
use noble_store_core::core::{Blake3Hex32, CoreError, MAX_BUNDLE_BYTES};
use noble_store_core::flat_dag_store::get_store_world_prog_dag;
use noble_store_core::fs_slot::{
    read_regular_file_nofollow, reject_symlink_in_path, resolve_out_dir_path,
    verify_existing_dir_no_symlinks, ReadRegularFileError,
};
use noble_store_core::local_disk::{
    read_proof_cache_root_file, write_file_atomic_nofollow, AtomicWorldRootRef, GcExecutionMode,
    GcReport, LocalOfflineStore, ProofCacheRootLock, ShardedDiskBlobStore, StoreWriteBarrier,
    UcmBranchHeadLock, UcmBranchName, UcmGcHistoryPolicy, WorldStoreLock,
    E_GC_INVALID_HISTORY_LIMIT, MAX_UCM_GC_HISTORY_DEPTH,
};
use noble_store_core::merkle_world::{
    commit_world_root, insert_pareto_candidate, insert_pareto_candidate_integrity_admitted,
    insert_pareto_candidate_unadmitted, load_pareto_frontier, load_world_root,
    AdmittedParetoCandidate, IntegrityAdmittedParetoCandidate, ParetoCandidate,
    ParetoCandidateMetrics, WorldRootCommitInput, WorldRootSnapshot,
    E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH, E_MERKLE_WORLD_BLOB_NOT_FOUND,
    E_MERKLE_WORLD_CORRUPT_PARETO, E_MERKLE_WORLD_EQUIV_CONFLICT, E_MERKLE_WORLD_INVALID_BITMAP,
    E_MERKLE_WORLD_INVALID_CANDIDATE, E_MERKLE_WORLD_INVALID_GENERATION,
    E_MERKLE_WORLD_INVALID_NPKG, E_MERKLE_WORLD_INVALID_PATH, E_MERKLE_WORLD_KEY_MISMATCH,
    E_MERKLE_WORLD_KIND, E_MERKLE_WORLD_LIMIT_EXCEEDED, E_MERKLE_WORLD_MAGIC,
    E_MERKLE_WORLD_MAX_DEPTH, E_MERKLE_WORLD_MVCC_DIVERGED, E_MERKLE_WORLD_MVCC_DOWNGRADE,
    E_MERKLE_WORLD_TRAILING_BYTES, E_MERKLE_WORLD_TRUNCATED, E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
    MAX_PARETO_CT_LEVEL,
};
use noble_store_core::storage_port::{SlotStoragePort, StoreError};
use noble_store_core::ucm_namespace::{
    get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, E_UCM_GENERATION_REGRESSION,
};
use noble_store_core::ucm_proof_cache::{
    get_proof_cache_entry, put_proof_cache_entry, validate_cache_isa_tag, validate_checker_id,
    ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload, E_NPC1_INVALID_NLD1,
    E_NPC1_INVALID_NPKG, E_NPC1_KEY_MISMATCH,
};
use noble_store_core::ucm_propagate::normalize_pareto_isa_tag;
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit_integrity_only, verify_npkg_v3_structural_bytes,
    NpkgV3AdmissionPolicy, NpkgV3Auth, ProofSemanticsClass, ReleaseKeyCustodyProfile,
    E_NPKG_V3_UNAUTHENTICATED,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::pqc_lms::{LmsPublicKey, LmsSignature, LMS_PUBKEY_BYTES};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::flat_ssa_dag::{DagDigest, ReconstructedStoreWorldProg};
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde_json::json;

use crate::crypto_so::{build_elf64_shared_object, ElfKernelInput};
use crate::evolve_cli::{
    encode_evolve_bytearray_ref_nld1, evolve_bytearray_ref_base_checkpoint,
    evolve_bytearray_ref_expected_stmt, evolve_bytearray_ref_meaning_pin,
    EVOLVE_BYTEARRAY_REF_CODE_DEF, EVOLVE_BYTEARRAY_REF_TARGET_ROOT,
};
use crate::native_refine_cli::{
    elaborate_and_export_ext5_behavioral_nld1, elaborate_and_export_ext6_behavioral_nld1,
    elaborate_multi_isa_behavioral_nld1, generate_ext5_behavioral_certificate,
    generate_ext6_behavioral_certificate, generate_ext6_bytearray_ref_certificate,
    resolve_ext6_olean_dir, verify_ext6_bytearray_ref_nld1_o1, Ext5BehavioralCertKind,
    Ext5ElaboratedNld1Bundle, Ext6BehavioralCertKind, Ext6ElaboratedNld1Bundle,
    MultiIsaFatProofReport, RelIsaArch, EXT5_KERNEL_LIMITS, EXT6_KERNEL_LIMITS,
    E_EXT5_BASE_PIN_MISMATCH, E_EXT6_BASE_PIN_MISMATCH, PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3,
    PINNED_EXT6_BUF_CERT_MEANING_BLAKE3, PINNED_EXT6_MEANING_BLAKE3,
    PINNED_REL_EQUIV_MULTI_ISA_MEANING_BLAKE3, REL_EQUIV_KERNEL_LIMITS,
};
use crate::nfd1_view::{render_store_world_prog_view, DagViewStyle};
use crate::self_dogfood_gate::MAX_EVAL_FOR_ITERS;
use crate::ucm_cache_cli::map_npc1_store_err;
use crate::ucm_cli::{
    assign_once_path, assign_once_str, derive_view_fn_name, emit_ucm_report, load_branch_snapshot,
    map_flat_err, map_lock_acquire_err, parse_bool_strict, parse_branch_opt, parse_optional_hex32,
    parse_u64_strict, read_branch_head_if_present, require_path_opt, require_str_opt,
    resolve_term_selector, ucm_usage_err, BranchName, UcmCliError, UcmOutputFormat,
    E_NUCM_AMBIGUOUS_HASH, E_NUCM_BRANCH_CAS_MISMATCH, E_NUCM_IO, E_NUCM_STORE,
};
use crate::ucm_propagate_cli::E_WORLD_ROOT_CAS_MISMATCH;

/// Frozen JSON schema identifier for `noble ucm test`.
pub const UCM_TEST_SCHEMA_V1: &str = "noble.ucm-test.v1";

/// Frozen JSON schema identifier for `noble ucm prove`.
pub const UCM_PROVE_SCHEMA_V1: &str = "noble.ucm-prove.v1";

/// Frozen JSON schema identifier for `noble ucm gc`.
pub const UCM_GC_SCHEMA_V1: &str = "noble.ucm-gc.v1";

/// Frozen JSON schema identifier for `noble ucm compile`.
pub const UCM_COMPILE_SCHEMA_V1: &str = "noble.ucm-compile.v1";

/// Target ISA tag emitted by direct `noble ucm compile` (`noble-lower` x86-64 regalloc backend).
pub const UCM_COMPILE_ISA_X86_64_REGALLOC: &str = "x86_64-regalloc";

/// Honest boundary admission note emitted by `noble ucm compile`.
pub const UCM_COMPILE_ADMISSION_NOTE: &str =
    "Untrusted noble-lower output; requires Gate 17 .npkg v3 admission before execution.";

/// Honest boundary admission note emitted by `noble ucm prove` in live LMS Gate 17 admission mode.
pub const UCM_PROVE_LIVE_ADMISSION_NOTE: &str = "\
Live #![no_std] NoStdLeanKernel CIC replay and ProductionRelease LMS signature verified the \
.npkg v3 and promoted it to ProofAdmitted in the Pareto frontier; NPC1 metadata \
(nanoda_stack_bytes, con_ron_verified, leanchecker_verified) and Pareto metrics (step_bound, \
ct_level) remain caller-supplied metadata, and live OS RX sealing remains strictly gated by \
SpecHandle / AdmittedStoreWorldRuntime (execution_admitted=false).";

/// Honest boundary admission note emitted by `noble ucm prove` in keyless BLAKE3 pin live Gate 17
/// admission mode.
pub const UCM_PROVE_KEYLESS_ADMISSION_NOTE: &str = "\
Live #![no_std] NoStdLeanKernel CIC replay and exact keyless BLAKE3 exec_text+artifact pins \
verified the .npkg v3 and promoted it to ProofAdmitted in the Pareto frontier (zero signature key \
ceremony; caller-supplied metadata in NPC1/Pareto remains informational, and live OS RX sealing \
remains strictly gated by SpecHandle / AdmittedStoreWorldRuntime (execution_admitted=false)).";

/// Honest boundary admission note emitted by `noble ucm prove --auto`.
pub const UCM_PROVE_AUTO_ADMISSION_NOTE: &str = "\
Auto-compiled via untrusted noble-lower and replayed live through #![no_std] NoStdLeanKernel \
CIC verification with keyless BLAKE3 exec_text+artifact pins, binding ONLY the exact compiled \
machine bytes (self-contained code-binding witness, NOT full source-to-byte Lean 4.35 functional \
refinement; supply an external Lean 4.35 --proof-nld1 + --admit-policy for full functional \
refinement). Demoted to ParetoAdmissionTier::IntegrityAdmitted (NEVER ProofAdmitted; strictly \
loses to genuine ProofAdmitted incumbents and is never returned by strict resolve). Independent \
triple-kernel checks (nanoda_bin, con-ron, leanchecker-paranoid) did NOT run, so no NPC1 \
OptionBProof entry is written (nanoda_stack_bytes=0, con_ron_verified=false, \
leanchecker_verified=false), and live OS RX sealing remains strictly gated by \
SpecHandle / AdmittedStoreWorldRuntime (execution_admitted=false).";

/// Pinned `checker_id` recorded by `noble ucm prove --auto` when only code-binding applies.
pub const DEFAULT_UCM_PROVE_AUTO_CHECKER_ID: &str = "noble-ucm-auto-code-binding/v1";

/// Pinned `checker_id` recorded by `noble ucm prove --auto` when real Lean 4.35 behavioral
/// refinement (`NobleNativeRefineExt5`) + Gate 17 replay discharges a finite `step_bound` and
/// genuinely promotes the term to `ParetoAdmissionTier::ProofAdmitted`.
pub const DEFAULT_UCM_PROVE_BEHAVIORAL_AUTO_CHECKER_ID: &str = "noble-ucm-behavioral-auto/v1";

/// Pinned `checker_id` recorded by `noble ucm prove --auto` when real Lean 4.35 `Ext6` decoded
/// bounded-loop or disjoint-slice buffer refinement (`NobleNativeRefineExt6`) + O(1) `ByteArrayRef`
/// verification + Gate 17 replay discharges a finite `step_bound` and promotes to `ProofAdmitted`.
pub const DEFAULT_UCM_PROVE_BEHAVIORAL_EXT6_CHECKER_ID: &str = "noble-ucm-behavioral-auto-ext6/v1";

/// Error code: `--require-proof-admitted` was requested under `noble ucm prove --auto`, but
/// automated behavioral Lean 4.35 proof discharge could not be completed (refusing to silently
/// demote to `IntegrityAdmitted`).
pub const E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED: &str = "E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED";

/// Honest boundary admission note emitted by `noble ucm prove --auto` when full machine-code
/// behavioral Lean 4.35 (`NobleNativeRefineExt5.BehavioralScalarKernelCert`) refinement + Gate 17
/// replay succeeds.
pub const UCM_PROVE_BEHAVIORAL_AUTO_ADMISSION_NOTE: &str = "\
Auto-compiled via untrusted noble-lower, discharged by real Lean 4.35 \
NobleNativeRefineExt5.BehavioralScalarKernelCert (decoding and refining exact x86-64 machine \
bytes against the compiled-in pinned base meaning closure) into an NLD1 proof delta, and \
replayed live through #![no_std] NoStdLeanKernel via Gate 17 (verify_npkg_v3_embed_admitted) \
with keyless BLAKE3 exec_text+artifact pins and an exact decoded-instruction-count step_bound. \
Promoted to genuine ParetoAdmissionTier::ProofAdmitted \
(checker_id=noble-ucm-behavioral-auto/v1). Hint-loop-only certificates NEVER promote to \
ProofAdmitted; independent triple-kernel checks (nanoda_bin, con-ron, leanchecker-paranoid) \
did NOT run inline, so no NPC1 OptionBProof entry is written (nanoda_stack_bytes=0, \
con_ron_verified=false, leanchecker_verified=false), toolchain_pinned is recorded honestly, \
and live OS RX sealing remains strictly gated by SpecHandle / AdmittedStoreWorldRuntime \
(execution_admitted=false).";

/// Pinned `checker_id` recorded by `noble ucm prove --auto --multi-isa` when all 3 ISAs
/// (`x86_64`, `aarch64`, `riscv64`) pass Lean 4.35 `MultiIsaBehavioralCert` + Gate-17 replay.
pub const DEFAULT_UCM_PROVE_MULTI_ISA_CHECKER_ID: &str = "noble-ucm-behavioral-multi-isa/v1";

/// Closed union of machine-code-refining behavioral certificate kinds recorded by
/// `noble ucm prove --auto` (`Ext5` straight-line, `Ext6` decoded loop/buffer, or 3-ISA fat).
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
#[serde(untagged)]
pub enum BehavioralAutoCertKind {
    Ext5(Ext5BehavioralCertKind),
    Ext6(Ext6BehavioralCertKind),
    MultiIsaFat {
        isa_count: usize,
        archs: Vec<String>,
    },
}

/// Sealed linear witness minted ONLY after real Lean 4.35 `NobleNativeRefineExt5`/`Ext6`
/// behavioral `NLD1` elaboration AND live Gate 17 replay via `verify_npkg_v3_embed_admitted` with
/// `admitted=true`, `spec_verified=true`, `code_bound=true`, and a finite `step_bound < u64::MAX`.
///
/// Private fields prevent external forgery (`compile_fail,E0616` / `compile_fail,E0451`):
///
/// ```compile_fail,E0616
/// use noble_tools::ucm_prove_test_cli::BehavioralAutoProofWitness;
/// fn forge_field(w: BehavioralAutoProofWitness) -> u64 {
///     w.step_bound
/// }
/// ```
///
/// ```compile_fail,E0451
/// use noble_tools::native_refine_cli::Ext5BehavioralCertKind;
/// use noble_tools::ucm_prove_test_cli::{BehavioralAutoCertKind, BehavioralAutoProofWitness};
/// fn forge_literal() -> BehavioralAutoProofWitness {
///     BehavioralAutoProofWitness {
///         checker_id: "noble-ucm-behavioral-auto/v1",
///         step_bound: 1,
///         replayed_symbol_count: 1,
///         kernel_replay_steps: 1,
///         cert_kind: BehavioralAutoCertKind::Ext5(Ext5BehavioralCertKind::StraightLineExt5 {
///             ret_slot: 0,
///             stmt_count: 1,
///             code_len_bytes: 1,
///         }),
///         toolchain_pinned: false,
///     }
/// }
/// ```
#[derive(Debug)]
pub struct BehavioralAutoProofWitness {
    checker_id: &'static str,
    step_bound: u64,
    replayed_symbol_count: usize,
    kernel_replay_steps: u64,
    cert_kind: BehavioralAutoCertKind,
    toolchain_pinned: bool,
}

impl BehavioralAutoProofWitness {
    pub const fn checker_id(&self) -> &'static str {
        self.checker_id
    }
    pub const fn step_bound(&self) -> u64 {
        self.step_bound
    }
    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }
    pub const fn kernel_replay_steps(&self) -> u64 {
        self.kernel_replay_steps
    }
    pub fn cert_kind(&self) -> &BehavioralAutoCertKind {
        &self.cert_kind
    }
    pub const fn toolchain_pinned(&self) -> bool {
        self.toolchain_pinned
    }
}

/// Default canonical ISA tag for `noble ucm prove --auto`.
pub const DEFAULT_UCM_PROVE_AUTO_ISA: &str = "x86_64-baseline";

const AUTO_CODE_CHUNK_BYTES: usize = 16;
const AUTO_PROVE_CODE_DEF: &str = "NobleUcmAutoCode";
const AUTO_PROVE_TARGET_ROOT: &str = "NobleUcmAuto.code_ok";
const AUTO_PROVE_BASE_MAX_IN: u32 = 31;
const AUTO_PROVE_BASE_MAX_IE: u32 = 123;
const AUTO_IE_LIST_U8_TY: u32 = 87;
const AUTO_IE_CHUNKED_U8_TY: u32 = 88;
const AUTO_IE_PRED_FLAT: u32 = 96;
const AUTO_IE_PRED_CHUNKED: u32 = 107;
const AUTO_IE_LIST_NIL_U8: u32 = 114;
const AUTO_IE_LIST_NIL_CHUNK: u32 = 115;
const AUTO_IE_LIST_CONS_U8: u32 = 117;
const AUTO_IE_LIST_CONS_CHUNK: u32 = 118;
const AUTO_IE_OFNAT_U8: u32 = 120;
const AUTO_IE_UINT8_INST_OFNAT: u32 = 121;
const AUTO_IE_PRED_FLAT_OK: u32 = 122;
const AUTO_IE_PRED_CHUNKED_OK: u32 = 123;

const AUTO_PROVE_BASE_NDJSON: &str = concat!(
    "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Nat\"}}\n",
    "{\"il\":1,\"succ\":0}\n",
    "{\"ie\":0,\"sort\":1}\n",
    "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"zero\"}}\n",
    "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"succ\"}}\n",
    "{\"const\":{\"name\":1,\"us\":[]},\"ie\":1}\n",
    "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"n\"}}\n",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":4,\"type\":1},\"ie\":2}\n",
    "{\"in\":5,\"str\":{\"pre\":1,\"str\":\"rec\"}}\n",
    "{\"in\":6,\"str\":{\"pre\":0,\"str\":\"u\"}}\n",
    "{\"il\":2,\"param\":6}\n",
    "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"motive\"}}\n",
    "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"t\"}}\n",
    "{\"ie\":3,\"sort\":2}\n",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":8,\"type\":1},\"ie\":4}\n",
    "{\"in\":9,\"str\":{\"pre\":0,\"str\":\"zero\"}}\n",
    "{\"bvar\":0,\"ie\":5}\n",
    "{\"const\":{\"name\":2,\"us\":[]},\"ie\":6}\n",
    "{\"app\":{\"arg\":6,\"fn\":5},\"ie\":7}\n",
    "{\"in\":10,\"str\":{\"pre\":0,\"str\":\"succ\"}}\n",
    "{\"in\":11,\"str\":{\"pre\":0,\"str\":\"n_ih\"}}\n",
    "{\"bvar\":2,\"ie\":8}\n",
    "{\"app\":{\"arg\":5,\"fn\":8},\"ie\":9}\n",
    "{\"bvar\":3,\"ie\":10}\n",
    "{\"const\":{\"name\":3,\"us\":[]},\"ie\":11}\n",
    "{\"bvar\":1,\"ie\":12}\n",
    "{\"app\":{\"arg\":12,\"fn\":11},\"ie\":13}\n",
    "{\"app\":{\"arg\":13,\"fn\":10},\"ie\":14}\n",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":14,\"name\":11,\"type\":9},\"ie\":15}\n",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":15,\"name\":4,\"type\":1},\"ie\":16}\n",
    "{\"app\":{\"arg\":5,\"fn\":10},\"ie\":17}\n",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":17,\"name\":8,\"type\":1},\"ie\":18}\n",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":18,\"name\":10,\"type\":16},\"ie\":19}\n",
    "{\"forallE\":{\"binderInfo\":\"default\",\"body\":19,\"name\":9,\"type\":7},\"ie\":20}\n",
    "{\"forallE\":{\"binderInfo\":\"implicit\",\"body\":20,\"name\":7,\"type\":4},\"ie\":21}\n",
    "{\"ie\":22,\"lam\":{\"binderInfo\":\"default\",\"body\":12,\"name\":10,\"type\":16}}\n",
    "{\"ie\":23,\"lam\":{\"binderInfo\":\"default\",\"body\":22,\"name\":9,\"type\":7}}\n",
    "{\"ie\":24,\"lam\":{\"binderInfo\":\"default\",\"body\":23,\"name\":7,\"type\":4}}\n",
    "{\"app\":{\"arg\":5,\"fn\":12},\"ie\":25}\n",
    "{\"const\":{\"name\":5,\"us\":[2]},\"ie\":26}\n",
    "{\"app\":{\"arg\":10,\"fn\":26},\"ie\":27}\n",
    "{\"app\":{\"arg\":8,\"fn\":27},\"ie\":28}\n",
    "{\"app\":{\"arg\":12,\"fn\":28},\"ie\":29}\n",
    "{\"app\":{\"arg\":5,\"fn\":29},\"ie\":30}\n",
    "{\"app\":{\"arg\":30,\"fn\":25},\"ie\":31}\n",
    "{\"ie\":32,\"lam\":{\"binderInfo\":\"default\",\"body\":31,\"name\":4,\"type\":1}}\n",
    "{\"ie\":33,\"lam\":{\"binderInfo\":\"default\",\"body\":32,\"name\":10,\"type\":16}}\n",
    "{\"ie\":34,\"lam\":{\"binderInfo\":\"default\",\"body\":33,\"name\":9,\"type\":7}}\n",
    "{\"ie\":35,\"lam\":{\"binderInfo\":\"default\",\"body\":34,\"name\":7,\"type\":4}}\n",
    "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":1,\"isUnsafe\":false,\"levelParams\":[],",
    "\"name\":2,\"numFields\":0,\"numParams\":0,\"type\":1},{\"cidx\":1,\"induct\":1,",
    "\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"numFields\":1,\"numParams\":0,",
    "\"type\":2}],\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[6],",
    "\"name\":5,\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,",
    "\"rules\":[{\"ctor\":2,\"nfields\":0,\"rhs\":24},{\"ctor\":3,\"nfields\":1,\"rhs\":35}],",
    "\"type\":21}],\"types\":[{\"all\":[1],\"ctors\":[2,3],\"isRec\":true,",
    "\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":1,",
    "\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}\n",
    "{\"in\":12,\"str\":{\"pre\":0,\"str\":\"a\"}}\n",
    "{\"in\":13,\"str\":{\"pre\":0,\"str\":\"b\"}}\n",
    "{\"in\":14,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
    "{\"in\":15,\"str\":{\"pre\":0,\"str\":\"xs\"}}\n",
    "{\"in\":16,\"str\":{\"pre\":0,\"str\":\"inst\"}}\n",
    "{\"in\":17,\"str\":{\"pre\":0,\"str\":\"UInt8\"}}\n",
    "{\"in\":18,\"str\":{\"pre\":17,\"str\":\"mk\"}}\n",
    "{\"in\":19,\"str\":{\"pre\":0,\"str\":\"List\"}}\n",
    "{\"in\":20,\"str\":{\"pre\":19,\"str\":\"nil\"}}\n",
    "{\"in\":21,\"str\":{\"pre\":19,\"str\":\"cons\"}}\n",
    "{\"in\":22,\"str\":{\"pre\":0,\"str\":\"OfNat\"}}\n",
    "{\"in\":23,\"str\":{\"pre\":22,\"str\":\"mk\"}}\n",
    "{\"in\":24,\"str\":{\"pre\":22,\"str\":\"ofNat\"}}\n",
    "{\"in\":25,\"str\":{\"pre\":17,\"str\":\"instOfNat\"}}\n",
    "{\"in\":26,\"str\":{\"pre\":0,\"str\":\"Eq\"}}\n",
    "{\"in\":27,\"str\":{\"pre\":26,\"str\":\"refl\"}}\n",
    "{\"in\":28,\"str\":{\"pre\":0,\"str\":\"NobleUcmAutoCodeBoundFlat\"}}\n",
    "{\"in\":29,\"str\":{\"pre\":0,\"str\":\"NobleUcmAutoCodeBoundFlat_ok\"}}\n",
    "{\"in\":30,\"str\":{\"pre\":0,\"str\":\"NobleUcmAutoCodeBoundChunked\"}}\n",
    "{\"in\":31,\"str\":{\"pre\":0,\"str\":\"NobleUcmAutoCodeBoundChunked_ok\"}}\n",
    "{\"il\":3,\"succ\":2}\n",
    "{\"ie\":36,\"sort\":0}\n",
    "{\"ie\":37,\"sort\":3}\n",
    "{\"ie\":38,\"const\":{\"name\":17,\"us\":[]}}\n",
    "{\"ie\":39,\"forallE\":{\"binderInfo\":\"default\",\"body\":38,\"name\":4,\"type\":1}}\n",
    "{\"ie\":40,\"const\":{\"name\":18,\"us\":[]}}\n",
    "{\"inductive\":{\"types\":[{\"name\":17,\"levelParams\":[],\"type\":0,\"numParams\":0,",
    "\"numIndices\":0,\"all\":[17],\"ctors\":[18],\"numNested\":0,\"isRec\":false,",
    "\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":18,\"levelParams\":[],",
    "\"type\":39,\"induct\":17,\"cidx\":0,\"numParams\":0,\"numFields\":1,",
    "\"isUnsafe\":false}],\"recs\":[]}}\n",
    "{\"ie\":41,\"forallE\":{\"binderInfo\":\"default\",\"body\":37,\"name\":12,\"type\":37}}\n",
    "{\"ie\":42,\"const\":{\"name\":19,\"us\":[2]}}\n",
    "{\"ie\":43,\"app\":{\"arg\":5,\"fn\":42}}\n",
    "{\"ie\":44,\"forallE\":{\"binderInfo\":\"default\",\"body\":43,\"name\":12,\"type\":37}}\n",
    "{\"ie\":45,\"app\":{\"arg\":12,\"fn\":42}}\n",
    "{\"ie\":46,\"app\":{\"arg\":8,\"fn\":42}}\n",
    "{\"ie\":47,\"forallE\":{\"binderInfo\":\"default\",\"body\":46,\"name\":15,\"type\":45}}\n",
    "{\"ie\":48,\"forallE\":{\"binderInfo\":\"default\",\"body\":47,\"name\":14,\"type\":5}}\n",
    "{\"ie\":49,\"forallE\":{\"binderInfo\":\"default\",\"body\":48,\"name\":12,\"type\":37}}\n",
    "{\"inductive\":{\"types\":[{\"name\":19,\"levelParams\":[6],\"type\":41,\"numParams\":1,",
    "\"numIndices\":0,\"all\":[19],\"ctors\":[20,21],\"numNested\":0,\"isRec\":true,",
    "\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":20,\"levelParams\":[6],",
    "\"type\":44,\"induct\":19,\"cidx\":0,\"numParams\":1,\"numFields\":0,\"isUnsafe\":false},",
    "{\"name\":21,\"levelParams\":[6],\"type\":49,\"induct\":19,\"cidx\":1,\"numParams\":1,",
    "\"numFields\":2,\"isUnsafe\":false}],\"recs\":[]}}\n",
    "{\"ie\":50,\"forallE\":{\"binderInfo\":\"default\",\"body\":37,\"name\":4,\"type\":1}}\n",
    "{\"ie\":51,\"forallE\":{\"binderInfo\":\"default\",\"body\":50,\"name\":12,\"type\":37}}\n",
    "{\"ie\":52,\"const\":{\"name\":22,\"us\":[2]}}\n",
    "{\"ie\":53,\"app\":{\"arg\":8,\"fn\":52}}\n",
    "{\"ie\":54,\"app\":{\"arg\":12,\"fn\":53}}\n",
    "{\"ie\":55,\"forallE\":{\"binderInfo\":\"default\",\"body\":54,\"name\":14,\"type\":12}}\n",
    "{\"ie\":56,\"forallE\":{\"binderInfo\":\"default\",\"body\":55,\"name\":4,\"type\":1}}\n",
    "{\"ie\":57,\"forallE\":{\"binderInfo\":\"default\",\"body\":56,\"name\":12,\"type\":37}}\n",
    "{\"inductive\":{\"types\":[{\"name\":22,\"levelParams\":[6],\"type\":51,\"numParams\":2,",
    "\"numIndices\":0,\"all\":[22],\"ctors\":[23],\"numNested\":0,\"isRec\":false,",
    "\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":23,\"levelParams\":[6],",
    "\"type\":57,\"induct\":22,\"cidx\":0,\"numParams\":2,\"numFields\":1,",
    "\"isUnsafe\":false}],\"recs\":[]}}\n",
    "{\"ie\":58,\"app\":{\"arg\":12,\"fn\":52}}\n",
    "{\"ie\":59,\"app\":{\"arg\":5,\"fn\":58}}\n",
    "{\"ie\":60,\"forallE\":{\"binderInfo\":\"default\",\"body\":8,\"name\":16,\"type\":59}}\n",
    "{\"ie\":61,\"forallE\":{\"binderInfo\":\"default\",\"body\":60,\"name\":4,\"type\":1}}\n",
    "{\"ie\":62,\"forallE\":{\"binderInfo\":\"default\",\"body\":61,\"name\":12,\"type\":37}}\n",
    "{\"ie\":63,\"proj\":{\"idx\":0,\"struct\":5,\"typeName\":22}}\n",
    "{\"ie\":64,\"lam\":{\"binderInfo\":\"default\",\"body\":63,\"name\":16,\"type\":59}}\n",
    "{\"ie\":65,\"lam\":{\"binderInfo\":\"default\",\"body\":64,\"name\":4,\"type\":1}}\n",
    "{\"ie\":66,\"lam\":{\"binderInfo\":\"default\",\"body\":65,\"name\":12,\"type\":37}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[6],\"name\":24,\"safety\":\"safe\",\"type\":62,\"value\":66}}\n",
    "{\"ie\":67,\"const\":{\"name\":22,\"us\":[0]}}\n",
    "{\"ie\":68,\"app\":{\"arg\":38,\"fn\":67}}\n",
    "{\"ie\":69,\"app\":{\"arg\":5,\"fn\":68}}\n",
    "{\"ie\":70,\"forallE\":{\"binderInfo\":\"default\",\"body\":69,\"name\":4,\"type\":1}}\n",
    "{\"ie\":71,\"const\":{\"name\":23,\"us\":[0]}}\n",
    "{\"ie\":72,\"app\":{\"arg\":38,\"fn\":71}}\n",
    "{\"ie\":73,\"app\":{\"arg\":5,\"fn\":72}}\n",
    "{\"ie\":74,\"app\":{\"arg\":5,\"fn\":40}}\n",
    "{\"ie\":75,\"app\":{\"arg\":74,\"fn\":73}}\n",
    "{\"ie\":76,\"lam\":{\"binderInfo\":\"default\",\"body\":75,\"name\":4,\"type\":1}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":25,\"safety\":\"safe\",\"type\":70,\"value\":76}}\n",
    "{\"ie\":77,\"forallE\":{\"binderInfo\":\"default\",\"body\":36,\"name\":13,\"type\":12}}\n",
    "{\"ie\":78,\"forallE\":{\"binderInfo\":\"default\",\"body\":77,\"name\":14,\"type\":5}}\n",
    "{\"ie\":79,\"forallE\":{\"binderInfo\":\"default\",\"body\":78,\"name\":12,\"type\":3}}\n",
    "{\"ie\":80,\"const\":{\"name\":26,\"us\":[2]}}\n",
    "{\"ie\":81,\"app\":{\"arg\":12,\"fn\":80}}\n",
    "{\"ie\":82,\"app\":{\"arg\":5,\"fn\":81}}\n",
    "{\"ie\":83,\"app\":{\"arg\":5,\"fn\":82}}\n",
    "{\"ie\":84,\"forallE\":{\"binderInfo\":\"default\",\"body\":83,\"name\":14,\"type\":5}}\n",
    "{\"ie\":85,\"forallE\":{\"binderInfo\":\"default\",\"body\":84,\"name\":12,\"type\":3}}\n",
    "{\"inductive\":{\"types\":[{\"name\":26,\"levelParams\":[6],\"type\":79,\"numParams\":2,",
    "\"numIndices\":1,\"all\":[26],\"ctors\":[27],\"numNested\":0,\"isRec\":false,",
    "\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[{\"name\":27,\"levelParams\":[6],",
    "\"type\":85,\"induct\":26,\"cidx\":0,\"numParams\":2,\"numFields\":0,",
    "\"isUnsafe\":false}],\"recs\":[]}}\n",
    "{\"ie\":86,\"const\":{\"name\":19,\"us\":[0]}}\n",
    "{\"ie\":87,\"app\":{\"arg\":38,\"fn\":86}}\n",
    "{\"ie\":88,\"app\":{\"arg\":87,\"fn\":86}}\n",
    "{\"ie\":89,\"const\":{\"name\":26,\"us\":[1]}}\n",
    "{\"ie\":90,\"const\":{\"name\":27,\"us\":[1]}}\n",
    "{\"ie\":91,\"app\":{\"arg\":87,\"fn\":89}}\n",
    "{\"ie\":92,\"app\":{\"arg\":5,\"fn\":91}}\n",
    "{\"ie\":93,\"app\":{\"arg\":5,\"fn\":92}}\n",
    "{\"ie\":94,\"forallE\":{\"binderInfo\":\"default\",\"body\":36,\"name\":15,\"type\":87}}\n",
    "{\"ie\":95,\"lam\":{\"binderInfo\":\"default\",\"body\":93,\"name\":15,\"type\":87}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":28,\"safety\":\"safe\",\"type\":94,\"value\":95}}\n",
    "{\"ie\":96,\"const\":{\"name\":28,\"us\":[]}}\n",
    "{\"ie\":97,\"app\":{\"arg\":5,\"fn\":96}}\n",
    "{\"ie\":98,\"forallE\":{\"binderInfo\":\"default\",\"body\":97,\"name\":15,\"type\":87}}\n",
    "{\"ie\":99,\"app\":{\"arg\":87,\"fn\":90}}\n",
    "{\"ie\":100,\"app\":{\"arg\":5,\"fn\":99}}\n",
    "{\"ie\":101,\"lam\":{\"binderInfo\":\"default\",\"body\":100,\"name\":15,\"type\":87}}\n",
    "{\"thm\":{\"levelParams\":[],\"name\":29,\"type\":98,\"value\":101}}\n",
    "{\"ie\":102,\"app\":{\"arg\":88,\"fn\":89}}\n",
    "{\"ie\":103,\"app\":{\"arg\":5,\"fn\":102}}\n",
    "{\"ie\":104,\"app\":{\"arg\":5,\"fn\":103}}\n",
    "{\"ie\":105,\"forallE\":{\"binderInfo\":\"default\",\"body\":36,\"name\":15,\"type\":88}}\n",
    "{\"ie\":106,\"lam\":{\"binderInfo\":\"default\",\"body\":104,\"name\":15,\"type\":88}}\n",
    "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":30,\"safety\":\"safe\",\"type\":105,\"value\":106}}\n",
    "{\"ie\":107,\"const\":{\"name\":30,\"us\":[]}}\n",
    "{\"ie\":108,\"app\":{\"arg\":5,\"fn\":107}}\n",
    "{\"ie\":109,\"forallE\":{\"binderInfo\":\"default\",\"body\":108,\"name\":15,\"type\":88}}\n",
    "{\"ie\":110,\"app\":{\"arg\":88,\"fn\":90}}\n",
    "{\"ie\":111,\"app\":{\"arg\":5,\"fn\":110}}\n",
    "{\"ie\":112,\"lam\":{\"binderInfo\":\"default\",\"body\":111,\"name\":15,\"type\":88}}\n",
    "{\"thm\":{\"levelParams\":[],\"name\":31,\"type\":109,\"value\":112}}\n",
    "{\"ie\":113,\"const\":{\"name\":20,\"us\":[0]}}\n",
    "{\"ie\":114,\"app\":{\"arg\":38,\"fn\":113}}\n",
    "{\"ie\":115,\"app\":{\"arg\":87,\"fn\":113}}\n",
    "{\"ie\":116,\"const\":{\"name\":21,\"us\":[0]}}\n",
    "{\"ie\":117,\"app\":{\"arg\":38,\"fn\":116}}\n",
    "{\"ie\":118,\"app\":{\"arg\":87,\"fn\":116}}\n",
    "{\"ie\":119,\"const\":{\"name\":24,\"us\":[0]}}\n",
    "{\"ie\":120,\"app\":{\"arg\":38,\"fn\":119}}\n",
    "{\"ie\":121,\"const\":{\"name\":25,\"us\":[]}}\n",
    "{\"ie\":122,\"const\":{\"name\":29,\"us\":[]}}\n",
    "{\"ie\":123,\"const\":{\"name\":31,\"us\":[]}}\n"
);

/// Pinned `checker_id` recorded by `noble ucm test`.
pub const DEFAULT_UCM_TEST_CHECKER_ID: &str = "noble-ucm-flat-eval/v1";

/// Pinned canonical ISA tag recorded by `noble ucm test`.
pub const DEFAULT_UCM_TEST_ISA: &str = "x86_64-baseline";

/// Default `checker_id` recorded by `noble ucm prove` when `--checker-id` is omitted.
pub const DEFAULT_UCM_PROVE_CHECKER_ID: &str = "noble-pcc/4.35";

/// Domain separator for deterministic `noble ucm test` input digests.
pub const UCM_TEST_INPUT_DOMAIN: &[u8] = b"noble-ucm-test-inputs/v1\0";

/// Domain separator for deterministic `noble ucm test` output digests.
pub const UCM_TEST_OUTPUT_DOMAIN: &[u8] = b"noble-ucm-test-output/v1\0";

/// Domain-separated sentinel `spec_id` keying `NPC1` `PureTest` entries independently of mutable
/// `TermBinding.spec_id` or alias sort order.
pub const UCM_PURE_TEST_SPEC_DOMAIN: &[u8] = b"noble-ucm-pure-test-spec/v1\0";

/// Maximum scalar u64 arguments accepted by `noble ucm test --args`.
pub const MAX_UCM_TEST_ARGS: usize = 6;

/// Honest boundary admission note emitted by `noble ucm prove`.
pub const UCM_PROVE_ADMISSION_NOTE: &str = "\
Structural .npkg v3 and NLD1 wire verification, NPC1 cache ingestion, and StructuralUnadmitted \
Pareto indexing only; .npkg v3 binding is verified structurally by frozen spec_id/abi_id/isa/nld1 \
(not dag_root-to-code semantic refinement), and kernel verification flags are recorded as \
caller-supplied NPC1 metadata pending live Gate 17 replay (execution_admitted=false). Executable \
RX sealing remains strictly gated by typed Gate 17 .npkg v3 admission.";

/// Fail-closed error code: `noble ucm test` AST evaluation trapped or required memory regions.
pub const E_NUCM_TEST_EVAL_FAILED: &str = "E_NUCM_TEST_EVAL_FAILED";

/// Fail-closed error code: term lacks frozen `spec_id`, sibling aliases conflict, or `--spec-id`
/// conflicts with term `binding.spec_id` / `.npkg` v3 header.
pub const E_NUCM_PROVE_SPEC_MISMATCH: &str = "E_NUCM_PROVE_SPEC_MISMATCH";

/// Fail-closed error code: `--abi-id` conflicts with `.npkg` v3 container `abi_id`.
pub const E_NUCM_PROVE_ABI_MISMATCH: &str = "E_NUCM_PROVE_ABI_MISMATCH";

/// Fail-closed error code: symlink rejected while reading `--npkg` or `--proof-nld1`.
pub const E_NUCM_PROVE_SYMLINK: &str = "E_NUCM_PROVE_SYMLINK";

/// Fail-closed error code: `--admit-policy` JSON or `--lms-pubkey` / `--base-ndjson` invalid.
pub const E_NUCM_PROVE_POLICY_INVALID: &str = "E_NUCM_PROVE_POLICY_INVALID";

/// Fail-closed error code: `noble ucm compile` failed projecting or lowering an NFD1 term.
pub const E_NUCM_COMPILE_FAILED: &str = "E_NUCM_COMPILE_FAILED";

/// Fail-closed error code: `--auto` compiled machine code exceeds the `NoStdLeanKernel`
/// `max_depth = 512` byte-list nesting cap before allocating an NLD1 witness buffer.
pub const E_NUCM_AUTO_CODE_TOO_LARGE: &str = "E_NUCM_AUTO_CODE_TOO_LARGE";

/// Upfront compiled-code byte cap for `--auto` code-binding NLD1 encoding under `max_depth = 512`,
/// enforced BEFORE allocating `code.len() * 140`.
#[must_use]
pub const fn auto_prove_max_code_bytes(layout: ByteListLayout) -> usize {
    match layout {
        ByteListLayout::FlatU8 => LIVE_ADMIT_KERNEL_LIMITS.max_depth,
        ByteListLayout::ChunkedListU8 => LIVE_ADMIT_KERNEL_LIMITS.max_depth * AUTO_CODE_CHUNK_BYTES,
        ByteListLayout::Blake3ByteArrayRef => 16 * 1024 * 1024,
    }
}

const MAX_ADMIT_POLICY_BYTES: usize = 1_048_576;
const MAX_LMS_PUBKEY_FILE_BYTES: usize = 4096;
const MAX_PROVE_BASE_NDJSON_BYTES: usize = 64 * 1024 * 1024;

const LIVE_ADMIT_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 20_000_000,
    max_depth: 512,
    max_expr_nodes: 1_000_000,
    max_decls: 100_000,
};

const UCM_TEST_USAGE: &str = "\
usage: noble ucm test <path|#hash> --store <dir> [--args <u64,...>] \
[--branch main] [--no-cache] [--json]";

const UCM_PROVE_USAGE: &str = "\
usage: noble ucm prove <path|#hash> --store <dir> \
(--auto [--isa x86_64-baseline] [--code-layout chunked_u8|flat_u8|blake3_bytearray_ref] \
[--lean-olean-dir <dir>] [--bytearray-ref] [--multi-isa] [--require-proof-admitted] \
[--spec-id <hex64>] | \
--npkg <file.npkg> --proof-nld1 <file.nld1> --isa <isa> --step-bound <N> --stack-bytes <B> \
--nanoda-stack <B> --con-ron-verified <bool> --leanchecker-verified <bool> \
[--checker-id <id>] [--spec-id <hex64>] [--abi-id <hex64>] [--ct <0..2>] \
[--admit-policy <policy.json> (--lms-pubkey <pubkey.bin|hex> | \
--keyless-exec-blake3 <hex64> --keyless-artifact-blake3 <hex64>) --base-ndjson <base.ndjson>]) \
[--branch main] [--json]";

const UCM_GC_USAGE: &str =
    "usage: noble ucm gc --store <dir> [--keep-last <N>] [--dry-run] [--json]";

const UCM_COMPILE_USAGE: &str =
    "usage: noble ucm compile <path|#hash> --store <dir> --out <out.bin> [--branch main] [--json]";

const TEST_VALUE_FLAGS: &[&str] = &["--store", "--args", "--branch"];

const PROVE_VALUE_FLAGS: &[&str] = &[
    "--store",
    "--npkg",
    "--proof-nld1",
    "--isa",
    "--code-layout",
    "--step-bound",
    "--stack-bytes",
    "--nanoda-stack",
    "--con-ron-verified",
    "--leanchecker-verified",
    "--checker-id",
    "--spec-id",
    "--abi-id",
    "--ct",
    "--admit-policy",
    "--lms-pubkey",
    "--keyless-exec-blake3",
    "--keyless-artifact-blake3",
    "--base-ndjson",
    "--lean-olean-dir",
    "--branch",
];

const GC_VALUE_FLAGS: &[&str] = &["--store", "--keep-last"];

const COMPILE_VALUE_FLAGS: &[&str] = &["--store", "--out", "--branch"];

// ---------------------------------------------------------------------------
// Shared strict flag helpers, symlink-safe I/O, and error mapping
// ---------------------------------------------------------------------------

fn reject_flag_like_value(val: &str, flag: &str, cmd: &str) -> Result<(), UcmCliError> {
    if val.is_empty() {
        return Err(ucm_usage_err(format!(
            "{flag} requires a non-empty value for `{cmd}`"
        )));
    }
    if val.starts_with('-') {
        return Err(ucm_usage_err(format!(
            "{flag} received flag-like value `{val}` for `{cmd}`"
        )));
    }
    Ok(())
}

struct FlagScanSpec<'a> {
    cmd: &'a str,
    usage: &'a str,
    value_flags: &'a [&'a str],
    bool_flags: &'a [&'a str],
    max_positionals: usize,
}

struct FlagScanResult {
    positionals: Vec<String>,
    format: UcmOutputFormat,
}

fn scan_cli_flags(
    args: &[String],
    spec: &FlagScanSpec<'_>,
    mut on_value: impl FnMut(&str, &str) -> Result<(), UcmCliError>,
    mut on_bool: impl FnMut(&str) -> Result<(), UcmCliError>,
) -> Result<Option<FlagScanResult>, UcmCliError> {
    let mut positionals: Vec<String> = Vec::new();
    let mut json_seen = false;
    let mut format = UcmOutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "-h" | "--help" => {
                println!("{}", spec.usage);
                return Ok(None);
            }
            "--json" => {
                if json_seen {
                    return Err(ucm_usage_err(format!(
                        "duplicate --json for `{}`",
                        spec.cmd
                    )));
                }
                json_seen = true;
                format = UcmOutputFormat::Json;
                i = i.saturating_add(1);
            }
            flag if spec.bool_flags.contains(&flag) => {
                on_bool(flag)?;
                i = i.saturating_add(1);
            }
            flag if spec.value_flags.contains(&flag) => {
                let val = args.get(i.saturating_add(1)).ok_or_else(|| {
                    ucm_usage_err(format!("{flag} requires a value for `{}`", spec.cmd))
                })?;
                on_value(flag, val)?;
                i = i.saturating_add(2);
            }
            other => {
                if let Some((flag, val)) = other.split_once('=') {
                    if spec.value_flags.contains(&flag) {
                        on_value(flag, val)?;
                        i = i.saturating_add(1);
                        continue;
                    }
                }
                if other.starts_with('-') {
                    return Err(ucm_usage_err(format!(
                        "unknown flag `{other}` for `{}`",
                        spec.cmd
                    )));
                }
                if other.is_empty() || positionals.len() >= spec.max_positionals {
                    return Err(ucm_usage_err(spec.usage));
                }
                positionals.push(other.to_string());
                i = i.saturating_add(1);
            }
        }
    }
    Ok(Some(FlagScanResult {
        positionals,
        format,
    }))
}

fn parse_test_args_csv(raw: &str) -> Result<Vec<u64>, UcmCliError> {
    let mut out: Vec<u64> = Vec::with_capacity(MAX_UCM_TEST_ARGS);
    for part in raw.split(',') {
        if part.is_empty() {
            return Err(ucm_usage_err(format!(
                "invalid --args `{raw}`: empty element in CSV"
            )));
        }
        if out.len() >= MAX_UCM_TEST_ARGS {
            return Err(ucm_usage_err(format!(
                "invalid --args `{raw}`: at most {MAX_UCM_TEST_ARGS} u64 arguments are supported"
            )));
        }
        out.push(parse_u64_strict(part, "--args")?);
    }
    Ok(out)
}

const MERKLE_WORLD_ERROR_CODES: &[&str] = &[
    E_MERKLE_WORLD_MAGIC,
    E_MERKLE_WORLD_KIND,
    E_MERKLE_WORLD_TRUNCATED,
    E_MERKLE_WORLD_TRAILING_BYTES,
    E_MERKLE_WORLD_BLOB_NOT_FOUND,
    E_MERKLE_WORLD_MAX_DEPTH,
    E_MERKLE_WORLD_INVALID_BITMAP,
    E_MERKLE_WORLD_INVALID_CANDIDATE,
    E_MERKLE_WORLD_INVALID_GENERATION,
    E_MERKLE_WORLD_KEY_MISMATCH,
    E_MERKLE_WORLD_MVCC_DOWNGRADE,
    E_MERKLE_WORLD_MVCC_DIVERGED,
    E_MERKLE_WORLD_LIMIT_EXCEEDED,
    E_MERKLE_WORLD_CORRUPT_PARETO,
    E_MERKLE_WORLD_EQUIV_CONFLICT,
    E_MERKLE_WORLD_INVALID_PATH,
    E_MERKLE_WORLD_INVALID_NPKG,
    E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
    E_MERKLE_WORLD_UNADMITTED_CANDIDATE,
];

fn map_prove_test_store_err(err: StoreError) -> UcmCliError {
    if let StoreError::Storage(ref msg) = err {
        if let Some(&code) = MERKLE_WORLD_ERROR_CODES
            .iter()
            .find(|&&code| msg.starts_with(code))
        {
            return UcmCliError::fail(code, msg.clone());
        }
    }
    map_npc1_store_err(err)
}

fn verify_and_open_existing_stores(
    store_dir: &Path,
) -> Result<(PathBuf, LocalOfflineStore, ShardedDiskBlobStore), UcmCliError> {
    let resolved = resolve_out_dir_path(store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    verify_existing_dir_no_symlinks(&resolved).map_err(|e| {
        UcmCliError::fail(E_NUCM_STORE, format!("store dir missing or invalid: {e}"))
    })?;
    let ucm_store = LocalOfflineStore::open_existing(resolved.clone())
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let sharded = ShardedDiskBlobStore::open_existing(resolved.join("blobs"))
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    Ok((resolved, ucm_store, sharded))
}

fn is_symlink_core_err(err: &CoreError) -> bool {
    match err {
        CoreError::Transport(inner) => inner.starts_with("symlink "),
        CoreError::InvalidDigest(_)
        | CoreError::InvalidAuthor(_)
        | CoreError::InvalidDocKey(_)
        | CoreError::BundleTooLarge { actual: _, max: _ }
        | CoreError::ArtifactTooLarge { actual: _, max: _ }
        | CoreError::WitnessTooLarge { actual: _, max: _ }
        | CoreError::DuplicateJsonKey(_)
        | CoreError::MalformedJson(_)
        | CoreError::InvalidArtifactHex(_)
        | CoreError::ArtifactHashMismatch {
            expected: _,
            actual: _,
        }
        | CoreError::BundleHashMismatch {
            expected: _,
            actual: _,
        }
        | CoreError::AdmissionViolation {
            code: _,
            message: _,
        }
        | CoreError::EligibilityRejected(_)
        | CoreError::LayoutValidationFailed {
            code: _,
            message: _,
        }
        | CoreError::Verifier(_) => false,
    }
}

fn read_input_file_nofollow(
    path: &Path,
    max_bytes: usize,
    label: &str,
) -> Result<Vec<u8>, UcmCliError> {
    let resolved = resolve_out_dir_path(path)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid path for {label}: {e}")))?;
    reject_symlink_in_path(&resolved, false).map_err(|e| {
        let code = if is_symlink_core_err(&e) {
            E_NUCM_PROVE_SYMLINK
        } else {
            E_NUCM_IO
        };
        UcmCliError::fail(code, format!("symlink check failed for {label}: {e}"))
    })?;
    read_regular_file_nofollow(&resolved, max_bytes).map_err(|err| match err {
        ReadRegularFileError::SymlinkAttack(msg) => UcmCliError::fail(
            E_NUCM_PROVE_SYMLINK,
            format!("symlink rejected for {label}: {msg}"),
        ),
        ReadRegularFileError::Other => UcmCliError::fail(
            E_NUCM_IO,
            format!(
                "failed reading regular {label} `{}` within {max_bytes} bytes",
                path.display()
            ),
        ),
    })
}

fn compute_test_input_digest(args: &[u64]) -> Result<Blake3Hex32, UcmCliError> {
    let len_u32 = u32::try_from(args.len())
        .map_err(|_| ucm_usage_err("too many --args for u32 length prefix"))?;
    let cap = UCM_TEST_INPUT_DOMAIN
        .len()
        .saturating_add(4)
        .saturating_add(args.len().saturating_mul(8));
    let mut buf = Vec::with_capacity(cap);
    buf.extend_from_slice(UCM_TEST_INPUT_DOMAIN);
    buf.extend_from_slice(&len_u32.to_le_bytes());
    for &arg in args {
        buf.extend_from_slice(&arg.to_le_bytes());
    }
    Ok(Blake3Hex32::of_bytes(&buf))
}

fn compute_test_output_digest(ret_val: u64) -> Blake3Hex32 {
    let mut buf = Vec::with_capacity(UCM_TEST_OUTPUT_DOMAIN.len().saturating_add(8));
    buf.extend_from_slice(UCM_TEST_OUTPUT_DOMAIN);
    buf.extend_from_slice(&ret_val.to_le_bytes());
    Blake3Hex32::of_bytes(&buf)
}

// ---------------------------------------------------------------------------
// 1. `noble ucm test`
// ---------------------------------------------------------------------------

struct TestCliArgs {
    selector: String,
    store_dir: PathBuf,
    args: Option<Vec<u64>>,
    branch: BranchName,
    no_cache: bool,
    format: UcmOutputFormat,
}

struct TestFlagAcc {
    store: Option<PathBuf>,
    args_csv: Option<String>,
    branch: Option<String>,
}

fn assign_test_flag(
    acc: &mut TestFlagAcc,
    flag: &str,
    val: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    reject_flag_like_value(val, flag, cmd)?;
    match flag {
        "--store" => assign_once_path(&mut acc.store, val, flag, cmd),
        "--args" => assign_once_str(&mut acc.args_csv, val, flag, cmd),
        "--branch" => assign_once_str(&mut acc.branch, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

fn finish_test_cli_args(
    mut positionals: Vec<String>,
    acc: TestFlagAcc,
    no_cache: bool,
    format: UcmOutputFormat,
) -> Result<TestCliArgs, UcmCliError> {
    let cmd = "noble ucm test";
    if positionals.len() != 1 {
        return Err(ucm_usage_err(UCM_TEST_USAGE));
    }
    let store_dir = require_path_opt(&acc.store, "--store <dir>", cmd)?;
    let args = match acc.args_csv.as_deref() {
        Some(csv) => Some(parse_test_args_csv(csv)?),
        None => None,
    };
    let branch = parse_branch_opt(acc.branch.as_deref())?;
    Ok(TestCliArgs {
        selector: positionals.remove(0),
        store_dir,
        args,
        branch,
        no_cache,
        format,
    })
}

fn parse_test_cli_args(args: &[String]) -> Result<Option<TestCliArgs>, UcmCliError> {
    let cmd = "noble ucm test";
    let mut acc = TestFlagAcc {
        store: None,
        args_csv: None,
        branch: None,
    };
    let mut no_cache = false;
    let spec = FlagScanSpec {
        cmd,
        usage: UCM_TEST_USAGE,
        value_flags: TEST_VALUE_FLAGS,
        bool_flags: &["--no-cache"],
        max_positionals: 2,
    };
    let Some(scanned) = scan_cli_flags(
        args,
        &spec,
        |flag, val| assign_test_flag(&mut acc, flag, val, cmd),
        |flag| match flag {
            "--no-cache" => {
                if no_cache {
                    return Err(ucm_usage_err(format!("duplicate --no-cache for `{cmd}`")));
                }
                no_cache = true;
                Ok(())
            }
            other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
        },
    )?
    else {
        return Ok(None);
    };
    Ok(Some(finish_test_cli_args(
        scanned.positionals,
        acc,
        no_cache,
        scanned.format,
    )?))
}

fn resolve_exact_arity_args(
    supplied: Option<&[u64]>,
    expected_arity: usize,
    term_path: &str,
) -> Result<Vec<u64>, UcmCliError> {
    match supplied {
        Some(args) => {
            if args.len() != expected_arity {
                return Err(ucm_usage_err(format!(
                    "--args provided {} value(s) but term `{term_path}` requires exact arity \
                     {expected_arity}",
                    args.len()
                )));
            }
            Ok(args.to_vec())
        }
        None => {
            if expected_arity == 0 {
                Ok(Vec::new())
            } else {
                Err(ucm_usage_err(format!(
                    "missing required `--args` for term `{term_path}` (exact arity \
                     {expected_arity}; zero-padding is disabled)"
                )))
            }
        }
    }
}

struct TestRunOutcome {
    output_digest: Blake3Hex32,
    return_value: Option<u64>,
    step_count: u64,
    cache_hit: bool,
    cache_root: Option<Blake3Hex32>,
    cache_note: &'static str,
}

fn try_lookup_pure_test_cache(
    sharded: &ShardedDiskBlobStore,
    resolved_store: &Path,
    key: &ProofCacheKey,
    input_digest: &Blake3Hex32,
) -> Result<Option<TestRunOutcome>, UcmCliError> {
    let cache_root = read_proof_cache_root_file(resolved_store)
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let Some(ref root_digest) = cache_root else {
        return Ok(None);
    };
    let Some(entry) =
        get_proof_cache_entry(sharded, Some(root_digest), key).map_err(map_prove_test_store_err)?
    else {
        return Ok(None);
    };
    match entry.payload() {
        ProofCachePayload::PureTest {
            input_digest: cached_in,
            output_digest: cached_out,
            passed,
            step_count,
        } => {
            if cached_in != input_digest {
                return Err(UcmCliError::fail(
                    E_NPC1_KEY_MISMATCH,
                    format!(
                        "cached PureTest input_digest `{}` disagrees with computed `{}`",
                        cached_in.to_hex(),
                        input_digest.to_hex()
                    ),
                ));
            }
            if !*passed {
                return Err(UcmCliError::fail(
                    E_NUCM_TEST_EVAL_FAILED,
                    "cached PureTest entry recorded passed=false",
                ));
            }
            Ok(Some(TestRunOutcome {
                output_digest: cached_out.clone(),
                return_value: None,
                step_count: *step_count,
                cache_hit: true,
                cache_root,
                cache_note: "O(1) NPC1 PureTest cache hit skipped re-evaluation",
            }))
        }
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: _,
            proof_nld1_blob: _,
            semantics_blake3: _,
            nanoda_stack_bytes: _,
            con_ron_verified: _,
            leanchecker_verified: _,
            proven_step_bound: _,
            proven_stack_bytes: _,
        }
        | ProofCachePayload::SiliconFuzz {
            calls_executed: _,
            guard_page_prot_none: _,
            stack_poison_pattern: _,
            mismatches: _,
        } => Err(UcmCliError::fail(
            E_NPC1_KEY_MISMATCH,
            "unexpected non-PureTest payload returned for PureTest cache key",
        )),
    }
}

fn eval_reconstructed_term(
    reconstructed: &noble_verify_ext::flat_ssa_dag::ReconstructedStoreWorldProg,
    term_path: &str,
    args: &[u64],
) -> Result<(u64, u64), UcmCliError> {
    let fn_name = derive_view_fn_name(term_path);
    let rendered = render_store_world_prog_view(reconstructed, DagViewStyle::Nssa, &fn_name)
        .map_err(|e| {
            UcmCliError::fail(
                E_NUCM_TEST_EVAL_FAILED,
                format!("failed projecting NFD1 term `{term_path}` for evaluation: {e}"),
            )
        })?;
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(&rendered, &resolver).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_TEST_EVAL_FAILED,
            format!("failed lifting NFD1 term `{term_path}` for evaluation: {e}"),
        )
    })?;
    if prog.arity() != args.len() {
        return Err(ucm_usage_err(format!(
            "--args provided {} value(s) but lifted term `{term_path}` has arity {}",
            args.len(),
            prog.arity()
        )));
    }
    let raw_steps = prog.body().stmt_count();
    let ast_stmt_count = match u64::try_from(raw_steps) {
        Ok(0) => 1u64,
        Ok(n) => n,
        Err(_) => u64::MAX,
    };
    let ret_val = eval_store_world_ast_flat_regions(&prog, args, &mut [], MAX_EVAL_FOR_ITERS)
        .map_err(|e| {
            UcmCliError::fail(
                E_NUCM_TEST_EVAL_FAILED,
                format!(
                    "deterministic evaluation of `{term_path}` failed ({}): {}",
                    e.code, e.message
                ),
            )
        })?;
    Ok((ret_val, ast_stmt_count))
}

fn persist_pure_test_entry(
    sharded: &mut ShardedDiskBlobStore,
    resolved_store: &Path,
    key: ProofCacheKey,
    input_digest: Blake3Hex32,
    output_digest: Blake3Hex32,
    step_count: u64,
) -> Result<Blake3Hex32, UcmCliError> {
    let payload = ProofCachePayload::PureTest {
        input_digest,
        output_digest,
        passed: true,
        step_count,
    };
    let entry = ProofCacheEntry::new(key, payload).map_err(map_prove_test_store_err)?;
    let root_lock = ProofCacheRootLock::acquire_existing(resolved_store)
        .map_err(|e| map_lock_acquire_err(e, "proof cache root lock"))?;
    let current_root = root_lock
        .read_root()
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, format!("read proof cache root: {e}")))?;
    let receipt = put_proof_cache_entry(sharded, current_root.as_ref(), &entry)
        .map_err(map_prove_test_store_err)?;
    root_lock
        .write_root(receipt.new_cache_root())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("write proof cache root: {e}")))?;
    Ok(receipt.new_cache_root().clone())
}

struct TestMissInputs<'a> {
    resolved_store: &'a Path,
    reconstructed: &'a noble_verify_ext::flat_ssa_dag::ReconstructedStoreWorldProg,
    term_path: &'a str,
    resolved_args: &'a [u64],
    no_cache: bool,
    input_digest: &'a Blake3Hex32,
}

fn execute_test_miss(
    sharded: &mut ShardedDiskBlobStore,
    miss: &TestMissInputs<'_>,
    key: ProofCacheKey,
) -> Result<TestRunOutcome, UcmCliError> {
    let (ret_val, step_count) =
        eval_reconstructed_term(miss.reconstructed, miss.term_path, miss.resolved_args)?;
    let output_digest = compute_test_output_digest(ret_val);
    let (cache_root, cache_note) = if miss.no_cache {
        let existing_root = read_proof_cache_root_file(miss.resolved_store)
            .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
        (
            existing_root,
            "re-evaluated with --no-cache (NPC1 cache not updated)",
        )
    } else {
        let new_root = persist_pure_test_entry(
            sharded,
            miss.resolved_store,
            key,
            miss.input_digest.clone(),
            output_digest.clone(),
            step_count,
        )?;
        (
            Some(new_root),
            "evaluated deterministically and stored NPC1 PureTest receipt",
        )
    };
    Ok(TestRunOutcome {
        output_digest,
        return_value: Some(ret_val),
        step_count,
        cache_hit: false,
        cache_root,
        cache_note,
    })
}

struct TestReportData<'a> {
    inp: &'a TestCliArgs,
    term_path: &'a str,
    dag_root: &'a Blake3Hex32,
    binding_spec_id: Option<&'a Blake3Hex32>,
    cache_key_spec_id: &'a Blake3Hex32,
    resolved_args: &'a [u64],
    input_digest: &'a Blake3Hex32,
    outcome: &'a TestRunOutcome,
}

/// CLI entrypoint for `noble ucm test`.
pub fn run_ucm_test_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_test_cli_args(args)? else {
        return Ok(());
    };
    let (resolved_store, ucm_store, mut sharded) = verify_and_open_existing_stores(&inp.store_dir)?;
    let (_head, snap) = load_branch_snapshot(&ucm_store, &resolved_store, &inp.branch)?;
    let (term_path, binding, _aliases) = resolve_term_selector(&snap, &inp.selector)?;

    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex()).map_err(map_flat_err)?;
    let reconstructed = get_store_world_prog_dag(&sharded, &binding.dag_blob, expected_root)
        .map_err(map_prove_test_store_err)?;

    let resolved_args =
        resolve_exact_arity_args(inp.args.as_deref(), reconstructed.arity, &term_path)?;
    let input_digest = compute_test_input_digest(&resolved_args)?;
    let cache_key_spec_id = Blake3Hex32::of_bytes(UCM_PURE_TEST_SPEC_DOMAIN);
    let key = ProofCacheKey {
        dag_root: binding.dag_root.clone(),
        spec_id: cache_key_spec_id.clone(),
        abi_id: input_digest.clone(),
        checker_id: DEFAULT_UCM_TEST_CHECKER_ID.to_string(),
        isa_tag: DEFAULT_UCM_TEST_ISA.to_string(),
        kind: ProofCacheKind::PureTest,
    };

    let cached_opt = if inp.no_cache {
        None
    } else {
        try_lookup_pure_test_cache(&sharded, &resolved_store, &key, &input_digest)?
    };
    let outcome = match cached_opt {
        Some(hit) => hit,
        None => execute_test_miss(
            &mut sharded,
            &TestMissInputs {
                resolved_store: &resolved_store,
                reconstructed: &reconstructed,
                term_path: &term_path,
                resolved_args: &resolved_args,
                no_cache: inp.no_cache,
                input_digest: &input_digest,
            },
            key,
        )?,
    };

    emit_test_report(&TestReportData {
        inp: &inp,
        term_path: &term_path,
        dag_root: &binding.dag_root,
        binding_spec_id: binding.spec_id.as_ref(),
        cache_key_spec_id: &cache_key_spec_id,
        resolved_args: &resolved_args,
        input_digest: &input_digest,
        outcome: &outcome,
    })
}

fn emit_test_report(data: &TestReportData<'_>) -> Result<(), UcmCliError> {
    let return_value_note = if data.outcome.cache_hit {
        Some("omitted_on_cache_hit_output_digest_verified")
    } else {
        None
    };
    let json_val = json!({
        "schema": UCM_TEST_SCHEMA_V1,
        "ok": true,
        "branch": data.inp.branch.as_str(),
        "term_path": data.term_path,
        "dag_root": data.dag_root.to_hex(),
        "spec_id": data.binding_spec_id.map(Blake3Hex32::to_hex),
        "cache_key_spec_id": data.cache_key_spec_id.to_hex(),
        "cache_key_abi_id": data.input_digest.to_hex(),
        "checker_id": DEFAULT_UCM_TEST_CHECKER_ID,
        "isa_tag": DEFAULT_UCM_TEST_ISA,
        "args": data.resolved_args,
        "input_digest": data.input_digest.to_hex(),
        "output_digest": data.outcome.output_digest.to_hex(),
        "return_value": data.outcome.return_value,
        "return_value_note": return_value_note,
        "step_count": data.outcome.step_count,
        "ast_stmt_count": data.outcome.step_count,
        "step_count_kind": "static_ast_stmt_count",
        "cache_hit": data.outcome.cache_hit,
        "no_cache": data.inp.no_cache,
        "cache_root": data.outcome.cache_root.as_ref().map(Blake3Hex32::to_hex),
        "cache_note": data.outcome.cache_note,
        "execution_admitted": false,
    });
    let ret_display = match data.outcome.return_value {
        Some(v) => v.to_string(),
        None => "cached (output_digest verified)".to_string(),
    };
    let cache_root_display = match &data.outcome.cache_root {
        Some(r) => r.to_hex(),
        None => "none".to_string(),
    };
    let rows = [
        ("branch", data.inp.branch.as_str().to_string()),
        ("term_path", data.term_path.to_string()),
        ("dag_root", data.dag_root.to_hex()),
        ("cache_hit", data.outcome.cache_hit.to_string()),
        ("return_value", ret_display),
        ("ast_stmt_count", data.outcome.step_count.to_string()),
        ("output_digest", data.outcome.output_digest.to_hex()),
        ("cache_root", cache_root_display),
    ];
    emit_ucm_report(data.inp.format, &json_val, "Noble UCM Test", &rows)
}

// ---------------------------------------------------------------------------
// 2. `noble ucm prove`
// ---------------------------------------------------------------------------

enum LiveAdmitAuthCli {
    LmsPubkey(PathBuf),
    KeylessPins {
        exec_text_blake3: Blake3Hex32,
        artifact_blake3: Blake3Hex32,
    },
}

struct LiveAdmitCliArgs {
    policy_path: PathBuf,
    auth: LiveAdmitAuthCli,
    base_ndjson_path: PathBuf,
}

enum ProveModeCli {
    Manual(ManualProveCliArgs),
    Auto {
        code_layout: ByteListLayout,
        require_proof_admitted: bool,
        bytearray_ref: bool,
        multi_isa: bool,
        lean_olean_dir: Option<PathBuf>,
    },
}

struct ManualProveCliArgs {
    npkg_path: PathBuf,
    proof_nld1_path: PathBuf,
    step_bound: u64,
    stack_bytes: u64,
    nanoda_stack_bytes: u64,
    con_ron_verified: bool,
    leanchecker_verified: bool,
    abi_id_opt: Option<Blake3Hex32>,
    live_admit: Option<LiveAdmitCliArgs>,
}

struct ProveCliArgs {
    selector: String,
    store_dir: PathBuf,
    isa_tag: String,
    checker_id: String,
    spec_id_opt: Option<Blake3Hex32>,
    ct_level: u8,
    mode: ProveModeCli,
    branch: BranchName,
    format: UcmOutputFormat,
}

struct ProveFlagAcc {
    store: Option<PathBuf>,
    npkg: Option<PathBuf>,
    proof_nld1: Option<PathBuf>,
    isa: Option<String>,
    code_layout: Option<String>,
    step_bound: Option<String>,
    stack_bytes: Option<String>,
    nanoda_stack: Option<String>,
    con_ron_verified: Option<String>,
    leanchecker_verified: Option<String>,
    checker_id: Option<String>,
    spec_id: Option<String>,
    abi_id: Option<String>,
    ct: Option<String>,
    admit_policy: Option<PathBuf>,
    lms_pubkey: Option<PathBuf>,
    keyless_exec_blake3: Option<String>,
    keyless_artifact_blake3: Option<String>,
    base_ndjson: Option<PathBuf>,
    lean_olean_dir: Option<PathBuf>,
    branch: Option<String>,
}

impl ProveFlagAcc {
    const fn new() -> Self {
        Self {
            store: None,
            npkg: None,
            proof_nld1: None,
            isa: None,
            code_layout: None,
            step_bound: None,
            stack_bytes: None,
            nanoda_stack: None,
            con_ron_verified: None,
            leanchecker_verified: None,
            checker_id: None,
            spec_id: None,
            abi_id: None,
            ct: None,
            admit_policy: None,
            lms_pubkey: None,
            keyless_exec_blake3: None,
            keyless_artifact_blake3: None,
            base_ndjson: None,
            lean_olean_dir: None,
            branch: None,
        }
    }
}

fn assign_prove_flag(
    acc: &mut ProveFlagAcc,
    flag: &str,
    val: &str,
    cmd: &str,
) -> Result<(), UcmCliError> {
    reject_flag_like_value(val, flag, cmd)?;
    match flag {
        "--store" => assign_once_path(&mut acc.store, val, flag, cmd),
        "--npkg" => assign_once_path(&mut acc.npkg, val, flag, cmd),
        "--proof-nld1" => assign_once_path(&mut acc.proof_nld1, val, flag, cmd),
        "--isa" => assign_once_str(&mut acc.isa, val, flag, cmd),
        "--code-layout" => assign_once_str(&mut acc.code_layout, val, flag, cmd),
        "--step-bound" => assign_once_str(&mut acc.step_bound, val, flag, cmd),
        "--stack-bytes" => assign_once_str(&mut acc.stack_bytes, val, flag, cmd),
        "--nanoda-stack" => assign_once_str(&mut acc.nanoda_stack, val, flag, cmd),
        "--con-ron-verified" => assign_once_str(&mut acc.con_ron_verified, val, flag, cmd),
        "--leanchecker-verified" => assign_once_str(&mut acc.leanchecker_verified, val, flag, cmd),
        "--checker-id" => assign_once_str(&mut acc.checker_id, val, flag, cmd),
        "--spec-id" => assign_once_str(&mut acc.spec_id, val, flag, cmd),
        "--abi-id" => assign_once_str(&mut acc.abi_id, val, flag, cmd),
        "--ct" => assign_once_str(&mut acc.ct, val, flag, cmd),
        "--admit-policy" => assign_once_path(&mut acc.admit_policy, val, flag, cmd),
        "--lms-pubkey" => assign_once_path(&mut acc.lms_pubkey, val, flag, cmd),
        "--keyless-exec-blake3" => assign_once_str(&mut acc.keyless_exec_blake3, val, flag, cmd),
        "--keyless-artifact-blake3" => {
            assign_once_str(&mut acc.keyless_artifact_blake3, val, flag, cmd)
        }
        "--base-ndjson" => assign_once_path(&mut acc.base_ndjson, val, flag, cmd),
        "--lean-olean-dir" => assign_once_path(&mut acc.lean_olean_dir, val, flag, cmd),
        "--branch" => assign_once_str(&mut acc.branch, val, flag, cmd),
        other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    }
}

struct ParsedVerifyFlags {
    isa_tag: String,
    step_bound: u64,
    stack_bytes: u64,
    nanoda_stack_bytes: u64,
    con_ron_verified: bool,
    leanchecker_verified: bool,
}

fn parse_prove_verify_flags(
    acc: &ProveFlagAcc,
    cmd: &str,
) -> Result<ParsedVerifyFlags, UcmCliError> {
    let isa_raw = require_str_opt(&acc.isa, "--isa <isa>", cmd)?;
    let isa_tag = normalize_pareto_isa_tag(isa_raw)
        .map_err(map_prove_test_store_err)?
        .to_string();
    validate_cache_isa_tag(&isa_tag).map_err(map_prove_test_store_err)?;

    let step_bound = parse_u64_strict(
        require_str_opt(&acc.step_bound, "--step-bound <N>", cmd)?,
        "--step-bound",
    )?;
    let stack_bytes = parse_u64_strict(
        require_str_opt(&acc.stack_bytes, "--stack-bytes <B>", cmd)?,
        "--stack-bytes",
    )?;
    let nanoda_stack_bytes = parse_u64_strict(
        require_str_opt(&acc.nanoda_stack, "--nanoda-stack <B>", cmd)?,
        "--nanoda-stack",
    )?;
    let con_ron_verified = parse_bool_strict(
        require_str_opt(&acc.con_ron_verified, "--con-ron-verified <bool>", cmd)?,
        "--con-ron-verified",
    )?;
    let leanchecker_verified = parse_bool_strict(
        require_str_opt(
            &acc.leanchecker_verified,
            "--leanchecker-verified <bool>",
            cmd,
        )?,
        "--leanchecker-verified",
    )?;
    Ok(ParsedVerifyFlags {
        isa_tag,
        step_bound,
        stack_bytes,
        nanoda_stack_bytes,
        con_ron_verified,
        leanchecker_verified,
    })
}

fn parse_ct_level_opt(raw_opt: Option<&str>) -> Result<u8, UcmCliError> {
    match raw_opt {
        Some(raw) => {
            if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
                return Err(ucm_usage_err(format!(
                    "invalid --ct `{raw}` (expected decimal 0..={MAX_PARETO_CT_LEVEL})"
                )));
            }
            let v = raw.parse::<u8>().map_err(|e| {
                ucm_usage_err(format!(
                    "invalid --ct `{raw}` (expected 0..={MAX_PARETO_CT_LEVEL}): {e}"
                ))
            })?;
            if v > MAX_PARETO_CT_LEVEL {
                return Err(ucm_usage_err(format!(
                    "invalid --ct `{v}`: exceeds maximum {MAX_PARETO_CT_LEVEL}"
                )));
            }
            Ok(v)
        }
        None => Ok(0u8),
    }
}

fn parse_live_admit_cli_args(
    admit_policy: Option<PathBuf>,
    lms_pubkey: Option<PathBuf>,
    keyless_exec_blake3: Option<String>,
    keyless_artifact_blake3: Option<String>,
    base_ndjson: Option<PathBuf>,
) -> Result<Option<LiveAdmitCliArgs>, UcmCliError> {
    let keyless_exec_opt =
        parse_optional_hex32(keyless_exec_blake3.as_deref(), "--keyless-exec-blake3")?;
    let keyless_art_opt = parse_optional_hex32(
        keyless_artifact_blake3.as_deref(),
        "--keyless-artifact-blake3",
    )?;
    let keyless_opt = match (keyless_exec_opt, keyless_art_opt) {
        (Some(exec_text_blake3), Some(artifact_blake3)) => {
            Some((exec_text_blake3, artifact_blake3))
        }
        (None, None) => None,
        (Some(_), None) | (None, Some(_)) => {
            return Err(ucm_usage_err(
                "keyless Gate 17 admission requires BOTH --keyless-exec-blake3 <hex64> \
                 and --keyless-artifact-blake3 <hex64>",
            ));
        }
    };
    let auth_opt = match (lms_pubkey, keyless_opt) {
        (Some(_), Some(_)) => {
            return Err(ucm_usage_err(
                "--lms-pubkey and --keyless-{exec,artifact}-blake3 are mutually exclusive for `noble ucm prove`",
            ));
        }
        (Some(lms_pubkey_path), None) => Some(LiveAdmitAuthCli::LmsPubkey(lms_pubkey_path)),
        (None, Some((exec_text_blake3, artifact_blake3))) => Some(LiveAdmitAuthCli::KeylessPins {
            exec_text_blake3,
            artifact_blake3,
        }),
        (None, None) => None,
    };
    match (admit_policy, auth_opt, base_ndjson) {
        (Some(policy_path), Some(auth), Some(base_ndjson_path)) => Ok(Some(LiveAdmitCliArgs {
            policy_path,
            auth,
            base_ndjson_path,
        })),
        (None, None, None) => Ok(None),
        (Some(_), Some(_), None)
        | (Some(_), None, Some(_))
        | (Some(_), None, None)
        | (None, Some(_), Some(_))
        | (None, Some(_), None)
        | (None, None, Some(_)) => Err(ucm_usage_err(
            "live Gate 17 admission requires --admit-policy <policy.json>, \
             --base-ndjson <base.ndjson>, and either --lms-pubkey <pubkey.bin|hex> \
             or (--keyless-exec-blake3 <64-hex> + --keyless-artifact-blake3 <64-hex>)",
        )),
    }
}

fn parse_code_layout_opt(raw_opt: Option<&str>) -> Result<ByteListLayout, UcmCliError> {
    match raw_opt {
        None | Some("chunked_u8") | Some("chunked_list_u8") => Ok(ByteListLayout::ChunkedListU8),
        Some("flat_u8") => Ok(ByteListLayout::FlatU8),
        Some("blake3_bytearray_ref") | Some("bytearray_ref") => {
            Ok(ByteListLayout::Blake3ByteArrayRef)
        }
        Some(other) => Err(ucm_usage_err(format!(
            "invalid --code-layout `{other}` (expected chunked_u8|flat_u8|blake3_bytearray_ref)"
        ))),
    }
}

const fn code_layout_str(layout: ByteListLayout) -> &'static str {
    match layout {
        ByteListLayout::ChunkedListU8 => "chunked_list_u8",
        ByteListLayout::FlatU8 => "flat_u8",
        ByteListLayout::Blake3ByteArrayRef => "blake3_bytearray_ref",
    }
}

fn reject_auto_manual_conflicts(acc: &ProveFlagAcc) -> Result<(), UcmCliError> {
    let conflict: Option<&str> = if acc.npkg.is_some() {
        Some("--npkg")
    } else if acc.proof_nld1.is_some() {
        Some("--proof-nld1")
    } else if acc.admit_policy.is_some() {
        Some("--admit-policy")
    } else if acc.lms_pubkey.is_some() {
        Some("--lms-pubkey")
    } else if acc.keyless_exec_blake3.is_some() {
        Some("--keyless-exec-blake3")
    } else if acc.keyless_artifact_blake3.is_some() {
        Some("--keyless-artifact-blake3")
    } else if acc.base_ndjson.is_some() {
        Some("--base-ndjson")
    } else if acc.abi_id.is_some() {
        Some("--abi-id")
    } else if acc.step_bound.is_some() {
        Some("--step-bound")
    } else if acc.stack_bytes.is_some() {
        Some("--stack-bytes")
    } else if acc.nanoda_stack.is_some() {
        Some("--nanoda-stack")
    } else if acc.con_ron_verified.is_some() {
        Some("--con-ron-verified")
    } else if acc.leanchecker_verified.is_some() {
        Some("--leanchecker-verified")
    } else if acc.checker_id.is_some() {
        Some("--checker-id")
    } else if acc.ct.is_some() {
        Some("--ct")
    } else {
        None
    };
    if let Some(flag) = conflict {
        return Err(ucm_usage_err(format!(
            "--auto cannot be combined with manual flag `{flag}` for `noble ucm prove`"
        )));
    }
    Ok(())
}

fn finish_auto_prove_cli_args(
    selector: String,
    store_dir: PathBuf,
    acc: ProveFlagAcc,
    require_proof_admitted: bool,
    bytearray_ref: bool,
    multi_isa: bool,
    format: UcmOutputFormat,
) -> Result<ProveCliArgs, UcmCliError> {
    reject_auto_manual_conflicts(&acc)?;
    let isa_raw = acc.isa.as_deref().unwrap_or(DEFAULT_UCM_PROVE_AUTO_ISA);
    let isa_tag = normalize_pareto_isa_tag(isa_raw)
        .map_err(map_prove_test_store_err)?
        .to_string();
    validate_cache_isa_tag(&isa_tag).map_err(map_prove_test_store_err)?;
    if isa_tag != DEFAULT_UCM_PROVE_AUTO_ISA {
        return Err(ucm_usage_err(format!(
            "--auto only supports x86-64 regalloc target `{DEFAULT_UCM_PROVE_AUTO_ISA}`, \
             got `--isa {isa_tag}`"
        )));
    }
    let code_layout = match (acc.code_layout.as_deref(), bytearray_ref) {
        (Some(raw), _) => parse_code_layout_opt(Some(raw))?,
        (None, true) => ByteListLayout::Blake3ByteArrayRef,
        (None, false) => ByteListLayout::ChunkedListU8,
    };
    let effective_bytearray_ref =
        bytearray_ref || code_layout == ByteListLayout::Blake3ByteArrayRef;
    let checker_id = DEFAULT_UCM_PROVE_AUTO_CHECKER_ID.to_string();
    validate_checker_id(&checker_id).map_err(map_prove_test_store_err)?;
    let spec_id_opt = parse_optional_hex32(acc.spec_id.as_deref(), "--spec-id")?;
    let ct_level = 0u8;
    let branch = parse_branch_opt(acc.branch.as_deref())?;
    Ok(ProveCliArgs {
        selector,
        store_dir,
        isa_tag,
        checker_id,
        spec_id_opt,
        ct_level,
        mode: ProveModeCli::Auto {
            code_layout,
            require_proof_admitted,
            bytearray_ref: effective_bytearray_ref,
            multi_isa,
            lean_olean_dir: acc.lean_olean_dir,
        },
        branch,
        format,
    })
}

fn finish_prove_cli_args(
    mut positionals: Vec<String>,
    acc: ProveFlagAcc,
    auto_mode: bool,
    require_proof_admitted: bool,
    bytearray_ref: bool,
    multi_isa: bool,
    format: UcmOutputFormat,
) -> Result<ProveCliArgs, UcmCliError> {
    let cmd = "noble ucm prove";
    if positionals.len() != 1 {
        return Err(ucm_usage_err(UCM_PROVE_USAGE));
    }
    let store_dir = require_path_opt(&acc.store, "--store <dir>", cmd)?;
    let selector = positionals.remove(0);
    if auto_mode {
        return finish_auto_prove_cli_args(
            selector,
            store_dir,
            acc,
            require_proof_admitted,
            bytearray_ref,
            multi_isa,
            format,
        );
    }
    if acc.code_layout.is_some() {
        return Err(ucm_usage_err(
            "--code-layout is only valid with `--auto` for `noble ucm prove`",
        ));
    }
    if acc.lean_olean_dir.is_some() {
        return Err(ucm_usage_err(
            "--lean-olean-dir is only valid with `--auto` for `noble ucm prove`",
        ));
    }
    if require_proof_admitted {
        return Err(ucm_usage_err(
            "--require-proof-admitted is only valid with `--auto` for `noble ucm prove`",
        ));
    }
    if bytearray_ref {
        return Err(ucm_usage_err(
            "--bytearray-ref is only valid with `--auto` for `noble ucm prove`",
        ));
    }
    if multi_isa {
        return Err(ucm_usage_err(
            "--multi-isa is only valid with `--auto` for `noble ucm prove`",
        ));
    }
    let npkg_path = require_path_opt(&acc.npkg, "--npkg <file.npkg>", cmd)?;
    let proof_nld1_path = require_path_opt(&acc.proof_nld1, "--proof-nld1 <file.nld1>", cmd)?;
    let vf = parse_prove_verify_flags(&acc, cmd)?;

    let checker_id = match acc.checker_id {
        Some(id) => id,
        None => DEFAULT_UCM_PROVE_CHECKER_ID.to_string(),
    };
    validate_checker_id(&checker_id).map_err(map_prove_test_store_err)?;

    let spec_id_opt = parse_optional_hex32(acc.spec_id.as_deref(), "--spec-id")?;
    let abi_id_opt = parse_optional_hex32(acc.abi_id.as_deref(), "--abi-id")?;
    let ct_level = parse_ct_level_opt(acc.ct.as_deref())?;
    let live_admit = parse_live_admit_cli_args(
        acc.admit_policy,
        acc.lms_pubkey,
        acc.keyless_exec_blake3,
        acc.keyless_artifact_blake3,
        acc.base_ndjson,
    )?;
    let branch = parse_branch_opt(acc.branch.as_deref())?;

    Ok(ProveCliArgs {
        selector,
        store_dir,
        isa_tag: vf.isa_tag,
        checker_id,
        spec_id_opt,
        ct_level,
        mode: ProveModeCli::Manual(ManualProveCliArgs {
            npkg_path,
            proof_nld1_path,
            step_bound: vf.step_bound,
            stack_bytes: vf.stack_bytes,
            nanoda_stack_bytes: vf.nanoda_stack_bytes,
            con_ron_verified: vf.con_ron_verified,
            leanchecker_verified: vf.leanchecker_verified,
            abi_id_opt,
            live_admit,
        }),
        branch,
        format,
    })
}

fn parse_prove_cli_args(args: &[String]) -> Result<Option<ProveCliArgs>, UcmCliError> {
    let cmd = "noble ucm prove";
    let mut acc = ProveFlagAcc::new();
    let mut auto_mode = false;
    let mut require_proof_admitted = false;
    let mut bytearray_ref = false;
    let mut multi_isa = false;
    let spec = FlagScanSpec {
        cmd,
        usage: UCM_PROVE_USAGE,
        value_flags: PROVE_VALUE_FLAGS,
        bool_flags: &[
            "--auto",
            "--require-proof-admitted",
            "--bytearray-ref",
            "--multi-isa",
        ],
        max_positionals: 2,
    };
    let Some(scanned) = scan_cli_flags(
        args,
        &spec,
        |flag, val| assign_prove_flag(&mut acc, flag, val, cmd),
        |flag| match flag {
            "--auto" => {
                if auto_mode {
                    return Err(ucm_usage_err(format!("duplicate --auto for `{cmd}`")));
                }
                auto_mode = true;
                Ok(())
            }
            "--require-proof-admitted" => {
                if require_proof_admitted {
                    return Err(ucm_usage_err(format!(
                        "duplicate --require-proof-admitted for `{cmd}`"
                    )));
                }
                require_proof_admitted = true;
                Ok(())
            }
            "--bytearray-ref" => {
                if bytearray_ref {
                    return Err(ucm_usage_err(format!(
                        "duplicate --bytearray-ref for `{cmd}`"
                    )));
                }
                bytearray_ref = true;
                Ok(())
            }
            "--multi-isa" => {
                if multi_isa {
                    return Err(ucm_usage_err(format!("duplicate --multi-isa for `{cmd}`")));
                }
                multi_isa = true;
                Ok(())
            }
            other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
        },
    )?
    else {
        return Ok(None);
    };
    Ok(Some(finish_prove_cli_args(
        scanned.positionals,
        acc,
        auto_mode,
        require_proof_admitted,
        bytearray_ref,
        multi_isa,
        scanned.format,
    )?))
}

fn resolve_prove_spec_id(
    binding: &TermBinding,
    cli_spec_id: Option<&Blake3Hex32>,
    term_path: &str,
) -> Result<Blake3Hex32, UcmCliError> {
    let Some(existing) = binding.spec_id.as_ref() else {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_SPEC_MISMATCH,
            format!(
                "term `{term_path}` has no frozen spec_id; bind/freeze spec_id first via \
                 `noble ucm add --spec-id` or `noble ucm update --spec-id`"
            ),
        ));
    };
    if let Some(supplied) = cli_spec_id {
        if existing != supplied {
            return Err(UcmCliError::fail(
                E_NUCM_PROVE_SPEC_MISMATCH,
                format!(
                    "supplied --spec-id `{}` conflicts with term `{term_path}` binding spec_id \
                     `{}`",
                    supplied.to_hex(),
                    existing.to_hex()
                ),
            ));
        }
    }
    Ok(existing.clone())
}

fn verify_sibling_aliases_spec_id(
    snap: &NamespaceSnapshot,
    expected_dag_root: &Blake3Hex32,
    expected_spec_id: &Blake3Hex32,
    term_path: &str,
) -> Result<(), UcmCliError> {
    for (path, binding) in &snap.terms {
        if &binding.dag_root != expected_dag_root {
            continue;
        }
        if binding.spec_id.as_ref() != Some(expected_spec_id) {
            return Err(UcmCliError::fail(
                E_NUCM_PROVE_SPEC_MISMATCH,
                format!(
                    "sibling alias `{path}` sharing dag_root `{}` has inconsistent or missing \
                     spec_id relative to `{term_path}` (`{}`)",
                    expected_dag_root.to_hex(),
                    expected_spec_id.to_hex()
                ),
            ));
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LiveProveAuthMode {
    LmsProductionRelease,
    KeylessBlake3Pins,
    AutoKeylessBehavioralProof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProveAuthOutcome {
    StructuralUnadmitted,
    LiveAdmittedLmsProductionRelease,
    LiveAdmittedKeylessBlake3Pins,
    LiveAdmittedAutoKeylessBehavioralProof,
    LiveIntegrityAdmittedAutoKeylessCodeBinding,
}

impl ProveAuthOutcome {
    const fn from_live_mode(mode: LiveProveAuthMode) -> Self {
        match mode {
            LiveProveAuthMode::LmsProductionRelease => Self::LiveAdmittedLmsProductionRelease,
            LiveProveAuthMode::KeylessBlake3Pins => Self::LiveAdmittedKeylessBlake3Pins,
            LiveProveAuthMode::AutoKeylessBehavioralProof => {
                Self::LiveAdmittedAutoKeylessBehavioralProof
            }
        }
    }

    const fn is_proof_admitted(self) -> bool {
        match self {
            Self::LiveAdmittedLmsProductionRelease
            | Self::LiveAdmittedKeylessBlake3Pins
            | Self::LiveAdmittedAutoKeylessBehavioralProof => true,
            Self::StructuralUnadmitted | Self::LiveIntegrityAdmittedAutoKeylessCodeBinding => false,
        }
    }

    const fn live_nostd_kernel_replayed(self) -> bool {
        match self {
            Self::StructuralUnadmitted => false,
            Self::LiveAdmittedLmsProductionRelease
            | Self::LiveAdmittedKeylessBlake3Pins
            | Self::LiveAdmittedAutoKeylessBehavioralProof
            | Self::LiveIntegrityAdmittedAutoKeylessCodeBinding => true,
        }
    }

    const fn pareto_tier_str(self) -> &'static str {
        match self {
            Self::StructuralUnadmitted => "structural_unadmitted",
            Self::LiveIntegrityAdmittedAutoKeylessCodeBinding => "integrity_admitted",
            Self::LiveAdmittedLmsProductionRelease
            | Self::LiveAdmittedKeylessBlake3Pins
            | Self::LiveAdmittedAutoKeylessBehavioralProof => "proof_admitted",
        }
    }

    const fn auth_mode_str(self) -> &'static str {
        match self {
            Self::StructuralUnadmitted => "structural_unadmitted",
            Self::LiveAdmittedLmsProductionRelease => "lms_production_release",
            Self::LiveAdmittedKeylessBlake3Pins => "keyless_blake3_pins",
            Self::LiveAdmittedAutoKeylessBehavioralProof => "auto_keyless_behavioral_proof",
            Self::LiveIntegrityAdmittedAutoKeylessCodeBinding => "auto_keyless_code_binding",
        }
    }

    const fn admission_note(self) -> &'static str {
        match self {
            Self::StructuralUnadmitted => UCM_PROVE_ADMISSION_NOTE,
            Self::LiveAdmittedLmsProductionRelease => UCM_PROVE_LIVE_ADMISSION_NOTE,
            Self::LiveAdmittedKeylessBlake3Pins => UCM_PROVE_KEYLESS_ADMISSION_NOTE,
            Self::LiveAdmittedAutoKeylessBehavioralProof => {
                UCM_PROVE_BEHAVIORAL_AUTO_ADMISSION_NOTE
            }
            Self::LiveIntegrityAdmittedAutoKeylessCodeBinding => UCM_PROVE_AUTO_ADMISSION_NOTE,
        }
    }
}

#[derive(Clone)]
struct AutoProveTelemetry {
    code_layout: ByteListLayout,
    compiled_code_bytes: usize,
    behavioral_proof_discharged: bool,
    step_bound: u64,
    cert_kind: Option<BehavioralAutoCertKind>,
    toolchain_pinned: Option<bool>,
    bytearray_ref_o1_verified: bool,
    bytearray_ref_cic_steps: Option<u64>,
    bytearray_ref_nld1_bytes_len: Option<usize>,
    multi_isa_verified: bool,
    multi_isa_fat_npkg_v3_blob: Option<Blake3Hex32>,
    pareto_x86_npkg_v3_blob: Option<Blake3Hex32>,
    compiled_x86_code_bytes: Option<usize>,
    compiled_fat_multi_isa_code_bytes: Option<usize>,
    multi_isa_profiles: Option<Vec<String>>,
    multi_isa_replayed_symbol_count: Option<usize>,
    multi_isa_report: Option<MultiIsaFatProofReport>,
}

enum ProveParetoPayload {
    StructuralUnadmitted(ParetoCandidate),
    IntegrityAdmitted {
        candidate: IntegrityAdmittedParetoCandidate,
        proof_table_blob: Blake3Hex32,
        proof_table_bytes: Vec<u8>,
        replayed_symbol_count: usize,
        kernel_replay_steps: u64,
    },
    ProofAdmitted {
        candidate: AdmittedParetoCandidate,
        proof_table_blob: Blake3Hex32,
        proof_table_bytes: Vec<u8>,
        replayed_symbol_count: usize,
        kernel_replay_steps: u64,
        auth_mode: LiveProveAuthMode,
    },
}

struct VerifiedProveInputs {
    spec_id: Blake3Hex32,
    abi_id: Blake3Hex32,
    effective_checker_id: String,
    semantics_blake3: Blake3Hex32,
    npkg_bytes: Vec<u8>,
    npkg_v3_blob: Blake3Hex32,
    extra_cas_blobs: Vec<(Blake3Hex32, Vec<u8>)>,
    proof_bytes: Vec<u8>,
    proof_nld1_blob: Blake3Hex32,
    cache_entry: Option<ProofCacheEntry>,
    nanoda_stack_bytes: u64,
    con_ron_verified: bool,
    leanchecker_verified: bool,
    pareto_payload: ProveParetoPayload,
    auto_telemetry: Option<AutoProveTelemetry>,
}

struct ParsedV3AdmitPolicy {
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
    certified_steps_const: Option<u64>,
}

fn slice_policy_span<'a>(raw: &'a str, span: (usize, usize)) -> Result<&'a str, UcmCliError> {
    raw.get(span.0..span.1).ok_or_else(|| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy JSON produced out-of-bounds UTF-8 span",
        )
    })
}

fn eval_policy_ast_ops(raw: &str, ops: &[V3AstOp]) -> Result<OptionBNoStdExprAst, UcmCliError> {
    let cap = cic_verify_v3_ast_ops_stack(ops).map_err(|_| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy expected_statement AST failed stack verification",
        )
    })?;
    let mut stack: Vec<OptionBNoStdExprAst> = Vec::with_capacity(cap);
    for &op in ops {
        let node = match op {
            V3AstOp::Const(a, b) => {
                OptionBNoStdExprAst::Const(slice_policy_span(raw, (a, b))?.to_string())
            }
            V3AstOp::Nat(a, b) => {
                OptionBNoStdExprAst::NatVal(slice_policy_span(raw, (a, b))?.to_string())
            }
            V3AstOp::Str(a, b) => {
                OptionBNoStdExprAst::StrVal(slice_policy_span(raw, (a, b))?.to_string())
            }
            V3AstOp::BVar(u) => OptionBNoStdExprAst::BVar(u),
            V3AstOp::Sort(u) => OptionBNoStdExprAst::Sort(u),
            V3AstOp::App => {
                let rhs = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST App missing rhs")
                })?);
                let lhs = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST App missing lhs")
                })?);
                OptionBNoStdExprAst::App(lhs, rhs)
            }
            V3AstOp::Lam => {
                let body = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST Lam missing body")
                })?);
                let ty = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST Lam missing type")
                })?);
                OptionBNoStdExprAst::Lam { ty, body }
            }
            V3AstOp::Forall => {
                let body = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST Forall missing body")
                })?);
                let ty = Box::new(stack.pop().ok_or_else(|| {
                    UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, "AST Forall missing type")
                })?);
                OptionBNoStdExprAst::ForallE { ty, body }
            }
        };
        stack.push(node);
    }
    if stack.len() != 1 {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy expected_statement AST left unbalanced stack",
        ));
    }
    stack.pop().ok_or_else(|| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy expected_statement AST empty",
        )
    })
}

struct PolicyParseAcc {
    seen_keys: BTreeSet<(String, String)>,
    expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
}

fn ingest_policy_symbol_entry(
    raw_str: &str,
    entry: &V3PolicySymEntry,
    ops: &[V3AstOp],
    acc: &mut PolicyParseAcc,
) -> Result<(), UcmCliError> {
    let isa = slice_policy_span(raw_str, entry.isa)?.to_string();
    let sym = slice_policy_span(raw_str, entry.symbol)?.to_string();
    let key = (isa, sym);
    if !acc.seen_keys.insert(key.clone()) {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            format!(
                "duplicate admission policy entry for (isa=`{}`, symbol=`{}`)",
                key.0, key.1
            ),
        ));
    }
    let sid = entry.spec_id.ok_or_else(|| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            format!(
                "admission policy symbol (isa=`{}`, symbol=`{}`) missing mandatory `spec_id`",
                key.0, key.1
            ),
        )
    })?;
    acc.expected_symbol_spec_ids.insert(key.clone(), sid);
    if let Some((a, b)) = entry.stmt_ops {
        let op_slice = ops.get(a..b).ok_or_else(|| {
            UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                "admission policy AST span out of range",
            )
        })?;
        let ast = eval_policy_ast_ops(raw_str, op_slice)?;
        acc.expected_statements.insert(key.clone(), ast);
    }
    if let Some((code_layout, code_span, meaning_closure_blake3)) = wc_v3_sym_binding(entry) {
        let code_def = slice_policy_span(raw_str, code_span)?.to_string();
        acc.symbol_bindings.insert(
            key,
            DeltaCodeBinding {
                code_def,
                code_layout,
                meaning_closure_blake3,
            },
        );
    }
    Ok(())
}

fn load_v3_admit_policy(policy_path: &Path) -> Result<ParsedV3AdmitPolicy, UcmCliError> {
    let raw_bytes =
        read_input_file_nofollow(policy_path, MAX_ADMIT_POLICY_BYTES, "admission policy JSON")?;
    let raw_str = std::str::from_utf8(&raw_bytes).map_err(|_| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            "admission policy JSON is not valid UTF-8",
        )
    })?;
    let mut syms = vec![V3PolicySymEntry::empty(); MAX_KL_SYMS];
    let mut ops = vec![V3AstOp::App; MAX_V3_OPS];
    let parsed =
        parse_v3_admission_policy_json(raw_str.as_bytes(), &mut syms, &mut ops).map_err(|_| {
            UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                "invalid noble-npkg-v3-admission-policy/v1 JSON document",
            )
        })?;
    let count = parsed.sym_count.min(syms.len());
    let mut acc = PolicyParseAcc {
        seen_keys: BTreeSet::new(),
        expected_statements: BTreeMap::new(),
        symbol_bindings: BTreeMap::new(),
        expected_symbol_spec_ids: BTreeMap::new(),
    };
    for entry in &syms[..count] {
        ingest_policy_symbol_entry(raw_str, entry, &ops, &mut acc)?;
    }
    Ok(ParsedV3AdmitPolicy {
        expected_statements: acc.expected_statements,
        symbol_bindings: acc.symbol_bindings,
        expected_symbol_spec_ids: acc.expected_symbol_spec_ids,
        certified_steps_const: parsed.bound.map(|b| b.steps_const),
    })
}

fn load_lms_pubkey_file(path: &Path) -> Result<LmsPublicKey, UcmCliError> {
    let raw = read_input_file_nofollow(path, MAX_LMS_PUBKEY_FILE_BYTES, "LMS public key")?;
    if raw.len() == LMS_PUBKEY_BYTES {
        return LmsPublicKey::from_bytes(&raw).map_err(|e| {
            UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                format!("invalid binary LMS public key: {}", e.message),
            )
        });
    }
    let hex_str = std::str::from_utf8(&raw)
        .map_err(|_| {
            UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                format!("LMS public key must be {LMS_PUBKEY_BYTES} raw bytes or valid UTF-8 hex"),
            )
        })?
        .trim();
    LmsPublicKey::from_hex(hex_str).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            format!("invalid hex LMS public key: {}", e.message),
        )
    })
}

fn extract_embedded_lms_signature(approval: &[u8]) -> Result<LmsSignature, UcmCliError> {
    if approval.is_empty() {
        return Err(UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            ".npkg v3 approval section is empty; embedded LMS signature is required",
        ));
    }
    if let Ok(sig) = LmsSignature::from_bytes(approval) {
        return Ok(sig);
    }
    let (start, end) = extract_v3_sig_hex_span_core(approval).map_err(|_| {
        UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            "failed extracting embedded LMS signature from .npkg v3 approval section",
        )
    })?;
    let hex_bytes = approval.get(start..end).ok_or_else(|| {
        UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            "embedded LMS signature span out of bounds",
        )
    })?;
    let hex_str = std::str::from_utf8(hex_bytes).map_err(|_| {
        UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            "embedded LMS signature hex is not valid UTF-8",
        )
    })?;
    LmsSignature::from_hex(hex_str).map_err(|e| {
        UcmCliError::fail(
            E_NPKG_V3_UNAUTHENTICATED,
            format!("invalid embedded LMS signature: {}", e.message),
        )
    })
}

struct LiveAdmitMatchCtx<'a> {
    npkg_bytes: &'a [u8],
    spec_id: &'a Blake3Hex32,
    abi_id: &'a Blake3Hex32,
    isa_tag: &'a str,
    step_bound: u64,
    stack_bytes: u64,
    ct_level: u8,
    certified_steps_const: Option<u64>,
    auth_mode: LiveProveAuthMode,
}

fn verify_live_admit_identities_and_bound(
    embed_binding: &noble_embed::npkg_v3::VerifiedNpkgV3EmbedBinding,
    ctx: &LiveAdmitMatchCtx<'_>,
) -> Result<(), UcmCliError> {
    if embed_binding.spec_id() != ctx.spec_id.as_bytes() {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_SPEC_MISMATCH,
            "live Gate 17 admitted spec_id disagrees with resolved term spec_id",
        ));
    }
    if embed_binding.abi_id() != ctx.abi_id.as_bytes() {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_ABI_MISMATCH,
            "live Gate 17 admitted abi_id disagrees with resolved .npkg v3 abi_id",
        ));
    }
    if let Some(bound_steps) = ctx.certified_steps_const {
        if ctx.step_bound < bound_steps {
            return Err(UcmCliError::fail(
                E_NUCM_PROVE_POLICY_INVALID,
                format!(
                    "--step-bound ({}) is below admission policy certified_bound.steps_const \
                     ({bound_steps})",
                    ctx.step_bound
                ),
            ));
        }
    }
    Ok(())
}

fn verify_admitted_candidate_matches_cli(
    admitted: &noble_verify_core::npkg_v3_core::NpkgV3Admitted<'_>,
    embed_binding: &noble_embed::npkg_v3::VerifiedNpkgV3EmbedBinding,
    ctx: &LiveAdmitMatchCtx<'_>,
) -> Result<ProveParetoPayload, UcmCliError> {
    verify_live_admit_identities_and_bound(embed_binding, ctx)?;
    let admitted_candidate = AdmittedParetoCandidate::from_npkg_v3_admitted(
        admitted,
        ctx.npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: ctx.step_bound,
            ct_level: ctx.ct_level,
            dep_cut_mask: 0,
        },
    )
    .map_err(map_prove_test_store_err)?;
    if admitted_candidate.isa_tag() != ctx.isa_tag {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 admitted ISA `{}` disagrees with --isa `{}`",
                admitted_candidate.isa_tag(),
                ctx.isa_tag
            ),
        ));
    }
    if admitted_candidate.stack_bytes() != ctx.stack_bytes {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 admitted stack_bytes ({}) disagrees with --stack-bytes ({})",
                admitted_candidate.stack_bytes(),
                ctx.stack_bytes
            ),
        ));
    }
    let proof_table_bytes = admitted.view().structure().proof_table_slice().to_vec();
    let proof_table_blob = Blake3Hex32::of_bytes(&proof_table_bytes);
    if &proof_table_blob != admitted_candidate.proof_blob_blake3() {
        return Err(UcmCliError::fail(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            "admitted proof_table BLAKE3 disagrees with AdmittedParetoCandidate proof_blob_blake3",
        ));
    }
    let kernel_replay_steps = admitted
        .view()
        .replayed_symbols()
        .iter()
        .fold(0u64, |acc, s| {
            acc.saturating_add(s.kernel_report().steps_used())
        });
    Ok(ProveParetoPayload::ProofAdmitted {
        candidate: admitted_candidate,
        proof_table_blob,
        proof_table_bytes,
        replayed_symbol_count: embed_binding.replayed_symbol_count(),
        kernel_replay_steps,
        auth_mode: ctx.auth_mode,
    })
}

enum PreparedLiveAuth<'a> {
    Lms {
        pubkey: LmsPublicKey,
        signature: LmsSignature,
    },
    Keyless {
        exec_text_blake3: &'a Blake3Hex32,
        artifact_blake3: &'a Blake3Hex32,
    },
}

impl<'a> PreparedLiveAuth<'a> {
    fn from_cli(auth: &'a LiveAdmitAuthCli, approval_slice: &[u8]) -> Result<Self, UcmCliError> {
        match auth {
            LiveAdmitAuthCli::LmsPubkey(lms_pubkey_path) => Ok(Self::Lms {
                pubkey: load_lms_pubkey_file(lms_pubkey_path)?,
                signature: extract_embedded_lms_signature(approval_slice)?,
            }),
            LiveAdmitAuthCli::KeylessPins {
                exec_text_blake3,
                artifact_blake3,
            } => Ok(Self::Keyless {
                exec_text_blake3,
                artifact_blake3,
            }),
        }
    }

    const fn auth_mode(&self) -> LiveProveAuthMode {
        match self {
            Self::Lms {
                pubkey: _,
                signature: _,
            } => LiveProveAuthMode::LmsProductionRelease,
            Self::Keyless {
                exec_text_blake3: _,
                artifact_blake3: _,
            } => LiveProveAuthMode::KeylessBlake3Pins,
        }
    }

    fn as_npkg_auth(&'a self, spec_id: &'a Blake3Hex32) -> NpkgV3Auth<'a> {
        match self {
            Self::Lms { pubkey, signature } => NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
                pubkey,
                signature,
                custody: ReleaseKeyCustodyProfile::ProductionRelease,
            },
            Self::Keyless {
                exec_text_blake3,
                artifact_blake3,
            } => NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: Some(*spec_id.as_bytes()),
                expected_exec_text_blake3: Some(*exec_text_blake3.as_bytes()),
                expected_artifact_blake3: Some(*artifact_blake3.as_bytes()),
            },
        }
    }
}

struct LiveAdmitBundle<'a> {
    parsed_policy: ParsedV3AdmitPolicy,
    base_checkpoint: &'a BaseEnvCheckpoint,
    prepared_auth: PreparedLiveAuth<'a>,
}

struct LiveAdmitCallParams<'a> {
    npkg_bytes: &'a [u8],
    spec_id: &'a Blake3Hex32,
    abi_id: &'a Blake3Hex32,
    isa_tag: &'a str,
    step_bound: u64,
    stack_bytes: u64,
    ct_level: u8,
}

fn build_live_admitted_pareto(
    params: &LiveAdmitCallParams<'_>,
    bundle: &LiveAdmitBundle<'_>,
) -> Result<ProveParetoPayload, UcmCliError> {
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: bundle.base_checkpoint,
        expected_symbol_spec_ids: Some(&bundle.parsed_policy.expected_symbol_spec_ids),
        expected_statements: &bundle.parsed_policy.expected_statements,
        symbol_bindings: &bundle.parsed_policy.symbol_bindings,
        limits: LIVE_ADMIT_KERNEL_LIMITS,
    };
    let auth_mode = bundle.prepared_auth.auth_mode();
    let auth = bundle.prepared_auth.as_npkg_auth(params.spec_id);
    let (embed_binding, admitted) =
        verify_npkg_v3_embed_admitted(params.npkg_bytes, &auth, &policy)
            .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    verify_admitted_candidate_matches_cli(
        &admitted,
        &embed_binding,
        &LiveAdmitMatchCtx {
            npkg_bytes: params.npkg_bytes,
            spec_id: params.spec_id,
            abi_id: params.abi_id,
            isa_tag: params.isa_tag,
            step_bound: params.step_bound,
            stack_bytes: params.stack_bytes,
            ct_level: params.ct_level,
            certified_steps_const: bundle.parsed_policy.certified_steps_const,
            auth_mode,
        },
    )
}

fn build_live_admitted_pareto_from_cli(
    params: &LiveAdmitCallParams<'_>,
    approval_slice: &[u8],
    live: &LiveAdmitCliArgs,
) -> Result<ProveParetoPayload, UcmCliError> {
    let parsed_policy = load_v3_admit_policy(&live.policy_path)?;
    let base_bytes = read_input_file_nofollow(
        &live.base_ndjson_path,
        MAX_PROVE_BASE_NDJSON_BYTES,
        "base NDJSON checkpoint",
    )?;
    let base_checkpoint = checkpoint_base_env(
        &base_bytes,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_PROVE_BASE_NDJSON_BYTES,
        &LIVE_ADMIT_KERNEL_LIMITS,
    )
    .map_err(|e| {
        UcmCliError::fail(
            E_NUCM_PROVE_POLICY_INVALID,
            format!("failed checkpointing --base-ndjson: {}", e.message),
        )
    })?;
    let prepared_auth = PreparedLiveAuth::from_cli(&live.auth, approval_slice)?;
    let bundle = LiveAdmitBundle {
        parsed_policy,
        base_checkpoint: &base_checkpoint,
        prepared_auth,
    };
    build_live_admitted_pareto(params, &bundle)
}

fn verify_npkg_header_identities(
    npkg_view: &noble_verify_core::npkg_v3_core::NpkgV3StructuralView<'_>,
    spec_id: &Blake3Hex32,
    abi_id_opt: Option<&Blake3Hex32>,
) -> Result<Blake3Hex32, UcmCliError> {
    let container_spec = Blake3Hex32::from_bytes(*npkg_view.spec_id());
    if &container_spec != spec_id {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_SPEC_MISMATCH,
            format!(
                ".npkg v3 spec_id `{}` disagrees with resolved spec_id `{}`",
                container_spec.to_hex(),
                spec_id.to_hex()
            ),
        ));
    }
    let container_abi = Blake3Hex32::from_bytes(*npkg_view.abi_id());
    match abi_id_opt {
        Some(supplied) => {
            if supplied != &container_abi {
                return Err(UcmCliError::fail(
                    E_NUCM_PROVE_ABI_MISMATCH,
                    format!(
                        "supplied --abi-id `{}` disagrees with .npkg v3 container abi_id `{}`",
                        supplied.to_hex(),
                        container_abi.to_hex()
                    ),
                ));
            }
            Ok(supplied.clone())
        }
        None => Ok(container_abi),
    }
}

fn verify_npkg_exact_stack_entry(
    npkg_view: &noble_verify_core::npkg_v3_core::NpkgV3StructuralView<'_>,
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    proof_nld1_blob: &Blake3Hex32,
    isa_tag: &str,
    expected_stack_bytes: u64,
) -> Result<(), UcmCliError> {
    let exact_match = npkg_view.proof_entries().iter().any(|pe| {
        pe.isa_profile().as_str() == isa_tag
            && pe.spec_id() == spec_id.as_bytes()
            && pe.abi_id() == abi_id.as_bytes()
            && pe.nld1_blake3() == proof_nld1_blob.as_bytes()
            && u64::from(pe.stack_bound_bytes()) == expected_stack_bytes
    });
    if !exact_match {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 has no proof entry matching (isa=`{isa_tag}`, spec_id=`{}`, \
                 abi_id=`{}`, nld1=`{}`) with exact stack_bound_bytes == {expected_stack_bytes}",
                spec_id.to_hex(),
                abi_id.to_hex(),
                proof_nld1_blob.to_hex()
            ),
        ));
    }
    Ok(())
}

struct AutoProveBaseEnv {
    checkpoint: BaseEnvCheckpoint,
    flat_meaning_pin: [u8; 32],
    chunked_meaning_pin: [u8; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SyntheticAutoLayout {
    FlatU8,
    ChunkedListU8,
}

impl SyntheticAutoLayout {
    const fn as_byte_list_layout(self) -> ByteListLayout {
        match self {
            SyntheticAutoLayout::FlatU8 => ByteListLayout::FlatU8,
            SyntheticAutoLayout::ChunkedListU8 => ByteListLayout::ChunkedListU8,
        }
    }
}

fn auto_prove_expected_stmt(layout: SyntheticAutoLayout) -> OptionBNoStdExprAst {
    let pred_name = match layout {
        SyntheticAutoLayout::FlatU8 => "NobleUcmAutoCodeBoundFlat",
        SyntheticAutoLayout::ChunkedListU8 => "NobleUcmAutoCodeBoundChunked",
    };
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const(pred_name.to_string()),
        OptionBNoStdExprAst::Const(AUTO_PROVE_CODE_DEF.to_string()),
    )
}

fn encode_auto_byte_expr(
    full: &mut String,
    next_ie: &mut u32,
    cache: &mut [Option<u32>; 256],
    byte: u8,
) -> u32 {
    if let Some(existing) = cache[usize::from(byte)] {
        return existing;
    }
    let lit_ie = *next_ie;
    *next_ie = next_ie.saturating_add(1);
    full.push_str(&format!("{{\"ie\":{lit_ie},\"natVal\":\"{byte}\"}}\n"));
    let ofnat_lit = *next_ie;
    *next_ie = next_ie.saturating_add(1);
    full.push_str(&format!(
        "{{\"ie\":{ofnat_lit},\"app\":{{\"fn\":{AUTO_IE_OFNAT_U8},\"arg\":{lit_ie}}}}}\n"
    ));
    let inst_lit = *next_ie;
    *next_ie = next_ie.saturating_add(1);
    full.push_str(&format!(
        "{{\"ie\":{inst_lit},\"app\":{{\"fn\":{AUTO_IE_UINT8_INST_OFNAT},\"arg\":{lit_ie}}}}}\n"
    ));
    let elem_ie = *next_ie;
    *next_ie = next_ie.saturating_add(1);
    full.push_str(&format!(
        "{{\"ie\":{elem_ie},\"app\":{{\"fn\":{ofnat_lit},\"arg\":{inst_lit}}}}}\n"
    ));
    cache[usize::from(byte)] = Some(elem_ie);
    elem_ie
}

fn encode_auto_flat_list_expr(
    full: &mut String,
    next_ie: &mut u32,
    cache: &mut [Option<u32>; 256],
    bytes: &[u8],
) -> u32 {
    let mut tail_ie = AUTO_IE_LIST_NIL_U8;
    for &b in bytes.iter().rev() {
        let elem_ie = encode_auto_byte_expr(full, next_ie, cache, b);
        let cons_elem = *next_ie;
        *next_ie = next_ie.saturating_add(1);
        full.push_str(&format!(
            "{{\"ie\":{cons_elem},\"app\":{{\"fn\":{AUTO_IE_LIST_CONS_U8},\"arg\":{elem_ie}}}}}\n"
        ));
        let cons_full = *next_ie;
        *next_ie = next_ie.saturating_add(1);
        full.push_str(&format!(
            "{{\"ie\":{cons_full},\"app\":{{\"fn\":{cons_elem},\"arg\":{tail_ie}}}}}\n"
        ));
        tail_ie = cons_full;
    }
    tail_ie
}

fn encode_auto_chunked_list_expr(
    full: &mut String,
    next_ie: &mut u32,
    byte_cache: &mut [Option<u32>; 256],
    bytes: &[u8],
) -> u32 {
    let mut chunk_cache: BTreeMap<&[u8], u32> = BTreeMap::new();
    let chunks: Vec<&[u8]> = bytes.chunks(AUTO_CODE_CHUNK_BYTES).collect();
    let mut outer_tail = AUTO_IE_LIST_NIL_CHUNK;
    for chunk in chunks.into_iter().rev() {
        let chunk_ie = if let Some(&cached) = chunk_cache.get(chunk) {
            cached
        } else {
            let built = encode_auto_flat_list_expr(full, next_ie, byte_cache, chunk);
            chunk_cache.insert(chunk, built);
            built
        };
        let cons_chunk = *next_ie;
        *next_ie = next_ie.saturating_add(1);
        full.push_str(&format!(
            "{{\"ie\":{cons_chunk},\"app\":{{\"fn\":{AUTO_IE_LIST_CONS_CHUNK},\"arg\":{chunk_ie}}}}}\n"
        ));
        let cons_full = *next_ie;
        *next_ie = next_ie.saturating_add(1);
        full.push_str(&format!(
            "{{\"ie\":{cons_full},\"app\":{{\"fn\":{cons_chunk},\"arg\":{outer_tail}}}}}\n"
        ));
        outer_tail = cons_full;
    }
    outer_tail
}

fn encode_auto_code_binding_nld1(
    checkpoint: &BaseEnvCheckpoint,
    code: &[u8],
    layout: SyntheticAutoLayout,
) -> Result<Vec<u8>, UcmCliError> {
    let wire_layout = layout.as_byte_list_layout();
    let max_bytes = auto_prove_max_code_bytes(wire_layout);
    if code.len() > max_bytes {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_CODE_TOO_LARGE,
            format!(
                "compiled code size ({} bytes) exceeds --auto `{}` nesting cap ({max_bytes} bytes \
                 for max_depth={})",
                code.len(),
                code_layout_str(wire_layout),
                LIVE_ADMIT_KERNEL_LIMITS.max_depth
            ),
        ));
    }
    let mut full = String::with_capacity(
        AUTO_PROVE_BASE_NDJSON
            .len()
            .saturating_add(code.len().saturating_mul(140)),
    );
    full.push_str(AUTO_PROVE_BASE_NDJSON);
    let code_in = AUTO_PROVE_BASE_MAX_IN.saturating_add(1);
    let ns_in = AUTO_PROVE_BASE_MAX_IN.saturating_add(2);
    let thm_in = AUTO_PROVE_BASE_MAX_IN.saturating_add(3);
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"{AUTO_PROVE_CODE_DEF}\"}}}}\n\
         {{\"in\":{ns_in},\"str\":{{\"pre\":0,\"str\":\"NobleUcmAuto\"}}}}\n\
         {{\"in\":{thm_in},\"str\":{{\"pre\":{ns_in},\"str\":\"code_ok\"}}}}\n"
    ));

    let mut next_ie = AUTO_PROVE_BASE_MAX_IE.saturating_add(1);
    let mut byte_cache = [None; 256];
    let (code_ty_ie, code_val_ie, pred_ie, pred_ok_ie) = match layout {
        SyntheticAutoLayout::FlatU8 => (
            AUTO_IE_LIST_U8_TY,
            encode_auto_flat_list_expr(&mut full, &mut next_ie, &mut byte_cache, code),
            AUTO_IE_PRED_FLAT,
            AUTO_IE_PRED_FLAT_OK,
        ),
        SyntheticAutoLayout::ChunkedListU8 => (
            AUTO_IE_CHUNKED_U8_TY,
            encode_auto_chunked_list_expr(&mut full, &mut next_ie, &mut byte_cache, code),
            AUTO_IE_PRED_CHUNKED,
            AUTO_IE_PRED_CHUNKED_OK,
        ),
    };
    let code_const_ie = next_ie;
    let thm_ty_ie = next_ie.saturating_add(1);
    let thm_val_ie = next_ie.saturating_add(2);
    full.push_str(&format!(
        "{{\"ie\":{code_const_ie},\"const\":{{\"name\":{code_in},\"us\":[]}}}}\n\
         {{\"ie\":{thm_ty_ie},\"app\":{{\"fn\":{pred_ie},\"arg\":{code_const_ie}}}}}\n\
         {{\"ie\":{thm_val_ie},\"app\":{{\"fn\":{pred_ok_ie},\"arg\":{code_const_ie}}}}}\n\
         {{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":{code_in},\"safety\":\"safe\",\"type\":{code_ty_ie},\"value\":{code_val_ie}}}}}\n\
         {{\"thm\":{{\"levelParams\":[],\"name\":{thm_in},\"type\":{thm_ty_ie},\"value\":{thm_val_ie}}}}}\n"
    ));
    encode_delta_from_text_export(
        &full,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .map_err(|e| {
        UcmCliError::fail(
            E_NPC1_INVALID_NLD1,
            format!("failed encoding auto code-binding NLD1 delta: {e}"),
        )
    })
}

fn init_auto_prove_base_env() -> Result<AutoProveBaseEnv, String> {
    let checkpoint = checkpoint_base_env(
        AUTO_PROVE_BASE_NDJSON.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_PROVE_BASE_NDJSON_BYTES,
        &LIVE_ADMIT_KERNEL_LIMITS,
    )
    .map_err(|e| format!("auto base checkpoint failed: {}", e.message))?;
    let empty_flat = encode_auto_code_binding_nld1(&checkpoint, &[], SyntheticAutoLayout::FlatU8)
        .map_err(|e| e.message)?;
    let empty_chunked =
        encode_auto_code_binding_nld1(&checkpoint, &[], SyntheticAutoLayout::ChunkedListU8)
            .map_err(|e| e.message)?;
    let flat_meaning_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &empty_flat,
        &auto_prove_expected_stmt(SyntheticAutoLayout::FlatU8),
        AUTO_PROVE_CODE_DEF,
        ByteListLayout::FlatU8,
        LIVE_ADMIT_KERNEL_LIMITS,
    )
    .map_err(|e| format!("auto flat meaning closure failed: {}", e.message))?;
    let chunked_meaning_pin = derive_delta_meaning_closure_blake3(
        &checkpoint,
        &empty_chunked,
        &auto_prove_expected_stmt(SyntheticAutoLayout::ChunkedListU8),
        AUTO_PROVE_CODE_DEF,
        ByteListLayout::ChunkedListU8,
        LIVE_ADMIT_KERNEL_LIMITS,
    )
    .map_err(|e| format!("auto chunked meaning closure failed: {}", e.message))?;
    Ok(AutoProveBaseEnv {
        checkpoint,
        flat_meaning_pin,
        chunked_meaning_pin,
    })
}

fn auto_prove_base_env() -> Result<&'static AutoProveBaseEnv, UcmCliError> {
    static BASE: OnceLock<Result<AutoProveBaseEnv, String>> = OnceLock::new();
    match BASE.get_or_init(init_auto_prove_base_env) {
        Ok(env) => Ok(env),
        Err(msg) => Err(UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, msg.clone())),
    }
}

fn derive_auto_contract_and_abi_ids(
    spec_id: &Blake3Hex32,
    dag_root: &Blake3Hex32,
    isa_tag: &str,
    stack_bytes: u64,
) -> (Blake3Hex32, Blake3Hex32) {
    let mut ch = blake3::Hasher::new();
    ch.update(b"noble-contract/v1\0");
    ch.update(spec_id.as_bytes());
    ch.update(b"ucm-auto-storeworld\0");
    ch.update(dag_root.as_bytes());
    let contract_id = Blake3Hex32::from_bytes(*ch.finalize().as_bytes());

    let mut ah = blake3::Hasher::new();
    ah.update(b"noble-abi/v1\0");
    ah.update(contract_id.as_bytes());
    ah.update(isa_tag.as_bytes());
    ah.update(&[0u8]);
    ah.update(&stack_bytes.to_le_bytes());
    let abi_id = Blake3Hex32::from_bytes(*ah.finalize().as_bytes());
    (contract_id, abi_id)
}

fn compile_term_for_auto_prove(
    reconstructed: &ReconstructedStoreWorldProg,
    term_path: &str,
) -> Result<(String, String, RegallocStoreWorldArtifact), UcmCliError> {
    let fn_name = derive_view_fn_name(term_path);
    let rendered = render_store_world_prog_view(reconstructed, DagViewStyle::Nssa, &fn_name)
        .map_err(|e| {
            UcmCliError::fail(
                E_NUCM_COMPILE_FAILED,
                format!("failed projecting NFD1 term `{term_path}` for auto prove: {e}"),
            )
        })?;
    let artifact = compile_store_world_ssa_regalloc(&rendered, Some(&fn_name)).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_COMPILE_FAILED,
            format!("noble-lower compile failed for `{term_path}`: {e}"),
        )
    })?;
    Ok((fn_name, rendered, artifact))
}

fn build_auto_policy_for_symbol(
    isa_tag: &str,
    symbol_name: &str,
    spec_id: &Blake3Hex32,
    code_layout: SyntheticAutoLayout,
    base_env: &AutoProveBaseEnv,
) -> ParsedV3AdmitPolicy {
    let key = (isa_tag.to_string(), symbol_name.to_string());
    let meaning_pin = match code_layout {
        SyntheticAutoLayout::FlatU8 => base_env.flat_meaning_pin,
        SyntheticAutoLayout::ChunkedListU8 => base_env.chunked_meaning_pin,
    };
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), auto_prove_expected_stmt(code_layout));
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key.clone(),
        DeltaCodeBinding {
            code_def: AUTO_PROVE_CODE_DEF.to_string(),
            code_layout: code_layout.as_byte_list_layout(),
            meaning_closure_blake3: meaning_pin,
        },
    );
    let mut expected_symbol_spec_ids = BTreeMap::new();
    expected_symbol_spec_ids.insert(key, *spec_id.as_bytes());
    ParsedV3AdmitPolicy {
        expected_statements,
        symbol_bindings,
        expected_symbol_spec_ids,
        certified_steps_const: None,
    }
}

fn build_auto_npkg_v3_with_target(
    fn_name: &str,
    artifact: &RegallocStoreWorldArtifact,
    spec_id: &Blake3Hex32,
    contract_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    target_root: &str,
    metadata_bytes: &[u8],
    nld1_bytes: &[u8],
) -> Result<(Vec<u8>, Blake3Hex32, Blake3Hex32), UcmCliError> {
    let stack_u32 = u32::try_from(artifact.static_stack_bound_bytes).map_err(|_| {
        UcmCliError::fail(
            E_NUCM_COMPILE_FAILED,
            "compiled static_stack_bound_bytes exceeds u32",
        )
    })?;
    let size_u32 = u32::try_from(artifact.text_bytes.len()).map_err(|_| {
        UcmCliError::fail(E_NUCM_COMPILE_FAILED, "compiled code length exceeds u32")
    })?;
    let built_elf = build_elf64_shared_object(
        &[ElfKernelInput {
            symbol: fn_name.to_string(),
            bytes: artifact.text_bytes.clone(),
            stack_bound_bytes: u64::from(stack_u32),
        }],
        62,
    )
    .map_err(|e| UcmCliError::fail(E_NUCM_COMPILE_FAILED, format!("ELF64 build failed: {e}")))?;
    let sym = NpkgV3BuildSymbol {
        name: fn_name,
        exec_offset: 0,
        size_bytes: size_u32,
        stack_bound_bytes: stack_u32,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: *spec_id.as_bytes(),
        target_root,
        nld1_bytes,
    };
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *contract_id.as_bytes(),
        abi_id: *abi_id.as_bytes(),
        metadata_bytes,
        exec_text_bytes: &artifact.text_bytes,
        payload_bytes: &built_elf.elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .map_err(|e| {
        UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!("failed building auto .npkg v3 container: {e}"),
        )
    })?;
    let exec_text_blake3 = Blake3Hex32::of_bytes(&artifact.text_bytes);
    let artifact_blake3 = Blake3Hex32::of_bytes(&built_elf.elf);
    Ok((npkg_bytes, exec_text_blake3, artifact_blake3))
}

fn build_auto_npkg_v3(
    fn_name: &str,
    artifact: &RegallocStoreWorldArtifact,
    spec_id: &Blake3Hex32,
    contract_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    nld1_bytes: &[u8],
) -> Result<(Vec<u8>, Blake3Hex32, Blake3Hex32), UcmCliError> {
    build_auto_npkg_v3_with_target(
        fn_name,
        artifact,
        spec_id,
        contract_id,
        abi_id,
        AUTO_PROVE_TARGET_ROOT,
        b"noble-ucm-prove-auto/v1",
        nld1_bytes,
    )
}

struct AutoProvePrepared {
    fn_name: String,
    compiled_code_bytes: usize,
    stack_bytes: u64,
    step_bound: u64,
    abi_id: Blake3Hex32,
    npkg_bytes: Vec<u8>,
    proof_bytes: Vec<u8>,
    exec_text_blake3: Blake3Hex32,
    artifact_blake3: Blake3Hex32,
}

fn prepare_auto_prove_container(
    inp: &ProveCliArgs,
    code_layout: SyntheticAutoLayout,
    binding: &TermBinding,
    spec_id: &Blake3Hex32,
    base_env: &AutoProveBaseEnv,
    fn_name: String,
    artifact: &RegallocStoreWorldArtifact,
) -> Result<AutoProvePrepared, UcmCliError> {
    let compiled_code_bytes = artifact.text_bytes.len();
    let stack_bytes = artifact.static_stack_bound_bytes as u64;
    // Code-binding-only `--auto` does NOT prove a finite runtime step budget; pin to `u64::MAX`
    // so it never misreports static AST length or evicts a genuinely proved finite-bound incumbent.
    let step_bound = u64::MAX;
    let (contract_id, abi_id) =
        derive_auto_contract_and_abi_ids(spec_id, &binding.dag_root, &inp.isa_tag, stack_bytes);
    let proof_bytes =
        encode_auto_code_binding_nld1(&base_env.checkpoint, &artifact.text_bytes, code_layout)?;
    let (npkg_bytes, exec_text_blake3, artifact_blake3) = build_auto_npkg_v3(
        &fn_name,
        artifact,
        spec_id,
        &contract_id,
        &abi_id,
        &proof_bytes,
    )?;
    Ok(AutoProvePrepared {
        fn_name,
        compiled_code_bytes,
        stack_bytes,
        step_bound,
        abi_id,
        npkg_bytes,
        proof_bytes,
        exec_text_blake3,
        artifact_blake3,
    })
}

fn build_auto_bytearray_ref_policy_for_symbol(
    isa_tag: &str,
    symbol_name: &str,
    spec_id: &Blake3Hex32,
    meaning_pin: [u8; 32],
) -> ParsedV3AdmitPolicy {
    let key = (isa_tag.to_string(), symbol_name.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), evolve_bytearray_ref_expected_stmt());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key.clone(),
        DeltaCodeBinding {
            code_def: EVOLVE_BYTEARRAY_REF_CODE_DEF.to_string(),
            code_layout: ByteListLayout::Blake3ByteArrayRef,
            meaning_closure_blake3: meaning_pin,
        },
    );
    let mut expected_symbol_spec_ids = BTreeMap::new();
    expected_symbol_spec_ids.insert(key, *spec_id.as_bytes());
    ParsedV3AdmitPolicy {
        expected_statements,
        symbol_bindings,
        expected_symbol_spec_ids,
        certified_steps_const: None,
    }
}

fn prepare_auto_prove_bytearray_ref_container(
    inp: &ProveCliArgs,
    binding: &TermBinding,
    spec_id: &Blake3Hex32,
    fn_name: String,
    artifact: &RegallocStoreWorldArtifact,
) -> Result<AutoProvePrepared, UcmCliError> {
    let compiled_code_bytes = artifact.text_bytes.len();
    let max_bytes = auto_prove_max_code_bytes(ByteListLayout::Blake3ByteArrayRef);
    if compiled_code_bytes > max_bytes {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_CODE_TOO_LARGE,
            format!(
                "compiled code size ({compiled_code_bytes} bytes) exceeds --auto \
                 `blake3_bytearray_ref` cap ({max_bytes} bytes)"
            ),
        ));
    }
    let stack_bytes = artifact.static_stack_bound_bytes as u64;
    // Integrity code-binding ONLY (NEVER behavioral proof): pin `step_bound = u64::MAX`.
    let step_bound = u64::MAX;
    let (contract_id, abi_id) =
        derive_auto_contract_and_abi_ids(spec_id, &binding.dag_root, &inp.isa_tag, stack_bytes);
    let proof_bytes = encode_evolve_bytearray_ref_nld1(&artifact.text_bytes).map_err(|e| {
        UcmCliError::fail(
            E_NPC1_INVALID_NLD1,
            format!("failed encoding native single-payload ByteArrayRef NLD1 delta: {e}"),
        )
    })?;
    let (npkg_bytes, exec_text_blake3, artifact_blake3) = build_auto_npkg_v3_with_target(
        &fn_name,
        artifact,
        spec_id,
        &contract_id,
        &abi_id,
        EVOLVE_BYTEARRAY_REF_TARGET_ROOT,
        b"noble-ucm-prove-auto-bytearray-ref/v1",
        &proof_bytes,
    )?;
    Ok(AutoProvePrepared {
        fn_name,
        compiled_code_bytes,
        stack_bytes,
        step_bound,
        abi_id,
        npkg_bytes,
        proof_bytes,
        exec_text_blake3,
        artifact_blake3,
    })
}

fn admit_auto_prove_prepared(
    inp: &ProveCliArgs,
    spec_id: &Blake3Hex32,
    base_checkpoint: &BaseEnvCheckpoint,
    parsed_policy: &ParsedV3AdmitPolicy,
    prep: &AutoProvePrepared,
) -> Result<ProveParetoPayload, UcmCliError> {
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint,
        expected_symbol_spec_ids: Some(&parsed_policy.expected_symbol_spec_ids),
        expected_statements: &parsed_policy.expected_statements,
        symbol_bindings: &parsed_policy.symbol_bindings,
        limits: LIVE_ADMIT_KERNEL_LIMITS,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id.as_bytes()),
        expected_exec_text_blake3: Some(*prep.exec_text_blake3.as_bytes()),
        expected_artifact_blake3: Some(*prep.artifact_blake3.as_bytes()),
    };
    // Shift-left tier separation: `--auto` proves tautological code-binding (`Eq.refl`) ONLY,
    // never functional semantic equivalence, so it routes through `verify_npkg_v3_and_admit_integrity_only`
    // (`ProofSemanticsClass::IntegrityByteBindingOnly`) and mints `IntegrityAdmittedParetoCandidate`
    // (`ParetoAdmissionTier::IntegrityAdmitted`), NEVER `AdmittedParetoCandidate` (`ProofAdmitted`).
    let admitted = verify_npkg_v3_and_admit_integrity_only(&prep.npkg_bytes, &auth, &policy)
        .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    if admitted.semantics_class() != ProofSemanticsClass::IntegrityByteBindingOnly {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            "unexpected proof semantics class from integrity-only admission",
        ));
    }
    let st = admitted.view().structure();
    if st.spec_id() != spec_id.as_bytes() {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_SPEC_MISMATCH,
            "auto Gate 17 admitted spec_id disagrees with resolved term spec_id",
        ));
    }
    if st.abi_id() != prep.abi_id.as_bytes() {
        return Err(UcmCliError::fail(
            E_NUCM_PROVE_ABI_MISMATCH,
            "auto Gate 17 admitted abi_id disagrees with resolved .npkg v3 abi_id",
        ));
    }
    let integrity_candidate = IntegrityAdmittedParetoCandidate::from_npkg_v3_integrity_admitted(
        &admitted,
        &prep.npkg_bytes,
        ParetoCandidateMetrics {
            step_bound: prep.step_bound,
            ct_level: inp.ct_level,
            dep_cut_mask: 0,
        },
    )
    .map_err(map_prove_test_store_err)?;
    if integrity_candidate.isa_tag() != inp.isa_tag {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 auto-admitted ISA `{}` disagrees with --isa `{}`",
                integrity_candidate.isa_tag(),
                inp.isa_tag
            ),
        ));
    }
    if integrity_candidate.stack_bytes() != prep.stack_bytes {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 auto-admitted stack_bytes ({}) disagrees with compiled stack_bytes ({})",
                integrity_candidate.stack_bytes(),
                prep.stack_bytes
            ),
        ));
    }
    let proof_table_bytes = st.proof_table_slice().to_vec();
    let proof_table_blob = Blake3Hex32::of_bytes(&proof_table_bytes);
    if &proof_table_blob != integrity_candidate.proof_blob_blake3() {
        return Err(UcmCliError::fail(
            E_MERKLE_WORLD_ADMITTED_DIGEST_MISMATCH,
            "auto-admitted proof_table BLAKE3 disagrees with IntegrityAdmittedParetoCandidate",
        ));
    }
    let kernel_replay_steps = admitted
        .view()
        .replayed_symbols()
        .iter()
        .fold(0u64, |acc, s| {
            acc.saturating_add(s.kernel_report().steps_used())
        });
    Ok(ProveParetoPayload::IntegrityAdmitted {
        candidate: integrity_candidate,
        proof_table_blob,
        proof_table_bytes,
        replayed_symbol_count: admitted.view().replayed_symbol_count(),
        kernel_replay_steps,
    })
}

fn expected_stmt_head_const(expr: &OptionBNoStdExprAst) -> Option<&str> {
    let mut cur = expr;
    loop {
        match cur {
            OptionBNoStdExprAst::App(fn_expr, _) => cur = fn_expr.as_ref(),
            OptionBNoStdExprAst::Const(name) | OptionBNoStdExprAst::ConstLevels(name, _) => {
                return Some(name.as_str());
            }
            OptionBNoStdExprAst::BVar(_)
            | OptionBNoStdExprAst::Sort(_)
            | OptionBNoStdExprAst::Lam { ty: _, body: _ }
            | OptionBNoStdExprAst::ForallE { ty: _, body: _ }
            | OptionBNoStdExprAst::LetE {
                ty: _,
                val: _,
                body: _,
            }
            | OptionBNoStdExprAst::Proj {
                type_name: _,
                idx: _,
                struct_expr: _,
            }
            | OptionBNoStdExprAst::NatVal(_)
            | OptionBNoStdExprAst::StrVal(_) => return None,
        }
    }
}

fn replay_behavioral_auto_through_gate17(
    inp: &ProveCliArgs,
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    fn_name: &str,
    stack_bytes: u64,
    npkg_bytes: &[u8],
    exec_text_blake3: &Blake3Hex32,
    artifact_blake3: &Blake3Hex32,
    bundle: &Ext5ElaboratedNld1Bundle,
) -> Result<(BehavioralAutoProofWitness, ProveParetoPayload), UcmCliError> {
    if !bundle.refines_exact_machine_bytes()
        || expected_stmt_head_const(bundle.expected_statement())
            != Some("NobleNativeExt5.BehavioralScalarKernelCert")
    {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
            "only machine-code-refining BehavioralScalarKernelCert may mint ProofAdmitted \
             (BehavioralHintLoopCert is permanently blocked from ProofAdmitted)",
        ));
    }
    let base_pin_hex = Blake3Hex32::from_bytes(bundle.base_checkpoint().closure_blake3()).to_hex();
    if base_pin_hex != PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3 {
        return Err(UcmCliError::fail(
            E_EXT5_BASE_PIN_MISMATCH,
            format!(
                "Ext5 base checkpoint closure `{base_pin_hex}` != compiled-in pin \
                 `{PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3}`"
            ),
        ));
    }
    if bundle.step_bound() == 0 || bundle.step_bound() == u64::MAX {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
            "behavioral auto proof must carry a finite non-zero step_bound (< u64::MAX)",
        ));
    }
    let key = (inp.isa_tag.clone(), fn_name.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), bundle.expected_statement().clone());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key.clone(),
        DeltaCodeBinding {
            code_def: bundle.code_def().to_string(),
            code_layout: bundle.code_layout(),
            meaning_closure_blake3: bundle.meaning_closure_blake3(),
        },
    );
    let mut expected_symbol_spec_ids = BTreeMap::new();
    expected_symbol_spec_ids.insert(key, *spec_id.as_bytes());
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: bundle.base_checkpoint(),
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: EXT5_KERNEL_LIMITS,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id.as_bytes()),
        expected_exec_text_blake3: Some(*exec_text_blake3.as_bytes()),
        expected_artifact_blake3: Some(*artifact_blake3.as_bytes()),
    };
    // Gate 17 choke point: reuse existing `verify_npkg_v3_embed_admitted` exclusively.
    let (embed_binding, admitted) = verify_npkg_v3_embed_admitted(npkg_bytes, &auth, &policy)
        .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    let inner = admitted.view();
    if !inner.admitted() || !inner.spec_verified() || !inner.code_bound() {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
            "Gate 17 replay did not yield admitted=true, spec_verified=true, code_bound=true",
        ));
    }
    let payload = verify_admitted_candidate_matches_cli(
        &admitted,
        &embed_binding,
        &LiveAdmitMatchCtx {
            npkg_bytes,
            spec_id,
            abi_id,
            isa_tag: &inp.isa_tag,
            step_bound: bundle.step_bound(),
            stack_bytes,
            ct_level: inp.ct_level,
            certified_steps_const: Some(bundle.step_bound()),
            auth_mode: LiveProveAuthMode::AutoKeylessBehavioralProof,
        },
    )?;
    let (replayed_symbol_count, kernel_replay_steps) = match &payload {
        ProveParetoPayload::ProofAdmitted {
            candidate: _,
            proof_table_blob: _,
            proof_table_bytes: _,
            replayed_symbol_count,
            kernel_replay_steps,
            auth_mode: _,
        } => (*replayed_symbol_count, *kernel_replay_steps),
        ProveParetoPayload::StructuralUnadmitted(_)
        | ProveParetoPayload::IntegrityAdmitted {
            candidate: _,
            proof_table_blob: _,
            proof_table_bytes: _,
            replayed_symbol_count: _,
            kernel_replay_steps: _,
        } => {
            return Err(UcmCliError::fail(
                E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                "internal invariant: expected ProofAdmitted payload after behavioral Gate 17 replay",
            ));
        }
    };
    let witness = BehavioralAutoProofWitness {
        checker_id: DEFAULT_UCM_PROVE_BEHAVIORAL_AUTO_CHECKER_ID,
        step_bound: bundle.step_bound(),
        replayed_symbol_count,
        kernel_replay_steps,
        cert_kind: BehavioralAutoCertKind::Ext5(bundle.cert_kind().clone()),
        toolchain_pinned: bundle.toolchain_pinned(),
    };
    Ok((witness, payload))
}

fn replay_ext6_behavioral_auto_through_gate17(
    inp: &ProveCliArgs,
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    fn_name: &str,
    stack_bytes: u64,
    npkg_bytes: &[u8],
    exec_text_blake3: &Blake3Hex32,
    artifact_blake3: &Blake3Hex32,
    bundle: &Ext6ElaboratedNld1Bundle,
) -> Result<(BehavioralAutoProofWitness, ProveParetoPayload), UcmCliError> {
    let expected_pin = match (
        bundle.refines_exact_machine_bytes(),
        expected_stmt_head_const(bundle.expected_statement()),
    ) {
        (true, Some("NobleNativeExt6.Ext6DecodedLoopCert")) => PINNED_EXT6_MEANING_BLAKE3,
        (true, Some("NobleNativeExt6.Ext6BufKernelCert")) => PINNED_EXT6_BUF_CERT_MEANING_BLAKE3,
        _ => {
            return Err(UcmCliError::fail(
                E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                "only machine-code-refining Ext6DecodedLoopCert or Ext6BufKernelCert may mint ProofAdmitted",
            ));
        }
    };
    let base_pin_hex = Blake3Hex32::from_bytes(bundle.base_checkpoint().closure_blake3()).to_hex();
    if base_pin_hex != expected_pin {
        return Err(UcmCliError::fail(
            E_EXT6_BASE_PIN_MISMATCH,
            format!(
                "Ext6 base checkpoint closure `{base_pin_hex}` != compiled-in pin `{expected_pin}`"
            ),
        ));
    }
    if bundle.step_bound() == 0 || bundle.step_bound() == u64::MAX {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
            "Ext6 behavioral auto proof must carry a finite non-zero step_bound (< u64::MAX)",
        ));
    }
    let key = (inp.isa_tag.clone(), fn_name.to_string());
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(key.clone(), bundle.expected_statement().clone());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        key.clone(),
        DeltaCodeBinding {
            code_def: bundle.code_def().to_string(),
            code_layout: bundle.code_layout(),
            meaning_closure_blake3: bundle.meaning_closure_blake3(),
        },
    );
    let mut expected_symbol_spec_ids = BTreeMap::new();
    expected_symbol_spec_ids.insert(key, *spec_id.as_bytes());
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: bundle.base_checkpoint(),
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: EXT6_KERNEL_LIMITS,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id.as_bytes()),
        expected_exec_text_blake3: Some(*exec_text_blake3.as_bytes()),
        expected_artifact_blake3: Some(*artifact_blake3.as_bytes()),
    };
    // Gate 17 choke point: reuse existing `verify_npkg_v3_embed_admitted` exclusively.
    let (embed_binding, admitted) = verify_npkg_v3_embed_admitted(npkg_bytes, &auth, &policy)
        .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    let inner = admitted.view();
    if !inner.admitted() || !inner.spec_verified() || !inner.code_bound() {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
            "Ext6 Gate 17 replay did not yield admitted=true, spec_verified=true, code_bound=true",
        ));
    }
    let payload = verify_admitted_candidate_matches_cli(
        &admitted,
        &embed_binding,
        &LiveAdmitMatchCtx {
            npkg_bytes,
            spec_id,
            abi_id,
            isa_tag: &inp.isa_tag,
            step_bound: bundle.step_bound(),
            stack_bytes,
            ct_level: inp.ct_level,
            certified_steps_const: Some(bundle.step_bound()),
            auth_mode: LiveProveAuthMode::AutoKeylessBehavioralProof,
        },
    )?;
    let (replayed_symbol_count, kernel_replay_steps) = match &payload {
        ProveParetoPayload::ProofAdmitted {
            candidate: _,
            proof_table_blob: _,
            proof_table_bytes: _,
            replayed_symbol_count,
            kernel_replay_steps,
            auth_mode: _,
        } => (*replayed_symbol_count, *kernel_replay_steps),
        ProveParetoPayload::StructuralUnadmitted(_)
        | ProveParetoPayload::IntegrityAdmitted {
            candidate: _,
            proof_table_blob: _,
            proof_table_bytes: _,
            replayed_symbol_count: _,
            kernel_replay_steps: _,
        } => {
            return Err(UcmCliError::fail(
                E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                "internal invariant: expected ProofAdmitted payload after Ext6 Gate 17 replay",
            ));
        }
    };
    let witness = BehavioralAutoProofWitness {
        checker_id: DEFAULT_UCM_PROVE_BEHAVIORAL_EXT6_CHECKER_ID,
        step_bound: bundle.step_bound(),
        replayed_symbol_count,
        kernel_replay_steps,
        cert_kind: BehavioralAutoCertKind::Ext6(bundle.cert_kind().clone()),
        toolchain_pinned: bundle.toolchain_pinned(),
    };
    Ok((witness, payload))
}

fn try_ext6_behavioral_auto_prove(
    inp: &ProveCliArgs,
    binding: &TermBinding,
    spec_id: &Blake3Hex32,
    fn_name: &str,
    rendered_nssa: &str,
    artifact: &RegallocStoreWorldArtifact,
    lean_olean_dir: Option<&Path>,
) -> Result<Option<Result<VerifiedProveInputs, String>>, UcmCliError> {
    if resolve_ext6_olean_dir(lean_olean_dir).is_none() {
        return Ok(None);
    }
    let plan_opt = generate_ext6_behavioral_certificate(rendered_nssa, &artifact.text_bytes, None)
        .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    let Some(plan) = plan_opt else {
        return Ok(None);
    };
    if !plan.refines_exact_machine_bytes() {
        return Ok(None);
    }
    let bundle = match elaborate_and_export_ext6_behavioral_nld1(&plan, lean_olean_dir) {
        Ok(b) => b,
        Err(e) if e.code == E_EXT6_BASE_PIN_MISMATCH => {
            return Err(UcmCliError::fail(e.code, e.message));
        }
        Err(e) => {
            return Ok(Some(Err(format!("{}: {}", e.code, e.message))));
        }
    };
    // Default for Ext6: also verify O(1) ByteArrayRef delta through NoStdLeanKernel.
    let baref_plan = generate_ext6_bytearray_ref_certificate(
        fn_name,
        plan.ssa_blake3(),
        &artifact.text_bytes,
        bundle.step_bound(),
        bundle.cert_kind().profile_tag(),
    )
    .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    let baref_report = match verify_ext6_bytearray_ref_nld1_o1(
        &baref_plan,
        &artifact.text_bytes,
        lean_olean_dir,
    ) {
        Ok(r) => r,
        Err(e) if e.code == E_EXT6_BASE_PIN_MISMATCH => {
            return Err(UcmCliError::fail(e.code, e.message));
        }
        Err(e) => {
            return Ok(Some(Err(format!("{}: {}", e.code, e.message))));
        }
    };

    let stack_bytes = artifact.static_stack_bound_bytes as u64;
    let (contract_id, abi_id) =
        derive_auto_contract_and_abi_ids(spec_id, &binding.dag_root, &inp.isa_tag, stack_bytes);
    let (npkg_bytes, exec_text_blake3, artifact_blake3) = build_auto_npkg_v3_with_target(
        fn_name,
        artifact,
        spec_id,
        &contract_id,
        &abi_id,
        bundle.target_root(),
        b"noble-ucm-prove-behavioral-auto-ext6/v1",
        bundle.nld1_bytes(),
    )?;
    let (witness, pareto_payload) = replay_ext6_behavioral_auto_through_gate17(
        inp,
        spec_id,
        &abi_id,
        fn_name,
        stack_bytes,
        &npkg_bytes,
        &exec_text_blake3,
        &artifact_blake3,
        &bundle,
    )?;
    let semantics_blake3 = Blake3Hex32::from_bytes(bundle.base_checkpoint().closure_blake3());
    let proof_bytes = bundle.nld1_bytes().to_vec();
    let npkg_v3_blob = Blake3Hex32::of_bytes(&npkg_bytes);
    let proof_nld1_blob = Blake3Hex32::of_bytes(&proof_bytes);
    let effective_checker_id = witness.checker_id().to_string();
    let proven_step_bound = witness.step_bound();
    let cert_kind = witness.cert_kind().clone();
    Ok(Some(Ok(VerifiedProveInputs {
        spec_id: spec_id.clone(),
        abi_id,
        effective_checker_id,
        semantics_blake3,
        npkg_bytes,
        npkg_v3_blob,
        extra_cas_blobs: Vec::new(),
        proof_bytes,
        proof_nld1_blob,
        cache_entry: None,
        nanoda_stack_bytes: 0,
        con_ron_verified: false,
        leanchecker_verified: false,
        pareto_payload,
        auto_telemetry: Some(AutoProveTelemetry {
            code_layout: bundle.code_layout(),
            compiled_code_bytes: artifact.text_bytes.len(),
            behavioral_proof_discharged: true,
            step_bound: proven_step_bound,
            cert_kind: Some(cert_kind),
            toolchain_pinned: Some(witness.toolchain_pinned()),
            bytearray_ref_o1_verified: true,
            bytearray_ref_cic_steps: Some(baref_report.cic_steps()),
            bytearray_ref_nld1_bytes_len: Some(baref_report.nld1_bytes_len()),
            multi_isa_verified: false,
            multi_isa_fat_npkg_v3_blob: None,
            pareto_x86_npkg_v3_blob: None,
            compiled_x86_code_bytes: None,
            compiled_fat_multi_isa_code_bytes: None,
            multi_isa_profiles: None,
            multi_isa_replayed_symbol_count: None,
            multi_isa_report: None,
        }),
    })))
}

fn build_wx_clean_elf64_multi_isa(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let text_off = 0x1000usize;
    let total = text_off.saturating_add(code.len());
    let mut buf = vec![0u8; total];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2; // ELFCLASS64
    buf[5] = 1; // ELFDATA2LSB
    buf[6] = 1; // EV_CURRENT
    buf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    buf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    buf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    buf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum

    let ph = 64usize;
    let clen = code.len() as u64;
    buf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    buf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes()); // PF_R | PF_X
    buf[ph + 8..ph + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 16..ph + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 24..ph + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 32..ph + 40].copy_from_slice(&clen.to_le_bytes());
    buf[ph + 40..ph + 48].copy_from_slice(&clen.to_le_bytes());
    buf[ph + 48..ph + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

fn build_nfat_payload_multi_isa(slices: &[(NpkgCoreIsaProfile, Vec<u8>)]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE
        .saturating_add(slices.len().saturating_mul(NFAT_SLICE_RECORD_SIZE));
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, (profile, bytes)) in slices.iter().enumerate() {
        let off = out.len().div_ceil(16).saturating_mul(16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec =
            NFAT_PAYLOAD_HEADER_SIZE.saturating_add(idx.saturating_mul(NFAT_SLICE_RECORD_SIZE));
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }
    out
}

/// Deterministic fat 3-ISA `.npkg` v3 container + consumer policy pieces built from a verified
/// [`MultiIsaFatProofReport`].
pub struct FatMultiIsaNpkgV3Bundle {
    pub fat_npkg_bytes: Vec<u8>,
    pub exec_text_blake3: Blake3Hex32,
    pub artifact_blake3: Blake3Hex32,
    pub expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    pub symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    pub expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
    pub isa_offsets: BTreeMap<String, (usize, usize)>,
}

/// Pack all 3 ISA artifacts (`x86_64-baseline`, `aarch64-neon`, `riscv64`) from a
/// [`MultiIsaFatProofReport`] into ONE fat `.npkg` v3 (`NpkgFatLayoutMode::FatMultiIsa`).
pub fn build_fat_three_isa_npkg_v3_from_report(
    fn_name: &str,
    spec_id: &Blake3Hex32,
    contract_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    report: &MultiIsaFatProofReport,
) -> Result<FatMultiIsaNpkgV3Bundle, UcmCliError> {
    if report.artifacts().len() != 3 {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
            format!(
                "expected 3 ISA artifacts for fat multi-ISA .npkg v3, got {}",
                report.artifacts().len()
            ),
        ));
    }
    let mut exec_text = Vec::new();
    let mut nfat_slices: Vec<(NpkgCoreIsaProfile, Vec<u8>)> = Vec::with_capacity(3);
    let mut build_syms: Vec<NpkgV3BuildSymbol<'_>> = Vec::with_capacity(3);
    let mut expected_statements = BTreeMap::new();
    let mut symbol_bindings = BTreeMap::new();
    let mut expected_symbol_spec_ids = BTreeMap::new();
    let mut isa_offsets = BTreeMap::new();

    for art in report.artifacts() {
        let aligned = exec_text.len().div_ceil(16).saturating_mul(16);
        exec_text.resize(aligned, 0);
        let slice_start = exec_text.len();
        exec_text.extend_from_slice(art.code_bytes());
        let profile = art.arch().isa_profile();
        let e_machine: u16 = match art.arch() {
            RelIsaArch::X86_64 => 62,
            RelIsaArch::Aarch64 => 183,
            RelIsaArch::Riscv64 => 243,
        };
        let elf_slice = build_wx_clean_elf64_multi_isa(e_machine, art.code_bytes());
        nfat_slices.push((profile, elf_slice));

        let exec_offset = u32::try_from(slice_start).map_err(|_| {
            UcmCliError::fail(
                E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                "fat exec_offset overflow",
            )
        })?;
        let size_bytes = u32::try_from(art.code_bytes().len()).map_err(|_| {
            UcmCliError::fail(
                E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                "fat size_bytes overflow",
            )
        })?;
        build_syms.push(NpkgV3BuildSymbol {
            name: fn_name,
            exec_offset,
            size_bytes,
            stack_bound_bytes: 0,
            isa_profile: profile,
            spec_id: *spec_id.as_bytes(),
            target_root: art.target_root(),
            nld1_bytes: art.nld1_bytes(),
        });
        let key = (profile.as_str().to_string(), fn_name.to_string());
        expected_statements.insert(key.clone(), art.expected_statement().clone());
        symbol_bindings.insert(
            key.clone(),
            DeltaCodeBinding {
                code_def: art.code_def().to_string(),
                code_layout: art.code_layout(),
                meaning_closure_blake3: art.meaning_closure_blake3(),
            },
        );
        expected_symbol_spec_ids.insert(key, *spec_id.as_bytes());
        isa_offsets.insert(
            profile.as_str().to_string(),
            (slice_start, art.code_bytes().len()),
        );
    }

    let payload_bytes = build_nfat_payload_multi_isa(&nfat_slices);
    let fat_npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *contract_id.as_bytes(),
        abi_id: *abi_id.as_bytes(),
        metadata_bytes: b"noble-ucm-prove-multi-isa-fat-behavioral/v1",
        exec_text_bytes: &exec_text,
        payload_bytes: &payload_bytes,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &build_syms,
    })
    .map_err(|e| UcmCliError::fail(e.code, e.message))?;

    let exec_text_blake3 = Blake3Hex32::of_bytes(&exec_text);
    let artifact_blake3 = Blake3Hex32::of_bytes(&payload_bytes);
    Ok(FatMultiIsaNpkgV3Bundle {
        fat_npkg_bytes,
        exec_text_blake3,
        artifact_blake3,
        expected_statements,
        symbol_bindings,
        expected_symbol_spec_ids,
        isa_offsets,
    })
}

fn try_multi_isa_behavioral_auto_prove(
    inp: &ProveCliArgs,
    binding: &TermBinding,
    spec_id: &Blake3Hex32,
    fn_name: &str,
    rendered_nssa: &str,
    artifact: &RegallocStoreWorldArtifact,
    lean_olean_dir: Option<&Path>,
) -> Result<VerifiedProveInputs, UcmCliError> {
    let report = elaborate_multi_isa_behavioral_nld1(
        rendered_nssa,
        Some(&artifact.text_bytes),
        lean_olean_dir,
    )
    .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    let base_pin_hex = Blake3Hex32::from_bytes(report.base_checkpoint().closure_blake3()).to_hex();
    if base_pin_hex != PINNED_REL_EQUIV_MULTI_ISA_MEANING_BLAKE3 {
        return Err(UcmCliError::fail(
            "E_REL_EQUIV_BASE_PIN_MISMATCH",
            format!(
                "MultiIsa base checkpoint closure `{base_pin_hex}` != compiled-in pin \
                 `{PINNED_REL_EQUIV_MULTI_ISA_MEANING_BLAKE3}`"
            ),
        ));
    }

    let (contract_id, abi_id) =
        derive_auto_contract_and_abi_ids(spec_id, &binding.dag_root, &inp.isa_tag, 0);
    let fat_bundle =
        build_fat_three_isa_npkg_v3_from_report(fn_name, spec_id, &contract_id, &abi_id, &report)?;

    let fat_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: report.base_checkpoint(),
        expected_symbol_spec_ids: Some(&fat_bundle.expected_symbol_spec_ids),
        expected_statements: &fat_bundle.expected_statements,
        symbol_bindings: &fat_bundle.symbol_bindings,
        limits: REL_EQUIV_KERNEL_LIMITS,
    };
    let fat_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id.as_bytes()),
        expected_exec_text_blake3: Some(*fat_bundle.exec_text_blake3.as_bytes()),
        expected_artifact_blake3: Some(*fat_bundle.artifact_blake3.as_bytes()),
    };
    let (_fat_embed_binding, fat_admitted) = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("noble-ucm-fat-gate17".to_string())
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, || {
                verify_npkg_v3_embed_admitted(&fat_bundle.fat_npkg_bytes, &fat_auth, &fat_policy)
            })
            .map_err(|e| {
                UcmCliError::fail(
                    E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                    format!("failed spawning 16 MiB fat Gate-17 thread: {e}"),
                )
            })?
            .join()
            .map_err(|_| {
                UcmCliError::fail(
                    E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                    "16 MiB fat Gate-17 replay thread panicked",
                )
            })?
            .map_err(|e| UcmCliError::fail(e.code, e.message))
    })?;
    let fat_view = fat_admitted.view();
    if !fat_view.admitted()
        || !fat_view.spec_verified()
        || !fat_view.code_bound()
        || fat_view.replayed_symbol_count() != 3
    {
        return Err(UcmCliError::fail(
            E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
            format!(
                "fat 3-ISA Gate-17 replay failed completeness check (admitted={}, \
                 spec_verified={}, code_bound={}, replayed_symbol_count={})",
                fat_view.admitted(),
                fat_view.spec_verified(),
                fat_view.code_bound(),
                fat_view.replayed_symbol_count()
            ),
        ));
    }

    let x86_art = report
        .artifacts()
        .iter()
        .find(|a| a.arch() == RelIsaArch::X86_64)
        .ok_or_else(|| {
            UcmCliError::fail(
                E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                "missing x86_64 artifact in MultiIsaFatProofReport",
            )
        })?;
    let x86_elf = build_wx_clean_elf64_multi_isa(62, x86_art.code_bytes());
    let x86_size_u32 = u32::try_from(x86_art.code_bytes().len()).map_err(|_| {
        UcmCliError::fail(
            E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
            "x86 code size overflow",
        )
    })?;
    let x86_sym = NpkgV3BuildSymbol {
        name: fn_name,
        exec_offset: 0,
        size_bytes: x86_size_u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: *spec_id.as_bytes(),
        target_root: x86_art.target_root(),
        nld1_bytes: x86_art.nld1_bytes(),
    };
    let x86_npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id.as_bytes(),
        contract_id: *contract_id.as_bytes(),
        abi_id: *abi_id.as_bytes(),
        metadata_bytes: b"noble-ucm-prove-multi-isa-x86-frontier/v1",
        exec_text_bytes: x86_art.code_bytes(),
        payload_bytes: &x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[x86_sym],
    })
    .map_err(|e| UcmCliError::fail(e.code, e.message))?;

    let x86_key = (inp.isa_tag.clone(), fn_name.to_string());
    let mut x86_stmts = BTreeMap::new();
    x86_stmts.insert(x86_key.clone(), x86_art.expected_statement().clone());
    let mut x86_bindings = BTreeMap::new();
    x86_bindings.insert(
        x86_key.clone(),
        DeltaCodeBinding {
            code_def: x86_art.code_def().to_string(),
            code_layout: x86_art.code_layout(),
            meaning_closure_blake3: x86_art.meaning_closure_blake3(),
        },
    );
    let mut x86_spec_ids = BTreeMap::new();
    x86_spec_ids.insert(x86_key, *spec_id.as_bytes());
    let x86_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: report.base_checkpoint(),
        expected_symbol_spec_ids: Some(&x86_spec_ids),
        expected_statements: &x86_stmts,
        symbol_bindings: &x86_bindings,
        limits: REL_EQUIV_KERNEL_LIMITS,
    };
    let x86_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id.as_bytes()),
        expected_exec_text_blake3: Some(*blake3::hash(x86_art.code_bytes()).as_bytes()),
        expected_artifact_blake3: Some(*blake3::hash(&x86_elf).as_bytes()),
    };
    let (x86_embed_binding, x86_admitted) = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("noble-ucm-x86-gate17".to_string())
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, || {
                verify_npkg_v3_embed_admitted(&x86_npkg_bytes, &x86_auth, &x86_policy)
            })
            .map_err(|e| {
                UcmCliError::fail(
                    E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                    format!("failed spawning 16 MiB x86 Gate-17 thread: {e}"),
                )
            })?
            .join()
            .map_err(|_| {
                UcmCliError::fail(
                    E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                    "16 MiB x86 Gate-17 replay thread panicked",
                )
            })?
            .map_err(|e| UcmCliError::fail(e.code, e.message))
    })?;
    let pareto_payload = verify_admitted_candidate_matches_cli(
        &x86_admitted,
        &x86_embed_binding,
        &LiveAdmitMatchCtx {
            npkg_bytes: &x86_npkg_bytes,
            spec_id,
            abi_id: &abi_id,
            isa_tag: &inp.isa_tag,
            step_bound: x86_art.step_bound(),
            stack_bytes: 0,
            ct_level: inp.ct_level,
            certified_steps_const: Some(x86_art.step_bound()),
            auth_mode: LiveProveAuthMode::AutoKeylessBehavioralProof,
        },
    )?;

    let fat_npkg_v3_blob = Blake3Hex32::of_bytes(&fat_bundle.fat_npkg_bytes);
    let x86_npkg_v3_blob = Blake3Hex32::of_bytes(&x86_npkg_bytes);
    let proof_bytes = x86_art.nld1_bytes().to_vec();
    let proof_nld1_blob = Blake3Hex32::of_bytes(&proof_bytes);
    let semantics_blake3 = Blake3Hex32::from_bytes(report.base_checkpoint().closure_blake3());
    let profiles: Vec<String> = report
        .isa_summaries()
        .iter()
        .map(|s| s.isa_profile().to_string())
        .collect();
    let archs: Vec<String> = report
        .isa_summaries()
        .iter()
        .map(|s| s.arch().as_str().to_string())
        .collect();
    let replayed_count = fat_view.replayed_symbol_count();
    let x86_code_bytes_len = x86_art.code_bytes().len();
    let total_code_bytes: usize = report
        .artifacts()
        .iter()
        .map(|a| a.code_bytes().len())
        .sum();
    let toolchain_pinned = report.toolchain_pinned();

    Ok(VerifiedProveInputs {
        spec_id: spec_id.clone(),
        abi_id,
        effective_checker_id: DEFAULT_UCM_PROVE_MULTI_ISA_CHECKER_ID.to_string(),
        semantics_blake3,
        npkg_bytes: fat_bundle.fat_npkg_bytes,
        npkg_v3_blob: fat_npkg_v3_blob.clone(),
        extra_cas_blobs: vec![(x86_npkg_v3_blob.clone(), x86_npkg_bytes)],
        proof_bytes,
        proof_nld1_blob,
        cache_entry: None,
        nanoda_stack_bytes: 0,
        con_ron_verified: false,
        leanchecker_verified: false,
        pareto_payload,
        auto_telemetry: Some(AutoProveTelemetry {
            code_layout: ByteListLayout::FlatU8,
            compiled_code_bytes: x86_code_bytes_len,
            behavioral_proof_discharged: true,
            step_bound: x86_art.step_bound(),
            cert_kind: Some(BehavioralAutoCertKind::MultiIsaFat {
                isa_count: 3,
                archs,
            }),
            toolchain_pinned: Some(toolchain_pinned),
            bytearray_ref_o1_verified: false,
            bytearray_ref_cic_steps: None,
            bytearray_ref_nld1_bytes_len: None,
            multi_isa_verified: true,
            multi_isa_fat_npkg_v3_blob: Some(fat_npkg_v3_blob),
            pareto_x86_npkg_v3_blob: Some(x86_npkg_v3_blob),
            compiled_x86_code_bytes: Some(x86_code_bytes_len),
            compiled_fat_multi_isa_code_bytes: Some(total_code_bytes),
            multi_isa_profiles: Some(profiles),
            multi_isa_replayed_symbol_count: Some(replayed_count),
            multi_isa_report: Some(report),
        }),
    })
}

fn try_behavioral_auto_prove(
    inp: &ProveCliArgs,
    binding: &TermBinding,
    spec_id: &Blake3Hex32,
    fn_name: &str,
    rendered_nssa: &str,
    artifact: &RegallocStoreWorldArtifact,
    bytearray_ref: bool,
    lean_olean_dir: Option<&Path>,
) -> Result<Result<VerifiedProveInputs, String>, UcmCliError> {
    if let Some(ext6_res) = try_ext6_behavioral_auto_prove(
        inp,
        binding,
        spec_id,
        fn_name,
        rendered_nssa,
        artifact,
        lean_olean_dir,
    )? {
        return Ok(ext6_res);
    }

    let plan_opt = generate_ext5_behavioral_certificate(rendered_nssa, &artifact.text_bytes, None)
        .map_err(|e| UcmCliError::fail(e.code, e.message))?;
    let Some(plan) = plan_opt else {
        return Ok(Err(
            "term falls outside the automated NobleNativeRefineExt5/Ext6 machine-code-refining \
             fragment (straight-line scalar, decoded bounded linear loop, or disjoint-slice buffer)"
                .to_string(),
        ));
    };
    if !plan.refines_exact_machine_bytes() {
        return Ok(Err(
            "BehavioralHintLoopCert verifies only an abstract Z3-guided loop model and does not \
             decode or refine x86-64 machine bytes; provide NobleNativeRefineExt6.olean for \
             decoded loop ProofAdmitted or route honestly to IntegrityAdmitted (step_bound=u64::MAX)"
                .to_string(),
        ));
    }
    let bundle = match elaborate_and_export_ext5_behavioral_nld1(&plan, lean_olean_dir) {
        Ok(b) => b,
        Err(e) if e.code == E_EXT5_BASE_PIN_MISMATCH => {
            return Err(UcmCliError::fail(e.code, e.message));
        }
        Err(e) => {
            return Ok(Err(format!("{}: {}", e.code, e.message)));
        }
    };
    let (bytearray_ref_o1_verified, bytearray_ref_cic_steps, bytearray_ref_nld1_bytes_len) =
        if bytearray_ref && resolve_ext6_olean_dir(lean_olean_dir).is_some() {
            let baref_plan = generate_ext6_bytearray_ref_certificate(
                fn_name,
                plan.ssa_blake3(),
                &artifact.text_bytes,
                bundle.step_bound(),
                "x86_64-ext5-scalar",
            )
            .map_err(|e| UcmCliError::fail(e.code, e.message))?;
            let baref_report = match verify_ext6_bytearray_ref_nld1_o1(
                &baref_plan,
                &artifact.text_bytes,
                lean_olean_dir,
            ) {
                Ok(r) => r,
                Err(e) if e.code == E_EXT6_BASE_PIN_MISMATCH => {
                    return Err(UcmCliError::fail(e.code, e.message));
                }
                Err(e) => return Ok(Err(format!("{}: {}", e.code, e.message))),
            };
            (
                true,
                Some(baref_report.cic_steps()),
                Some(baref_report.nld1_bytes_len()),
            )
        } else {
            (false, None, None)
        };
    let stack_bytes = artifact.static_stack_bound_bytes as u64;
    let (contract_id, abi_id) =
        derive_auto_contract_and_abi_ids(spec_id, &binding.dag_root, &inp.isa_tag, stack_bytes);
    let (npkg_bytes, exec_text_blake3, artifact_blake3) = build_auto_npkg_v3_with_target(
        fn_name,
        artifact,
        spec_id,
        &contract_id,
        &abi_id,
        bundle.target_root(),
        b"noble-ucm-prove-behavioral-auto/v1",
        bundle.nld1_bytes(),
    )?;
    let (witness, pareto_payload) = replay_behavioral_auto_through_gate17(
        inp,
        spec_id,
        &abi_id,
        fn_name,
        stack_bytes,
        &npkg_bytes,
        &exec_text_blake3,
        &artifact_blake3,
        &bundle,
    )?;
    let semantics_blake3 = Blake3Hex32::from_bytes(bundle.base_checkpoint().closure_blake3());
    let proof_bytes = bundle.nld1_bytes().to_vec();
    let npkg_v3_blob = Blake3Hex32::of_bytes(&npkg_bytes);
    let proof_nld1_blob = Blake3Hex32::of_bytes(&proof_bytes);
    let effective_checker_id = witness.checker_id().to_string();
    let proven_step_bound = witness.step_bound();
    let cert_kind = witness.cert_kind().clone();
    Ok(Ok(VerifiedProveInputs {
        spec_id: spec_id.clone(),
        abi_id,
        effective_checker_id,
        semantics_blake3,
        npkg_bytes,
        npkg_v3_blob,
        extra_cas_blobs: Vec::new(),
        proof_bytes,
        proof_nld1_blob,
        cache_entry: None,
        nanoda_stack_bytes: 0,
        con_ron_verified: false,
        leanchecker_verified: false,
        pareto_payload,
        auto_telemetry: Some(AutoProveTelemetry {
            code_layout: bundle.code_layout(),
            compiled_code_bytes: artifact.text_bytes.len(),
            behavioral_proof_discharged: true,
            step_bound: proven_step_bound,
            cert_kind: Some(cert_kind),
            toolchain_pinned: Some(witness.toolchain_pinned()),
            bytearray_ref_o1_verified,
            bytearray_ref_cic_steps,
            bytearray_ref_nld1_bytes_len,
            multi_isa_verified: false,
            multi_isa_fat_npkg_v3_blob: None,
            pareto_x86_npkg_v3_blob: None,
            compiled_x86_code_bytes: None,
            compiled_fat_multi_isa_code_bytes: None,
            multi_isa_profiles: None,
            multi_isa_replayed_symbol_count: None,
            multi_isa_report: None,
        }),
    }))
}

fn validate_auto_prove_artifacts(
    inp: &ProveCliArgs,
    code_layout: ByteListLayout,
    require_proof_admitted: bool,
    bytearray_ref: bool,
    multi_isa: bool,
    lean_olean_dir: Option<&Path>,
    binding: &TermBinding,
    reconstructed: &ReconstructedStoreWorldProg,
    term_path: &str,
) -> Result<VerifiedProveInputs, UcmCliError> {
    let spec_id = resolve_prove_spec_id(binding, inp.spec_id_opt.as_ref(), term_path)?;
    let (fn_name, rendered_nssa, artifact) = compile_term_for_auto_prove(reconstructed, term_path)?;

    if multi_isa {
        return try_multi_isa_behavioral_auto_prove(
            inp,
            binding,
            &spec_id,
            &fn_name,
            &rendered_nssa,
            &artifact,
            lean_olean_dir,
        );
    }

    match try_behavioral_auto_prove(
        inp,
        binding,
        &spec_id,
        &fn_name,
        &rendered_nssa,
        &artifact,
        bytearray_ref,
        lean_olean_dir,
    )? {
        Ok(behavioral_verified) => return Ok(behavioral_verified),
        Err(reason) => {
            if require_proof_admitted {
                return Err(UcmCliError::fail(
                    E_NUCM_AUTO_PROOF_ADMITTED_REQUIRED,
                    format!("--require-proof-admitted failed closed for `{term_path}`: {reason}"),
                ));
            }
        }
    }

    if code_layout == ByteListLayout::Blake3ByteArrayRef {
        let base_checkpoint = evolve_bytearray_ref_base_checkpoint()
            .map_err(|e| UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, e))?;
        let meaning_pin = evolve_bytearray_ref_meaning_pin()
            .map_err(|e| UcmCliError::fail(E_NUCM_PROVE_POLICY_INVALID, e))?;
        let prep =
            prepare_auto_prove_bytearray_ref_container(inp, binding, &spec_id, fn_name, &artifact)?;
        let parsed_policy = build_auto_bytearray_ref_policy_for_symbol(
            &inp.isa_tag,
            &prep.fn_name,
            &spec_id,
            meaning_pin,
        );
        let semantics_blake3 = Blake3Hex32::from_bytes(base_checkpoint.closure_blake3());
        let npkg_v3_blob = Blake3Hex32::of_bytes(&prep.npkg_bytes);
        let proof_nld1_blob = Blake3Hex32::of_bytes(&prep.proof_bytes);
        let pareto_payload =
            admit_auto_prove_prepared(inp, &spec_id, base_checkpoint, &parsed_policy, &prep)?;
        let replay_steps = match &pareto_payload {
            ProveParetoPayload::IntegrityAdmitted {
                candidate: _,
                proof_table_blob: _,
                proof_table_bytes: _,
                replayed_symbol_count: _,
                kernel_replay_steps,
            } => *kernel_replay_steps,
            ProveParetoPayload::StructuralUnadmitted(_)
            | ProveParetoPayload::ProofAdmitted {
                candidate: _,
                proof_table_blob: _,
                proof_table_bytes: _,
                replayed_symbol_count: _,
                kernel_replay_steps: _,
                auth_mode: _,
            } => 0,
        };
        let nld1_len = prep.proof_bytes.len();
        return Ok(VerifiedProveInputs {
            spec_id,
            abi_id: prep.abi_id,
            effective_checker_id: inp.checker_id.clone(),
            semantics_blake3,
            npkg_bytes: prep.npkg_bytes,
            npkg_v3_blob,
            extra_cas_blobs: Vec::new(),
            proof_bytes: prep.proof_bytes,
            proof_nld1_blob,
            cache_entry: None,
            nanoda_stack_bytes: 0,
            con_ron_verified: false,
            leanchecker_verified: false,
            pareto_payload,
            auto_telemetry: Some(AutoProveTelemetry {
                code_layout: ByteListLayout::Blake3ByteArrayRef,
                compiled_code_bytes: prep.compiled_code_bytes,
                behavioral_proof_discharged: false,
                step_bound: prep.step_bound,
                cert_kind: None,
                toolchain_pinned: None,
                bytearray_ref_o1_verified: true,
                bytearray_ref_cic_steps: Some(replay_steps),
                bytearray_ref_nld1_bytes_len: Some(nld1_len),
                multi_isa_verified: false,
                multi_isa_fat_npkg_v3_blob: None,
                pareto_x86_npkg_v3_blob: None,
                compiled_x86_code_bytes: None,
                compiled_fat_multi_isa_code_bytes: None,
                multi_isa_profiles: None,
                multi_isa_replayed_symbol_count: None,
                multi_isa_report: None,
            }),
        });
    }

    let synth_layout = match code_layout {
        ByteListLayout::FlatU8 => SyntheticAutoLayout::FlatU8,
        ByteListLayout::ChunkedListU8 => SyntheticAutoLayout::ChunkedListU8,
        ByteListLayout::Blake3ByteArrayRef => {
            return Err(ucm_usage_err(
                "internal invariant: Blake3ByteArrayRef handled above",
            ));
        }
    };
    let base_env = auto_prove_base_env()?;
    let prep = prepare_auto_prove_container(
        inp,
        synth_layout,
        binding,
        &spec_id,
        base_env,
        fn_name,
        &artifact,
    )?;
    let parsed_policy = build_auto_policy_for_symbol(
        &inp.isa_tag,
        &prep.fn_name,
        &spec_id,
        synth_layout,
        base_env,
    );
    let semantics_blake3 = Blake3Hex32::from_bytes(base_env.checkpoint.closure_blake3());
    let npkg_v3_blob = Blake3Hex32::of_bytes(&prep.npkg_bytes);
    let proof_nld1_blob = Blake3Hex32::of_bytes(&prep.proof_bytes);
    let pareto_payload =
        admit_auto_prove_prepared(inp, &spec_id, &base_env.checkpoint, &parsed_policy, &prep)?;
    // Honest kernel reporting: `--auto` runs `#![no_std]` `NoStdLeanKernel` ONLY — it NEVER runs
    // `nanoda_bin`, `con-ron`, or `leanchecker-paranoid`, so it MUST NOT fabricate an `NPC1`
    // `OptionBProof` cache entry claiming 8 MiB nanoda / con-ron / leanchecker verification.
    Ok(VerifiedProveInputs {
        spec_id,
        abi_id: prep.abi_id,
        effective_checker_id: inp.checker_id.clone(),
        semantics_blake3,
        npkg_bytes: prep.npkg_bytes,
        npkg_v3_blob,
        extra_cas_blobs: Vec::new(),
        proof_bytes: prep.proof_bytes,
        proof_nld1_blob,
        cache_entry: None,
        nanoda_stack_bytes: 0,
        con_ron_verified: false,
        leanchecker_verified: false,
        pareto_payload,
        auto_telemetry: Some(AutoProveTelemetry {
            code_layout,
            compiled_code_bytes: prep.compiled_code_bytes,
            behavioral_proof_discharged: false,
            step_bound: prep.step_bound,
            cert_kind: None,
            toolchain_pinned: None,
            bytearray_ref_o1_verified: false,
            bytearray_ref_cic_steps: None,
            bytearray_ref_nld1_bytes_len: None,
            multi_isa_verified: false,
            multi_isa_fat_npkg_v3_blob: None,
            pareto_x86_npkg_v3_blob: None,
            compiled_x86_code_bytes: None,
            compiled_fat_multi_isa_code_bytes: None,
            multi_isa_profiles: None,
            multi_isa_replayed_symbol_count: None,
            multi_isa_report: None,
        }),
    })
}

fn build_structural_pareto_candidate(
    npkg_bytes: &[u8],
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    proof_nld1_blob: &Blake3Hex32,
    inp: &ProveCliArgs,
    manual: &ManualProveCliArgs,
) -> Result<ParetoCandidate, UcmCliError> {
    let target_isa = NpkgCoreIsaProfile::parse_strict(&inp.isa_tag).ok_or_else(|| {
        UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                "unsupported canonical --isa `{}` for .npkg v3 entry lookup",
                inp.isa_tag
            ),
        )
    })?;
    let pareto_candidate = ParetoCandidate::from_npkg_v3_entry_unadmitted(
        npkg_bytes,
        target_isa,
        spec_id,
        abi_id,
        proof_nld1_blob,
        ParetoCandidateMetrics {
            step_bound: manual.step_bound,
            ct_level: inp.ct_level,
            dep_cut_mask: 0,
        },
    )
    .map_err(map_prove_test_store_err)?;
    if pareto_candidate.isa_tag() != inp.isa_tag {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 derived ISA `{}` disagrees with --isa `{}`",
                pareto_candidate.isa_tag(),
                inp.isa_tag
            ),
        ));
    }
    if pareto_candidate.stack_bytes() != manual.stack_bytes {
        return Err(UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(
                ".npkg v3 derived stack_bytes ({}) disagrees with --stack-bytes ({})",
                pareto_candidate.stack_bytes(),
                manual.stack_bytes
            ),
        ));
    }
    Ok(pareto_candidate)
}

struct ProveCacheBuildInputs<'a> {
    isa_tag: &'a str,
    checker_id: &'a str,
    step_bound: u64,
    stack_bytes: u64,
    nanoda_stack_bytes: u64,
    con_ron_verified: bool,
    leanchecker_verified: bool,
    dag_root: &'a Blake3Hex32,
    spec_id: &'a Blake3Hex32,
    abi_id: &'a Blake3Hex32,
    semantics_blake3: &'a Blake3Hex32,
    npkg_v3_blob: &'a Blake3Hex32,
    proof_nld1_blob: &'a Blake3Hex32,
}

fn build_verified_prove_cache_entry(
    info: &ProveCacheBuildInputs<'_>,
    npkg_bytes: &[u8],
    proof_bytes: &[u8],
) -> Result<ProofCacheEntry, UcmCliError> {
    let key = ProofCacheKey {
        dag_root: info.dag_root.clone(),
        spec_id: info.spec_id.clone(),
        abi_id: info.abi_id.clone(),
        checker_id: info.checker_id.to_string(),
        isa_tag: info.isa_tag.to_string(),
        kind: ProofCacheKind::OptionBProof,
    };
    let payload = ProofCachePayload::OptionBProof {
        npkg_v3_blob: info.npkg_v3_blob.clone(),
        proof_nld1_blob: info.proof_nld1_blob.clone(),
        semantics_blake3: info.semantics_blake3.clone(),
        nanoda_stack_bytes: info.nanoda_stack_bytes,
        con_ron_verified: info.con_ron_verified,
        leanchecker_verified: info.leanchecker_verified,
        proven_step_bound: info.step_bound,
        proven_stack_bytes: info.stack_bytes,
    };
    let cache_entry = ProofCacheEntry::new(key, payload).map_err(map_prove_test_store_err)?;
    cache_entry
        .verify_option_b_blob_bytes(npkg_bytes, proof_bytes)
        .map_err(map_prove_test_store_err)?;
    Ok(cache_entry)
}

fn build_prove_pareto_payload(
    npkg_bytes: &[u8],
    approval_slice: &[u8],
    spec_id: &Blake3Hex32,
    abi_id: &Blake3Hex32,
    proof_nld1_blob: &Blake3Hex32,
    inp: &ProveCliArgs,
    manual: &ManualProveCliArgs,
) -> Result<ProveParetoPayload, UcmCliError> {
    match &manual.live_admit {
        Some(live) => build_live_admitted_pareto_from_cli(
            &LiveAdmitCallParams {
                npkg_bytes,
                spec_id,
                abi_id,
                isa_tag: &inp.isa_tag,
                step_bound: manual.step_bound,
                stack_bytes: manual.stack_bytes,
                ct_level: inp.ct_level,
            },
            approval_slice,
            live,
        ),
        None => Ok(ProveParetoPayload::StructuralUnadmitted(
            build_structural_pareto_candidate(
                npkg_bytes,
                spec_id,
                abi_id,
                proof_nld1_blob,
                inp,
                manual,
            )?,
        )),
    }
}

struct ManualProveRawArtifacts {
    npkg_bytes: Vec<u8>,
    proof_bytes: Vec<u8>,
    abi_id: Blake3Hex32,
    semantics_blake3: Blake3Hex32,
    npkg_v3_blob: Blake3Hex32,
    proof_nld1_blob: Blake3Hex32,
    approval_slice: Vec<u8>,
}

fn load_and_verify_manual_raw_artifacts(
    inp: &ProveCliArgs,
    manual: &ManualProveCliArgs,
    spec_id: &Blake3Hex32,
) -> Result<ManualProveRawArtifacts, UcmCliError> {
    let npkg_bytes =
        read_input_file_nofollow(&manual.npkg_path, MAX_BUNDLE_BYTES, ".npkg v3 input")?;
    let proof_bytes = read_input_file_nofollow(
        &manual.proof_nld1_path,
        MAX_DELTA_WIRE_BYTES,
        "NLD1 proof input",
    )?;
    let npkg_view = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        UcmCliError::fail(
            E_NPC1_INVALID_NPKG,
            format!(".npkg v3 structural verification failed: {e}"),
        )
    })?;
    let abi_id = verify_npkg_header_identities(&npkg_view, spec_id, manual.abi_id_opt.as_ref())?;
    let decoded_nld1 = decode_binary_delta_export_with_limit(&proof_bytes, MAX_DELTA_WIRE_BYTES)
        .map_err(|e| {
            UcmCliError::fail(
                E_NPC1_INVALID_NLD1,
                format!("NLD1 proof wire decode failed: {e}"),
            )
        })?;
    let semantics_blake3 = Blake3Hex32::from_bytes(decoded_nld1.base_closure_blake3());
    let npkg_v3_blob = Blake3Hex32::of_bytes(&npkg_bytes);
    let proof_nld1_blob = Blake3Hex32::of_bytes(&proof_bytes);
    verify_npkg_exact_stack_entry(
        &npkg_view,
        spec_id,
        &abi_id,
        &proof_nld1_blob,
        &inp.isa_tag,
        manual.stack_bytes,
    )?;
    let approval_slice = npkg_view.approval_slice().to_vec();
    Ok(ManualProveRawArtifacts {
        npkg_bytes,
        proof_bytes,
        abi_id,
        semantics_blake3,
        npkg_v3_blob,
        proof_nld1_blob,
        approval_slice,
    })
}

fn validate_manual_prove_artifacts(
    inp: &ProveCliArgs,
    manual: &ManualProveCliArgs,
    binding: &TermBinding,
    term_path: &str,
) -> Result<VerifiedProveInputs, UcmCliError> {
    let spec_id = resolve_prove_spec_id(binding, inp.spec_id_opt.as_ref(), term_path)?;
    let raw = load_and_verify_manual_raw_artifacts(inp, manual, &spec_id)?;
    let cache_entry = build_verified_prove_cache_entry(
        &ProveCacheBuildInputs {
            isa_tag: &inp.isa_tag,
            checker_id: &inp.checker_id,
            step_bound: manual.step_bound,
            stack_bytes: manual.stack_bytes,
            nanoda_stack_bytes: manual.nanoda_stack_bytes,
            con_ron_verified: manual.con_ron_verified,
            leanchecker_verified: manual.leanchecker_verified,
            dag_root: &binding.dag_root,
            spec_id: &spec_id,
            abi_id: &raw.abi_id,
            semantics_blake3: &raw.semantics_blake3,
            npkg_v3_blob: &raw.npkg_v3_blob,
            proof_nld1_blob: &raw.proof_nld1_blob,
        },
        &raw.npkg_bytes,
        &raw.proof_bytes,
    )?;
    let pareto_payload = build_prove_pareto_payload(
        &raw.npkg_bytes,
        &raw.approval_slice,
        &spec_id,
        &raw.abi_id,
        &raw.proof_nld1_blob,
        inp,
        manual,
    )?;
    Ok(VerifiedProveInputs {
        spec_id,
        abi_id: raw.abi_id,
        effective_checker_id: inp.checker_id.clone(),
        semantics_blake3: raw.semantics_blake3,
        npkg_bytes: raw.npkg_bytes,
        npkg_v3_blob: raw.npkg_v3_blob,
        extra_cas_blobs: Vec::new(),
        proof_bytes: raw.proof_bytes,
        proof_nld1_blob: raw.proof_nld1_blob,
        cache_entry: Some(cache_entry),
        nanoda_stack_bytes: manual.nanoda_stack_bytes,
        con_ron_verified: manual.con_ron_verified,
        leanchecker_verified: manual.leanchecker_verified,
        pareto_payload,
        auto_telemetry: None,
    })
}

fn validate_prove_artifacts(
    inp: &ProveCliArgs,
    binding: &TermBinding,
    reconstructed: &ReconstructedStoreWorldProg,
    term_path: &str,
) -> Result<VerifiedProveInputs, UcmCliError> {
    match &inp.mode {
        ProveModeCli::Manual(manual) => {
            validate_manual_prove_artifacts(inp, manual, binding, term_path)
        }
        ProveModeCli::Auto {
            code_layout,
            require_proof_admitted,
            bytearray_ref,
            multi_isa,
            lean_olean_dir,
        } => validate_auto_prove_artifacts(
            inp,
            *code_layout,
            *require_proof_admitted,
            *bytearray_ref,
            *multi_isa,
            lean_olean_dir.as_deref(),
            binding,
            reconstructed,
            term_path,
        ),
    }
}

struct ProveTxContext<'a> {
    resolved_store: &'a Path,
    branch: &'a BranchName,
    isa_tag: &'a str,
    initial_head: &'a Blake3Hex32,
    term_path: &'a str,
    expected_dag_root: &'a Blake3Hex32,
    expected_dag_blob: &'a Blake3Hex32,
    expected_initial_spec_id: &'a Blake3Hex32,
}

struct ProveTxOutcome {
    cache_root: Option<Blake3Hex32>,
    npc1_option_b_cached: bool,
    nanoda_stack_bytes: u64,
    con_ron_verified: bool,
    leanchecker_verified: bool,
    world_root: Blake3Hex32,
    snapshot_hash: Blake3Hex32,
    generation: u64,
    pareto_admitted_to_frontier: bool,
    auth_outcome: ProveAuthOutcome,
    replayed_symbol_count: usize,
    kernel_replay_steps: u64,
    proof_table_blob: Option<Blake3Hex32>,
    updated_paths: Vec<String>,
}

fn verify_locked_branch_state(
    current_snap: &NamespaceSnapshot,
    ctx: &ProveTxContext<'_>,
) -> Result<(), UcmCliError> {
    let current_binding = current_snap.terms.get(ctx.term_path).ok_or_else(|| {
        UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "term `{}` no longer exists on branch `{}`",
                ctx.term_path,
                ctx.branch.as_str()
            ),
        )
    })?;
    if &current_binding.dag_root != ctx.expected_dag_root
        || &current_binding.dag_blob != ctx.expected_dag_blob
    {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "branch `{}` moved concurrently: term `{}` dag_root changed from `{}` to `{}`",
                ctx.branch.as_str(),
                ctx.term_path,
                ctx.expected_dag_root.to_hex(),
                current_binding.dag_root.to_hex()
            ),
        ));
    }
    if current_binding.spec_id.as_ref() != Some(ctx.expected_initial_spec_id) {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "branch `{}` moved concurrently: term `{}` spec_id changed",
                ctx.branch.as_str(),
                ctx.term_path
            ),
        ));
    }
    verify_sibling_aliases_spec_id(
        current_snap,
        ctx.expected_dag_root,
        ctx.expected_initial_spec_id,
        ctx.term_path,
    )
}

fn prepare_branch_update(
    current_snap: NamespaceSnapshot,
    head_hash: Blake3Hex32,
    expected_dag_root: &Blake3Hex32,
    npkg_v3_blob: &Blake3Hex32,
    allow_branch_overwrite: bool,
) -> Result<(Option<NamespaceSnapshot>, Vec<String>, u64), UcmCliError> {
    if !allow_branch_overwrite {
        return Ok((None, Vec::new(), current_snap.generation));
    }
    let mut updated_paths: Vec<String> = Vec::new();
    let mut needs_write = false;
    for (path, entry) in &current_snap.terms {
        if &entry.dag_root == expected_dag_root {
            updated_paths.push(path.clone());
            if entry.npkg_v3_blob.as_ref() != Some(npkg_v3_blob) {
                needs_write = true;
            }
        }
    }
    if !needs_write {
        return Ok((None, updated_paths, current_snap.generation));
    }
    let next_generation = current_snap.generation.checked_add(1).ok_or_else(|| {
        UcmCliError::fail(
            E_UCM_GENERATION_REGRESSION,
            "namespace snapshot generation overflow",
        )
    })?;
    let mut updated_terms = current_snap.terms;
    for entry in updated_terms.values_mut() {
        if &entry.dag_root == expected_dag_root {
            entry.npkg_v3_blob = Some(npkg_v3_blob.clone());
        }
    }
    let next_snap = NamespaceSnapshot {
        generation: next_generation,
        parent_snapshot: Some(head_hash),
        terms: updated_terms,
        patches: current_snap.patches,
    };
    next_snap.validate().map_err(map_prove_test_store_err)?;
    Ok((Some(next_snap), updated_paths, next_generation))
}

fn stage_world_root_update(
    sharded: &mut ShardedDiskBlobStore,
    existing_world: Option<&WorldRootSnapshot>,
    pareto_payload: ProveParetoPayload,
) -> Result<(Option<WorldRootSnapshot>, Blake3Hex32, bool), UcmCliError> {
    let existing_pareto_root = existing_world.and_then(|w| w.pareto_egraph_root()).cloned();
    let pareto_receipt = match pareto_payload {
        ProveParetoPayload::StructuralUnadmitted(candidate) => {
            insert_pareto_candidate_unadmitted(sharded, existing_pareto_root.as_ref(), candidate)
                .map_err(map_prove_test_store_err)?
        }
        ProveParetoPayload::IntegrityAdmitted {
            candidate,
            proof_table_blob: _,
            proof_table_bytes: _,
            replayed_symbol_count: _,
            kernel_replay_steps: _,
        } => insert_pareto_candidate_integrity_admitted(
            sharded,
            existing_pareto_root.as_ref(),
            candidate,
        )
        .map_err(map_prove_test_store_err)?,
        ProveParetoPayload::ProofAdmitted {
            candidate,
            proof_table_blob: _,
            proof_table_bytes: _,
            replayed_symbol_count: _,
            kernel_replay_steps: _,
            auth_mode: _,
        } => insert_pareto_candidate(sharded, existing_pareto_root.as_ref(), candidate)
            .map_err(map_prove_test_store_err)?,
    };
    let admitted_to_frontier = pareto_receipt.admitted_to_frontier();

    if existing_pareto_root.as_ref() == Some(pareto_receipt.new_pareto_root()) {
        if let Some(world) = existing_world {
            let root = world.world_root_blake3().clone();
            return Ok((None, root, admitted_to_frontier));
        }
    }
    let commit_input = match existing_world {
        Some(parent) => WorldRootCommitInput::next_from(
            parent,
            parent.spec_subgraph_root().cloned(),
            Some(pareto_receipt.new_pareto_root().clone()),
            parent.equiv_edges_root().cloned(),
            parent.vein_promotions_blob().cloned(),
        )
        .map_err(map_prove_test_store_err)?,
        None => WorldRootCommitInput::genesis(
            None,
            Some(pareto_receipt.new_pareto_root().clone()),
            None,
            None,
        ),
    };
    let committed = commit_world_root(sharded, commit_input).map_err(map_prove_test_store_err)?;
    let root = committed.world_root_blake3().clone();
    Ok((Some(committed), root, admitted_to_frontier))
}

fn stage_prove_cas_blobs(
    ucm_store: &mut LocalOfflineStore,
    sharded: &mut ShardedDiskBlobStore,
    verified: &VerifiedProveInputs,
) -> Result<(), UcmCliError> {
    sharded
        .put_blob_verified(&verified.npkg_v3_blob, &verified.npkg_bytes)
        .map_err(map_prove_test_store_err)?;
    for (extra_hash, extra_bytes) in &verified.extra_cas_blobs {
        sharded
            .put_blob_verified(extra_hash, extra_bytes)
            .map_err(map_prove_test_store_err)?;
    }
    sharded
        .put_blob_verified(&verified.proof_nld1_blob, &verified.proof_bytes)
        .map_err(map_prove_test_store_err)?;
    match &verified.pareto_payload {
        ProveParetoPayload::ProofAdmitted {
            candidate: _,
            proof_table_blob,
            proof_table_bytes,
            replayed_symbol_count: _,
            kernel_replay_steps: _,
            auth_mode: _,
        }
        | ProveParetoPayload::IntegrityAdmitted {
            candidate: _,
            proof_table_blob,
            proof_table_bytes,
            replayed_symbol_count: _,
            kernel_replay_steps: _,
        } => {
            sharded
                .put_blob_verified(proof_table_blob, proof_table_bytes)
                .map_err(map_prove_test_store_err)?;
        }
        ProveParetoPayload::StructuralUnadmitted(_) => {}
    }
    ucm_store
        .put_blob_verified(&verified.npkg_v3_blob, &verified.npkg_bytes)
        .map_err(map_prove_test_store_err)?;
    Ok(())
}

fn read_and_verify_locked_branch_head(
    ucm_store: &LocalOfflineStore,
    ctx: &ProveTxContext<'_>,
) -> Result<(Blake3Hex32, NamespaceSnapshot), UcmCliError> {
    let head_hash =
        read_branch_head_if_present(ctx.resolved_store, ctx.branch)?.ok_or_else(|| {
            UcmCliError::fail(
                E_NUCM_BRANCH_CAS_MISMATCH,
                format!(
                    "branch `{}` head disappeared concurrently",
                    ctx.branch.as_str()
                ),
            )
        })?;
    if &head_hash != ctx.initial_head {
        return Err(UcmCliError::fail(
            E_NUCM_BRANCH_CAS_MISMATCH,
            format!(
                "branch `{}` moved concurrently: expected head `{}`, observed `{}`",
                ctx.branch.as_str(),
                ctx.initial_head.to_hex(),
                head_hash.to_hex()
            ),
        ));
    }
    let current_snap = get_snapshot(ucm_store, &head_hash).map_err(map_prove_test_store_err)?;
    verify_locked_branch_state(&current_snap, ctx)?;
    Ok((head_hash, current_snap))
}

struct RootCommitPlan<'a> {
    world_ref: &'a AtomicWorldRootRef,
    world_lock: &'a WorldStoreLock,
    cache_lock: &'a ProofCacheRootLock,
    branch_lock: &'a UcmBranchHeadLock,
    prev_cache_root: Option<&'a Blake3Hex32>,
    new_cache_root: Option<&'a Blake3Hex32>,
    expected_world_root: Option<&'a Blake3Hex32>,
    prev_world_snap: Option<&'a WorldRootSnapshot>,
    world_to_commit: Option<&'a WorldRootSnapshot>,
    branch_head_to_write: Option<&'a Blake3Hex32>,
}

fn append_world_rollback(msg: &mut String, world_changed: bool, plan: &RootCommitPlan<'_>) {
    if !world_changed {
        return;
    }
    if let Err(rb_err) = plan
        .world_ref
        .restore_root_under_lock(plan.world_lock, plan.prev_world_snap)
    {
        msg.push_str(&format!("; world_root rollback failed: {rb_err}"));
    }
}

fn append_cache_rollback(msg: &mut String, cache_changed: bool, plan: &RootCommitPlan<'_>) {
    if !cache_changed {
        return;
    }
    let res = match plan.prev_cache_root {
        Some(prev) => plan.cache_lock.write_root(prev),
        None => plan.cache_lock.remove_root(),
    };
    if let Err(rb_err) = res {
        msg.push_str(&format!("; cache_root rollback failed: {rb_err}"));
    }
}

fn commit_three_roots_under_locks(plan: &RootCommitPlan<'_>) -> Result<(), UcmCliError> {
    let world_changed = plan.world_to_commit.is_some();
    let cache_root_to_write = plan
        .new_cache_root
        .filter(|new_root| plan.prev_cache_root != Some(*new_root));
    let cache_changed = cache_root_to_write.is_some();

    // Step 1 (CAS-first): if this fails, zero roots have been modified.
    if let Some(new_world_snap) = plan.world_to_commit {
        plan.world_ref
            .compare_and_swap_under_lock(plan.world_lock, plan.expected_world_root, new_world_snap)
            .map_err(|e| {
                let msg = e.to_string();
                if msg.contains(E_WORLD_ROOT_CAS_MISMATCH) {
                    UcmCliError::fail(E_WORLD_ROOT_CAS_MISMATCH, msg)
                } else {
                    UcmCliError::fail(E_NUCM_IO, msg)
                }
            })?;
    }

    // Step 2: write proof cache root; on failure, roll back world_root if modified.
    if let Some(new_cache_root) = cache_root_to_write {
        if let Err(e) = plan.cache_lock.write_root(new_cache_root) {
            let mut msg = format!("write proof cache root: {e}");
            append_world_rollback(&mut msg, world_changed, plan);
            return Err(UcmCliError::fail(E_NUCM_IO, msg));
        }
    }

    // Step 3: write branch head; on failure, roll back cache_root and world_root if modified.
    if let Some(new_head) = plan.branch_head_to_write {
        if let Err(e) = plan.branch_lock.write_head(new_head) {
            let mut msg = format!("write branch head: {e}");
            append_cache_rollback(&mut msg, cache_changed, plan);
            append_world_rollback(&mut msg, world_changed, plan);
            return Err(UcmCliError::fail(E_NUCM_IO, msg));
        }
    }
    Ok(())
}

/// Canonical 4-lock guard bundle for `noble ucm prove`.
/// Field order is reverse acquisition order so Rust drops inner locks before `_write_barrier`.
struct ProveTxLocks {
    branch_lock: UcmBranchHeadLock,
    cache_lock: ProofCacheRootLock,
    world_lock: WorldStoreLock,
    _write_barrier: StoreWriteBarrier,
}

fn acquire_prove_tx_locks(
    resolved_store: &Path,
    branch: &BranchName,
) -> Result<ProveTxLocks, UcmCliError> {
    let disk_branch = UcmBranchName::parse(branch.as_str())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    // Strict canonical GC lock acquisition order (one shared `.gc.lock` barrier fd):
    // StoreWriteBarrier -> WorldStoreLock -> ProofCacheRootLock -> UcmBranchHeadLock
    let write_barrier = StoreWriteBarrier::acquire_existing(resolved_store)
        .map_err(|e| map_lock_acquire_err(e, "store write barrier"))?;
    let world_lock = WorldStoreLock::acquire_under_barrier(resolved_store, &write_barrier)
        .map_err(|e| map_lock_acquire_err(e, "world store lock"))?;
    let cache_lock =
        ProofCacheRootLock::acquire_existing_under_barrier(resolved_store, &write_barrier)
            .map_err(|e| map_lock_acquire_err(e, "proof cache root lock"))?;
    let branch_lock =
        UcmBranchHeadLock::acquire_under_barrier(resolved_store, &disk_branch, &write_barrier)
            .map_err(|e| map_lock_acquire_err(e, "ucm branch head lock"))?;
    Ok(ProveTxLocks {
        branch_lock,
        cache_lock,
        world_lock,
        _write_barrier: write_barrier,
    })
}

fn load_locked_world_state(
    sharded: &ShardedDiskBlobStore,
    resolved_store: &Path,
) -> Result<
    (
        AtomicWorldRootRef,
        Option<Blake3Hex32>,
        Option<WorldRootSnapshot>,
    ),
    UcmCliError,
> {
    let world_ref = AtomicWorldRootRef::open_existing(resolved_store.to_path_buf())
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    let expected_world_root = world_ref
        .read_current()
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, e.to_string()))?;
    let existing_world = match &expected_world_root {
        Some(digest) => Some(load_world_root(sharded, digest).map_err(map_prove_test_store_err)?),
        None => None,
    };
    Ok((world_ref, expected_world_root, existing_world))
}

fn pareto_replay_summary(
    payload: &ProveParetoPayload,
) -> (ProveAuthOutcome, usize, u64, Option<Blake3Hex32>) {
    match payload {
        ProveParetoPayload::StructuralUnadmitted(_) => {
            (ProveAuthOutcome::StructuralUnadmitted, 0usize, 0u64, None)
        }
        ProveParetoPayload::IntegrityAdmitted {
            candidate: _,
            proof_table_blob,
            proof_table_bytes: _,
            replayed_symbol_count,
            kernel_replay_steps,
        } => (
            ProveAuthOutcome::LiveIntegrityAdmittedAutoKeylessCodeBinding,
            *replayed_symbol_count,
            *kernel_replay_steps,
            Some(proof_table_blob.clone()),
        ),
        ProveParetoPayload::ProofAdmitted {
            candidate: _,
            proof_table_blob,
            proof_table_bytes: _,
            replayed_symbol_count,
            kernel_replay_steps,
            auth_mode,
        } => (
            ProveAuthOutcome::from_live_mode(*auth_mode),
            *replayed_symbol_count,
            *kernel_replay_steps,
            Some(proof_table_blob.clone()),
        ),
    }
}

fn commit_prove_transaction(
    ucm_store: &mut LocalOfflineStore,
    sharded: &mut ShardedDiskBlobStore,
    ctx: &ProveTxContext<'_>,
    verified: VerifiedProveInputs,
) -> Result<ProveTxOutcome, UcmCliError> {
    let locks = acquire_prove_tx_locks(ctx.resolved_store, ctx.branch)?;
    let (head_hash, current_snap) = read_and_verify_locked_branch_head(ucm_store, ctx)?;
    let (world_ref, expected_world_root, existing_world) =
        load_locked_world_state(sharded, ctx.resolved_store)?;
    let existing_has_proof_admitted = existing_world
        .as_ref()
        .and_then(|w| w.pareto_egraph_root())
        .map(|root| {
            load_pareto_frontier(sharded, Some(root), &verified.spec_id, ctx.isa_tag)
                .map(|frontier| frontier.iter().any(|c| c.is_proof_admitted()))
        })
        .transpose()
        .map_err(map_prove_test_store_err)?
        .unwrap_or(false);
    let prev_cache_root = locks
        .cache_lock
        .read_root()
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, format!("read proof cache root: {e}")))?;

    let (auth_outcome, replayed_symbol_count, kernel_replay_steps, proof_table_blob) =
        pareto_replay_summary(&verified.pareto_payload);
    let nanoda_stack_bytes = verified.nanoda_stack_bytes;
    let con_ron_verified = verified.con_ron_verified;
    let leanchecker_verified = verified.leanchecker_verified;
    stage_prove_cas_blobs(ucm_store, sharded, &verified)?;
    let (new_cache_root, npc1_option_b_cached) = match verified.cache_entry.as_ref() {
        Some(cache_entry) => {
            let cache_receipt =
                put_proof_cache_entry(sharded, prev_cache_root.as_ref(), cache_entry)
                    .map_err(map_prove_test_store_err)?;
            (Some(cache_receipt.new_cache_root().clone()), true)
        }
        None => (prev_cache_root.clone(), false),
    };
    let (world_to_commit, final_world_root, pareto_admitted_to_frontier) =
        stage_world_root_update(sharded, existing_world.as_ref(), verified.pareto_payload)?;
    let allow_branch_overwrite = pareto_admitted_to_frontier
        && (auth_outcome.is_proof_admitted() || !existing_has_proof_admitted);
    let (next_snap_opt, updated_paths, generation) = prepare_branch_update(
        current_snap,
        head_hash.clone(),
        ctx.expected_dag_root,
        &verified.npkg_v3_blob,
        allow_branch_overwrite,
    )?;
    let (snapshot_hash, branch_head_to_write) = match next_snap_opt {
        Some(ref next_snap) => {
            let hash = put_snapshot(ucm_store, next_snap).map_err(map_prove_test_store_err)?;
            (hash.clone(), Some(hash))
        }
        None => (head_hash, None),
    };

    commit_three_roots_under_locks(&RootCommitPlan {
        world_ref: &world_ref,
        world_lock: &locks.world_lock,
        cache_lock: &locks.cache_lock,
        branch_lock: &locks.branch_lock,
        prev_cache_root: prev_cache_root.as_ref(),
        new_cache_root: new_cache_root.as_ref(),
        expected_world_root: expected_world_root.as_ref(),
        prev_world_snap: existing_world.as_ref(),
        world_to_commit: world_to_commit.as_ref(),
        branch_head_to_write: branch_head_to_write.as_ref(),
    })?;

    Ok(ProveTxOutcome {
        cache_root: new_cache_root,
        npc1_option_b_cached,
        nanoda_stack_bytes,
        con_ron_verified,
        leanchecker_verified,
        world_root: final_world_root,
        snapshot_hash,
        generation,
        pareto_admitted_to_frontier,
        auth_outcome,
        replayed_symbol_count,
        kernel_replay_steps,
        proof_table_blob,
        updated_paths,
    })
}

struct ProveReportData<'a> {
    inp: &'a ProveCliArgs,
    effective_checker_id: &'a str,
    term_path: &'a str,
    dag_root: &'a Blake3Hex32,
    spec_id: &'a Blake3Hex32,
    abi_id: &'a Blake3Hex32,
    semantics_blake3: &'a Blake3Hex32,
    npkg_v3_blob: &'a Blake3Hex32,
    proof_nld1_blob: &'a Blake3Hex32,
    nld1_bytes_len: usize,
    auto_telemetry: Option<AutoProveTelemetry>,
    tx: &'a ProveTxOutcome,
}

fn emit_prove_report(data: &ProveReportData<'_>) -> Result<(), UcmCliError> {
    let auth_outcome = data.tx.auth_outcome;
    let tier_str = auth_outcome.pareto_tier_str();
    let admission_note = auth_outcome.admission_note();
    let auto_compiled = data.auto_telemetry.is_some();
    let behavioral_proof_discharged = data
        .auto_telemetry
        .as_ref()
        .is_some_and(|t| t.behavioral_proof_discharged);
    let code_binding_only = auto_compiled && !behavioral_proof_discharged;
    let code_layout = data
        .auto_telemetry
        .as_ref()
        .map(|t| code_layout_str(t.code_layout));
    let compiled_code_bytes = data.auto_telemetry.as_ref().map(|t| t.compiled_code_bytes);
    let auto_step_bound = data.auto_telemetry.as_ref().map(|t| t.step_bound);
    let behavioral_cert_kind = data
        .auto_telemetry
        .as_ref()
        .and_then(|t| t.cert_kind.as_ref());
    let toolchain_pinned = data
        .auto_telemetry
        .as_ref()
        .and_then(|t| t.toolchain_pinned);
    let bytearray_ref_o1_verified = data
        .auto_telemetry
        .as_ref()
        .is_some_and(|t| t.bytearray_ref_o1_verified);
    let bytearray_ref_cic_steps = data
        .auto_telemetry
        .as_ref()
        .and_then(|t| t.bytearray_ref_cic_steps);
    let bytearray_ref_nld1_bytes_len = data
        .auto_telemetry
        .as_ref()
        .and_then(|t| t.bytearray_ref_nld1_bytes_len);
    let mut json_val = json!({
        "schema": UCM_PROVE_SCHEMA_V1,
        "ok": true,
        "auto_compiled": auto_compiled,
        "code_layout": code_layout,
        "compiled_code_bytes": compiled_code_bytes,
        "nld1_bytes_len": data.nld1_bytes_len,
        "kernel_replay_steps": data.tx.kernel_replay_steps,
        "term_path": data.term_path,
        "updated_paths": data.tx.updated_paths,
        "branch": data.inp.branch.as_str(),
        "dag_root": data.dag_root.to_hex(),
        "spec_id": data.spec_id.to_hex(),
        "abi_id": data.abi_id.to_hex(),
        "isa_tag": data.inp.isa_tag,
        "checker_id": data.effective_checker_id,
        "semantics_blake3": data.semantics_blake3.to_hex(),
        "npkg_v3_blob": data.npkg_v3_blob.to_hex(),
        "proof_nld1_blob": data.proof_nld1_blob.to_hex(),
        "proof_table_blob": data.tx.proof_table_blob.as_ref().map(Blake3Hex32::to_hex),
        "cache_root": data.tx.cache_root.as_ref().map(Blake3Hex32::to_hex),
        "npc1_option_b_cached": data.tx.npc1_option_b_cached,
        "nanoda_stack_bytes": data.tx.nanoda_stack_bytes,
        "con_ron_verified": data.tx.con_ron_verified,
        "leanchecker_verified": data.tx.leanchecker_verified,
        "code_binding_only": code_binding_only,
        "behavioral_proof_discharged": behavioral_proof_discharged,
        "step_bound": auto_step_bound,
        "behavioral_cert_kind": behavioral_cert_kind,
        "toolchain_pinned": toolchain_pinned,
        "world_root": data.tx.world_root.to_hex(),
        "snapshot_hash": data.tx.snapshot_hash.to_hex(),
        "generation": data.tx.generation,
        "pareto_admission_tier": tier_str,
        "pareto_admitted_to_frontier": data.tx.pareto_admitted_to_frontier,
        "auth_mode": auth_outcome.auth_mode_str(),
        "live_nostd_kernel_replayed": auth_outcome.live_nostd_kernel_replayed(),
        "replayed_symbol_count": data.tx.replayed_symbol_count,
        "execution_admitted": false,
        "admission_note": admission_note,
    });
    if let Some(obj) = json_val.as_object_mut() {
        obj.insert(
            "bytearray_ref_o1_verified".to_string(),
            json!(bytearray_ref_o1_verified),
        );
        obj.insert(
            "bytearray_ref_cic_steps".to_string(),
            json!(bytearray_ref_cic_steps),
        );
        obj.insert(
            "bytearray_ref_nld1_bytes_len".to_string(),
            json!(bytearray_ref_nld1_bytes_len),
        );
        let multi_isa_verified = data
            .auto_telemetry
            .as_ref()
            .is_some_and(|t| t.multi_isa_verified);
        let multi_isa_fat_npkg_v3_blob = data
            .auto_telemetry
            .as_ref()
            .and_then(|t| t.multi_isa_fat_npkg_v3_blob.as_ref())
            .map(Blake3Hex32::to_hex);
        let pareto_x86_npkg_v3_blob = data
            .auto_telemetry
            .as_ref()
            .and_then(|t| t.pareto_x86_npkg_v3_blob.as_ref())
            .map(Blake3Hex32::to_hex);
        let compiled_x86_code_bytes = data
            .auto_telemetry
            .as_ref()
            .and_then(|t| t.compiled_x86_code_bytes);
        let compiled_fat_multi_isa_code_bytes = data
            .auto_telemetry
            .as_ref()
            .and_then(|t| t.compiled_fat_multi_isa_code_bytes);
        let multi_isa_profiles = data
            .auto_telemetry
            .as_ref()
            .and_then(|t| t.multi_isa_profiles.as_ref());
        let multi_isa_replayed_symbol_count = data
            .auto_telemetry
            .as_ref()
            .and_then(|t| t.multi_isa_replayed_symbol_count);
        let multi_isa_report = data
            .auto_telemetry
            .as_ref()
            .and_then(|t| t.multi_isa_report.as_ref());
        obj.insert("multi_isa_verified".to_string(), json!(multi_isa_verified));
        obj.insert(
            "multi_isa_fat_npkg_v3_blob".to_string(),
            json!(multi_isa_fat_npkg_v3_blob),
        );
        obj.insert(
            "pareto_x86_npkg_v3_blob".to_string(),
            json!(pareto_x86_npkg_v3_blob),
        );
        obj.insert(
            "compiled_x86_code_bytes".to_string(),
            json!(compiled_x86_code_bytes),
        );
        obj.insert(
            "compiled_fat_multi_isa_code_bytes".to_string(),
            json!(compiled_fat_multi_isa_code_bytes),
        );
        obj.insert("multi_isa_profiles".to_string(), json!(multi_isa_profiles));
        obj.insert(
            "multi_isa_replayed_symbol_count".to_string(),
            json!(multi_isa_replayed_symbol_count),
        );
        obj.insert("multi_isa_report".to_string(), json!(multi_isa_report));
    }
    let cache_root_row = data
        .tx
        .cache_root
        .as_ref()
        .map_or_else(|| "none".to_string(), Blake3Hex32::to_hex);
    let rows = [
        ("branch", data.inp.branch.as_str().to_string()),
        ("term_path", data.term_path.to_string()),
        ("auto_compiled", auto_compiled.to_string()),
        ("spec_id", data.spec_id.to_hex()),
        ("abi_id", data.abi_id.to_hex()),
        ("isa_tag", data.inp.isa_tag.clone()),
        ("npkg_v3_blob", data.npkg_v3_blob.to_hex()),
        ("proof_nld1_blob", data.proof_nld1_blob.to_hex()),
        ("nld1_bytes_len", data.nld1_bytes_len.to_string()),
        ("pareto_tier", tier_str.to_string()),
        ("auth_mode", auth_outcome.auth_mode_str().to_string()),
        ("cache_root", cache_root_row),
        ("world_root", data.tx.world_root.to_hex()),
        ("snapshot_hash", data.tx.snapshot_hash.to_hex()),
    ];
    emit_ucm_report(data.inp.format, &json_val, "Noble UCM Prove", &rows)
}

fn reject_ambiguous_prove_hash(
    selector: &str,
    term_path: &str,
    aliases: &[String],
) -> Result<(), UcmCliError> {
    if selector.starts_with('#') && !aliases.is_empty() {
        return Err(UcmCliError::fail(
            E_NUCM_AMBIGUOUS_HASH,
            format!(
                "hash selector `{selector}` matches multiple aliases ({term_path}, {}); specify an \
                 explicit term path",
                aliases.join(", ")
            ),
        ));
    }
    Ok(())
}

/// CLI entrypoint for `noble ucm prove`.
pub fn run_ucm_prove_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_prove_cli_args(args)? else {
        return Ok(());
    };
    let (resolved_store, mut ucm_store, mut sharded) =
        verify_and_open_existing_stores(&inp.store_dir)?;
    let (initial_head, initial_snap) =
        load_branch_snapshot(&ucm_store, &resolved_store, &inp.branch)?;
    let (term_path, initial_binding, aliases) =
        resolve_term_selector(&initial_snap, &inp.selector)?;
    reject_ambiguous_prove_hash(&inp.selector, &term_path, &aliases)?;

    let expected_dag_root = initial_binding.dag_root.clone();
    let expected_dag_blob = initial_binding.dag_blob.clone();
    let expected_digest =
        DagDigest::parse_hex(&expected_dag_root.to_hex()).map_err(map_flat_err)?;
    let verified_prog = get_store_world_prog_dag(&sharded, &expected_dag_blob, expected_digest)
        .map_err(map_prove_test_store_err)?;

    let verified = validate_prove_artifacts(&inp, initial_binding, &verified_prog, &term_path)?;
    verify_sibling_aliases_spec_id(
        &initial_snap,
        &expected_dag_root,
        &verified.spec_id,
        &term_path,
    )?;

    let spec_id = verified.spec_id.clone();
    let abi_id = verified.abi_id.clone();
    let effective_checker_id = verified.effective_checker_id.clone();
    let semantics_blake3 = verified.semantics_blake3.clone();
    let npkg_v3_blob = verified.npkg_v3_blob.clone();
    let proof_nld1_blob = verified.proof_nld1_blob.clone();
    let nld1_bytes_len = verified.proof_bytes.len();
    let auto_telemetry = verified.auto_telemetry.clone();
    let tx = commit_prove_transaction(
        &mut ucm_store,
        &mut sharded,
        &ProveTxContext {
            resolved_store: &resolved_store,
            branch: &inp.branch,
            isa_tag: &inp.isa_tag,
            initial_head: &initial_head,
            term_path: &term_path,
            expected_dag_root: &expected_dag_root,
            expected_dag_blob: &expected_dag_blob,
            expected_initial_spec_id: &spec_id,
        },
        verified,
    )?;
    emit_prove_report(&ProveReportData {
        inp: &inp,
        effective_checker_id: &effective_checker_id,
        term_path: &term_path,
        dag_root: &expected_dag_root,
        spec_id: &spec_id,
        abi_id: &abi_id,
        semantics_blake3: &semantics_blake3,
        npkg_v3_blob: &npkg_v3_blob,
        proof_nld1_blob: &proof_nld1_blob,
        nld1_bytes_len,
        auto_telemetry,
        tx: &tx,
    })
}

// ---------------------------------------------------------------------------
// 3. `noble ucm gc`
// ---------------------------------------------------------------------------

struct GcCliArgs {
    store_dir: PathBuf,
    history_policy: UcmGcHistoryPolicy,
    mode: GcExecutionMode,
    format: UcmOutputFormat,
}

const GC_PRESERVED_ERROR_CODES: &[&str] = &[
    E_GC_INVALID_HISTORY_LIMIT,
    "E_GC_LOCK_TIMEOUT",
    "E_GC_STORE_ROOT_MISMATCH",
    "E_UCM_GC_HISTORY_CYCLE",
    "E_UCM_GC_GENERATION_NON_MONOTONIC",
];

fn map_gc_core_err(err: CoreError) -> UcmCliError {
    let msg = err.to_string();
    for &code in GC_PRESERVED_ERROR_CODES {
        if msg.contains(code) {
            return UcmCliError::fail(code, msg);
        }
    }
    map_lock_acquire_err(err, "ucm gc")
}

fn parse_gc_history_policy(keep_last_raw: Option<&str>) -> Result<UcmGcHistoryPolicy, UcmCliError> {
    let Some(raw) = keep_last_raw else {
        return Ok(UcmGcHistoryPolicy::FullBounded);
    };
    let parsed = parse_u64_strict(raw, "--keep-last")?;
    let count = usize::try_from(parsed).map_err(|_| {
        UcmCliError::fail(
            E_GC_INVALID_HISTORY_LIMIT,
            format!(
                "{E_GC_INVALID_HISTORY_LIMIT}: --keep-last {parsed} outside \
                 1..={MAX_UCM_GC_HISTORY_DEPTH}"
            ),
        )
    })?;
    let policy = UcmGcHistoryPolicy::KeepLast(count);
    let _validated = policy.validated_limit().map_err(map_gc_core_err)?;
    Ok(policy)
}

fn parse_gc_cli_args(args: &[String]) -> Result<Option<GcCliArgs>, UcmCliError> {
    let cmd = "noble ucm gc";
    let mut store: Option<PathBuf> = None;
    let mut keep_last_raw: Option<String> = None;
    let mut dry_run = false;
    let spec = FlagScanSpec {
        cmd,
        usage: UCM_GC_USAGE,
        value_flags: GC_VALUE_FLAGS,
        bool_flags: &["--dry-run"],
        max_positionals: 0,
    };
    let Some(scanned) = scan_cli_flags(
        args,
        &spec,
        |flag, val| {
            reject_flag_like_value(val, flag, cmd)?;
            match flag {
                "--store" => assign_once_path(&mut store, val, flag, cmd),
                "--keep-last" => assign_once_str(&mut keep_last_raw, val, flag, cmd),
                other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
            }
        },
        |flag| match flag {
            "--dry-run" => {
                if dry_run {
                    return Err(ucm_usage_err(format!("duplicate --dry-run for `{cmd}`")));
                }
                dry_run = true;
                Ok(())
            }
            other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
        },
    )?
    else {
        return Ok(None);
    };
    if !scanned.positionals.is_empty() {
        return Err(ucm_usage_err(UCM_GC_USAGE));
    }
    let store_dir = require_path_opt(&store, "--store <dir>", cmd)?;
    let history_policy = parse_gc_history_policy(keep_last_raw.as_deref())?;
    let mode = if dry_run {
        GcExecutionMode::DryRun
    } else {
        GcExecutionMode::Execute
    };
    Ok(Some(GcCliArgs {
        store_dir,
        history_policy,
        mode,
        format: scanned.format,
    }))
}

/// CLI entrypoint for `noble ucm gc`.
pub fn run_ucm_gc_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_gc_cli_args(args)? else {
        return Ok(());
    };
    let resolved_store = resolve_out_dir_path(&inp.store_dir)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid store path: {e}")))?;
    verify_existing_dir_no_symlinks(&resolved_store).map_err(|e| {
        UcmCliError::fail(E_NUCM_STORE, format!("store dir missing or invalid: {e}"))
    })?;
    let sharded = ShardedDiskBlobStore::open_existing(resolved_store.join("blobs"))
        .map_err(|e| UcmCliError::fail(E_NUCM_STORE, e.to_string()))?;
    let report = sharded
        .gc_store_with_policy(&resolved_store, inp.history_policy, inp.mode)
        .map_err(map_gc_core_err)?;

    let (policy_name, keep_last) = match inp.history_policy {
        UcmGcHistoryPolicy::FullBounded => ("full_bounded", None),
        UcmGcHistoryPolicy::KeepLast(n) => ("keep_last", Some(n)),
    };
    let is_dry_run = match inp.mode {
        GcExecutionMode::DryRun => true,
        GcExecutionMode::Execute => false,
    };
    let GcReport {
        retained_blobs,
        deleted_blobs,
        stale_tmps_deleted,
        reclaimed_bytes,
    } = report;
    let json_val = json!({
        "schema": UCM_GC_SCHEMA_V1,
        "ok": true,
        "store_dir": resolved_store.display().to_string(),
        "history_policy": policy_name,
        "keep_last": keep_last,
        "dry_run": is_dry_run,
        "retained_blobs": retained_blobs,
        "deleted_blobs": deleted_blobs,
        "stale_tmps_deleted": stale_tmps_deleted,
        "reclaimed_bytes": reclaimed_bytes,
        "execution_admitted": false,
    });
    let rows = [
        ("store_dir", resolved_store.display().to_string()),
        ("history_policy", policy_name.to_string()),
        ("dry_run", is_dry_run.to_string()),
        ("retained_blobs", retained_blobs.to_string()),
        ("deleted_blobs", deleted_blobs.to_string()),
        ("stale_tmps_deleted", stale_tmps_deleted.to_string()),
        ("reclaimed_bytes", reclaimed_bytes.to_string()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM GC", &rows)
}

// ---------------------------------------------------------------------------
// 4. `noble ucm compile`
// ---------------------------------------------------------------------------

struct CompileCliArgs {
    selector: String,
    store_dir: PathBuf,
    out_path: PathBuf,
    branch: BranchName,
    format: UcmOutputFormat,
}

fn parse_compile_cli_args(args: &[String]) -> Result<Option<CompileCliArgs>, UcmCliError> {
    let cmd = "noble ucm compile";
    let mut store: Option<PathBuf> = None;
    let mut out: Option<PathBuf> = None;
    let mut branch_raw: Option<String> = None;
    let spec = FlagScanSpec {
        cmd,
        usage: UCM_COMPILE_USAGE,
        value_flags: COMPILE_VALUE_FLAGS,
        bool_flags: &[],
        max_positionals: 2,
    };
    let Some(mut scanned) = scan_cli_flags(
        args,
        &spec,
        |flag, val| {
            reject_flag_like_value(val, flag, cmd)?;
            match flag {
                "--store" => assign_once_path(&mut store, val, flag, cmd),
                "--out" => assign_once_path(&mut out, val, flag, cmd),
                "--branch" => assign_once_str(&mut branch_raw, val, flag, cmd),
                other => Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
            }
        },
        |other| Err(ucm_usage_err(format!("unknown flag `{other}` for `{cmd}`"))),
    )?
    else {
        return Ok(None);
    };
    if scanned.positionals.len() != 1 {
        return Err(ucm_usage_err(UCM_COMPILE_USAGE));
    }
    let store_dir = require_path_opt(&store, "--store <dir>", cmd)?;
    let out_path = require_path_opt(&out, "--out <out.bin>", cmd)?;
    let branch = parse_branch_opt(branch_raw.as_deref())?;
    Ok(Some(CompileCliArgs {
        selector: scanned.positionals.remove(0),
        store_dir,
        out_path,
        branch,
        format: scanned.format,
    }))
}

/// CLI entrypoint for `noble ucm compile`.
pub fn run_ucm_compile_cli(args: &[String]) -> Result<(), UcmCliError> {
    let Some(inp) = parse_compile_cli_args(args)? else {
        return Ok(());
    };
    let (resolved_store, ucm_store, sharded) = verify_and_open_existing_stores(&inp.store_dir)?;
    let (_head, snap) = load_branch_snapshot(&ucm_store, &resolved_store, &inp.branch)?;
    let (term_path, binding, _aliases) = resolve_term_selector(&snap, &inp.selector)?;

    let expected_root = DagDigest::parse_hex(&binding.dag_root.to_hex()).map_err(map_flat_err)?;
    let reconstructed = get_store_world_prog_dag(&sharded, &binding.dag_blob, expected_root)
        .map_err(map_prove_test_store_err)?;

    let fn_name = derive_view_fn_name(&term_path);
    let rendered = render_store_world_prog_view(&reconstructed, DagViewStyle::Nssa, &fn_name)
        .map_err(|e| {
            UcmCliError::fail(
                E_NUCM_COMPILE_FAILED,
                format!("failed projecting NFD1 term `{term_path}` for compile: {e}"),
            )
        })?;
    let artifact = compile_store_world_ssa_regalloc(&rendered, Some(&fn_name)).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_COMPILE_FAILED,
            format!("noble-lower compile failed for `{term_path}`: {e}"),
        )
    })?;

    let resolved_out = resolve_out_dir_path(&inp.out_path)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("invalid --out path: {e}")))?;
    reject_symlink_in_path(&resolved_out, true)
        .map_err(|e| UcmCliError::fail(E_NUCM_IO, format!("symlink rejected for --out: {e}")))?;
    write_file_atomic_nofollow(&resolved_out, &artifact.text_bytes).map_err(|e| {
        UcmCliError::fail(
            E_NUCM_IO,
            format!(
                "failed writing compiled output `{}`: {e}",
                resolved_out.display()
            ),
        )
    })?;

    let code_blake3 = Blake3Hex32::of_bytes(&artifact.text_bytes);
    let json_val = json!({
        "schema": UCM_COMPILE_SCHEMA_V1,
        "ok": true,
        "term_path": term_path,
        "branch": inp.branch.as_str(),
        "dag_root": binding.dag_root.to_hex(),
        "isa": UCM_COMPILE_ISA_X86_64_REGALLOC,
        "code_bytes": artifact.text_bytes.len(),
        "frame_bytes": artifact.frame_bytes,
        "code_blake3": code_blake3.to_hex(),
        "out_path": resolved_out.display().to_string(),
        "execution_admitted": false,
        "admission_note": UCM_COMPILE_ADMISSION_NOTE,
    });
    let rows = [
        ("term_path", term_path),
        ("branch", inp.branch.as_str().to_string()),
        ("dag_root", binding.dag_root.to_hex()),
        ("isa", UCM_COMPILE_ISA_X86_64_REGALLOC.to_string()),
        ("code_bytes", artifact.text_bytes.len().to_string()),
        ("frame_bytes", artifact.frame_bytes.to_string()),
        ("code_blake3", code_blake3.to_hex()),
        ("out_path", resolved_out.display().to_string()),
    ];
    emit_ucm_report(inp.format, &json_val, "Noble UCM Compile", &rows)
}
