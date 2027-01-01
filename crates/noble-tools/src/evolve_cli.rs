#![forbid(unsafe_code)]
//! Closed-Loop Verified Superoptimization & SIMD Pareto Engine (`noble evolve`).
//!
//! Implements the 5-lock verified optimization loop over Noble's content-addressed UCM store:
//! 1. **Lock 1 (Spec Freeze):** Parse & pin canonical `.nssa` (`spec_id` / `ssa_blake3` frozen;
//!    re-verified post-loop against `E_SPEC_WRITE_FORBIDDEN`).
//! 2. **Lock 2 (Multi-Profile Portfolio Lowering):** Lower all 4 deterministic profiles
//!    (`BaselineRegalloc`, `SuperoptPeephole`, `SwarUnrolled4x`, `SimdAvx2Vectorized`) via
//!    untrusted `noble-lower`.
//! 3. **Lock 3 (Fast Differential & Boundary Equivalence Gate):** Evaluate boundary and seeded
//!    SplitMix64 differential vectors on live hardware x86-64 silicon (strict hardware-W^X
//!    static ELF64 + 2 KiB `0xA5A5A5A5DEADBEEF` poisoned stack + 6-register callee-saved canary)
//!    against the frozen `.nssa` reference oracle, rejecting any unsound candidate fail-closed
//!    with exact error code `E_EVOLVE_CANDIDATE_UNSOUND`.
//! 4. **Lock 4 (`.npkg` v3 Packaging + Gate-17 Admission + Live Zen 5 Benchmark):** Encode
//!    code-binding `NLD1` delta proofs, package strictly as `.npkg` v3 (Gate 21), admit through
//!    the single existing Gate-17 choke point (`noble_embed::npkg_v3::verify_npkg_v3_embed_admitted`),
//!    and measure real code size, static stack bound, and Zen 5 execution latency (`ns/call`)
//!    via an in-process `SYS_clock_gettime(CLOCK_MONOTONIC)` static W^X ELF64 benchmark harness.
//! 5. **Lock 5 (Strict Pareto Frontier Promotion):** Promote ONLY strictly Pareto-dominant
//!    verified candidates into the UCM store frontier via `insert_pareto_candidate_integrity_admitted`,
//!    preserving `ParetoAdmissionTier` rules (NEVER evicting a `ProofAdmitted` incumbent with a
//!    lower tier!).
//!
//! Security & Hygiene Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `#[cfg(test)]`, ZERO `..` wildcards.
//! - Zero `Deserialize` on sealed receipts/verdicts (`EvolveCandidateVerdict`, `EvolvePromotionReceipt`).
//! - Zero direct calls to `verify_npkg_v3_and_admit`, `seal_rx_and_flush`, or raw `mprotect(PROT_EXEC)`.

use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use noble_embed::npkg_v3::verify_npkg_v3_embed_admitted;
use noble_lower::flat_eval::{eval_store_world_ast_flat_regions, FlatMemRegion};
use noble_lower::store_world_superopt::{
    compile_store_world_ssa_portfolio, LowerCandidateProfile, PortfolioCandidateArtifact,
};
use noble_lower::structured_frontend::lower_structured_to_nssa;
use noble_pcc_elf_core::blake3_core::Blake3CoreHasher;
use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::{
    ReflectiveCodeLayout, BYTEARRAY_REF_MAX_CIC_STEPS, BYTEARRAY_REF_MAX_CODE_BYTES,
};
use noble_ssa_ast::{parse_store_world_ssa, StoreWorldSsaProgram};
use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::{
    AtomicWorldRootRef, ShardedDiskBlobStore, StoreWriteBarrier, WorldStoreLock,
};
use noble_store_core::merkle_world::{
    commit_world_root, insert_pareto_candidate, insert_pareto_candidate_integrity_admitted,
    load_pareto_frontier, load_world_root, AdmittedParetoCandidate,
    IntegrityAdmittedParetoCandidate, ParetoAdmissionTier, ParetoCandidateMetrics,
    ParetoCandidateReceipt, WorldRootCommitInput,
};
use noble_store_core::storage_port::SlotStoragePort;
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3,
    derive_delta_meaning_closure_blake3_reflective, BaseCheckpointRoots, BaseEnvCheckpoint,
    DeltaCodeBinding, DeltaVerifyPolicy, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit_integrity_only, NpkgV3AdmissionPolicy, NpkgV3Admitted, NpkgV3Auth,
    ProofSemanticsClass,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::ports::NoStdLeanKernel;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde::Serialize;

use crate::crypto_so::{build_elf64_shared_object, ElfKernelInput};
use crate::native_refine_cli::{
    elaborate_and_export_ext5_behavioral_nld1, elaborate_and_export_ext6_behavioral_nld1,
    elaborate_rel_equiv_x86_nld1, generate_ext5_behavioral_certificate,
    generate_ext6_behavioral_certificate, resolve_ext6_olean_dir, resolve_rel_equiv_olean_dir,
    EXT5_KERNEL_LIMITS, EXT6_KERNEL_LIMITS, E_EXT5_BASE_PIN_MISMATCH, E_EXT6_BASE_PIN_MISMATCH,
    E_REL_EQUIV_BASE_PIN_MISMATCH, REL_EQUIV_KERNEL_LIMITS,
};
use crate::rsi_store_loop::{
    compute_store_world_4layer_identities, reject_symlink_if_exists_tagged,
    write_ephemeral_exec_elf_tagged,
};
use crate::z3_contract_oracle::{
    discover_z3_binary, parse_contract_spec_block, run_z3_contract_oracle, Z3OracleConfig,
    Z3OracleVerdict,
};

/// Canonical schema identifier for `noble evolve` promotion receipts.
pub const EVOLVE_PROMOTION_RECEIPT_SCHEMA_V1: &str = "noble-evolve-promotion-receipt/v1";

/// Canonical schema identifier for autonomous spec-to-silicon synthesis foundry receipts.
pub const SYNTHESIS_FOUNDRY_RECEIPT_SCHEMA_V1: &str = "noble-synthesis-foundry-receipt/v1";

/// Canonical Lean specification predicate name for O(1) `ByteArrayRef` code bindings.
pub const EVOLVE_BYTEARRAY_REF_SPEC_DEF: &str = "NobleEvolveAuto.codeSpec";

/// Canonical Lean definition name for O(1) `ByteArrayRef` code bindings.
pub const EVOLVE_BYTEARRAY_REF_CODE_DEF: &str = "NobleEvolveAuto.kernelCodeRef";

/// Canonical Lean target theorem root for O(1) `ByteArrayRef` code bindings.
pub const EVOLVE_BYTEARRAY_REF_TARGET_ROOT: &str = "NobleEvolveAuto.bytearray_ref_ok";

/// Canonical Lean definition name for Gate-17 chunked code bindings.
pub const EVOLVE_CHUNKED_CODE_DEF: &str = "NobleEvolveAutoCode";

/// Canonical Lean target theorem root for Gate-17 chunked code bindings.
pub const EVOLVE_CHUNKED_TARGET_ROOT: &str = "NobleEvolveAuto.code_ok";

/// Canonical wire code-layout string for O(1) `ByteArrayRef` reflective bindings.
pub const BYTEARRAY_REF_CODE_LAYOUT_TAG: &str = "blake3_bytearray_ref";

/// Default synthesis foundry round count.
pub const DEFAULT_SYNTHESIS_MAX_ROUNDS: usize = 2;

/// Hard upper bound on external candidate files ingested from `--candidates-dir`.
pub const MAX_FOUNDRY_EXTERNAL_CANDIDATES: usize = 64;

/// Exact fail-closed error code for any candidate failing semantic equivalence / boundary checks.
pub const E_EVOLVE_CANDIDATE_UNSOUND: &str = "E_EVOLVE_CANDIDATE_UNSOUND";

/// Exact fail-closed error code for frozen spec mutation during evolution.
pub const E_SPEC_WRITE_FORBIDDEN: &str = "E_SPEC_WRITE_FORBIDDEN";

/// Exact fail-closed error code for attempting to promote an `Eq xs xs` / auto code-binding
/// tautology into `ParetoAdmissionTier::ProofAdmitted`.
pub const E_EVOLVE_TAUTOLOGY_FORBIDDEN: &str = "E_EVOLVE_TAUTOLOGY_FORBIDDEN";

/// Default evolution loop iterations.
pub const DEFAULT_EVOLVE_ITERATIONS: usize = 1;

/// Default timed Zen 5 benchmark iterations per passing candidate.
pub const DEFAULT_EVOLVE_BENCH_ITERS: u64 = 10_000;

/// Default deterministic differential test vector count per candidate.
pub const DEFAULT_EVOLVE_DIFF_VECTORS: usize = 48;

const MAX_NSSA_BYTES: u64 = 2 * 1024 * 1024;
const MAX_ORACLE_LOOP_ITERS: u64 = 500_000;
const EVOLVE_RECEIPT_DOMAIN: &[u8] = b"noble-evolve-promotion-receipt/v1\0";
const SYNTHESIS_FOUNDRY_RECEIPT_DOMAIN: &[u8] = b"noble-synthesis-foundry-receipt/v1\0";
const NLD1_PAYLOAD_DOMAIN: &str = "noble-lean-delta-export/v1";

const EVOLVE_CODE_CHUNK_BYTES: usize = 16;
const EVOLVE_CODE_DEF: &str = EVOLVE_CHUNKED_CODE_DEF;
const EVOLVE_BASE_MAX_IN: u32 = 31;
const EVOLVE_BASE_MAX_IE: u32 = 123;
const EVOLVE_IE_CHUNKED_U8_TY: u32 = 88;
const EVOLVE_IE_PRED_CHUNKED: u32 = 107;
const EVOLVE_IE_LIST_NIL_U8: u32 = 114;
const EVOLVE_IE_LIST_NIL_CHUNK: u32 = 115;
const EVOLVE_IE_LIST_CONS_U8: u32 = 117;
const EVOLVE_IE_LIST_CONS_CHUNK: u32 = 118;
const EVOLVE_IE_OFNAT_U8: u32 = 120;
const EVOLVE_IE_UINT8_INST_OFNAT: u32 = 121;
const EVOLVE_IE_PRED_CHUNKED_OK: u32 = 123;

const EVOLVE_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 50_000_000,
    max_depth: 4096,
    max_expr_nodes: 4_000_000,
    max_decls: 100_000,
};

const EVOLVE_BASE_NDJSON: &str = concat!(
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
    "\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"numFields\":1,\"numParams\":0,\"type\":2}],",
    "\"recs\":[{\"all\":[1],\"isUnsafe\":false,\"k\":false,\"levelParams\":[6],\"name\":5,",
    "\"numIndices\":0,\"numMinors\":2,\"numMotives\":1,\"numParams\":0,\"rules\":[",
    "{\"ctor\":2,\"nfields\":0,\"rhs\":24},{\"ctor\":3,\"nfields\":1,\"rhs\":35}],\"type\":21}],",
    "\"types\":[{\"all\":[1],\"ctors\":[2,3],\"isRec\":true,\"isReflexive\":false,",
    "\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,",
    "\"numParams\":0,\"type\":0}]}}\n",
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
    "{\"in\":28,\"str\":{\"pre\":0,\"str\":\"NobleEvolveAutoCodeBoundFlat\"}}\n",
    "{\"in\":29,\"str\":{\"pre\":0,\"str\":\"NobleEvolveAutoCodeBoundFlat_ok\"}}\n",
    "{\"in\":30,\"str\":{\"pre\":0,\"str\":\"NobleEvolveAutoCodeBoundChunked\"}}\n",
    "{\"in\":31,\"str\":{\"pre\":0,\"str\":\"NobleEvolveAutoCodeBoundChunked_ok\"}}\n",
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

const SENTINEL_RBX: u64 = 0x1111_2222_3333_4444;
const SENTINEL_RBP: u64 = 0x2222_3333_4444_5555;
const SENTINEL_R12: u64 = 0x3333_4444_5555_6666;
const SENTINEL_R13: u64 = 0x4444_5555_6666_7777;
const SENTINEL_R14: u64 = 0x5555_6666_7777_8888;
const SENTINEL_R15: u64 = 0x6666_7777_8888_9999;

static EVOLVE_EPHEMERAL_SEQ: AtomicU64 = AtomicU64::new(1);

/// Configuration for [`run_evolve_engine`] and [`run_autonomous_synthesis_foundry`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvolveCliConfig {
    pub kernel_path: PathBuf,
    pub store_dir: PathBuf,
    pub iterations: usize,
    pub bench_iters: u64,
    pub json: bool,
    pub inject_mutant: bool,
    pub clang_compare: bool,
    pub prove_admitted: bool,
    pub synthesize: bool,
    pub max_rounds: usize,
    pub z3_triage: bool,
    pub compute_peer: Option<String>,
    pub candidates_dir: Option<PathBuf>,
}

impl EvolveCliConfig {
    #[must_use]
    pub fn new(kernel_path: PathBuf, store_dir: PathBuf) -> Self {
        Self {
            kernel_path,
            store_dir,
            iterations: DEFAULT_EVOLVE_ITERATIONS,
            bench_iters: DEFAULT_EVOLVE_BENCH_ITERS,
            json: false,
            inject_mutant: false,
            clang_compare: false,
            prove_admitted: false,
            synthesize: false,
            max_rounds: DEFAULT_SYNTHESIS_MAX_ROUNDS,
            z3_triage: false,
            compute_peer: None,
            candidates_dir: None,
        }
    }
}

/// Structured counterexample feedback emitted for every unsound candidate (`E_EVOLVE_CANDIDATE_UNSOUND`)
/// so an AI/LLM generator receives exact failing inputs for the next synthesis round.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CounterexampleFeedback {
    pub vector_index: usize,
    pub reason: String,
    pub observed_rc: Option<i64>,
    pub expected_rc: Option<i64>,
    pub inputs: Vec<(String, i64)>,
    pub z3_triage_summary: Option<String>,
}

/// Sealed O(1) `ByteArrayRef` verification report minted exclusively inside `evolve_cli`.
///
/// External callers cannot forge fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::evolve_cli::ByteArrayRefVerifyReport;
///
/// fn forge() -> ByteArrayRefVerifyReport {
///     ByteArrayRefVerifyReport {
///         code_layout: "blake3_bytearray_ref",
///         code_bytes: 64,
///         nld1_bytes_len: 300,
///         cic_steps: 148,
///         verify_us: 100,
///         code_blake3: String::new(),
///         nld1_blake3: String::new(),
///         meaning_closure_blake3: String::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ByteArrayRefVerifyReport {
    code_layout: &'static str,
    code_bytes: usize,
    nld1_bytes_len: usize,
    cic_steps: u64,
    verify_us: u64,
    code_blake3: String,
    nld1_blake3: String,
    meaning_closure_blake3: String,
}

impl ByteArrayRefVerifyReport {
    #[must_use]
    pub const fn code_layout(&self) -> &'static str {
        self.code_layout
    }

    #[must_use]
    pub const fn code_bytes(&self) -> usize {
        self.code_bytes
    }

    #[must_use]
    pub const fn nld1_bytes_len(&self) -> usize {
        self.nld1_bytes_len
    }

    #[must_use]
    pub const fn cic_steps(&self) -> u64 {
        self.cic_steps
    }

    #[must_use]
    pub const fn verify_us(&self) -> u64 {
        self.verify_us
    }

    #[must_use]
    pub fn code_blake3(&self) -> &str {
        &self.code_blake3
    }

    #[must_use]
    pub fn nld1_blake3(&self) -> &str {
        &self.nld1_blake3
    }

    #[must_use]
    pub fn meaning_closure_blake3(&self) -> &str {
        &self.meaning_closure_blake3
    }
}

/// Sealed per-candidate verdict minted exclusively inside `evolve_cli`.
///
/// External callers cannot forge fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::evolve_cli::EvolveCandidateVerdict;
///
/// fn forge() -> EvolveCandidateVerdict {
///     EvolveCandidateVerdict {
///         profile: "simd_avx2_vectorized".to_string(),
///         candidate_digest_blake3: String::new(),
///         sound: true,
///         error_code: None,
///         vectors_tested: 48,
///         vectors_passed: 48,
///         code_bytes: 64,
///         static_stack_bound_bytes: 0,
///         latency_ns_per_call: 1.0,
///         npkg_v3_blake3: None,
///         proof_table_blake3: None,
///         code_binding_layout: "blake3_bytearray_ref".to_string(),
///         bytearray_ref_cic_steps: 148,
///         bytearray_ref_verify_us: 120,
///         isa_tag: "x86_64-avx2".to_string(),
///         admission_tier: "integrity_admitted".to_string(),
///         admitted_to_frontier: true,
///         evicted_dominated_count: 0,
///         peephole_fusions_total: 0,
///         swar_unrolled_4x_loops: 0,
///         simd_vector_sites: 0,
///         avx2_instructions_emitted: 0,
///         counterexample: None,
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct EvolveCandidateVerdict {
    profile: String,
    candidate_digest_blake3: String,
    sound: bool,
    error_code: Option<String>,
    vectors_tested: usize,
    vectors_passed: usize,
    code_bytes: usize,
    static_stack_bound_bytes: usize,
    latency_ns_per_call: f64,
    npkg_v3_blake3: Option<String>,
    proof_table_blake3: Option<String>,
    code_binding_layout: String,
    bytearray_ref_cic_steps: u64,
    bytearray_ref_verify_us: u64,
    isa_tag: String,
    admission_tier: String,
    admitted_to_frontier: bool,
    evicted_dominated_count: usize,
    peephole_fusions_total: usize,
    swar_unrolled_4x_loops: usize,
    simd_vector_sites: usize,
    avx2_instructions_emitted: usize,
    counterexample: Option<CounterexampleFeedback>,
}

impl EvolveCandidateVerdict {
    #[must_use]
    pub fn profile(&self) -> &str {
        &self.profile
    }

    #[must_use]
    pub fn candidate_digest_blake3(&self) -> &str {
        &self.candidate_digest_blake3
    }

    #[must_use]
    pub const fn sound(&self) -> bool {
        self.sound
    }

    #[must_use]
    pub fn error_code(&self) -> Option<&str> {
        self.error_code.as_deref()
    }

    #[must_use]
    pub const fn vectors_tested(&self) -> usize {
        self.vectors_tested
    }

    #[must_use]
    pub const fn vectors_passed(&self) -> usize {
        self.vectors_passed
    }

    #[must_use]
    pub const fn code_bytes(&self) -> usize {
        self.code_bytes
    }

    #[must_use]
    pub const fn static_stack_bound_bytes(&self) -> usize {
        self.static_stack_bound_bytes
    }

    #[must_use]
    pub const fn latency_ns_per_call(&self) -> f64 {
        self.latency_ns_per_call
    }

    #[must_use]
    pub fn npkg_v3_blake3(&self) -> Option<&str> {
        self.npkg_v3_blake3.as_deref()
    }

    #[must_use]
    pub fn proof_table_blake3(&self) -> Option<&str> {
        self.proof_table_blake3.as_deref()
    }

    #[must_use]
    pub fn code_binding_layout(&self) -> &str {
        &self.code_binding_layout
    }

    #[must_use]
    pub const fn bytearray_ref_cic_steps(&self) -> u64 {
        self.bytearray_ref_cic_steps
    }

    #[must_use]
    pub const fn bytearray_ref_verify_us(&self) -> u64 {
        self.bytearray_ref_verify_us
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        &self.isa_tag
    }

    #[must_use]
    pub fn admission_tier(&self) -> &str {
        &self.admission_tier
    }

    #[must_use]
    pub const fn admitted_to_frontier(&self) -> bool {
        self.admitted_to_frontier
    }

    #[must_use]
    pub const fn evicted_dominated_count(&self) -> usize {
        self.evicted_dominated_count
    }

    #[must_use]
    pub const fn peephole_fusions_total(&self) -> usize {
        self.peephole_fusions_total
    }

    #[must_use]
    pub const fn swar_unrolled_4x_loops(&self) -> usize {
        self.swar_unrolled_4x_loops
    }

    #[must_use]
    pub const fn simd_vector_sites(&self) -> usize {
        self.simd_vector_sites
    }

    #[must_use]
    pub const fn avx2_instructions_emitted(&self) -> usize {
        self.avx2_instructions_emitted
    }

    #[must_use]
    pub fn counterexample(&self) -> Option<&CounterexampleFeedback> {
        self.counterexample.as_ref()
    }
}

/// Sealed `noble evolve` promotion receipt minted exclusively by [`run_evolve_engine`].
///
/// External callers cannot forge fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::evolve_cli::EvolvePromotionReceipt;
///
/// fn forge() -> EvolvePromotionReceipt {
///     EvolvePromotionReceipt {
///         schema: String::new(),
///         trust_role: String::new(),
///         kernel_path: String::new(),
///         fn_name: String::new(),
///         spec_id: String::new(),
///         spec_id_preserved: true,
///         iterations_completed: 1,
///         bench_iters: 1000,
///         isa_tag: String::new(),
///         baseline_code_bytes: 0,
///         best_code_bytes: 0,
///         code_bytes_saved: 0,
///         baseline_ns_per_call: 0.0,
///         best_ns_per_call: 0.0,
///         speedup_vs_baseline: 1.0,
///         best_profile: String::new(),
///         promoted_count: 0,
///         rejected_unsound_count: 0,
///         preserved_proof_admitted_incumbents: 0,
///         world_root_blake3: String::new(),
///         pareto_egraph_root_blake3: String::new(),
///         frontier_len: 0,
///         clang_o3_ns_per_call: None,
///         speedup_vs_clang_o3: None,
///         verdicts: Vec::new(),
///         receipt_blake3: String::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct EvolvePromotionReceipt {
    schema: String,
    trust_role: String,
    kernel_path: String,
    fn_name: String,
    spec_id: String,
    spec_id_preserved: bool,
    iterations_completed: usize,
    bench_iters: u64,
    isa_tag: String,
    baseline_code_bytes: usize,
    best_code_bytes: usize,
    code_bytes_saved: usize,
    baseline_ns_per_call: f64,
    best_ns_per_call: f64,
    speedup_vs_baseline: f64,
    best_profile: String,
    promoted_count: usize,
    rejected_unsound_count: usize,
    preserved_proof_admitted_incumbents: usize,
    world_root_blake3: String,
    pareto_egraph_root_blake3: String,
    frontier_len: usize,
    clang_o3_ns_per_call: Option<f64>,
    speedup_vs_clang_o3: Option<f64>,
    verdicts: Vec<EvolveCandidateVerdict>,
    receipt_blake3: String,
}

impl EvolvePromotionReceipt {
    #[must_use]
    pub fn schema(&self) -> &str {
        &self.schema
    }

    #[must_use]
    pub fn trust_role(&self) -> &str {
        &self.trust_role
    }

    #[must_use]
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    #[must_use]
    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    #[must_use]
    pub const fn spec_id_preserved(&self) -> bool {
        self.spec_id_preserved
    }

    #[must_use]
    pub const fn iterations_completed(&self) -> usize {
        self.iterations_completed
    }

    #[must_use]
    pub const fn bench_iters(&self) -> u64 {
        self.bench_iters
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        &self.isa_tag
    }

    #[must_use]
    pub const fn baseline_code_bytes(&self) -> usize {
        self.baseline_code_bytes
    }

    #[must_use]
    pub const fn best_code_bytes(&self) -> usize {
        self.best_code_bytes
    }

    #[must_use]
    pub const fn code_bytes_saved(&self) -> usize {
        self.code_bytes_saved
    }

    #[must_use]
    pub const fn baseline_ns_per_call(&self) -> f64 {
        self.baseline_ns_per_call
    }

    #[must_use]
    pub const fn best_ns_per_call(&self) -> f64 {
        self.best_ns_per_call
    }

    #[must_use]
    pub const fn speedup_vs_baseline(&self) -> f64 {
        self.speedup_vs_baseline
    }

    #[must_use]
    pub fn best_profile(&self) -> &str {
        &self.best_profile
    }

    #[must_use]
    pub const fn promoted_count(&self) -> usize {
        self.promoted_count
    }

    #[must_use]
    pub const fn rejected_unsound_count(&self) -> usize {
        self.rejected_unsound_count
    }

    #[must_use]
    pub const fn preserved_proof_admitted_incumbents(&self) -> usize {
        self.preserved_proof_admitted_incumbents
    }

    #[must_use]
    pub fn world_root_blake3(&self) -> &str {
        &self.world_root_blake3
    }

    #[must_use]
    pub fn pareto_egraph_root_blake3(&self) -> &str {
        &self.pareto_egraph_root_blake3
    }

    #[must_use]
    pub const fn frontier_len(&self) -> usize {
        self.frontier_len
    }

    #[must_use]
    pub const fn clang_o3_ns_per_call(&self) -> Option<f64> {
        self.clang_o3_ns_per_call
    }

    #[must_use]
    pub const fn speedup_vs_clang_o3(&self) -> Option<f64> {
        self.speedup_vs_clang_o3
    }

    #[must_use]
    pub fn verdicts(&self) -> &[EvolveCandidateVerdict] {
        &self.verdicts
    }

    #[must_use]
    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }

    /// Recompute and verify `receipt_blake3` over all semantic fields (ZERO `..` wildcards).
    #[must_use]
    pub fn verify_receipt_digest(&self) -> bool {
        self.schema == EVOLVE_PROMOTION_RECEIPT_SCHEMA_V1
            && self.receipt_blake3 == compute_evolve_receipt_blake3(self)
    }

    pub fn to_json_pretty(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self).map_err(|e| format!("E_EVOLVE_JSON: {e}"))
    }
}

/// Exhaustive domain-separated BLAKE3 digest over [`EvolvePromotionReceipt`] (ZERO `..` wildcards).
fn compute_evolve_receipt_blake3(receipt: &EvolvePromotionReceipt) -> String {
    let EvolvePromotionReceipt {
        schema,
        trust_role,
        kernel_path: _,
        fn_name,
        spec_id,
        spec_id_preserved,
        iterations_completed,
        bench_iters,
        isa_tag,
        baseline_code_bytes,
        best_code_bytes,
        code_bytes_saved,
        baseline_ns_per_call: _,
        best_ns_per_call: _,
        speedup_vs_baseline: _,
        best_profile,
        promoted_count,
        rejected_unsound_count,
        preserved_proof_admitted_incumbents,
        world_root_blake3,
        pareto_egraph_root_blake3,
        frontier_len,
        clang_o3_ns_per_call: _,
        speedup_vs_clang_o3: _,
        verdicts,
        receipt_blake3: _,
    } = receipt;

    let mut h = blake3::Hasher::new();
    h.update(EVOLVE_RECEIPT_DOMAIN);
    let put_str = |h: &mut blake3::Hasher, s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    put_str(&mut h, schema);
    put_str(&mut h, trust_role);
    put_str(&mut h, fn_name);
    put_str(&mut h, spec_id);
    h.update(&[u8::from(*spec_id_preserved)]);
    h.update(&(*iterations_completed as u64).to_le_bytes());
    h.update(&bench_iters.to_le_bytes());
    put_str(&mut h, isa_tag);
    h.update(&(*baseline_code_bytes as u64).to_le_bytes());
    h.update(&(*best_code_bytes as u64).to_le_bytes());
    h.update(&(*code_bytes_saved as u64).to_le_bytes());
    put_str(&mut h, best_profile);
    h.update(&(*promoted_count as u64).to_le_bytes());
    h.update(&(*rejected_unsound_count as u64).to_le_bytes());
    h.update(&(*preserved_proof_admitted_incumbents as u64).to_le_bytes());
    put_str(&mut h, world_root_blake3);
    put_str(&mut h, pareto_egraph_root_blake3);
    h.update(&(*frontier_len as u64).to_le_bytes());
    h.update(&(verdicts.len() as u64).to_le_bytes());
    for v in verdicts {
        hash_evolve_verdict(&mut h, v);
    }
    encode_hex(h.finalize().as_bytes())
}

fn hash_evolve_verdict(h: &mut blake3::Hasher, v: &EvolveCandidateVerdict) {
    let put_str = |h: &mut blake3::Hasher, s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    let EvolveCandidateVerdict {
        profile,
        candidate_digest_blake3,
        sound,
        error_code,
        vectors_tested,
        vectors_passed,
        code_bytes,
        static_stack_bound_bytes,
        latency_ns_per_call: _,
        npkg_v3_blake3,
        proof_table_blake3,
        code_binding_layout,
        bytearray_ref_cic_steps,
        bytearray_ref_verify_us: _,
        isa_tag: v_isa,
        admission_tier,
        admitted_to_frontier,
        evicted_dominated_count,
        peephole_fusions_total,
        swar_unrolled_4x_loops,
        simd_vector_sites,
        avx2_instructions_emitted,
        counterexample,
    } = v;
    put_str(h, profile);
    put_str(h, candidate_digest_blake3);
    h.update(&[u8::from(*sound)]);
    put_str(h, error_code.as_deref().unwrap_or(""));
    h.update(&(*vectors_tested as u64).to_le_bytes());
    h.update(&(*vectors_passed as u64).to_le_bytes());
    h.update(&(*code_bytes as u64).to_le_bytes());
    h.update(&(*static_stack_bound_bytes as u64).to_le_bytes());
    put_str(h, npkg_v3_blake3.as_deref().unwrap_or(""));
    put_str(h, proof_table_blake3.as_deref().unwrap_or(""));
    put_str(h, code_binding_layout);
    h.update(&bytearray_ref_cic_steps.to_le_bytes());
    put_str(h, v_isa);
    put_str(h, admission_tier);
    h.update(&[u8::from(*admitted_to_frontier)]);
    h.update(&(*evicted_dominated_count as u64).to_le_bytes());
    h.update(&(*peephole_fusions_total as u64).to_le_bytes());
    h.update(&(*swar_unrolled_4x_loops as u64).to_le_bytes());
    h.update(&(*simd_vector_sites as u64).to_le_bytes());
    h.update(&(*avx2_instructions_emitted as u64).to_le_bytes());
    match counterexample {
        Some(cex) => {
            h.update(&[1u8]);
            hash_counterexample_feedback(h, cex);
        }
        None => {
            h.update(&[0u8]);
        }
    }
}

fn hash_counterexample_feedback(h: &mut blake3::Hasher, cex: &CounterexampleFeedback) {
    let put_str = |h: &mut blake3::Hasher, s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    let CounterexampleFeedback {
        vector_index,
        reason,
        observed_rc,
        expected_rc,
        inputs,
        z3_triage_summary,
    } = cex;
    h.update(&(*vector_index as u64).to_le_bytes());
    put_str(h, reason);
    h.update(&[u8::from(observed_rc.is_some())]);
    if let Some(v) = observed_rc {
        h.update(&v.to_le_bytes());
    }
    h.update(&[u8::from(expected_rc.is_some())]);
    if let Some(v) = expected_rc {
        h.update(&v.to_le_bytes());
    }
    h.update(&(inputs.len() as u64).to_le_bytes());
    for (k, v) in inputs {
        put_str(h, k);
        h.update(&v.to_le_bytes());
    }
    put_str(h, z3_triage_summary.as_deref().unwrap_or(""));
}

/// Candidate-attributed counterexample record collected during autonomous synthesis rounds.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct FoundryCandidateCounterexample {
    pub round: usize,
    pub candidate_label: String,
    pub error_code: String,
    pub feedback: CounterexampleFeedback,
}

/// Sealed autonomous spec-to-silicon synthesis foundry receipt minted exclusively by
/// [`run_autonomous_synthesis_foundry`].
///
/// External callers cannot forge fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::evolve_cli::SynthesisFoundryReceipt;
///
/// fn forge() -> SynthesisFoundryReceipt {
///     SynthesisFoundryReceipt {
///         schema: String::new(),
///         trust_role: String::new(),
///         kernel_path: String::new(),
///         fn_name: String::new(),
///         spec_id: String::new(),
///         spec_id_preserved: true,
///         rounds_completed: 1,
///         bench_iters: 1000,
///         z3_triage_enabled: false,
///         z3_triage_queries: 0,
///         compute_peer: None,
///         prove_admitted: false,
///         isa_tag: String::new(),
///         external_candidates_evaluated: 0,
///         sound_candidates_count: 0,
///         rejected_unsound_count: 0,
///         promoted_count: 0,
///         preserved_proof_admitted_incumbents: 0,
///         baseline_code_bytes: 0,
///         best_code_bytes: 0,
///         code_bytes_saved: 0,
///         baseline_ns_per_call: 0.0,
///         best_ns_per_call: 0.0,
///         speedup_vs_baseline: 1.0,
///         best_profile: String::new(),
///         max_bytearray_ref_cic_steps: 148,
///         world_root_blake3: String::new(),
///         pareto_egraph_root_blake3: String::new(),
///         frontier_len: 0,
///         counterexamples: Vec::new(),
///         verdicts: Vec::new(),
///         receipt_blake3: String::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct SynthesisFoundryReceipt {
    schema: String,
    trust_role: String,
    kernel_path: String,
    fn_name: String,
    spec_id: String,
    spec_id_preserved: bool,
    rounds_completed: usize,
    bench_iters: u64,
    z3_triage_enabled: bool,
    z3_triage_queries: usize,
    compute_peer: Option<String>,
    prove_admitted: bool,
    isa_tag: String,
    external_candidates_evaluated: usize,
    sound_candidates_count: usize,
    rejected_unsound_count: usize,
    promoted_count: usize,
    preserved_proof_admitted_incumbents: usize,
    baseline_code_bytes: usize,
    best_code_bytes: usize,
    code_bytes_saved: usize,
    baseline_ns_per_call: f64,
    best_ns_per_call: f64,
    speedup_vs_baseline: f64,
    best_profile: String,
    max_bytearray_ref_cic_steps: u64,
    world_root_blake3: String,
    pareto_egraph_root_blake3: String,
    frontier_len: usize,
    counterexamples: Vec<FoundryCandidateCounterexample>,
    verdicts: Vec<EvolveCandidateVerdict>,
    receipt_blake3: String,
}

impl SynthesisFoundryReceipt {
    #[must_use]
    pub fn schema(&self) -> &str {
        &self.schema
    }

    #[must_use]
    pub fn trust_role(&self) -> &str {
        &self.trust_role
    }

    #[must_use]
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }

    #[must_use]
    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    #[must_use]
    pub const fn spec_id_preserved(&self) -> bool {
        self.spec_id_preserved
    }

    #[must_use]
    pub const fn rounds_completed(&self) -> usize {
        self.rounds_completed
    }

    #[must_use]
    pub const fn z3_triage_enabled(&self) -> bool {
        self.z3_triage_enabled
    }

    #[must_use]
    pub const fn z3_triage_queries(&self) -> usize {
        self.z3_triage_queries
    }

    #[must_use]
    pub fn compute_peer(&self) -> Option<&str> {
        self.compute_peer.as_deref()
    }

    #[must_use]
    pub const fn prove_admitted(&self) -> bool {
        self.prove_admitted
    }

    #[must_use]
    pub fn isa_tag(&self) -> &str {
        &self.isa_tag
    }

    #[must_use]
    pub const fn external_candidates_evaluated(&self) -> usize {
        self.external_candidates_evaluated
    }

    #[must_use]
    pub const fn sound_candidates_count(&self) -> usize {
        self.sound_candidates_count
    }

    #[must_use]
    pub const fn rejected_unsound_count(&self) -> usize {
        self.rejected_unsound_count
    }

    #[must_use]
    pub const fn promoted_count(&self) -> usize {
        self.promoted_count
    }

    #[must_use]
    pub const fn preserved_proof_admitted_incumbents(&self) -> usize {
        self.preserved_proof_admitted_incumbents
    }

    #[must_use]
    pub const fn baseline_code_bytes(&self) -> usize {
        self.baseline_code_bytes
    }

    #[must_use]
    pub const fn best_code_bytes(&self) -> usize {
        self.best_code_bytes
    }

    #[must_use]
    pub const fn code_bytes_saved(&self) -> usize {
        self.code_bytes_saved
    }

    #[must_use]
    pub const fn baseline_ns_per_call(&self) -> f64 {
        self.baseline_ns_per_call
    }

    #[must_use]
    pub const fn best_ns_per_call(&self) -> f64 {
        self.best_ns_per_call
    }

    #[must_use]
    pub const fn speedup_vs_baseline(&self) -> f64 {
        self.speedup_vs_baseline
    }

    #[must_use]
    pub fn best_profile(&self) -> &str {
        &self.best_profile
    }

    #[must_use]
    pub const fn max_bytearray_ref_cic_steps(&self) -> u64 {
        self.max_bytearray_ref_cic_steps
    }

    #[must_use]
    pub fn world_root_blake3(&self) -> &str {
        &self.world_root_blake3
    }

    #[must_use]
    pub fn pareto_egraph_root_blake3(&self) -> &str {
        &self.pareto_egraph_root_blake3
    }

    #[must_use]
    pub const fn frontier_len(&self) -> usize {
        self.frontier_len
    }

    #[must_use]
    pub fn counterexamples(&self) -> &[FoundryCandidateCounterexample] {
        &self.counterexamples
    }

    #[must_use]
    pub fn verdicts(&self) -> &[EvolveCandidateVerdict] {
        &self.verdicts
    }

    #[must_use]
    pub fn receipt_blake3(&self) -> &str {
        &self.receipt_blake3
    }

    #[must_use]
    pub fn verify_receipt_digest(&self) -> bool {
        self.schema == SYNTHESIS_FOUNDRY_RECEIPT_SCHEMA_V1
            && self.receipt_blake3 == compute_synthesis_foundry_receipt_blake3(self)
    }

    pub fn to_json_pretty(&self) -> Result<String, String> {
        serde_json::to_string_pretty(self).map_err(|e| format!("E_EVOLVE_JSON: {e}"))
    }
}

fn compute_synthesis_foundry_receipt_blake3(receipt: &SynthesisFoundryReceipt) -> String {
    let SynthesisFoundryReceipt {
        schema,
        trust_role,
        kernel_path: _,
        fn_name,
        spec_id,
        spec_id_preserved,
        rounds_completed,
        bench_iters,
        z3_triage_enabled,
        z3_triage_queries,
        compute_peer,
        prove_admitted,
        isa_tag,
        external_candidates_evaluated,
        sound_candidates_count,
        rejected_unsound_count,
        promoted_count,
        preserved_proof_admitted_incumbents,
        baseline_code_bytes,
        best_code_bytes,
        code_bytes_saved,
        baseline_ns_per_call: _,
        best_ns_per_call: _,
        speedup_vs_baseline: _,
        best_profile,
        max_bytearray_ref_cic_steps,
        world_root_blake3,
        pareto_egraph_root_blake3,
        frontier_len,
        counterexamples,
        verdicts,
        receipt_blake3: _,
    } = receipt;
    let mut h = blake3::Hasher::new();
    h.update(SYNTHESIS_FOUNDRY_RECEIPT_DOMAIN);
    let put_str = |h: &mut blake3::Hasher, s: &str| {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    };
    put_str(&mut h, schema);
    put_str(&mut h, trust_role);
    put_str(&mut h, fn_name);
    put_str(&mut h, spec_id);
    h.update(&[u8::from(*spec_id_preserved)]);
    h.update(&(*rounds_completed as u64).to_le_bytes());
    h.update(&bench_iters.to_le_bytes());
    h.update(&[u8::from(*z3_triage_enabled)]);
    h.update(&(*z3_triage_queries as u64).to_le_bytes());
    put_str(&mut h, compute_peer.as_deref().unwrap_or(""));
    h.update(&[u8::from(*prove_admitted)]);
    put_str(&mut h, isa_tag);
    h.update(&(*external_candidates_evaluated as u64).to_le_bytes());
    h.update(&(*sound_candidates_count as u64).to_le_bytes());
    h.update(&(*rejected_unsound_count as u64).to_le_bytes());
    h.update(&(*promoted_count as u64).to_le_bytes());
    h.update(&(*preserved_proof_admitted_incumbents as u64).to_le_bytes());
    h.update(&(*baseline_code_bytes as u64).to_le_bytes());
    h.update(&(*best_code_bytes as u64).to_le_bytes());
    h.update(&(*code_bytes_saved as u64).to_le_bytes());
    put_str(&mut h, best_profile);
    h.update(&max_bytearray_ref_cic_steps.to_le_bytes());
    put_str(&mut h, world_root_blake3);
    put_str(&mut h, pareto_egraph_root_blake3);
    h.update(&(*frontier_len as u64).to_le_bytes());
    h.update(&(counterexamples.len() as u64).to_le_bytes());
    for entry in counterexamples {
        let FoundryCandidateCounterexample {
            round,
            candidate_label,
            error_code,
            feedback,
        } = entry;
        h.update(&(*round as u64).to_le_bytes());
        put_str(&mut h, candidate_label);
        put_str(&mut h, error_code);
        hash_counterexample_feedback(&mut h, feedback);
    }
    h.update(&(verdicts.len() as u64).to_le_bytes());
    for v in verdicts {
        hash_evolve_verdict(&mut h, v);
    }
    encode_hex(h.finalize().as_bytes())
}

// ============================================================================
// CLI Argument Parser & Entry Point
// ============================================================================

/// Usage string printed by `noble evolve --help` / `-h`.
pub const EVOLVE_CLI_USAGE: &str =
    "usage: noble evolve <kernel.nssa> --store <dir> [--iterations N] \
     [--bench-iters M] [--json] [--inject-mutant] [--clang-compare] \
     [--prove-admitted] [--synthesize] [--max-rounds R] [--z3-triage] \
     [--compute-peer PEER] [--candidates-dir DIR]";

enum ParsedEvolveCli {
    Help,
    Run(EvolveCliConfig),
}

fn parse_evolve_cli_internal(args: &[String]) -> Result<ParsedEvolveCli, String> {
    let mut kernel_path: Option<PathBuf> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut iterations: usize = DEFAULT_EVOLVE_ITERATIONS;
    let mut bench_iters: u64 = DEFAULT_EVOLVE_BENCH_ITERS;
    let mut json = false;
    let mut inject_mutant = false;
    let mut clang_compare = false;
    let mut prove_admitted = false;
    let mut synthesize = false;
    let mut max_rounds: usize = DEFAULT_SYNTHESIS_MAX_ROUNDS;
    let mut z3_triage = false;
    let mut compute_peer: Option<String> = None;
    let mut candidates_dir: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "--store" | "--store-dir" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    format!("E_EVOLVE_ARGS: `{arg}` requires a store directory path")
                })?;
                store_dir = Some(PathBuf::from(val));
                i += 2;
            }
            "--kernel" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "E_EVOLVE_ARGS: `--kernel` requires a .nssa path".to_string())?;
                kernel_path = Some(PathBuf::from(val));
                i += 2;
            }
            "--iterations" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    "E_EVOLVE_ARGS: `--iterations` requires a positive integer".to_string()
                })?;
                let parsed: usize = val
                    .parse()
                    .map_err(|_| format!("E_EVOLVE_ARGS: invalid `--iterations` value `{val}`"))?;
                if parsed == 0 || parsed > 100 {
                    return Err(format!(
                        "E_EVOLVE_ARGS: `--iterations` must be in 1..=100 (got {parsed})"
                    ));
                }
                iterations = parsed;
                i += 2;
            }
            "--max-rounds" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    "E_EVOLVE_ARGS: `--max-rounds` requires a positive integer".to_string()
                })?;
                let parsed: usize = val
                    .parse()
                    .map_err(|_| format!("E_EVOLVE_ARGS: invalid `--max-rounds` value `{val}`"))?;
                if parsed == 0 || parsed > 64 {
                    return Err(format!(
                        "E_EVOLVE_ARGS: `--max-rounds` must be in 1..=64 (got {parsed})"
                    ));
                }
                max_rounds = parsed;
                i += 2;
            }
            "--bench-iters" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    "E_EVOLVE_ARGS: `--bench-iters` requires a positive integer".to_string()
                })?;
                let parsed: u64 = val
                    .parse()
                    .map_err(|_| format!("E_EVOLVE_ARGS: invalid `--bench-iters` value `{val}`"))?;
                if parsed == 0 || parsed > 50_000_000 {
                    return Err(format!(
                        "E_EVOLVE_ARGS: `--bench-iters` must be in 1..=50000000 (got {parsed})"
                    ));
                }
                bench_iters = parsed;
                i += 2;
            }
            "--compute-peer" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    "E_EVOLVE_ARGS: `--compute-peer` requires a peer ID or endpoint addr"
                        .to_string()
                })?;
                if val.trim().is_empty() {
                    return Err("E_EVOLVE_ARGS: `--compute-peer` cannot be empty".to_string());
                }
                compute_peer = Some(val.clone());
                i += 2;
            }
            "--candidates-dir" => {
                let val = args.get(i + 1).ok_or_else(|| {
                    "E_EVOLVE_ARGS: `--candidates-dir` requires a directory path".to_string()
                })?;
                candidates_dir = Some(PathBuf::from(val));
                i += 2;
            }
            "--json" => {
                json = true;
                i += 1;
            }
            "--inject-mutant" => {
                inject_mutant = true;
                i += 1;
            }
            "--clang-compare" => {
                clang_compare = true;
                i += 1;
            }
            "--prove-admitted" => {
                prove_admitted = true;
                i += 1;
            }
            "--synthesize" => {
                synthesize = true;
                i += 1;
            }
            "--z3-triage" => {
                z3_triage = true;
                i += 1;
            }
            "-h" | "--help" => {
                return Ok(ParsedEvolveCli::Help);
            }
            other if other.starts_with('-') => {
                return Err(format!("E_EVOLVE_ARGS: unknown flag `{other}`"));
            }
            positional => {
                if kernel_path.is_some() {
                    return Err(format!(
                        "E_EVOLVE_ARGS: unexpected extra positional argument `{positional}`"
                    ));
                }
                kernel_path = Some(PathBuf::from(positional));
                i += 1;
            }
        }
    }

    let kernel_path = kernel_path
        .ok_or_else(|| "E_EVOLVE_ARGS: missing required <kernel.nssa> path".to_string())?;
    let store_dir = store_dir
        .ok_or_else(|| "E_EVOLVE_ARGS: missing required `--store <dir>` argument".to_string())?;

    Ok(ParsedEvolveCli::Run(EvolveCliConfig {
        kernel_path,
        store_dir,
        iterations,
        bench_iters,
        json,
        inject_mutant,
        clang_compare,
        prove_admitted,
        synthesize,
        max_rounds,
        z3_triage,
        compute_peer,
        candidates_dir,
    }))
}

/// Parse `noble evolve <kernel.nssa> --store <dir> [--iterations N] [--bench-iters M] [--json]`.
pub fn parse_evolve_cli_args(args: &[String]) -> Result<EvolveCliConfig, String> {
    match parse_evolve_cli_internal(args)? {
        ParsedEvolveCli::Help => Err(EVOLVE_CLI_USAGE.to_string()),
        ParsedEvolveCli::Run(cfg) => Ok(cfg),
    }
}

/// Top-level CLI entry point exported for `noble evolve ...`.
pub fn run_evolve_command(args: &[String]) -> Result<(), String> {
    let config = match parse_evolve_cli_internal(args)? {
        ParsedEvolveCli::Help => {
            println!("{EVOLVE_CLI_USAGE}");
            return Ok(());
        }
        ParsedEvolveCli::Run(cfg) => cfg,
    };
    if config.synthesize {
        let receipt = run_autonomous_synthesis_foundry(&config)?;
        if config.json {
            println!("{}", receipt.to_json_pretty()?);
        } else {
            println!(
                "noble evolve --synthesize `{}` (spec_id={}..): rounds={} best={} \
                 code={}B->{}B (-{}B) latency={:.2}ns->{:.2}ns ({:.2}x) \
                 bytearray_ref_cic_steps<={} promoted={} rejected_unsound={} frontier={}",
                receipt.fn_name(),
                &receipt.spec_id()[..16.min(receipt.spec_id().len())],
                receipt.rounds_completed(),
                receipt.best_profile(),
                receipt.baseline_code_bytes(),
                receipt.best_code_bytes(),
                receipt.code_bytes_saved(),
                receipt.baseline_ns_per_call(),
                receipt.best_ns_per_call(),
                receipt.speedup_vs_baseline(),
                receipt.max_bytearray_ref_cic_steps(),
                receipt.promoted_count(),
                receipt.rejected_unsound_count(),
                receipt.frontier_len(),
            );
        }
        return Ok(());
    }
    let receipt = run_evolve_engine(&config)?;
    if config.json {
        println!("{}", receipt.to_json_pretty()?);
    } else {
        println!(
            "noble evolve `{}` (spec_id={}..): best={} code={}B->{}B (-{}B) \
             latency={:.2}ns->{:.2}ns ({:.2}x) promoted={} rejected_unsound={} frontier={}",
            receipt.fn_name(),
            &receipt.spec_id()[..16.min(receipt.spec_id().len())],
            receipt.best_profile(),
            receipt.baseline_code_bytes(),
            receipt.best_code_bytes(),
            receipt.code_bytes_saved(),
            receipt.baseline_ns_per_call(),
            receipt.best_ns_per_call(),
            receipt.speedup_vs_baseline(),
            receipt.promoted_count(),
            receipt.rejected_unsound_count(),
            receipt.frontier_len(),
        );
        if let (Some(c_ns), Some(vs_c)) = (
            receipt.clang_o3_ns_per_call(),
            receipt.speedup_vs_clang_o3(),
        ) {
            println!("  informational Clang -O3 comparison: {c_ns:.2} ns/call (Noble vs Clang -O3: {vs_c:.2}x)");
        }
    }
    Ok(())
}

// ============================================================================
// In-Process NoStdLeanKernel O(1) ByteArrayRef & Gate-17 Base Environment
// ============================================================================

struct EvolveCodeBindBaseEnv {
    checkpoint: BaseEnvCheckpoint,
    chunked_meaning_pin: [u8; 32],
}

struct EvolveByteArrayRefBaseEnv {
    checkpoint: BaseEnvCheckpoint,
    bytearray_ref_meaning_pin: [u8; 32],
}

const EVOLVE_BYTEARRAY_REF_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 20_000_000,
    max_depth: 512,
    max_expr_nodes: 1_000_000,
    max_decls: 100_000,
};

/// Consumer-owned expected statement AST for Gate-17 chunked code bindings.
#[must_use]
pub fn evolve_chunked_expected_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const("NobleEvolveAutoCodeBoundChunked".to_string()),
        OptionBNoStdExprAst::Const(EVOLVE_CODE_DEF.to_string()),
    )
}

/// Consumer-owned expected statement AST for O(1) `ByteArrayRef` reflective code bindings.
#[must_use]
pub fn evolve_bytearray_ref_expected_stmt() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::app(
        OptionBNoStdExprAst::Const(EVOLVE_BYTEARRAY_REF_SPEC_DEF.to_string()),
        OptionBNoStdExprAst::Const(EVOLVE_BYTEARRAY_REF_CODE_DEF.to_string()),
    )
}

fn find_evolve_lean_bin_dir() -> Option<PathBuf> {
    for var in ["NOBLE_LEAN_BIN_DIR", "NOBLE_TOOLCHAIN_DIR"] {
        if let Some(dir) = std::env::var_os(var).filter(|v| !v.is_empty()) {
            let p = PathBuf::from(dir);
            if p.join("lean").is_file() && p.join("leanexport").is_file() {
                return Some(p);
            }
        }
    }
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            if dir.join("lean").is_file() && dir.join("leanexport").is_file() {
                return Some(dir);
            }
        }
    }
    if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(home).join(".local/share/noble-lean-4.35.0/bin");
        if candidate.join("lean").is_file() && candidate.join("leanexport").is_file() {
            return Some(candidate);
        }
    }
    None
}

fn find_evolve_proofs_dir() -> Option<PathBuf> {
    if let Some(dir) = std::env::var_os("NOBLE_PROOFS_DIR").filter(|v| !v.is_empty()) {
        let p = PathBuf::from(dir);
        if p.join("NobleByteArrayReflectSem.lean").is_file() {
            return Some(p);
        }
    }
    let manifest_rel =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../verification/gpu-lower/proofs");
    if manifest_rel.join("NobleByteArrayReflectSem.lean").is_file() {
        return Some(manifest_rel);
    }
    if let Ok(cwd) = std::env::current_dir() {
        let cwd_rel = cwd.join("verification/gpu-lower/proofs");
        if cwd_rel.join("NobleByteArrayReflectSem.lean").is_file() {
            return Some(cwd_rel);
        }
    }
    None
}

fn export_real_lean435_evolve_bytearray_ref_base_ndjson() -> Result<String, String> {
    if let Some(path) =
        std::env::var_os("NOBLE_BYTEARRAY_REF_BASE_NDJSON").filter(|v| !v.is_empty())
    {
        return fs::read_to_string(&path).map_err(|e| {
            format!(
                "E_EVOLVE_BYTEARRAY_REF_BASE: read `{}` failed: {e}",
                PathBuf::from(path).display()
            )
        });
    }
    let bin = find_evolve_lean_bin_dir().ok_or_else(|| {
        "E_EVOLVE_BYTEARRAY_REF_BASE: Lean 4.35 (`lean` + `leanexport`) not found via NOBLE_LEAN_BIN_DIR, NOBLE_TOOLCHAIN_DIR, or PATH".to_string()
    })?;
    let proofs_dir = find_evolve_proofs_dir().ok_or_else(|| {
        "E_EVOLVE_BYTEARRAY_REF_BASE: NobleByteArrayReflectSem.lean not found via NOBLE_PROOFS_DIR or verification/gpu-lower/proofs".to_string()
    })?;
    let src_path = proofs_dir.join("NobleByteArrayReflectSem.lean");
    let pid = std::process::id();
    let tag_dig = blake3::hash(format!("noble-evolve-bref-base-{pid}").as_bytes());
    let tmp_dir =
        std::env::temp_dir().join(format!("noble-ev-bref-{pid}-{}", &tag_dig.to_hex()[..12]));
    let _ = fs::remove_dir_all(&tmp_dir);
    fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("E_EVOLVE_BYTEARRAY_REF_BASE: create temp dir failed: {e}"))?;
    let olean_path = tmp_dir.join("NobleByteArrayReflectSem.olean");
    let path_env = format!(
        "{}:{}",
        bin.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let c_out = Command::new(bin.join("lean"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp_dir)
        .arg("-R")
        .arg(&proofs_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&src_path)
        .output();
    match c_out {
        Ok(o) if o.status.success() => {}
        Ok(o) => {
            let _ = fs::remove_dir_all(&tmp_dir);
            return Err(format!(
                "E_EVOLVE_BYTEARRAY_REF_BASE: lean 4.35 compile failed: {}",
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        Err(e) => {
            let _ = fs::remove_dir_all(&tmp_dir);
            return Err(format!(
                "E_EVOLVE_BYTEARRAY_REF_BASE: spawn lean failed: {e}"
            ));
        }
    }
    let e_out = Command::new(bin.join("leanexport"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &tmp_dir)
        .arg("NobleByteArrayReflectSem")
        .arg("--")
        .arg("NobleByteArrayReflect.byteArrayRefWireAnchor")
        .arg("NobleByteArrayReflect.byteArrayRefWireAnchor_eq")
        .output();
    let _ = fs::remove_dir_all(&tmp_dir);
    let out =
        e_out.map_err(|e| format!("E_EVOLVE_BYTEARRAY_REF_BASE: spawn leanexport failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "E_EVOLVE_BYTEARRAY_REF_BASE: leanexport failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    String::from_utf8(out.stdout)
        .map_err(|e| format!("E_EVOLVE_BYTEARRAY_REF_BASE: leanexport UTF-8 error: {e}"))
}

fn push_nld1_var_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_nld1_str(out: &mut Vec<u8>, s: &str) {
    push_nld1_var_u32(out, s.len() as u32);
    out.extend_from_slice(s.as_bytes());
}

/// Encode an O(1) `NobleByteArrayReflect.ByteArrayRef` `NLD1` code-binding delta directly
/// against `checkpoint` for ANY machine-code slice up to `BYTEARRAY_REF_MAX_CODE_BYTES` (16 MiB).
///
/// Produces a constant ~415-byte wire delta that replays in O(1) (`148` CIC steps, `< 0.3 ms`)
/// regardless of binary size (64 B, 16 KiB, 64 KiB, 128 KiB+).
pub fn encode_bytearray_ref_code_binding_nld1(
    checkpoint: &BaseEnvCheckpoint,
    code: &[u8],
) -> Result<Vec<u8>, String> {
    if (code.len() as u64) > BYTEARRAY_REF_MAX_CODE_BYTES {
        return Err(format!(
            "E_EVOLVE_CODE_TOO_LARGE: code size ({} B) exceeds ByteArrayRef cap ({BYTEARRAY_REF_MAX_CODE_BYTES} B)",
            code.len()
        ));
    }
    let digest = blake3::hash(code);
    let len_str = code.len().to_string();
    let hex_str = encode_hex(digest.as_bytes());
    encode_bytearray_ref_delta_from_literals(checkpoint, &len_str, &hex_str)
}

fn encode_bytearray_ref_delta_from_literals(
    checkpoint: &BaseEnvCheckpoint,
    len_str: &str,
    hex_str: &str,
) -> Result<Vec<u8>, String> {
    let mut body: Vec<u8> = Vec::with_capacity(384);
    let strs = [
        "Eq",                    // 0
        "refl",                  // 1
        "NobleByteArrayReflect", // 2
        "ByteArrayRef",          // 3
        "mk",                    // 4
        "NobleEvolveAuto",       // 5
        "codeSpec",              // 6
        "kernelCodeRef",         // 7
        "bytearray_ref_ok",      // 8
        "r",                     // 9
        len_str,                 // 10
        hex_str,                 // 11
    ];
    for s in strs {
        push_nld1_str(&mut body, s);
    }

    let name_entries: [(u32, u32); 10] = [
        (0, 0), // 1: Eq
        (1, 1), // 2: Eq.refl
        (0, 2), // 3: NobleByteArrayReflect
        (3, 3), // 4: NobleByteArrayReflect.ByteArrayRef
        (4, 4), // 5: NobleByteArrayReflect.ByteArrayRef.mk
        (0, 5), // 6: NobleEvolveAuto
        (6, 6), // 7: NobleEvolveAuto.codeSpec
        (6, 7), // 8: NobleEvolveAuto.kernelCodeRef
        (6, 8), // 9: NobleEvolveAuto.bytearray_ref_ok
        (0, 9), // 10: r
    ];
    for (pre, s_idx) in name_entries {
        body.push(1u8);
        push_nld1_var_u32(&mut body, pre);
        push_nld1_var_u32(&mut body, s_idx);
    }

    // Levels: 1 = Succ(0)
    body.push(1u8);
    push_nld1_var_u32(&mut body, 0);

    // Exprs 0..20
    body.push(1);
    push_nld1_var_u32(&mut body, 0); // 0: Prop
    body.push(0);
    push_nld1_var_u32(&mut body, 0); // 1: b0
    body.push(2);
    push_nld1_var_u32(&mut body, 4);
    push_nld1_var_u32(&mut body, 0); // 2: Const ByteArrayRef []
    body.push(2);
    push_nld1_var_u32(&mut body, 5);
    push_nld1_var_u32(&mut body, 0); // 3: Const ByteArrayRef.mk []
    body.push(2);
    push_nld1_var_u32(&mut body, 1);
    push_nld1_var_u32(&mut body, 1);
    push_nld1_var_u32(&mut body, 1); // 4: Const Eq [1]
    body.push(2);
    push_nld1_var_u32(&mut body, 2);
    push_nld1_var_u32(&mut body, 1);
    push_nld1_var_u32(&mut body, 1); // 5: Const Eq.refl [1]
    body.push(5);
    push_nld1_var_u32(&mut body, 10);
    body.push(0);
    push_nld1_var_u32(&mut body, 2);
    push_nld1_var_u32(&mut body, 0); // 6: ByteArrayRef -> Prop
    body.push(3);
    push_nld1_var_u32(&mut body, 4);
    push_nld1_var_u32(&mut body, 2); // 7: Eq ByteArrayRef
    body.push(3);
    push_nld1_var_u32(&mut body, 7);
    push_nld1_var_u32(&mut body, 1); // 8: Eq ByteArrayRef b0
    body.push(3);
    push_nld1_var_u32(&mut body, 8);
    push_nld1_var_u32(&mut body, 1); // 9: Eq ByteArrayRef b0 b0
    body.push(4);
    push_nld1_var_u32(&mut body, 10);
    body.push(0);
    push_nld1_var_u32(&mut body, 2);
    push_nld1_var_u32(&mut body, 9); // 10: fun r => Eq ByteArrayRef r r
    body.push(7);
    push_nld1_var_u32(&mut body, 10); // 11: NatLit(len_str)
    body.push(8);
    push_nld1_var_u32(&mut body, 11); // 12: StrLit(hex_str)
    body.push(3);
    push_nld1_var_u32(&mut body, 3);
    push_nld1_var_u32(&mut body, 11); // 13: ByteArrayRef.mk len
    body.push(3);
    push_nld1_var_u32(&mut body, 13);
    push_nld1_var_u32(&mut body, 12); // 14: ByteArrayRef.mk len hex
    body.push(2);
    push_nld1_var_u32(&mut body, 7);
    push_nld1_var_u32(&mut body, 0); // 15: Const codeSpec []
    body.push(2);
    push_nld1_var_u32(&mut body, 8);
    push_nld1_var_u32(&mut body, 0); // 16: Const kernelCodeRef []
    body.push(3);
    push_nld1_var_u32(&mut body, 15);
    push_nld1_var_u32(&mut body, 16); // 17: codeSpec kernelCodeRef
    body.push(3);
    push_nld1_var_u32(&mut body, 5);
    push_nld1_var_u32(&mut body, 2); // 18: Eq.refl ByteArrayRef
    body.push(3);
    push_nld1_var_u32(&mut body, 18);
    push_nld1_var_u32(&mut body, 16); // 19: Eq.refl ByteArrayRef kernelCodeRef

    // Decl 0: Def NobleEvolveAuto.codeSpec
    body.push(1);
    push_nld1_var_u32(&mut body, 7);
    push_nld1_var_u32(&mut body, 0);
    push_nld1_var_u32(&mut body, 6);
    push_nld1_var_u32(&mut body, 10);
    body.push(1);

    // Decl 1: Def NobleEvolveAuto.kernelCodeRef
    body.push(1);
    push_nld1_var_u32(&mut body, 8);
    push_nld1_var_u32(&mut body, 0);
    push_nld1_var_u32(&mut body, 2);
    push_nld1_var_u32(&mut body, 14);
    body.push(1);

    // Decl 2: Thm NobleEvolveAuto.bytearray_ref_ok
    body.push(2);
    push_nld1_var_u32(&mut body, 9);
    push_nld1_var_u32(&mut body, 0);
    push_nld1_var_u32(&mut body, 17);
    push_nld1_var_u32(&mut body, 19);

    let base_decl_count_u32 = u32::try_from(checkpoint.base_decl_count())
        .map_err(|_| "E_EVOLVE_NLD1_ENCODE: base_decl_count exceeds u32".to_string())?;
    let mut wire = Vec::with_capacity(96 + body.len());
    wire.extend_from_slice(b"NLD1");
    wire.extend_from_slice(&1u16.to_le_bytes());
    wire.extend_from_slice(&0u16.to_le_bytes());
    wire.extend_from_slice(&checkpoint.closure_blake3());
    wire.extend_from_slice(&base_decl_count_u32.to_le_bytes());
    wire.extend_from_slice(&3u32.to_le_bytes());
    wire.extend_from_slice(&(strs.len() as u32).to_le_bytes());
    wire.extend_from_slice(&(name_entries.len() as u32).to_le_bytes());
    wire.extend_from_slice(&1u32.to_le_bytes());
    wire.extend_from_slice(&20u32.to_le_bytes());
    let mut hasher = Blake3CoreHasher::new();
    hasher.update(NLD1_PAYLOAD_DOMAIN.as_bytes());
    hasher.update_byte(0u8);
    hasher.update(&wire);
    hasher.update(&body);
    let payload_digest = hasher.finalize();
    wire.extend_from_slice(&payload_digest);
    wire.extend_from_slice(&body);
    Ok(wire)
}

fn evolve_expected_stmt() -> OptionBNoStdExprAst {
    evolve_chunked_expected_stmt()
}

fn encode_byte_expr(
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
        "{{\"ie\":{ofnat_lit},\"app\":{{\"fn\":{EVOLVE_IE_OFNAT_U8},\"arg\":{lit_ie}}}}}\n"
    ));
    let inst_lit = *next_ie;
    *next_ie = next_ie.saturating_add(1);
    full.push_str(&format!(
        "{{\"ie\":{inst_lit},\"app\":{{\"fn\":{EVOLVE_IE_UINT8_INST_OFNAT},\"arg\":{lit_ie}}}}}\n"
    ));
    let elem_ie = *next_ie;
    *next_ie = next_ie.saturating_add(1);
    full.push_str(&format!(
        "{{\"ie\":{elem_ie},\"app\":{{\"fn\":{ofnat_lit},\"arg\":{inst_lit}}}}}\n"
    ));
    cache[usize::from(byte)] = Some(elem_ie);
    elem_ie
}

fn encode_flat_list_expr(
    full: &mut String,
    next_ie: &mut u32,
    cache: &mut [Option<u32>; 256],
    bytes: &[u8],
) -> u32 {
    let mut tail_ie = EVOLVE_IE_LIST_NIL_U8;
    for &b in bytes.iter().rev() {
        let elem_ie = encode_byte_expr(full, next_ie, cache, b);
        let cons_elem = *next_ie;
        *next_ie = next_ie.saturating_add(1);
        full.push_str(&format!(
            "{{\"ie\":{cons_elem},\"app\":{{\"fn\":{EVOLVE_IE_LIST_CONS_U8},\"arg\":{elem_ie}}}}}\n"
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

fn encode_chunked_code_binding_nld1(
    checkpoint: &BaseEnvCheckpoint,
    code: &[u8],
) -> Result<Vec<u8>, String> {
    let max_chunks = (EVOLVE_KERNEL_LIMITS.max_depth as usize)
        .saturating_sub(64)
        .saturating_div(2);
    let max_bytes = max_chunks.saturating_mul(EVOLVE_CODE_CHUNK_BYTES);
    if code.len() > max_bytes {
        return Err(format!(
            "E_EVOLVE_CODE_TOO_LARGE: code size ({} B) exceeds chunked NLD1 limit ({max_bytes} B)",
            code.len()
        ));
    }
    let mut full = String::with_capacity(
        EVOLVE_BASE_NDJSON
            .len()
            .saturating_add(code.len().saturating_mul(140)),
    );
    full.push_str(EVOLVE_BASE_NDJSON);
    let code_in = EVOLVE_BASE_MAX_IN.saturating_add(1);
    let ns_in = EVOLVE_BASE_MAX_IN.saturating_add(2);
    let thm_in = EVOLVE_BASE_MAX_IN.saturating_add(3);
    full.push_str(&format!(
        "{{\"in\":{code_in},\"str\":{{\"pre\":0,\"str\":\"{EVOLVE_CODE_DEF}\"}}}}\n\
         {{\"in\":{ns_in},\"str\":{{\"pre\":0,\"str\":\"NobleEvolveAuto\"}}}}\n\
         {{\"in\":{thm_in},\"str\":{{\"pre\":{ns_in},\"str\":\"code_ok\"}}}}\n"
    ));

    let mut next_ie = EVOLVE_BASE_MAX_IE.saturating_add(1);
    let mut byte_cache = [None; 256];
    let mut chunk_cache: BTreeMap<&[u8], u32> = BTreeMap::new();
    let chunks: Vec<&[u8]> = code.chunks(EVOLVE_CODE_CHUNK_BYTES).collect();
    let mut outer_tail = EVOLVE_IE_LIST_NIL_CHUNK;
    for chunk in chunks.into_iter().rev() {
        let chunk_ie = if let Some(&cached) = chunk_cache.get(chunk) {
            cached
        } else {
            let built = encode_flat_list_expr(&mut full, &mut next_ie, &mut byte_cache, chunk);
            chunk_cache.insert(chunk, built);
            built
        };
        let cons_chunk = next_ie;
        next_ie = next_ie.saturating_add(1);
        full.push_str(&format!(
            "{{\"ie\":{cons_chunk},\"app\":{{\"fn\":{EVOLVE_IE_LIST_CONS_CHUNK},\"arg\":{chunk_ie}}}}}\n"
        ));
        let cons_full = next_ie;
        next_ie = next_ie.saturating_add(1);
        full.push_str(&format!(
            "{{\"ie\":{cons_full},\"app\":{{\"fn\":{cons_chunk},\"arg\":{outer_tail}}}}}\n"
        ));
        outer_tail = cons_full;
    }

    let code_const_ie = next_ie;
    let thm_ty_ie = next_ie.saturating_add(1);
    let thm_val_ie = next_ie.saturating_add(2);
    full.push_str(&format!(
        "{{\"ie\":{code_const_ie},\"const\":{{\"name\":{code_in},\"us\":[]}}}}\n\
         {{\"ie\":{thm_ty_ie},\"app\":{{\"fn\":{EVOLVE_IE_PRED_CHUNKED},\
         \"arg\":{code_const_ie}}}}}\n\
         {{\"ie\":{thm_val_ie},\"app\":{{\"fn\":{EVOLVE_IE_PRED_CHUNKED_OK},\
         \"arg\":{code_const_ie}}}}}\n\
         {{\"def\":{{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":{code_in},\
         \"safety\":\"safe\",\"type\":{EVOLVE_IE_CHUNKED_U8_TY},\"value\":{outer_tail}}}}}\n\
         {{\"thm\":{{\"levelParams\":[],\"name\":{thm_in},\
         \"type\":{thm_ty_ie},\"value\":{thm_val_ie}}}}}\n"
    ));

    encode_delta_from_text_export(
        &full,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .map_err(|e| format!("E_EVOLVE_NLD1_ENCODE: {e}"))
}

fn evolve_code_bind_base_env() -> Result<&'static EvolveCodeBindBaseEnv, String> {
    static BASE: OnceLock<Result<EvolveCodeBindBaseEnv, String>> = OnceLock::new();
    match BASE.get_or_init(|| {
        let checkpoint = checkpoint_base_env(
            EVOLVE_BASE_NDJSON.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            8 * 1024 * 1024,
            &EVOLVE_KERNEL_LIMITS,
        )
        .map_err(|e| format!("E_EVOLVE_BASE_CHECKPOINT: {}", e.message))?;
        let empty_chunked = encode_chunked_code_binding_nld1(&checkpoint, &[])?;
        let chunked_meaning_pin = derive_delta_meaning_closure_blake3(
            &checkpoint,
            &empty_chunked,
            &evolve_expected_stmt(),
            EVOLVE_CODE_DEF,
            ByteListLayout::ChunkedListU8,
            EVOLVE_KERNEL_LIMITS,
        )
        .map_err(|e| format!("E_EVOLVE_MEANING_PIN: {}", e.message))?;
        Ok(EvolveCodeBindBaseEnv {
            checkpoint,
            chunked_meaning_pin,
        })
    }) {
        Ok(env) => Ok(env),
        Err(msg) => Err(msg.clone()),
    }
}

fn evolve_bytearray_ref_base_env() -> Result<&'static EvolveByteArrayRefBaseEnv, String> {
    static BREF_BASE: OnceLock<Result<EvolveByteArrayRefBaseEnv, String>> = OnceLock::new();
    match BREF_BASE.get_or_init(|| {
        let base_ndjson = export_real_lean435_evolve_bytearray_ref_base_ndjson()?;
        let checkpoint = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .name("noble-evolve-bref-cp".to_string())
                .stack_size(16 * 1024 * 1024)
                .spawn_scoped(scope, || {
                    checkpoint_base_env(
                        base_ndjson.as_bytes(),
                        BaseCheckpointRoots::AllDeclsInDag,
                        64 * 1024 * 1024,
                        &EVOLVE_BYTEARRAY_REF_KERNEL_LIMITS,
                    )
                })
                .map_err(|e| format!("E_EVOLVE_BYTEARRAY_REF_CHECKPOINT: spawn failed: {e}"))?
                .join()
                .map_err(|_| {
                    "E_EVOLVE_BYTEARRAY_REF_CHECKPOINT: 16 MiB checkpoint thread panicked"
                        .to_string()
                })?
                .map_err(|e| format!("E_EVOLVE_BYTEARRAY_REF_CHECKPOINT: {}", e.message))
        })?;
        let placeholder_bref =
            encode_bytearray_ref_delta_from_literals(&checkpoint, "0", &encode_hex(&[0x11u8; 32]))?;
        let bytearray_ref_meaning_pin = derive_delta_meaning_closure_blake3_reflective(
            &checkpoint,
            &placeholder_bref,
            &evolve_bytearray_ref_expected_stmt(),
            EVOLVE_BYTEARRAY_REF_CODE_DEF,
            ReflectiveCodeLayout::Blake3ByteArrayRef,
            EVOLVE_BYTEARRAY_REF_KERNEL_LIMITS,
        )
        .map_err(|e| format!("E_EVOLVE_BYTEARRAY_REF_MEANING_PIN: {}", e.message))?;
        Ok(EvolveByteArrayRefBaseEnv {
            checkpoint,
            bytearray_ref_meaning_pin,
        })
    }) {
        Ok(env) => Ok(env),
        Err(msg) => Err(msg.clone()),
    }
}

/// Access the cached in-process `BaseEnvCheckpoint` for Gate-17 `ChunkedListU8` definitions.
pub fn evolve_base_checkpoint() -> Result<&'static BaseEnvCheckpoint, String> {
    Ok(&evolve_code_bind_base_env()?.checkpoint)
}

/// Access the cached real Lean 4.35 `NobleByteArrayReflectSem` `BaseEnvCheckpoint` for O(1)
/// `ByteArrayRef` verification (`PINNED_LEAN435_STRING_DIGEST`).
pub fn evolve_bytearray_ref_base_checkpoint() -> Result<&'static BaseEnvCheckpoint, String> {
    Ok(&evolve_bytearray_ref_base_env()?.checkpoint)
}

/// Consumer-pinned `meaning_closure_blake3` for O(1) `ByteArrayRef` deltas.
pub fn evolve_bytearray_ref_meaning_pin() -> Result<[u8; 32], String> {
    Ok(evolve_bytearray_ref_base_env()?.bytearray_ref_meaning_pin)
}

/// Consumer-pinned `meaning_closure_blake3` for Gate-17 chunked code-binding deltas.
pub fn evolve_chunked_meaning_pin() -> Result<[u8; 32], String> {
    Ok(evolve_code_bind_base_env()?.chunked_meaning_pin)
}

/// Encode a canonical O(1) `ByteArrayRef` `NLD1` code-binding delta against the cached Lean 4.35 base env.
pub fn encode_evolve_bytearray_ref_nld1(code: &[u8]) -> Result<Vec<u8>, String> {
    let base = evolve_bytearray_ref_base_env()?;
    encode_bytearray_ref_code_binding_nld1(&base.checkpoint, code)
}

/// Encode a canonical Gate-17 chunked `NLD1` code-binding delta against the cached base env.
pub fn encode_evolve_chunked_code_binding_nld1(code: &[u8]) -> Result<Vec<u8>, String> {
    let base = evolve_code_bind_base_env()?;
    encode_chunked_code_binding_nld1(&base.checkpoint, code)
}

/// Verify an O(1) `ByteArrayRef` `NLD1` delta against `code` through `#![no_std]`
/// [`NoStdLeanKernel::verify_binary_delta_export_with_bytearray_ref`] in `< 500` CIC steps.
pub fn verify_nld1_bytearray_ref_o1(
    nld1_bytes: &[u8],
    code: &[u8],
) -> Result<ByteArrayRefVerifyReport, String> {
    let base = evolve_bytearray_ref_base_env()?;
    let mut pol = DeltaVerifyPolicy::default_nostd();
    pol.limits = EVOLVE_BYTEARRAY_REF_KERNEL_LIMITS;
    pol.target_root = Some(EVOLVE_BYTEARRAY_REF_TARGET_ROOT.to_string());
    pol.expected_statement = Some(evolve_bytearray_ref_expected_stmt());

    let kernel = NoStdLeanKernel::default();
    let t0 = Instant::now();
    let report = kernel
        .verify_binary_delta_export_with_bytearray_ref(
            &base.checkpoint,
            nld1_bytes,
            &pol,
            EVOLVE_BYTEARRAY_REF_CODE_DEF.to_string(),
            base.bytearray_ref_meaning_pin,
            code,
        )
        .map_err(|e| format!("E_EVOLVE_BYTEARRAY_REF_VERIFY: {}: {}", e.code, e.message))?;
    let verify_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
    if report.steps_used() >= BYTEARRAY_REF_MAX_CIC_STEPS {
        return Err(format!(
            "E_EVOLVE_BYTEARRAY_REF_BUDGET: CIC steps {} exceeded O(1) cap {}",
            report.steps_used(),
            BYTEARRAY_REF_MAX_CIC_STEPS
        ));
    }
    Ok(ByteArrayRefVerifyReport {
        code_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG,
        code_bytes: code.len(),
        nld1_bytes_len: nld1_bytes.len(),
        cic_steps: report.steps_used(),
        verify_us,
        code_blake3: encode_hex(blake3::hash(code).as_bytes()),
        nld1_blake3: encode_hex(blake3::hash(nld1_bytes).as_bytes()),
        meaning_closure_blake3: encode_hex(&base.bytearray_ref_meaning_pin),
    })
}

/// Encode and live-verify an O(1) `ByteArrayRef` `NLD1` delta for any binary up to 16 MiB.
pub fn verify_code_bytes_bytearray_ref_o1(
    code: &[u8],
) -> Result<(Vec<u8>, ByteArrayRefVerifyReport), String> {
    let nld1 = encode_evolve_bytearray_ref_nld1(code)?;
    let report = verify_nld1_bytearray_ref_o1(&nld1, code)?;
    Ok((nld1, report))
}

// ============================================================================
// Deterministic Differential & Boundary Vectors + Oracle Evaluation
// ============================================================================

#[derive(Clone, Copy, Debug)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self {
            state: seed ^ 0x9E37_79B9_7F4A_7C15,
        }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn fill_bytes(&mut self, buf: &mut [u8]) {
        for chunk in buf.chunks_mut(8) {
            let w = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&w[..chunk.len()]);
        }
    }
}

#[derive(Clone, Debug)]
struct EvolveDiffVector {
    buf0_init: Vec<u8>,
    buf1_init: Vec<u8>,
    op: i64,
    arg: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct EvolveOutcome {
    rc: i64,
    buf0_out: Vec<u8>,
    buf1_out: Vec<u8>,
}

struct KernelAbiSpec {
    buf0_len: usize,
    buf1_len: usize,
    buf1_writable: bool,
}

fn infer_kernel_abi_spec(prog: &StoreWorldSsaProgram) -> KernelAbiSpec {
    let pre = prog.entry_pre();
    let find_sz = |arg_idx: usize, default_sz: usize| -> usize {
        pre.writable_const
            .iter()
            .chain(pre.readable_const.iter())
            .find(|&&(idx, _)| idx == arg_idx)
            .map_or(default_sz, |&(_, sz)| {
                usize::try_from(sz).unwrap_or(default_sz).clamp(64, 4096)
            })
    };
    let buf0_len = find_sz(0, 256);
    let has_slice_1 = pre.readable_slices.iter().any(|&(idx, _, _)| idx == 1);
    let buf1_len = if has_slice_1 { 512 } else { find_sz(1, 256) };
    let buf1_writable = pre.writable_const.iter().any(|&(idx, _)| idx == 1)
        || pre.writable_tables.iter().any(|t| t.ptr_arg == 1);
    KernelAbiSpec {
        buf0_len,
        buf1_len,
        buf1_writable,
    }
}

fn eval_frozen_oracle(
    prog: &StoreWorldSsaProgram,
    abi: &KernelAbiSpec,
    vec: &EvolveDiffVector,
) -> Result<EvolveOutcome, String> {
    const BUF0_BASE: u64 = 0x1000_0000;
    const BUF1_BASE: u64 = 0x2000_0000;
    let reg1 = if abi.buf1_writable {
        FlatMemRegion::writable(BUF1_BASE, vec.buf1_init.clone())
    } else {
        FlatMemRegion::read_only(BUF1_BASE, vec.buf1_init.clone())
    };
    let mut regions = [
        FlatMemRegion::writable(BUF0_BASE, vec.buf0_init.clone()),
        reg1,
    ];
    let args = [
        BUF0_BASE,
        BUF1_BASE,
        u64::from_le_bytes(vec.op.to_le_bytes()),
        u64::from_le_bytes(vec.arg.to_le_bytes()),
    ];
    let rc_u64 =
        eval_store_world_ast_flat_regions(prog, &args, &mut regions, MAX_ORACLE_LOOP_ITERS)
            .map_err(|e| format!("E_EVOLVE_ORACLE_EVAL: {e}"))?;
    Ok(EvolveOutcome {
        rc: i64::from_le_bytes(rc_u64.to_le_bytes()),
        buf0_out: regions[0].bytes.clone(),
        buf1_out: regions[1].bytes.clone(),
    })
}

fn generate_evolve_diff_vectors(
    prog: &StoreWorldSsaProgram,
    abi: &KernelAbiSpec,
    count: usize,
) -> Vec<EvolveDiffVector> {
    let mut rng = SplitMix64::new(0x0045_564F_4C56_4531);
    let max_len = abi.buf0_len.min(abi.buf1_len).min(512);
    let edge_lens: [usize; 14] = [0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 33, 64, 128];
    let fn_name = prog.fn_name();
    let mut vectors = Vec::with_capacity(count);

    for idx in 0..count {
        let mut buf0 = vec![0u8; abi.buf0_len];
        let mut buf1 = vec![0u8; abi.buf1_len];
        rng.fill_bytes(&mut buf0);
        rng.fill_bytes(&mut buf1);

        let len_val = if idx < edge_lens.len() {
            edge_lens[idx].min(max_len) as i64
        } else {
            (rng.next_u64() % ((max_len as u64).saturating_add(1))) as i64
        };

        let (op, arg) = if fn_name.contains("adler32") {
            let init = if idx % 3 == 0 {
                1i64
            } else {
                (rng.next_u64() & 0xFFFF_FFFF) as i64
            };
            (init, len_val)
        } else if fn_name.contains("fnv1a") {
            (0x0000_0000_811C_9DC5i64, len_val)
        } else if fn_name.contains("blake3") {
            let blen = (rng.next_u64() % 65) as u32;
            if buf0.len() >= 44 {
                buf0[40..44].copy_from_slice(&blen.to_le_bytes());
            }
            let op_v = match idx % 4 {
                0 | 1 => 1i64,
                2 => 2i64,
                _ => 99i64,
            };
            (op_v, 0i64)
        } else if fn_name.contains("ct_verify") || fn_name.contains("ct_root_eq") {
            if idx % 2 == 0 && buf0.len() >= 64 {
                let half = if fn_name.contains("root") { 32 } else { 16 };
                let prefix = buf0[..half].to_vec();
                buf0[half..half * 2].copy_from_slice(&prefix);
            }
            (0i64, 0i64)
        } else if fn_name.contains("literal_find") {
            let nlen = 1u64 + (rng.next_u64() % 8);
            if buf0.len() >= 16 {
                buf0[0..8].copy_from_slice(&nlen.to_le_bytes());
                let hlen = (len_val as usize).min(abi.buf1_len);
                if hlen >= nlen as usize && idx % 2 == 0 {
                    let pos = (rng.next_u64() as usize) % (hlen - (nlen as usize) + 1);
                    let needle = buf0[8..8 + (nlen as usize)].to_vec();
                    buf1[pos..pos + (nlen as usize)].copy_from_slice(&needle);
                }
            }
            (if idx % 7 == 0 { 2 } else { 1 }, len_val)
        } else {
            let op_v = 1i64 + (idx % 4) as i64;
            (op_v, len_val)
        };

        vectors.push(EvolveDiffVector {
            buf0_init: buf0,
            buf1_init: buf1,
            op,
            arg,
        });
    }
    vectors
}

// ============================================================================
// Pure-Safe-Rust Hardware-W^X Static x86-64 ELF64 Runner & Timed Benchmark
// ============================================================================

fn align_up(v: usize, align: usize) -> usize {
    if align == 0 {
        return v;
    }
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v.saturating_add(align - rem)
    }
}

fn patch_rel32(stub: &mut [u8], disp_off: usize, target_off: usize) -> Result<(), String> {
    let next_rip = disp_off
        .checked_add(4)
        .ok_or_else(|| "E_EVOLVE_ELF: rel32 next_rip overflow".to_string())?;
    let diff = (target_off as isize) - (next_rip as isize);
    let disp = i32::try_from(diff)
        .map_err(|_| "E_EVOLVE_ELF: rel32 displacement exceeds i32".to_string())?;
    let dst = stub
        .get_mut(disp_off..next_rip)
        .ok_or_else(|| "E_EVOLVE_ELF: rel32 patch OOB".to_string())?;
    dst.copy_from_slice(&disp.to_le_bytes());
    Ok(())
}

fn write_elf64_header_and_phdrs(
    elf: &mut [u8],
    entry_vaddr: u64,
    phdrs: &[(u32, u32, u64, u64, u64, u64, u64)],
) {
    const EHDR_LEN: usize = 64;
    const PHENT_LEN: usize = 56;
    const ET_EXEC: u16 = 2;
    const EM_X86_64: u16 = 62;

    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
    elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&entry_vaddr.to_le_bytes());
    elf[32..40].copy_from_slice(&(EHDR_LEN as u64).to_le_bytes());
    elf[52..54].copy_from_slice(&(EHDR_LEN as u16).to_le_bytes());
    elf[54..56].copy_from_slice(&(PHENT_LEN as u16).to_le_bytes());
    elf[56..58].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());

    for (idx, &(p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align)) in
        phdrs.iter().enumerate()
    {
        let base = EHDR_LEN + idx * PHENT_LEN;
        elf[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
        elf[base + 4..base + 8].copy_from_slice(&p_flags.to_le_bytes());
        elf[base + 8..base + 16].copy_from_slice(&p_offset.to_le_bytes());
        elf[base + 16..base + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        elf[base + 24..base + 32].copy_from_slice(&p_vaddr.to_le_bytes());
        elf[base + 32..base + 40].copy_from_slice(&p_filesz.to_le_bytes());
        elf[base + 40..base + 48].copy_from_slice(&p_memsz.to_le_bytes());
        elf[base + 48..base + 56].copy_from_slice(&p_align.to_le_bytes());
    }
}

/// Builds a strict hardware-W^X static Linux x86-64 `ET_EXEC` ELF64 that executes `code` across
/// all `vectors` with 2 KiB `0xA5A5A5A5DEADBEEF` stack poisoning and 6-reg callee-saved checks.
fn build_evolve_diff_elf(
    code: &[u8],
    abi: &KernelAbiSpec,
    vectors: &[EvolveDiffVector],
) -> Result<Vec<u8>, String> {
    const VADDR_CODE: u64 = 0x0040_0000;
    const ENTRY_OFF: usize = 0x200;
    const PT_LOAD: u32 = 1;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;

    if code.is_empty() || vectors.is_empty() {
        return Err("E_EVOLVE_ELF: empty code or vector set".to_string());
    }

    let b0 = abi.buf0_len;
    let b1 = abi.buf1_len;
    let out_stride = b0
        .checked_add(b1)
        .and_then(|v| v.checked_add(16))
        .ok_or_else(|| "E_EVOLVE_ELF: out_stride overflow".to_string())?;
    let in_stride = b1
        .checked_add(16)
        .ok_or_else(|| "E_EVOLVE_ELF: in_stride overflow".to_string())?;
    let out_seg_len = vectors
        .len()
        .checked_mul(out_stride)
        .ok_or_else(|| "E_EVOLVE_ELF: out_seg_len overflow".to_string())?;
    let in_seg_len = vectors
        .len()
        .checked_mul(in_stride)
        .ok_or_else(|| "E_EVOLVE_ELF: in_seg_len overflow".to_string())?;

    let b0_i32 = i32::try_from(b0).map_err(|_| "E_EVOLVE_ELF: b0 exceeds i32".to_string())?;
    let b0_plus_b1_i32 = i32::try_from(b0.saturating_add(b1))
        .map_err(|_| "E_EVOLVE_ELF: b0+b1 exceeds i32".to_string())?;
    let b0_plus_b1_8_i32 = i32::try_from(b0.saturating_add(b1).saturating_add(8))
        .map_err(|_| "E_EVOLVE_ELF: b0+b1+8 exceeds i32".to_string())?;
    let b1_i32 = i32::try_from(b1).map_err(|_| "E_EVOLVE_ELF: b1 exceeds i32".to_string())?;
    let b1_plus8_i32 = i32::try_from(b1.saturating_add(8))
        .map_err(|_| "E_EVOLVE_ELF: b1+8 exceeds i32".to_string())?;
    let out_stride_i32 = i32::try_from(out_stride)
        .map_err(|_| "E_EVOLVE_ELF: out_stride exceeds i32".to_string())?;
    let in_stride_i32 =
        i32::try_from(in_stride).map_err(|_| "E_EVOLVE_ELF: in_stride exceeds i32".to_string())?;

    let mut stub: Vec<u8> = Vec::with_capacity(640);
    // and rsp, -16 ; sub rsp, 32
    stub.extend_from_slice(&[0x48, 0x83, 0xE4, 0xF0]);
    stub.extend_from_slice(&[0x48, 0x83, 0xEC, 0x20]);

    // mov rax, N ; mov [rsp+0], rax
    stub.extend_from_slice(&[0x48, 0xB8]);
    stub.extend_from_slice(&(vectors.len() as u64).to_le_bytes());
    stub.extend_from_slice(&[0x48, 0x89, 0x04, 0x24]);

    // mov rax, VADDR_OUT ; mov [rsp+8], rax
    stub.extend_from_slice(&[0x48, 0xB8]);
    let vaddr_out_imm1_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x48, 0x89, 0x44, 0x24, 0x08]);

    // mov rax, VADDR_IN ; mov [rsp+16], rax
    stub.extend_from_slice(&[0x48, 0xB8]);
    let vaddr_in_imm_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x48, 0x89, 0x44, 0x24, 0x10]);

    // .loop:
    let loop_off = stub.len();
    stub.extend_from_slice(&[0x48, 0x8B, 0x04, 0x24]); // mov rax, [rsp+0]
    stub.extend_from_slice(&[0x48, 0x85, 0xC0]); // test rax, rax
    stub.extend_from_slice(&[0x0F, 0x84]); // jz .done
    let jz_done_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // Poison 2 KiB below RSP with 0xA5A5A5A5DEADBEEF before every call!
    stub.extend_from_slice(&[0x48, 0xB8]); // movabs rax, 0xA5A5A5A5DEADBEEF
    stub.extend_from_slice(&0xA5A5_A5A5_DEAD_BEEFu64.to_le_bytes());
    stub.extend_from_slice(&[0x4C, 0x8D, 0x9C, 0x24]); // lea r11, [rsp - 2048]
    stub.extend_from_slice(&(-2048i32).to_le_bytes());
    stub.extend_from_slice(&[0xB9, 0x00, 0x01, 0x00, 0x00]); // mov ecx, 256
    let poison_loop_off = stub.len();
    stub.extend_from_slice(&[0x49, 0x89, 0x03]); // mov [r11], rax
    stub.extend_from_slice(&[0x49, 0x83, 0xC3, 0x08]); // add r11, 8
    stub.extend_from_slice(&[0x48, 0xFF, 0xC9]); // dec rcx
    stub.extend_from_slice(&[0x0F, 0x85]); // jnz .poison
    let jnz_poison_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // rdi = [rsp+8] (buf0), rsi = buf1 (either writable in OUT+b0 or read-only in IN),
    // rdx = [IN+b1] (op), rcx = [IN+b1+8] (arg)
    stub.extend_from_slice(&[0x48, 0x8B, 0x7C, 0x24, 0x08]); // mov rdi, [rsp+8]
    stub.extend_from_slice(&[0x4C, 0x8B, 0x44, 0x24, 0x10]); // mov r8, [rsp+16] (in_ptr)
    if abi.buf1_writable {
        // rsi = rdi + b0 (writable buf1 inside OUT record)
        stub.extend_from_slice(&[0x48, 0x8D, 0xB7]); // lea rsi, [rdi + b0]
        stub.extend_from_slice(&b0_i32.to_le_bytes());
    } else {
        // rsi = r8 (hardware PF_R read-only buf1 inside IN segment!)
        stub.extend_from_slice(&[0x4C, 0x89, 0xC6]); // mov rsi, r8
    }
    stub.extend_from_slice(&[0x49, 0x8B, 0x90]); // mov rdx, [r8 + b1]
    stub.extend_from_slice(&b1_i32.to_le_bytes());
    stub.extend_from_slice(&[0x49, 0x8B, 0x88]); // mov rcx, [r8 + b1 + 8]
    stub.extend_from_slice(&b1_plus8_i32.to_le_bytes());

    // Poison all 6 System V AMD64 callee-saved registers.
    let sentinels: [([u8; 2], u64); 6] = [
        ([0x48, 0xBB], SENTINEL_RBX),
        ([0x48, 0xBD], SENTINEL_RBP),
        ([0x49, 0xBC], SENTINEL_R12),
        ([0x49, 0xBD], SENTINEL_R13),
        ([0x49, 0xBE], SENTINEL_R14),
        ([0x49, 0xBF], SENTINEL_R15),
    ];
    for (op, val) in sentinels {
        stub.extend_from_slice(&op);
        stub.extend_from_slice(&val.to_le_bytes());
    }

    // call rel32 <kernel>
    stub.push(0xE8);
    let call_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // Store rc at [out_ptr + b0 + b1]
    stub.extend_from_slice(&[0x4C, 0x8B, 0x44, 0x24, 0x08]); // mov r8, [rsp+8]
    stub.extend_from_slice(&[0x49, 0x89, 0x80]); // mov [r8 + b0 + b1], rax
    stub.extend_from_slice(&b0_plus_b1_i32.to_le_bytes());

    // Verify all 6 callee-saved regs into r9 (0 iff preserved)
    stub.extend_from_slice(&[0x4D, 0x31, 0xC9]); // xor r9, r9
    let verify_regs: [(u64, [u8; 3], [u8; 3]); 6] = [
        (SENTINEL_RBX, [0x4C, 0x31, 0xD3], [0x49, 0x09, 0xD9]),
        (SENTINEL_RBP, [0x4C, 0x31, 0xD5], [0x49, 0x09, 0xE9]),
        (SENTINEL_R12, [0x4D, 0x31, 0xD4], [0x4D, 0x09, 0xE1]),
        (SENTINEL_R13, [0x4D, 0x31, 0xD5], [0x4D, 0x09, 0xE9]),
        (SENTINEL_R14, [0x4D, 0x31, 0xD6], [0x4D, 0x09, 0xF1]),
        (SENTINEL_R15, [0x4D, 0x31, 0xD7], [0x4D, 0x09, 0xF9]),
    ];
    for (val, xor_op, or_op) in verify_regs {
        stub.extend_from_slice(&[0x49, 0xBA]); // mov r10, imm64
        stub.extend_from_slice(&val.to_le_bytes());
        stub.extend_from_slice(&xor_op);
        stub.extend_from_slice(&or_op);
    }
    stub.extend_from_slice(&[0x4D, 0x89, 0x88]); // mov [r8 + b0 + b1 + 8], r9
    stub.extend_from_slice(&b0_plus_b1_8_i32.to_le_bytes());

    // Advance pointers and loop
    stub.extend_from_slice(&[0x49, 0x81, 0xC0]);
    stub.extend_from_slice(&out_stride_i32.to_le_bytes());
    stub.extend_from_slice(&[0x4C, 0x89, 0x44, 0x24, 0x08]);
    stub.extend_from_slice(&[0x4C, 0x8B, 0x44, 0x24, 0x10]);
    stub.extend_from_slice(&[0x49, 0x81, 0xC0]);
    stub.extend_from_slice(&in_stride_i32.to_le_bytes());
    stub.extend_from_slice(&[0x4C, 0x89, 0x44, 0x24, 0x10]);
    stub.extend_from_slice(&[0x48, 0xFF, 0x0C, 0x24]);
    stub.push(0xE9);
    let jmp_loop_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // .done: write OUT segment to stdout
    let done_off = stub.len();
    stub.extend_from_slice(&[0x49, 0xBC]); // mov r12, VADDR_OUT
    let vaddr_out_imm2_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x49, 0xBD]); // mov r13, out_seg_len
    stub.extend_from_slice(&(out_seg_len as u64).to_le_bytes());

    let write_loop_off = stub.len();
    stub.extend_from_slice(&[0x4D, 0x85, 0xED]); // test r13, r13
    stub.extend_from_slice(&[0x0F, 0x84]); // jz .exit_ok
    let jz_exit_ok_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);
    stub.extend_from_slice(&[0xB8, 0x01, 0x00, 0x00, 0x00]); // SYS_write
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]); // stdout
    stub.extend_from_slice(&[0x4C, 0x89, 0xE6]); // mov rsi, r12
    stub.extend_from_slice(&[0x4C, 0x89, 0xEA]); // mov rdx, r13
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall
    stub.extend_from_slice(&[0x48, 0x85, 0xC0]);
    stub.extend_from_slice(&[0x0F, 0x8E]);
    let jle_exit_err_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);
    stub.extend_from_slice(&[0x49, 0x01, 0xC4]);
    stub.extend_from_slice(&[0x49, 0x29, 0xC5]);
    stub.push(0xE9);
    let jmp_write_loop_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    let exit_ok_off = stub.len();
    stub.extend_from_slice(&[0xB8, 0xE7, 0x00, 0x00, 0x00, 0x31, 0xFF, 0x0F, 0x05]);
    let exit_err_off = stub.len();
    stub.extend_from_slice(&[
        0xB8, 0xE7, 0x00, 0x00, 0x00, 0xBF, 0x01, 0x00, 0x00, 0x00, 0x0F, 0x05, 0x0F, 0x0B,
    ]);

    let kernel_stub_rel = align_up(stub.len(), 16);
    stub.resize(kernel_stub_rel, 0x90);

    patch_rel32(&mut stub, jz_done_disp_off, done_off)?;
    patch_rel32(&mut stub, jnz_poison_disp_off, poison_loop_off)?;
    patch_rel32(&mut stub, call_disp_off, kernel_stub_rel)?;
    patch_rel32(&mut stub, jmp_loop_disp_off, loop_off)?;
    patch_rel32(&mut stub, jz_exit_ok_disp_off, exit_ok_off)?;
    patch_rel32(&mut stub, jle_exit_err_disp_off, exit_err_off)?;
    patch_rel32(&mut stub, jmp_write_loop_disp_off, write_loop_off)?;

    let kernel_off = ENTRY_OFF.saturating_add(kernel_stub_rel);
    let code_seg_len = kernel_off.saturating_add(code.len());
    let out_file_off = align_up(code_seg_len, 4096);
    let in_file_off = align_up(out_file_off.saturating_add(out_seg_len), 4096);
    let total_file_len = in_file_off.saturating_add(in_seg_len);

    let vaddr_out = VADDR_CODE.saturating_add(align_up(code_seg_len, 0x10000) as u64 + 0x10000);
    let vaddr_in = vaddr_out.saturating_add(align_up(out_seg_len, 0x10000) as u64 + 0x10000);

    stub[vaddr_out_imm1_off..vaddr_out_imm1_off + 8].copy_from_slice(&vaddr_out.to_le_bytes());
    stub[vaddr_out_imm2_off..vaddr_out_imm2_off + 8].copy_from_slice(&vaddr_out.to_le_bytes());
    stub[vaddr_in_imm_off..vaddr_in_imm_off + 8].copy_from_slice(&vaddr_in.to_le_bytes());

    let mut elf = vec![0u8; total_file_len];
    write_elf64_header_and_phdrs(
        &mut elf,
        VADDR_CODE + ENTRY_OFF as u64,
        &[
            (
                PT_LOAD,
                PF_R | PF_X,
                0,
                VADDR_CODE,
                code_seg_len as u64,
                code_seg_len as u64,
                0x1000,
            ),
            (
                PT_LOAD,
                PF_R | PF_W,
                out_file_off as u64,
                vaddr_out,
                out_seg_len as u64,
                out_seg_len as u64,
                0x1000,
            ),
            (
                PT_LOAD,
                PF_R,
                in_file_off as u64,
                vaddr_in,
                in_seg_len as u64,
                in_seg_len as u64,
                0x1000,
            ),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        ],
    );
    elf[ENTRY_OFF..ENTRY_OFF + stub.len()].copy_from_slice(&stub);
    elf[kernel_off..kernel_off + code.len()].copy_from_slice(code);

    for (idx, vec) in vectors.iter().enumerate() {
        let out_base = out_file_off + idx * out_stride;
        elf[out_base..out_base + b0].copy_from_slice(&vec.buf0_init[..b0]);
        elf[out_base + b0..out_base + b0 + b1].copy_from_slice(&vec.buf1_init[..b1]);

        let in_base = in_file_off + idx * in_stride;
        elf[in_base..in_base + b1].copy_from_slice(&vec.buf1_init[..b1]);
        elf[in_base + b1..in_base + b1 + 8].copy_from_slice(&vec.op.to_le_bytes());
        elf[in_base + b1 + 8..in_base + b1 + 16].copy_from_slice(&vec.arg.to_le_bytes());
    }
    Ok(elf)
}

/// Evaluate `code` on live x86-64 hardware against `oracle` over `vectors`.
/// Fails closed with exact error code [`E_EVOLVE_CANDIDATE_UNSOUND`] on ANY divergence,
/// trap/SIGSEGV, or callee-saved register clobber.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn evaluate_candidate_soundness_on_silicon(
    run_dir: &Path,
    candidate_label: &str,
    code: &[u8],
    prog: &StoreWorldSsaProgram,
    vectors_count: usize,
) -> Result<(usize, usize), String> {
    let abi = infer_kernel_abi_spec(prog);
    let vectors = generate_evolve_diff_vectors(prog, &abi, vectors_count.max(16));
    let mut oracle = Vec::with_capacity(vectors.len());
    for v in &vectors {
        oracle.push(eval_frozen_oracle(prog, &abi, v)?);
    }
    evaluate_candidate_against_oracle(run_dir, candidate_label, code, &abi, &vectors, &oracle)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub fn evaluate_candidate_soundness_on_silicon(
    _run_dir: &Path,
    _candidate_label: &str,
    _code: &[u8],
    _prog: &StoreWorldSsaProgram,
    _vectors_count: usize,
) -> Result<(usize, usize), String> {
    Err(format!(
        "{E_EVOLVE_CANDIDATE_UNSOUND}: live x86-64 silicon verification requires Linux x86_64"
    ))
}

fn build_vector_inputs_feedback(vec: &EvolveDiffVector) -> Vec<(String, i64)> {
    let read_head_i64 = |buf: &[u8]| -> i64 {
        let mut raw = [0u8; 8];
        let n = buf.len().min(8);
        raw[..n].copy_from_slice(&buf[..n]);
        i64::from_le_bytes(raw)
    };
    vec![
        ("op".to_string(), vec.op),
        ("arg".to_string(), vec.arg),
        ("buf0_len".to_string(), vec.buf0_init.len() as i64),
        ("buf1_len".to_string(), vec.buf1_init.len() as i64),
        ("buf0_head_i64".to_string(), read_head_i64(&vec.buf0_init)),
        ("buf1_head_i64".to_string(), read_head_i64(&vec.buf1_init)),
    ]
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn evaluate_candidate_against_oracle_detailed(
    run_dir: &Path,
    candidate_label: &str,
    code: &[u8],
    abi: &KernelAbiSpec,
    vectors: &[EvolveDiffVector],
    oracle: &[EvolveOutcome],
) -> Result<(usize, usize), (String, CounterexampleFeedback)> {
    let make_cex = |idx: usize,
                    reason: String,
                    obs_rc: Option<i64>,
                    exp_rc: Option<i64>|
     -> CounterexampleFeedback {
        let inputs = vectors
            .get(idx)
            .map(build_vector_inputs_feedback)
            .unwrap_or_default();
        CounterexampleFeedback {
            vector_index: idx,
            reason,
            observed_rc: obs_rc,
            expected_rc: exp_rc,
            inputs,
            z3_triage_summary: None,
        }
    };

    let elf_bytes = build_evolve_diff_elf(code, abi, vectors).map_err(|e| {
        let cex = make_cex(0, e.clone(), None, oracle.first().map(|o| o.rc));
        (e, cex)
    })?;
    let elf_path = write_ephemeral_exec_elf_tagged(
        run_dir,
        ".evolve-diff",
        &elf_bytes,
        "E_EVOLVE_SYMLINK",
        "E_EVOLVE_IO",
    )
    .map_err(|(c, m)| {
        let msg = format!("{c}: {m}");
        let cex = make_cex(0, msg.clone(), None, oracle.first().map(|o| o.rc));
        (msg, cex)
    })?;
    let out_res = Command::new(&elf_path).output();
    let _ = fs::remove_file(&elf_path);
    let output = out_res.map_err(|e| {
        let msg = format!("{E_EVOLVE_CANDIDATE_UNSOUND}: spawn failed: {e}");
        let cex = make_cex(0, msg.clone(), None, oracle.first().map(|o| o.rc));
        (msg, cex)
    })?;
    if !output.status.success() {
        let msg = format!(
            "{E_EVOLVE_CANDIDATE_UNSOUND}: candidate `{candidate_label}` trapped/failed on live silicon ({})",
            output.status
        );
        let cex = make_cex(0, msg.clone(), None, oracle.first().map(|o| o.rc));
        return Err((msg, cex));
    }

    let b0 = abi.buf0_len;
    let b1 = abi.buf1_len;
    let out_stride = b0.saturating_add(b1).saturating_add(16);
    if output.stdout.len() != vectors.len().saturating_mul(out_stride) {
        let msg = format!(
            "{E_EVOLVE_CANDIDATE_UNSOUND}: candidate `{candidate_label}` returned truncated output ({} B)",
            output.stdout.len()
        );
        let cex = make_cex(0, msg.clone(), None, oracle.first().map(|o| o.rc));
        return Err((msg, cex));
    }

    let mut passed = 0usize;
    for (idx, exp) in oracle.iter().enumerate() {
        let base = idx * out_stride;
        let obs_b0 = &output.stdout[base..base + b0];
        let obs_b1 = &output.stdout[base + b0..base + b0 + b1];
        let mut rc_arr = [0u8; 8];
        rc_arr.copy_from_slice(&output.stdout[base + b0 + b1..base + b0 + b1 + 8]);
        let mut clob_arr = [0u8; 8];
        clob_arr.copy_from_slice(&output.stdout[base + b0 + b1 + 8..base + b0 + b1 + 16]);
        let clob = u64::from_le_bytes(clob_arr);
        if clob != 0 {
            let msg = format!(
                "{E_EVOLVE_CANDIDATE_UNSOUND}: candidate `{candidate_label}` clobbered callee-saved regs (mask=0x{clob:x}) on vector {idx}"
            );
            let cex = make_cex(idx, msg.clone(), None, Some(exp.rc));
            return Err((msg, cex));
        }
        let obs_rc = i64::from_le_bytes(rc_arr);
        if obs_rc != exp.rc
            || obs_b0 != exp.buf0_out.as_slice()
            || obs_b1 != exp.buf1_out.as_slice()
        {
            let msg = format!(
                "{E_EVOLVE_CANDIDATE_UNSOUND}: candidate `{candidate_label}` diverged from \
                 frozen spec oracle on vector {idx} (observed_rc={obs_rc}, expected_rc={})",
                exp.rc
            );
            let cex = make_cex(idx, msg.clone(), Some(obs_rc), Some(exp.rc));
            return Err((msg, cex));
        }
        passed = passed.saturating_add(1);
    }
    Ok((vectors.len(), passed))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn evaluate_candidate_against_oracle(
    run_dir: &Path,
    candidate_label: &str,
    code: &[u8],
    abi: &KernelAbiSpec,
    vectors: &[EvolveDiffVector],
    oracle: &[EvolveOutcome],
) -> Result<(usize, usize), String> {
    evaluate_candidate_against_oracle_detailed(run_dir, candidate_label, code, abi, vectors, oracle)
        .map_err(|(msg, _)| msg)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn evaluate_candidate_against_oracle_detailed(
    _run_dir: &Path,
    candidate_label: &str,
    _code: &[u8],
    _abi: &KernelAbiSpec,
    vectors: &[EvolveDiffVector],
    oracle: &[EvolveOutcome],
) -> Result<(usize, usize), (String, CounterexampleFeedback)> {
    let msg = format!(
        "{E_EVOLVE_CANDIDATE_UNSOUND}: candidate `{candidate_label}` requires Linux x86_64 silicon"
    );
    let inputs = vectors
        .first()
        .map(build_vector_inputs_feedback)
        .unwrap_or_default();
    let cex = CounterexampleFeedback {
        vector_index: 0,
        reason: msg.clone(),
        observed_rc: None,
        expected_rc: oracle.first().map(|o| o.rc),
        inputs,
        z3_triage_summary: None,
    };
    Err((msg, cex))
}

/// Build a pure-safe-Rust hardware-W^X static Linux x86-64 ELF64 that times `bench_iters`
/// invocations of `code` using `SYS_clock_gettime(CLOCK_MONOTONIC=1)` inside the process
/// (zero per-call spawn overhead, real AMD Zen 5 `ns/call`).
fn build_evolve_timed_bench_elf(
    code: &[u8],
    abi: &KernelAbiSpec,
    vec: &EvolveDiffVector,
    bench_iters: u64,
) -> Result<Vec<u8>, String> {
    const VADDR_CODE: u64 = 0x0040_0000;
    const ENTRY_OFF: usize = 0x200;
    const PT_LOAD: u32 = 1;
    const PT_GNU_STACK: u32 = 0x6474_e551;
    const PF_X: u32 = 1;
    const PF_W: u32 = 2;
    const PF_R: u32 = 4;

    let b0 = abi.buf0_len;
    let b1 = abi.buf1_len;
    // DATA layout: [buf0: b0 B] [buf1: b1 B] [t0: 16 B] [t1: 16 B] [sink: 8 B]
    let t0_off = align_up(b0.saturating_add(b1), 8);
    let t1_off = t0_off.saturating_add(16);
    let sink_off = t1_off.saturating_add(16);
    let data_seg_len = sink_off.saturating_add(8);

    let mut stub: Vec<u8> = Vec::with_capacity(512);
    // Align stack and reserve 48 B scratch
    stub.extend_from_slice(&[0x48, 0x83, 0xE4, 0xF0]); // and rsp, -16
    stub.extend_from_slice(&[0x48, 0x83, 0xEC, 0x30]); // sub rsp, 48

    // r12 = VADDR_DATA (buf0), r13 = VADDR_DATA + b0 (buf1), r14 = op, r15 = arg
    stub.extend_from_slice(&[0x49, 0xBC]); // mov r12, VADDR_DATA
    let vaddr_data_imm1_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x49, 0xBD]); // mov r13, VADDR_DATA + b0
    let vaddr_buf1_imm_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x49, 0xBE]); // mov r14, op
    stub.extend_from_slice(&vec.op.to_le_bytes());
    stub.extend_from_slice(&[0x49, 0xBF]); // mov r15, arg
    stub.extend_from_slice(&vec.arg.to_le_bytes());

    // Warmup loop: 64 iterations
    stub.extend_from_slice(&[0x48, 0xC7, 0xC3, 0x40, 0x00, 0x00, 0x00]); // mov rbx, 64
    let warm_loop_off = stub.len();
    stub.extend_from_slice(&[0x4C, 0x89, 0xE7]); // mov rdi, r12
    stub.extend_from_slice(&[0x4C, 0x89, 0xEE]); // mov rsi, r13
    stub.extend_from_slice(&[0x4C, 0x89, 0xF2]); // mov rdx, r14
    stub.extend_from_slice(&[0x4C, 0x89, 0xF9]); // mov rcx, r15
    stub.push(0xE8); // call kernel
    let call_warm_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);
    stub.extend_from_slice(&[0x48, 0xFF, 0xCB]); // dec rbx
    stub.extend_from_slice(&[0x0F, 0x85]); // jnz warm_loop
    let jnz_warm_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // SYS_clock_gettime(CLOCK_MONOTONIC=1, VADDR_DATA + t0_off)
    stub.extend_from_slice(&[0xB8, 0xE4, 0x00, 0x00, 0x00]); // mov eax, 228
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1
    stub.extend_from_slice(&[0x48, 0xBE]); // mov rsi, VADDR_DATA + t0_off
    let vaddr_t0_imm_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall

    // Timed loop: rbx = bench_iters, rbp = sink accumulator
    stub.extend_from_slice(&[0x48, 0xBB]); // movabs rbx, bench_iters
    stub.extend_from_slice(&bench_iters.to_le_bytes());
    stub.extend_from_slice(&[0x31, 0xED]); // xor ebp, ebp
    let bench_loop_off = stub.len();
    stub.extend_from_slice(&[0x4C, 0x89, 0xE7]); // mov rdi, r12
    stub.extend_from_slice(&[0x4C, 0x89, 0xEE]); // mov rsi, r13
    stub.extend_from_slice(&[0x4C, 0x89, 0xF2]); // mov rdx, r14
    stub.extend_from_slice(&[0x4C, 0x89, 0xF9]); // mov rcx, r15
    stub.push(0xE8); // call kernel
    let call_bench_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);
    stub.extend_from_slice(&[0x48, 0x31, 0xC5]); // xor rbp, rax
    stub.extend_from_slice(&[0x48, 0xFF, 0xCB]); // dec rbx
    stub.extend_from_slice(&[0x0F, 0x85]); // jnz bench_loop
    let jnz_bench_disp_off = stub.len();
    stub.extend_from_slice(&[0u8; 4]);

    // SYS_clock_gettime(CLOCK_MONOTONIC=1, VADDR_DATA + t1_off)
    stub.extend_from_slice(&[0xB8, 0xE4, 0x00, 0x00, 0x00]); // mov eax, 228
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]); // mov edi, 1
    stub.extend_from_slice(&[0x48, 0xBE]); // mov rsi, VADDR_DATA + t1_off
    let vaddr_t1_imm_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x0F, 0x05]); // syscall

    // Store sink at VADDR_DATA + sink_off
    stub.extend_from_slice(&[0x48, 0xB8]); // mov rax, VADDR_DATA + sink_off
    let vaddr_sink_imm_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0x48, 0x89, 0x28]); // mov [rax], rbp

    // SYS_write(1, VADDR_DATA + t0_off, 40) -> writes [t0 (16B), t1 (16B), sink (8B)]
    stub.extend_from_slice(&[0xB8, 0x01, 0x00, 0x00, 0x00]);
    stub.extend_from_slice(&[0xBF, 0x01, 0x00, 0x00, 0x00]);
    stub.extend_from_slice(&[0x48, 0xBE]);
    let vaddr_t0_write_imm_off = stub.len();
    stub.extend_from_slice(&0u64.to_le_bytes());
    stub.extend_from_slice(&[0xBA, 0x28, 0x00, 0x00, 0x00]); // mov edx, 40
    stub.extend_from_slice(&[0x0F, 0x05]);

    // SYS_exit_group(0)
    stub.extend_from_slice(&[0xB8, 0xE7, 0x00, 0x00, 0x00, 0x31, 0xFF, 0x0F, 0x05]);

    let kernel_stub_rel = align_up(stub.len(), 16);
    stub.resize(kernel_stub_rel, 0x90);

    patch_rel32(&mut stub, call_warm_disp_off, kernel_stub_rel)?;
    patch_rel32(&mut stub, jnz_warm_disp_off, warm_loop_off)?;
    patch_rel32(&mut stub, call_bench_disp_off, kernel_stub_rel)?;
    patch_rel32(&mut stub, jnz_bench_disp_off, bench_loop_off)?;

    let kernel_off = ENTRY_OFF.saturating_add(kernel_stub_rel);
    let code_seg_len = kernel_off.saturating_add(code.len());
    let data_file_off = align_up(code_seg_len, 4096);
    let total_file_len = data_file_off.saturating_add(data_seg_len);
    let vaddr_data = VADDR_CODE.saturating_add(align_up(code_seg_len, 0x10000) as u64 + 0x10000);

    stub[vaddr_data_imm1_off..vaddr_data_imm1_off + 8].copy_from_slice(&vaddr_data.to_le_bytes());
    stub[vaddr_buf1_imm_off..vaddr_buf1_imm_off + 8]
        .copy_from_slice(&(vaddr_data + b0 as u64).to_le_bytes());
    stub[vaddr_t0_imm_off..vaddr_t0_imm_off + 8]
        .copy_from_slice(&(vaddr_data + t0_off as u64).to_le_bytes());
    stub[vaddr_t1_imm_off..vaddr_t1_imm_off + 8]
        .copy_from_slice(&(vaddr_data + t1_off as u64).to_le_bytes());
    stub[vaddr_sink_imm_off..vaddr_sink_imm_off + 8]
        .copy_from_slice(&(vaddr_data + sink_off as u64).to_le_bytes());
    stub[vaddr_t0_write_imm_off..vaddr_t0_write_imm_off + 8]
        .copy_from_slice(&(vaddr_data + t0_off as u64).to_le_bytes());

    let mut elf = vec![0u8; total_file_len];
    write_elf64_header_and_phdrs(
        &mut elf,
        VADDR_CODE + ENTRY_OFF as u64,
        &[
            (
                PT_LOAD,
                PF_R | PF_X,
                0,
                VADDR_CODE,
                code_seg_len as u64,
                code_seg_len as u64,
                0x1000,
            ),
            (
                PT_LOAD,
                PF_R | PF_W,
                data_file_off as u64,
                vaddr_data,
                data_seg_len as u64,
                data_seg_len as u64,
                0x1000,
            ),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        ],
    );
    elf[ENTRY_OFF..ENTRY_OFF + stub.len()].copy_from_slice(&stub);
    elf[kernel_off..kernel_off + code.len()].copy_from_slice(code);
    elf[data_file_off..data_file_off + b0].copy_from_slice(&vec.buf0_init[..b0]);
    elf[data_file_off + b0..data_file_off + b0 + b1].copy_from_slice(&vec.buf1_init[..b1]);
    Ok(elf)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn measure_candidate_ns_per_call(
    run_dir: &Path,
    code: &[u8],
    abi: &KernelAbiSpec,
    bench_vec: &EvolveDiffVector,
    bench_iters: u64,
) -> Result<f64, String> {
    let elf_bytes = build_evolve_timed_bench_elf(code, abi, bench_vec, bench_iters.max(1))?;
    let elf_path = write_ephemeral_exec_elf_tagged(
        run_dir,
        ".evolve-bench",
        &elf_bytes,
        "E_EVOLVE_SYMLINK",
        "E_EVOLVE_IO",
    )
    .map_err(|(c, m)| format!("{c}: {m}"))?;

    // Take median of 3 live hardware samples for clean Zen 5 latency telemetry.
    let mut samples = [0.0f64; 3];
    for sample in &mut samples {
        let out = Command::new(&elf_path)
            .output()
            .map_err(|e| format!("E_EVOLVE_BENCH_EXEC: {e}"))?;
        if !out.status.success() || out.stdout.len() != 40 {
            let _ = fs::remove_file(&elf_path);
            return Err(format!(
                "E_EVOLVE_BENCH_EXEC: timed ELF failed (status={}, stdout_len={})",
                out.status,
                out.stdout.len()
            ));
        }
        let read_i64 = |off: usize| -> i64 {
            let mut b = [0u8; 8];
            b.copy_from_slice(&out.stdout[off..off + 8]);
            i64::from_le_bytes(b)
        };
        let t0_ns = (read_i64(0) as i128) * 1_000_000_000 + (read_i64(8) as i128);
        let t1_ns = (read_i64(16) as i128) * 1_000_000_000 + (read_i64(24) as i128);
        let elapsed_ns = (t1_ns - t0_ns).max(1) as f64;
        *sample = elapsed_ns / (bench_iters.max(1) as f64);
    }
    let _ = fs::remove_file(&elf_path);
    samples.sort_by(|a, b| a.total_cmp(b));
    Ok(samples[1])
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn measure_candidate_ns_per_call(
    _run_dir: &Path,
    _code: &[u8],
    _abi: &KernelAbiSpec,
    _bench_vec: &EvolveDiffVector,
    _bench_iters: u64,
) -> Result<f64, String> {
    Ok(0.0)
}

/// Optional informational Clang `-O3` comparison when `clang` is found on `PATH` (or `NOBLE_CLANG`).
/// Never hardcodes `/nix/store/` paths and never gates soundness or admission.
fn try_optional_clang_o3_comparison(
    run_dir: &Path,
    fn_name: &str,
    bench_len: usize,
    bench_iters: u64,
) -> Option<f64> {
    let clang_bin = find_clang_on_path()?;
    let c_body = if fn_name.contains("adler32") {
        r#"
__attribute__((noinline))
static uint64_t ref_kernel(uint8_t *buf0, const uint8_t *buf1, uint64_t op, uint64_t len) {
    (void)buf0;
    uint32_t s1 = (uint32_t)(op & 0xFFFFU) % 65521U;
    uint32_t s2 = (uint32_t)((op >> 16) & 0xFFFFU) % 65521U;
    for (uint64_t i = 0; i < len; i++) {
        s1 = (s1 + buf1[i]) % 65521U;
        s2 = (s2 + s1) % 65521U;
    }
    return ((uint64_t)s2 << 16) | (uint64_t)s1;
}
"#
    } else if fn_name.contains("fnv1a") {
        r#"
__attribute__((noinline))
static uint64_t ref_kernel(uint8_t *buf0, const uint8_t *buf1, uint64_t op, uint64_t len) {
    (void)buf0;
    uint64_t h = op;
    for (uint64_t i = 0; i < len; i++) {
        h ^= (uint64_t)buf1[i];
        h *= 0x100000001b3ULL;
    }
    return h;
}
"#
    } else if fn_name.contains("ct_verify") {
        r#"
__attribute__((noinline))
static uint64_t ref_kernel(uint8_t *buf0, const uint8_t *buf1, uint64_t op, uint64_t len) {
    (void)buf1; (void)op; (void)len;
    uint64_t d = 0;
    for (int i = 0; i < 16; i++) d |= (uint64_t)(buf0[i] ^ buf0[16 + i]);
    return d == 0 ? 0ULL : (uint64_t)(-33LL);
}
"#
    } else if fn_name.contains("dyn_avx2") || fn_name.contains("xor") {
        r#"
__attribute__((noinline))
static uint64_t ref_kernel(uint8_t *buf0, const uint8_t *buf1, uint64_t op, uint64_t len) {
    (void)op;
    for (uint64_t i = 0; i < len; i++) buf0[i] ^= buf1[i];
    return len;
}
"#
    } else {
        return None;
    };

    let tag = next_ephemeral_tag();
    let c_path = run_dir.join(format!(".evolve-clang-{tag}.c"));
    let bin_path = run_dir.join(format!(".evolve-clang-{tag}.bin"));
    let src = format!(
        "#include <stdint.h>\n#include <stdio.h>\n#include <time.h>\n\
         {c_body}\n\
         static uint64_t now_ns(void) {{\n\
           struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);\n\
           return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;\n\
         }}\n\
         int main(void) {{\n\
           static uint8_t a[4096], b[4096];\n\
           for (int i = 0; i < 4096; i++) {{ a[i] = (uint8_t)(i * 17 + 3); b[i] = (uint8_t)(i * 31 + 7); }}\n\
           volatile uint64_t vlen = {bench_len}ULL;\n\
           volatile uint64_t vop = 1ULL;\n\
           volatile uint64_t sink = 0;\n\
           uint64_t (*volatile fn_ptr)(uint8_t *, const uint8_t *, uint64_t, uint64_t) = ref_kernel;\n\
           for (uint64_t w = 0; w < 64; w++) sink ^= fn_ptr(a, b, vop, vlen);\n\
           uint64_t t0 = now_ns();\n\
           for (uint64_t i = 0; i < {bench_iters}ULL; i++) sink ^= fn_ptr(a, b, vop, vlen);\n\
           uint64_t t1 = now_ns();\n\
           printf(\"%.4f\\n\", (double)(t1 - t0) / (double){bench_iters}ULL);\n\
           return sink == 0xDEADCAFEBABE1234ULL ? 1 : 0;\n\
         }}\n"
    );
    fs::write(&c_path, src).ok()?;
    let cc = Command::new(clang_bin)
        .env("NIX_ENFORCE_NO_NATIVE", "0")
        .args(["-O3", "-march=native"])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .ok()?;
    let _ = fs::remove_file(&c_path);
    if !cc.status.success() {
        let _ = fs::remove_file(&bin_path);
        return None;
    }
    let run = Command::new(&bin_path).output().ok()?;
    let _ = fs::remove_file(&bin_path);
    if !run.status.success() {
        return None;
    }
    String::from_utf8(run.stdout)
        .ok()?
        .trim()
        .parse::<f64>()
        .ok()
}

fn find_clang_on_path() -> Option<PathBuf> {
    if let Some(p) = env::var_os("NOBLE_CLANG").filter(|v| !v.is_empty()) {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    env::var_os("PATH")
        .into_iter()
        .flat_map(|p| env::split_paths(&p).collect::<Vec<_>>())
        .map(|d| d.join("clang"))
        .find(|p| p.is_file())
}

fn next_ephemeral_tag() -> String {
    let pid = std::process::id();
    let seq = EVOLVE_EPHEMERAL_SEQ.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0u128, |d| d.as_nanos());
    format!("{pid}-{seq}-{nanos}")
}

fn read_nssa_bounded(path: &Path) -> Result<String, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("E_EVOLVE_IO: stat `{}` failed: {e}", path.display()))?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(format!(
            "E_EVOLVE_NOT_REGULAR_FILE: `{}` must be a regular file",
            path.display()
        ));
    }
    if meta.len() > MAX_NSSA_BYTES {
        return Err(format!(
            "E_EVOLVE_FILE_TOO_LARGE: `{}` ({} B) exceeds cap ({MAX_NSSA_BYTES} B)",
            path.display(),
            meta.len()
        ));
    }
    let file = fs::File::open(path)
        .map_err(|e| format!("E_EVOLVE_IO: open `{}` failed: {e}", path.display()))?;
    let mut buf = Vec::with_capacity(usize::try_from(meta.len()).unwrap_or(0));
    file.take(MAX_NSSA_BYTES.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| format!("E_EVOLVE_IO: read `{}` failed: {e}", path.display()))?;
    if u64::try_from(buf.len()).unwrap_or(u64::MAX) > MAX_NSSA_BYTES {
        return Err(format!(
            "E_EVOLVE_FILE_TOO_LARGE: `{}` exceeded cap during read",
            path.display()
        ));
    }
    String::from_utf8(buf).map_err(|e| {
        format!(
            "E_EVOLVE_UTF8: `{}` is not valid UTF-8: {e}",
            path.display()
        )
    })
}

// ============================================================================
// Lock 4 + Lock 5: O(1) ByteArrayRef + `.npkg` v3 Gate-17 Admission & Promotion
// ============================================================================

enum EvolveParetoCandidateHandle {
    IntegrityAdmitted(IntegrityAdmittedParetoCandidate),
    ProofAdmitted(AdmittedParetoCandidate),
}

impl EvolveParetoCandidateHandle {
    const fn tier_label(&self) -> &'static str {
        match self {
            Self::IntegrityAdmitted(_) => "integrity_admitted",
            Self::ProofAdmitted(_) => "proof_admitted",
        }
    }
}

struct AdmittedEvolveCandidate {
    npkg_bytes: Vec<u8>,
    npkg_blob: Blake3Hex32,
    proof_table_bytes: Vec<u8>,
    proof_table_blob: Blake3Hex32,
    bytearray_ref_report: ByteArrayRefVerifyReport,
    pareto_handle: EvolveParetoCandidateHandle,
}

fn is_evolve_auto_tautology_name(name: &str) -> bool {
    name.starts_with("NobleEvolveAuto")
        || name.contains("CodeBoundChunked")
        || name.contains("CodeBoundFlat")
}

fn reject_evolve_auto_tautology_admitted(admitted: &NpkgV3Admitted<'_>) -> Result<(), String> {
    let entries = admitted.view().structure().proof_entries();
    if entries.is_empty() {
        return Err(format!(
            "{E_EVOLVE_TAUTOLOGY_FORBIDDEN}: empty proof table cannot earn ProofAdmitted"
        ));
    }
    for pe in entries {
        if is_evolve_auto_tautology_name(pe.target_root()) {
            return Err(format!(
                "{E_EVOLVE_TAUTOLOGY_FORBIDDEN}: target_root `{}` is an Eq-refl code-binding \
                 tautology and is permanently forbidden from ProofAdmitted",
                pe.target_root()
            ));
        }
        let delta = decode_binary_delta_export_with_limit(pe.nld1_slice(), MAX_DELTA_WIRE_BYTES)
            .map_err(|e| {
                format!("{E_EVOLVE_TAUTOLOGY_FORBIDDEN}: failed decoding NLD1 delta: {e}")
            })?;
        for decl in delta.decls() {
            let nm = delta.display_name(decl.name);
            if is_evolve_auto_tautology_name(&nm) {
                return Err(format!(
                    "{E_EVOLVE_TAUTOLOGY_FORBIDDEN}: declaration `{nm}` is an Eq-refl \
                     code-binding tautology and is permanently forbidden from ProofAdmitted"
                ));
            }
        }
    }
    Ok(())
}

/// Promote a Gate-17 [`NpkgV3Admitted`] evolved candidate into the UCM Pareto frontier at
/// [`ParetoAdmissionTier::ProofAdmitted`].
///
/// Requires a non-forgeable [`NpkgV3Admitted`] minted exclusively by Gate-17 replay
/// (`verify_npkg_v3_embed_admitted`) over a genuine behavioral refinement proof (permanently
/// rejecting `NobleEvolveAutoCodeBoundChunked` / `Eq xs xs` tautologies and non-proved
/// `step_bound == 0 | u64::MAX`) and delegates strictly to [`insert_pareto_candidate`].
pub fn promote_evolve_candidate_proof_admitted<S: SlotStoragePort>(
    storage: &mut S,
    current_pareto_root: Option<&Blake3Hex32>,
    admitted: &NpkgV3Admitted<'_>,
    npkg_bytes: &[u8],
    metrics: ParetoCandidateMetrics,
) -> Result<ParetoCandidateReceipt, String> {
    reject_evolve_auto_tautology_admitted(admitted)?;
    if metrics.step_bound == 0 || metrics.step_bound == u64::MAX {
        return Err(format!(
            "{E_EVOLVE_TAUTOLOGY_FORBIDDEN}: ProofAdmitted requires a finite Lean-proved static \
             step_bound (got {})",
            metrics.step_bound
        ));
    }
    let proof_candidate =
        AdmittedParetoCandidate::from_npkg_v3_admitted(admitted, npkg_bytes, metrics)
            .map_err(|e| format!("E_EVOLVE_PROOF_ADMITTED_MINT: {e}"))?;
    insert_pareto_candidate(storage, current_pareto_root, proof_candidate)
        .map_err(|e| format!("E_EVOLVE_PROOF_ADMITTED_INSERT: {e}"))
}

fn insert_evolve_pareto_handle<S: SlotStoragePort>(
    storage: &mut S,
    current_pareto_root: Option<&Blake3Hex32>,
    handle: EvolveParetoCandidateHandle,
) -> Result<ParetoCandidateReceipt, String> {
    match handle {
        EvolveParetoCandidateHandle::IntegrityAdmitted(cand) => {
            insert_pareto_candidate_integrity_admitted(storage, current_pareto_root, cand)
                .map_err(|e| format!("E_EVOLVE_PARETO_INSERT: {e}"))
        }
        EvolveParetoCandidateHandle::ProofAdmitted(cand) => {
            insert_pareto_candidate(storage, current_pareto_root, cand)
                .map_err(|e| format!("E_EVOLVE_PROOF_ADMITTED_INSERT: {e}"))
        }
    }
}

struct CandidateAdmissionParams<'a> {
    cand: &'a PortfolioCandidateArtifact,
    nssa_source: &'a str,
    frozen_nssa_source: &'a str,
    candidate_matches_frozen_spec: bool,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    bref_base_env: &'a EvolveByteArrayRefBaseEnv,
    isa_profile: NpkgCoreIsaProfile,
    latency_ns_per_call: f64,
    prove_admitted: bool,
}

struct BehavioralGate17Inputs<'a> {
    fn_name: &'a str,
    text_bytes: &'a [u8],
    elf_bytes: &'a [u8],
    size_u32: u32,
    stack_u32: u32,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    isa_profile: NpkgCoreIsaProfile,
    meta: &'a [u8],
    base_checkpoint: &'a BaseEnvCheckpoint,
    nld1_bytes: &'a [u8],
    target_root: &'a str,
    expected_statement: &'a OptionBNoStdExprAst,
    code_def: &'a str,
    code_layout: ByteListLayout,
    meaning_closure_blake3: [u8; 32],
    limits: KernelCheckLimits,
    step_bound: u64,
}

fn replay_behavioral_bundle_through_gate17(
    inp: &BehavioralGate17Inputs<'_>,
    bytearray_ref_report: ByteArrayRefVerifyReport,
) -> Result<AdmittedEvolveCandidate, String> {
    if inp.step_bound == 0 || inp.step_bound == u64::MAX {
        return Err(format!(
            "{E_EVOLVE_TAUTOLOGY_FORBIDDEN}: behavioral refinement requires finite static \
             step_bound (got {})",
            inp.step_bound
        ));
    }
    let sym = NpkgV3BuildSymbol {
        name: inp.fn_name,
        exec_offset: 0,
        size_bytes: inp.size_u32,
        stack_bound_bytes: inp.stack_u32,
        isa_profile: inp.isa_profile,
        spec_id: inp.spec_id,
        target_root: inp.target_root,
        nld1_bytes: inp.nld1_bytes,
    };
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: inp.spec_id,
        contract_id: inp.contract_id,
        abi_id: inp.abi_id,
        metadata_bytes: inp.meta,
        exec_text_bytes: inp.text_bytes,
        payload_bytes: inp.elf_bytes,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .map_err(|e| format!("E_EVOLVE_NPKG_BUILD: {e}"))?;

    let sym_key = (
        String::from(inp.isa_profile.as_str()),
        inp.fn_name.to_string(),
    );
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(sym_key.clone(), inp.expected_statement.clone());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        sym_key.clone(),
        DeltaCodeBinding {
            code_def: inp.code_def.to_string(),
            code_layout: inp.code_layout,
            meaning_closure_blake3: inp.meaning_closure_blake3,
        },
    );
    let mut expected_symbol_spec_ids = BTreeMap::new();
    expected_symbol_spec_ids.insert(sym_key, inp.spec_id);

    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(inp.spec_id),
        expected_exec_text_blake3: Some(*blake3::hash(inp.text_bytes).as_bytes()),
        expected_artifact_blake3: Some(*blake3::hash(inp.elf_bytes).as_bytes()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: inp.base_checkpoint,
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: inp.limits,
    };

    let (embed_binding, admitted) = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("noble-evolve-gate17".to_string())
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, || {
                verify_npkg_v3_embed_admitted(&npkg_bytes, &auth, &policy)
            })
            .map_err(|e| format!("E_EVOLVE_GATE17_ADMIT: failed spawning 16 MiB thread: {e}"))?
            .join()
            .map_err(|_| "E_EVOLVE_GATE17_ADMIT: 16 MiB replay thread panicked".to_string())?
            .map_err(|e| format!("E_EVOLVE_GATE17_ADMIT: {}: {}", e.code, e.message))
    })?;
    if embed_binding.spec_id() != &inp.spec_id {
        return Err("E_EVOLVE_SPEC_DRIFT: Gate-17 admitted spec_id mismatch".to_string());
    }
    reject_evolve_auto_tautology_admitted(&admitted)?;

    let metrics = ParetoCandidateMetrics {
        step_bound: inp.step_bound,
        ct_level: 0,
        dep_cut_mask: 0,
    };
    let proof_cand =
        AdmittedParetoCandidate::from_npkg_v3_admitted(&admitted, &npkg_bytes, metrics)
            .map_err(|e| format!("E_EVOLVE_PROOF_ADMITTED_MINT: {e}"))?;
    let npkg_blob = Blake3Hex32::of_bytes(&npkg_bytes);
    let proof_table_bytes = admitted.view().structure().proof_table_slice().to_vec();
    let proof_table_blob = Blake3Hex32::of_bytes(&proof_table_bytes);
    Ok(AdmittedEvolveCandidate {
        npkg_bytes,
        npkg_blob,
        proof_table_bytes,
        proof_table_blob,
        bytearray_ref_report,
        pareto_handle: EvolveParetoCandidateHandle::ProofAdmitted(proof_cand),
    })
}

fn try_rel_equiv_proof_admitted_candidate(
    params: &CandidateAdmissionParams<'_>,
    elf_bytes: &[u8],
    size_u32: u32,
    stack_u32: u32,
    meta: &[u8],
    bytearray_ref_report: &ByteArrayRefVerifyReport,
) -> Result<Option<AdmittedEvolveCandidate>, String> {
    if resolve_rel_equiv_olean_dir(None).is_none() {
        return Ok(None);
    }
    let text_bytes = &params.cand.artifact.text_bytes;
    match elaborate_rel_equiv_x86_nld1(
        params.nssa_source,
        params.frozen_nssa_source,
        text_bytes,
        None,
    ) {
        Ok(bundle) => {
            let gate_inp = BehavioralGate17Inputs {
                fn_name: &params.cand.artifact.fn_name,
                text_bytes,
                elf_bytes,
                size_u32,
                stack_u32,
                spec_id: params.spec_id,
                contract_id: params.contract_id,
                abi_id: params.abi_id,
                isa_profile: params.isa_profile,
                meta,
                base_checkpoint: bundle.base_checkpoint(),
                nld1_bytes: bundle.nld1_bytes(),
                target_root: bundle.target_root(),
                expected_statement: bundle.expected_statement(),
                code_def: bundle.code_def(),
                code_layout: bundle.code_layout(),
                meaning_closure_blake3: bundle.meaning_closure_blake3(),
                limits: REL_EQUIV_KERNEL_LIMITS,
                step_bound: bundle.step_bound(),
            };
            if let Ok(admitted) =
                replay_behavioral_bundle_through_gate17(&gate_inp, bytearray_ref_report.clone())
            {
                return Ok(Some(admitted));
            }
            Ok(None)
        }
        Err(e) if e.code == E_REL_EQUIV_BASE_PIN_MISMATCH => {
            Err(format!("{}: {}", e.code, e.message))
        }
        Err(_) => Ok(None),
    }
}

fn try_behavioral_proof_admitted_candidate(
    params: &CandidateAdmissionParams<'_>,
    elf_bytes: &[u8],
    size_u32: u32,
    stack_u32: u32,
    meta: &[u8],
    bytearray_ref_report: &ByteArrayRefVerifyReport,
) -> Result<Option<AdmittedEvolveCandidate>, String> {
    // When an external candidate's canonical alpha-normalized SSA differs from `frozen_prog`,
    // ONLY a Lean 4.35 relational-equivalence proof (`RelEquivIsaCert: cand ≡ frozen` + x86 bytes
    // refine `cand` -> therefore refine `frozen`) may mint `ProofAdmitted` under `frozen_prog`'s
    // `spec_id`. Never fall through to Ext5/Ext6 on `params.nssa_source` alone!
    if !params.candidate_matches_frozen_spec {
        return try_rel_equiv_proof_admitted_candidate(
            params,
            elf_bytes,
            size_u32,
            stack_u32,
            meta,
            bytearray_ref_report,
        );
    }

    let text_bytes = &params.cand.artifact.text_bytes;
    // 1. Try Ext6 (decoded bounded linear loops & disjoint-slice buffer kernels) with
    //    compiled-in-pinned Lean 4.35 `NobleNativeRefineExt6.olean`.
    if resolve_ext6_olean_dir(None).is_some() {
        if let Ok(Some(plan)) =
            generate_ext6_behavioral_certificate(params.nssa_source, text_bytes, None)
        {
            if plan.refines_exact_machine_bytes() {
                match elaborate_and_export_ext6_behavioral_nld1(&plan, None) {
                    Ok(bundle) => {
                        let gate_inp = BehavioralGate17Inputs {
                            fn_name: &params.cand.artifact.fn_name,
                            text_bytes,
                            elf_bytes,
                            size_u32,
                            stack_u32,
                            spec_id: params.spec_id,
                            contract_id: params.contract_id,
                            abi_id: params.abi_id,
                            isa_profile: params.isa_profile,
                            meta,
                            base_checkpoint: bundle.base_checkpoint(),
                            nld1_bytes: bundle.nld1_bytes(),
                            target_root: bundle.target_root(),
                            expected_statement: bundle.expected_statement(),
                            code_def: bundle.code_def(),
                            code_layout: bundle.code_layout(),
                            meaning_closure_blake3: bundle.meaning_closure_blake3(),
                            limits: EXT6_KERNEL_LIMITS,
                            step_bound: bundle.step_bound(),
                        };
                        if let Ok(admitted) = replay_behavioral_bundle_through_gate17(
                            &gate_inp,
                            bytearray_ref_report.clone(),
                        ) {
                            return Ok(Some(admitted));
                        }
                    }
                    Err(e) if e.code == E_EXT6_BASE_PIN_MISMATCH => {
                        return Err(format!("{}: {}", e.code, e.message));
                    }
                    Err(_) => {}
                }
            }
        }
    }

    // 2. Try Ext5 (straight-line scalar exact machine-code refinement) with compiled-in-pinned
    //    Lean 4.35 `NobleNativeRefineExt5.olean`.
    if let Ok(Some(plan)) =
        generate_ext5_behavioral_certificate(params.nssa_source, text_bytes, None)
    {
        if plan.refines_exact_machine_bytes() {
            match elaborate_and_export_ext5_behavioral_nld1(&plan, None) {
                Ok(bundle) => {
                    let gate_inp = BehavioralGate17Inputs {
                        fn_name: &params.cand.artifact.fn_name,
                        text_bytes,
                        elf_bytes,
                        size_u32,
                        stack_u32,
                        spec_id: params.spec_id,
                        contract_id: params.contract_id,
                        abi_id: params.abi_id,
                        isa_profile: params.isa_profile,
                        meta,
                        base_checkpoint: bundle.base_checkpoint(),
                        nld1_bytes: bundle.nld1_bytes(),
                        target_root: bundle.target_root(),
                        expected_statement: bundle.expected_statement(),
                        code_def: bundle.code_def(),
                        code_layout: bundle.code_layout(),
                        meaning_closure_blake3: bundle.meaning_closure_blake3(),
                        limits: EXT5_KERNEL_LIMITS,
                        step_bound: bundle.step_bound(),
                    };
                    if let Ok(admitted) = replay_behavioral_bundle_through_gate17(
                        &gate_inp,
                        bytearray_ref_report.clone(),
                    ) {
                        return Ok(Some(admitted));
                    }
                }
                Err(e) if e.code == E_EXT5_BASE_PIN_MISMATCH => {
                    return Err(format!("{}: {}", e.code, e.message));
                }
                Err(_) => {}
            }
        }
    }

    // 3. Try `NobleRelEquivMultiIsa.RelEquivIsaCert` on identical-SSA leaf scalar/loop code
    //    when Ext6/Ext5 `.olean`s are absent or the leaf code uses shift/imm/lea forms covered
    //    directly by `validateX86RelProg`.
    try_rel_equiv_proof_admitted_candidate(
        params,
        elf_bytes,
        size_u32,
        stack_u32,
        meta,
        bytearray_ref_report,
    )
}

fn package_and_admit_candidate_npkg_v3(
    params: &CandidateAdmissionParams<'_>,
) -> Result<AdmittedEvolveCandidate, String> {
    let CandidateAdmissionParams {
        cand,
        nssa_source: _,
        frozen_nssa_source: _,
        candidate_matches_frozen_spec: _,
        spec_id,
        contract_id,
        abi_id,
        bref_base_env,
        isa_profile,
        latency_ns_per_call,
        prove_admitted,
    } = params;
    let text_bytes = &cand.artifact.text_bytes;
    let size_u32 = u32::try_from(text_bytes.len())
        .map_err(|_| "E_EVOLVE_SIZE: text_bytes exceeds u32".to_string())?;
    let stack_u32 = u32::try_from(cand.artifact.static_stack_bound_bytes)
        .map_err(|_| "E_EVOLVE_SIZE: static_stack_bound_bytes exceeds u32".to_string())?;

    // 1. Universal O(1) ByteArrayRef code-binding delta generation & live NoStdLeanKernel replay
    //    (< 500 CIC steps, < 0.3 ms regardless of binary size up to 16 MiB!).
    let (bref_nld1, bytearray_ref_report) = verify_code_bytes_bytearray_ref_o1(text_bytes)?;

    let built_elf = build_elf64_shared_object(
        &[ElfKernelInput {
            symbol: cand.artifact.fn_name.clone(),
            bytes: text_bytes.clone(),
            stack_bound_bytes: u64::from(stack_u32),
        }],
        62,
    )
    .map_err(|e| format!("E_EVOLVE_ELF64: {e}"))?;

    let meta = serde_json::to_vec(&serde_json::json!({
        "schema": "noble-evolve-candidate-meta/v1",
        "profile": cand.profile.as_str(),
        "candidate_digest_blake3": cand.candidate_digest_blake3,
        "latency_ns_per_call": latency_ns_per_call,
        "code_binding_layout": BYTEARRAY_REF_CODE_LAYOUT_TAG,
        "bytearray_ref_cic_steps": bytearray_ref_report.cic_steps(),
        "bytearray_ref_nld1_blake3": bytearray_ref_report.nld1_blake3(),
        "bytearray_ref_meaning_closure_blake3": bytearray_ref_report.meaning_closure_blake3(),
    }))
    .map_err(|e| format!("E_EVOLVE_JSON: {e}"))?;

    // 2. When `--prove-admitted` is requested, ONLY a genuine compiled-in-pinned Lean 4.35
    //    behavioral refinement proof (`Ext6` / `Ext5`) with a Lean-proved static `step_bound`
    //    replayed through Gate 17 may construct `AdmittedParetoCandidate` (`ProofAdmitted`).
    //    `NobleEvolveAuto.*` (`Eq xs xs` / `ByteArrayRef` reflexivity) is PERMANENTLY FORBIDDEN
    //    from ever constructing `ProofAdmitted`!
    if *prove_admitted {
        if let Some(proof_admitted) = try_behavioral_proof_admitted_candidate(
            params,
            &built_elf.elf,
            size_u32,
            stack_u32,
            &meta,
            &bytearray_ref_report,
        )? {
            return Ok(proof_admitted);
        }
    }

    // 3. Honest IntegrityAdmitted single-payload native `ByteListLayout::Blake3ByteArrayRef`
    //    Gate-17 packaging (no 8 KiB ChunkedListU8 cap; 148 CIC steps up to 16 MiB!).
    //    NEVER constructs `AdmittedParetoCandidate`, ALWAYS sets `step_bound = u64::MAX` (never
    //    substituting wall-clock `measured_ps` for a proved static bound), and NEVER evicts any
    //    `ProofAdmitted` incumbent.
    let sym = NpkgV3BuildSymbol {
        name: &cand.artifact.fn_name,
        exec_offset: 0,
        size_bytes: size_u32,
        stack_bound_bytes: stack_u32,
        isa_profile: *isa_profile,
        spec_id: *spec_id,
        target_root: EVOLVE_BYTEARRAY_REF_TARGET_ROOT,
        nld1_bytes: &bref_nld1,
    };
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec_id,
        contract_id: *contract_id,
        abi_id: *abi_id,
        metadata_bytes: &meta,
        exec_text_bytes: text_bytes,
        payload_bytes: &built_elf.elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .map_err(|e| format!("E_EVOLVE_NPKG_BUILD: {e}"))?;

    let sym_key = (
        String::from(isa_profile.as_str()),
        cand.artifact.fn_name.clone(),
    );
    let mut expected_statements = BTreeMap::new();
    expected_statements.insert(sym_key.clone(), evolve_bytearray_ref_expected_stmt());
    let mut symbol_bindings = BTreeMap::new();
    symbol_bindings.insert(
        sym_key.clone(),
        DeltaCodeBinding {
            code_def: EVOLVE_BYTEARRAY_REF_CODE_DEF.to_string(),
            code_layout: ByteListLayout::Blake3ByteArrayRef,
            meaning_closure_blake3: bref_base_env.bytearray_ref_meaning_pin,
        },
    );
    let mut expected_symbol_spec_ids = BTreeMap::new();
    expected_symbol_spec_ids.insert(sym_key, *spec_id);

    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*spec_id),
        expected_exec_text_blake3: Some(*blake3::hash(text_bytes).as_bytes()),
        expected_artifact_blake3: Some(*blake3::hash(&built_elf.elf).as_bytes()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &bref_base_env.checkpoint,
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: EVOLVE_BYTEARRAY_REF_KERNEL_LIMITS,
    };

    let admitted = verify_npkg_v3_and_admit_integrity_only(&npkg_bytes, &auth, &policy)
        .map_err(|e| format!("E_EVOLVE_GATE17_ADMIT: {}: {}", e.code, e.message))?;
    if admitted.semantics_class() != ProofSemanticsClass::IntegrityByteBindingOnly {
        return Err("E_EVOLVE_GATE17_ADMIT: unexpected proof semantics class".to_string());
    }
    if admitted.view().structure().spec_id() != spec_id {
        return Err("E_EVOLVE_SPEC_DRIFT: Gate-17 admitted spec_id mismatch".to_string());
    }
    for rep in admitted.view().replayed_symbols() {
        let steps = rep.kernel_report().steps_used();
        if steps == 0 || steps >= BYTEARRAY_REF_MAX_CIC_STEPS {
            return Err(format!(
                "E_EVOLVE_BYTEARRAY_REF_BUDGET: Gate-17 CIC steps {steps} outside 1..{BYTEARRAY_REF_MAX_CIC_STEPS}"
            ));
        }
    }

    let metrics = ParetoCandidateMetrics {
        step_bound: u64::MAX,
        ct_level: 0,
        dep_cut_mask: 0,
    };
    let integrity_cand = IntegrityAdmittedParetoCandidate::from_npkg_v3_integrity_admitted(
        &admitted,
        &npkg_bytes,
        metrics,
    )
    .map_err(|e| format!("E_EVOLVE_PARETO_MINT: {e}"))?;
    let pareto_handle = EvolveParetoCandidateHandle::IntegrityAdmitted(integrity_cand);

    let npkg_blob = Blake3Hex32::of_bytes(&npkg_bytes);
    let proof_table_bytes = admitted.view().structure().proof_table_slice().to_vec();
    let proof_table_blob = Blake3Hex32::of_bytes(&proof_table_bytes);
    Ok(AdmittedEvolveCandidate {
        npkg_bytes,
        npkg_blob,
        proof_table_bytes,
        proof_table_blob,
        bytearray_ref_report,
        pareto_handle,
    })
}

/// Run the full 5-lock closed-loop `noble evolve` engine and return a sealed
/// [`EvolvePromotionReceipt`].
pub fn run_evolve_engine(config: &EvolveCliConfig) -> Result<EvolvePromotionReceipt, String> {
    let EvolveCliConfig {
        kernel_path,
        store_dir,
        iterations,
        bench_iters,
        json: _,
        inject_mutant,
        clang_compare,
        prove_admitted,
        synthesize: _,
        max_rounds: _,
        z3_triage: _,
        compute_peer: _,
        candidates_dir: _,
    } = config;

    reject_symlink_if_exists_tagged(store_dir, "store dir", "E_EVOLVE_SYMLINK", "E_EVOLVE_IO")
        .map_err(|(c, m)| format!("{c}: {m}"))?;
    fs::create_dir_all(store_dir).map_err(|e| {
        format!(
            "E_EVOLVE_IO: failed creating `{}`: {e}",
            store_dir.display()
        )
    })?;
    let run_dir = store_dir.join("evolve-run");

    // -------------------------------------------------------------------------
    // Lock 1: Parse & Freeze Canonical `.nssa` (`spec_id` / `ssa_blake3` pinned)
    // -------------------------------------------------------------------------
    let source = read_nssa_bounded(kernel_path)?;
    let frozen_prog = parse_store_world_ssa(&source).map_err(|e| format!("E_EVOLVE_PARSE: {e}"))?;
    if !frozen_prog.callees().is_empty()
        || !frozen_prog.sw_callees().is_empty()
        || !frozen_prog.sw_imports().is_empty()
    {
        return Err(format!(
            "E_EVOLVE_NON_LEAF: `{}` has external callees; `noble evolve` requires a leaf StoreWorld kernel",
            frozen_prog.fn_name()
        ));
    }
    if frozen_prog.arity() != 4 {
        return Err(format!(
            "E_EVOLVE_ARITY: `{}` must use 4-arg StoreWorld ABI (found arity={})",
            frozen_prog.fn_name(),
            frozen_prog.arity()
        ));
    }
    let (spec_id_bytes, contract_id, abi_id) = compute_store_world_4layer_identities(
        &frozen_prog,
        None,
        b"x86_64-avx2\0sysv_amd64_storeworld_4arg",
    )
    .map_err(|e| format!("E_EVOLVE_SPEC_ID: {e}"))?;
    let spec_id_hex = Blake3Hex32::from_bytes(spec_id_bytes);

    let abi = infer_kernel_abi_spec(&frozen_prog);
    let diff_vectors =
        generate_evolve_diff_vectors(&frozen_prog, &abi, DEFAULT_EVOLVE_DIFF_VECTORS);
    let mut oracle_outcomes = Vec::with_capacity(diff_vectors.len());
    for vec in &diff_vectors {
        oracle_outcomes.push(eval_frozen_oracle(&frozen_prog, &abi, vec)?);
    }

    // Representative active-path benchmark vector (full-length / op=1 hot path)
    let bench_len = abi.buf0_len.min(abi.buf1_len).min(256);
    let mut bench_vec = diff_vectors[0].clone();
    if frozen_prog.fn_name().contains("blake3") {
        bench_vec.op = 1;
        bench_vec.arg = 0;
    } else if frozen_prog.fn_name().contains("ct_verify")
        || frozen_prog.fn_name().contains("ct_root_eq")
    {
        bench_vec.op = 0;
        bench_vec.arg = 0;
    } else {
        bench_vec.op = 1;
        bench_vec.arg = bench_len as i64;
    }

    let bref_base_env = evolve_bytearray_ref_base_env()?;
    let target_isa_profile = NpkgCoreIsaProfile::X86_64Avx2;
    let target_isa_tag = target_isa_profile.as_str();

    // Open UCM Sharded CAS Store + World Root under canonical lock ordering
    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs"))
        .map_err(|e| format!("E_EVOLVE_STORE: {e}"))?;
    let write_barrier =
        StoreWriteBarrier::acquire(store_dir).map_err(|e| format!("E_EVOLVE_LOCK: {e}"))?;
    let world_lock = WorldStoreLock::acquire_under_barrier(store_dir, &write_barrier)
        .map_err(|e| format!("E_EVOLVE_LOCK: {e}"))?;
    let world_ref = AtomicWorldRootRef::open(store_dir.to_path_buf())
        .map_err(|e| format!("E_EVOLVE_STORE: {e}"))?;
    let initial_world_root = world_ref
        .read_current()
        .map_err(|e| format!("E_EVOLVE_STORE: {e}"))?;
    let mut current_world = match &initial_world_root {
        Some(root) => {
            Some(load_world_root(&sharded, root).map_err(|e| format!("E_EVOLVE_WORLD_LOAD: {e}"))?)
        }
        None => None,
    };
    let mut current_pareto_root = current_world
        .as_ref()
        .and_then(|w| w.pareto_egraph_root().cloned());

    // Record any pre-existing ProofAdmitted incumbents so we assert 100% preservation when
    // running at IntegrityAdmitted tier!
    let pre_proof_admitted_blobs: Vec<Blake3Hex32> = load_pareto_frontier(
        &sharded,
        current_pareto_root.as_ref(),
        &spec_id_hex,
        target_isa_tag,
    )
    .map_err(|e| format!("E_EVOLVE_FRONTIER_LOAD: {e}"))?
    .into_iter()
    .filter(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted)
    .map(|c| c.npkg_blob_blake3().clone())
    .collect();

    let mut verdicts: Vec<EvolveCandidateVerdict> = Vec::new();
    let mut promoted_count = 0usize;
    let mut proof_admitted_promoted_count = 0usize;
    let mut rejected_unsound_count = 0usize;
    let mut baseline_code_bytes = 0usize;
    let mut baseline_ns_per_call = 0.0f64;
    let mut best_code_bytes = usize::MAX;
    let mut best_ns_per_call = f64::INFINITY;
    let mut best_profile = LowerCandidateProfile::BaselineRegalloc.as_str().to_string();

    // -------------------------------------------------------------------------
    // Lock 2..5: Multi-Iteration Portfolio Generation, Verification & Promotion
    // -------------------------------------------------------------------------
    for iter_idx in 0..(*iterations) {
        let portfolio = compile_store_world_ssa_portfolio(&source, None)
            .map_err(|e| format!("E_EVOLVE_LOWER: {e}"))?;

        if iter_idx == 0 && *inject_mutant {
            let hostile_code: [u8; 6] = [0xB8, 0x37, 0x13, 0x00, 0x00, 0xC3];
            let eval_res = evaluate_candidate_against_oracle_detailed(
                &run_dir,
                "injected_hostile_mutant",
                &hostile_code,
                &abi,
                &diff_vectors,
                &oracle_outcomes,
            );
            match eval_res {
                Ok(_) => {
                    return Err(
                        "E_EVOLVE_MUTANT_SURVIVED: injected hostile candidate was not rejected"
                            .to_string(),
                    );
                }
                Err((err_msg, cex)) => {
                    if !err_msg.contains(E_EVOLVE_CANDIDATE_UNSOUND) {
                        return Err(format!(
                            "E_EVOLVE_MUTANT_WRONG_ERR: expected {E_EVOLVE_CANDIDATE_UNSOUND}, got {err_msg}"
                        ));
                    }
                    rejected_unsound_count = rejected_unsound_count.saturating_add(1);
                    verdicts.push(EvolveCandidateVerdict {
                        profile: "injected_hostile_mutant".to_string(),
                        candidate_digest_blake3: blake3::hash(&hostile_code).to_hex().to_string(),
                        sound: false,
                        error_code: Some(E_EVOLVE_CANDIDATE_UNSOUND.to_string()),
                        vectors_tested: diff_vectors.len(),
                        vectors_passed: 0,
                        code_bytes: hostile_code.len(),
                        static_stack_bound_bytes: 0,
                        latency_ns_per_call: 0.0,
                        npkg_v3_blake3: None,
                        proof_table_blake3: None,
                        code_binding_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG.to_string(),
                        bytearray_ref_cic_steps: 0,
                        bytearray_ref_verify_us: 0,
                        isa_tag: target_isa_tag.to_string(),
                        admission_tier: "rejected_unsound".to_string(),
                        admitted_to_frontier: false,
                        evicted_dominated_count: 0,
                        peephole_fusions_total: 0,
                        swar_unrolled_4x_loops: 0,
                        simd_vector_sites: 0,
                        avx2_instructions_emitted: 0,
                        counterexample: Some(cex),
                    });
                }
            }
        }

        for cand in &portfolio {
            let label = cand.profile.as_str();
            let eval_res = evaluate_candidate_against_oracle_detailed(
                &run_dir,
                label,
                &cand.artifact.text_bytes,
                &abi,
                &diff_vectors,
                &oracle_outcomes,
            );
            let (vectors_tested, vectors_passed) = match eval_res {
                Ok(counts) => counts,
                Err((_, cex)) => {
                    rejected_unsound_count = rejected_unsound_count.saturating_add(1);
                    if iter_idx == 0 {
                        verdicts.push(EvolveCandidateVerdict {
                            profile: label.to_string(),
                            candidate_digest_blake3: cand.candidate_digest_blake3.clone(),
                            sound: false,
                            error_code: Some(E_EVOLVE_CANDIDATE_UNSOUND.to_string()),
                            vectors_tested: diff_vectors.len(),
                            vectors_passed: 0,
                            code_bytes: cand.artifact.text_len,
                            static_stack_bound_bytes: cand.artifact.static_stack_bound_bytes,
                            latency_ns_per_call: 0.0,
                            npkg_v3_blake3: None,
                            proof_table_blake3: None,
                            code_binding_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG.to_string(),
                            bytearray_ref_cic_steps: 0,
                            bytearray_ref_verify_us: 0,
                            isa_tag: target_isa_tag.to_string(),
                            admission_tier: "rejected_unsound".to_string(),
                            admitted_to_frontier: false,
                            evicted_dominated_count: 0,
                            peephole_fusions_total: cand.structural_witness.peephole_fusions_total,
                            swar_unrolled_4x_loops: cand.structural_witness.swar_unrolled_4x_loops,
                            simd_vector_sites: cand.structural_witness.simd_vector_sites,
                            avx2_instructions_emitted: cand
                                .structural_witness
                                .avx2_instructions_emitted,
                            counterexample: Some(cex),
                        });
                    }
                    continue;
                }
            };

            let latency_ns = measure_candidate_ns_per_call(
                &run_dir,
                &cand.artifact.text_bytes,
                &abi,
                &bench_vec,
                *bench_iters,
            )?;

            if cand.profile == LowerCandidateProfile::BaselineRegalloc && baseline_code_bytes == 0 {
                baseline_code_bytes = cand.artifact.text_len;
                baseline_ns_per_call = latency_ns;
            }
            if cand.artifact.text_len < best_code_bytes {
                best_code_bytes = cand.artifact.text_len;
            }
            if latency_ns < best_ns_per_call {
                best_ns_per_call = latency_ns;
                best_profile = label.to_string();
            }

            // Lock 4: Single-payload O(1) ByteArrayRef `.npkg` v3 Gate-17 admission
            let admitted = package_and_admit_candidate_npkg_v3(&CandidateAdmissionParams {
                cand,
                nssa_source: &source,
                frozen_nssa_source: &source,
                candidate_matches_frozen_spec: true,
                spec_id: spec_id_bytes,
                contract_id,
                abi_id,
                bref_base_env,
                isa_profile: target_isa_profile,
                latency_ns_per_call: latency_ns,
                prove_admitted: *prove_admitted,
            })?;

            // Lock 5: Stage verified blobs & promote strictly Pareto-dominant candidates into UCM frontier
            sharded
                .put_blob_verified(&admitted.npkg_blob, &admitted.npkg_bytes)
                .map_err(|e| format!("E_EVOLVE_STORE_PUT: {e}"))?;
            sharded
                .put_blob_verified(&admitted.proof_table_blob, &admitted.proof_table_bytes)
                .map_err(|e| format!("E_EVOLVE_STORE_PUT: {e}"))?;

            let is_proof_tier = matches!(
                admitted.pareto_handle,
                EvolveParetoCandidateHandle::ProofAdmitted(_)
            );
            let tier_label = admitted.pareto_handle.tier_label();
            let pareto_receipt = insert_evolve_pareto_handle(
                &mut sharded,
                current_pareto_root.as_ref(),
                admitted.pareto_handle,
            )?;

            if pareto_receipt.admitted_to_frontier() {
                promoted_count = promoted_count.saturating_add(1);
                if is_proof_tier {
                    proof_admitted_promoted_count = proof_admitted_promoted_count.saturating_add(1);
                }
                current_pareto_root = Some(pareto_receipt.new_pareto_root().clone());
            }

            if iter_idx == 0 {
                verdicts.push(EvolveCandidateVerdict {
                    profile: label.to_string(),
                    candidate_digest_blake3: cand.candidate_digest_blake3.clone(),
                    sound: true,
                    error_code: None,
                    vectors_tested,
                    vectors_passed,
                    code_bytes: cand.artifact.text_len,
                    static_stack_bound_bytes: cand.artifact.static_stack_bound_bytes,
                    latency_ns_per_call: latency_ns,
                    npkg_v3_blake3: Some(admitted.npkg_blob.to_hex()),
                    proof_table_blake3: Some(admitted.proof_table_blob.to_hex()),
                    code_binding_layout: admitted.bytearray_ref_report.code_layout().to_string(),
                    bytearray_ref_cic_steps: admitted.bytearray_ref_report.cic_steps(),
                    bytearray_ref_verify_us: admitted.bytearray_ref_report.verify_us(),
                    isa_tag: target_isa_tag.to_string(),
                    admission_tier: tier_label.to_string(),
                    admitted_to_frontier: pareto_receipt.admitted_to_frontier(),
                    evicted_dominated_count: pareto_receipt.evicted_dominated_count(),
                    peephole_fusions_total: cand.structural_witness.peephole_fusions_total,
                    swar_unrolled_4x_loops: cand.structural_witness.swar_unrolled_4x_loops,
                    simd_vector_sites: cand.structural_witness.simd_vector_sites,
                    avx2_instructions_emitted: cand.structural_witness.avx2_instructions_emitted,
                    counterexample: None,
                });
            }
        }
    }

    // Re-read frozen kernel `.nssa` from disk to prove zero spec mutation across evolution!
    let post_source = read_nssa_bounded(kernel_path)?;
    let post_prog =
        parse_store_world_ssa(&post_source).map_err(|e| format!("E_EVOLVE_POST_PARSE: {e}"))?;
    let (spec_id_after, _, _) = compute_store_world_4layer_identities(
        &post_prog,
        None,
        b"x86_64-avx2\0sysv_amd64_storeworld_4arg",
    )
    .map_err(|e| format!("E_EVOLVE_POST_SPEC_ID: {e}"))?;
    if spec_id_after != spec_id_bytes {
        return Err(format!(
            "{E_SPEC_WRITE_FORBIDDEN}: frozen spec_id mutated during evolve ({} -> {})",
            encode_hex(&spec_id_bytes),
            encode_hex(&spec_id_after)
        ));
    }

    // Verify ALL pre-existing ProofAdmitted incumbents survived untouched unless a genuine
    // Lean 4.35 behavioral ProofAdmitted candidate promoted (NEVER bypassed by --prove-admitted!).
    let final_frontier = load_pareto_frontier(
        &sharded,
        current_pareto_root.as_ref(),
        &spec_id_hex,
        target_isa_tag,
    )
    .map_err(|e| format!("E_EVOLVE_FRONTIER_LOAD: {e}"))?;
    let preserved_proof_admitted_count = pre_proof_admitted_blobs
        .iter()
        .filter(|required_blob| {
            final_frontier.iter().any(|c| {
                c.admission_tier() == ParetoAdmissionTier::ProofAdmitted
                    && c.npkg_blob_blake3() == *required_blob
            })
        })
        .count();
    if proof_admitted_promoted_count == 0
        && preserved_proof_admitted_count != pre_proof_admitted_blobs.len()
    {
        return Err(
            "E_EVOLVE_TIER_VIOLATION: ProofAdmitted incumbent was evicted by lower tier"
                .to_string(),
        );
    }

    // Commit updated WorldRootSnapshot atomically under WorldStoreLock
    let pareto_egraph_root_blake3 = current_pareto_root
        .as_ref()
        .map(|h| h.to_hex())
        .unwrap_or_default();
    let world_root_blake3 = if let Some(new_pareto) = current_pareto_root.as_ref() {
        let prev_pareto = current_world
            .as_ref()
            .and_then(|w| w.pareto_egraph_root().cloned());
        if prev_pareto.as_ref() != Some(new_pareto) {
            let commit_input = match current_world.as_ref() {
                Some(parent) => WorldRootCommitInput::next_from(
                    parent,
                    parent.spec_subgraph_root().cloned(),
                    Some(new_pareto.clone()),
                    parent.equiv_edges_root().cloned(),
                    parent.vein_promotions_blob().cloned(),
                )
                .map_err(|e| format!("E_EVOLVE_WORLD_COMMIT: {e}"))?,
                None => WorldRootCommitInput::genesis(None, Some(new_pareto.clone()), None, None),
            };
            let committed = commit_world_root(&mut sharded, commit_input)
                .map_err(|e| format!("E_EVOLVE_WORLD_COMMIT: {e}"))?;
            world_ref
                .compare_and_swap_under_lock(&world_lock, initial_world_root.as_ref(), &committed)
                .map_err(|e| format!("E_EVOLVE_WORLD_CAS: {e}"))?;
            let root_hex = committed.world_root_blake3().to_hex();
            current_world = Some(committed);
            let _ = &current_world;
            root_hex
        } else {
            initial_world_root
                .as_ref()
                .map(|h| h.to_hex())
                .unwrap_or_default()
        }
    } else {
        initial_world_root
            .as_ref()
            .map(|h| h.to_hex())
            .unwrap_or_default()
    };

    let best_code_final = if best_code_bytes == usize::MAX {
        baseline_code_bytes
    } else {
        best_code_bytes
    };
    let best_ns_final = if best_ns_per_call.is_finite() {
        best_ns_per_call
    } else {
        baseline_ns_per_call
    };
    let speedup_vs_baseline = if best_ns_final > 0.0 && baseline_ns_per_call > 0.0 {
        baseline_ns_per_call / best_ns_final
    } else {
        1.0
    };

    let clang_o3_ns_per_call = if *clang_compare {
        try_optional_clang_o3_comparison(&run_dir, frozen_prog.fn_name(), bench_len, *bench_iters)
    } else {
        None
    };
    let speedup_vs_clang_o3 = clang_o3_ns_per_call.and_then(|c_ns| {
        if best_ns_final > 0.0 {
            Some(c_ns / best_ns_final)
        } else {
            None
        }
    });

    let trust_role = if proof_admitted_promoted_count > 0 {
        "untrusted_evolve_pareto_orchestrator_gate17_proof_admitted"
    } else {
        "untrusted_evolve_pareto_orchestrator_gate17_integrity_admitted"
    };
    let mut receipt = EvolvePromotionReceipt {
        schema: EVOLVE_PROMOTION_RECEIPT_SCHEMA_V1.to_string(),
        trust_role: trust_role.to_string(),
        kernel_path: kernel_path.display().to_string(),
        fn_name: frozen_prog.fn_name().to_string(),
        spec_id: spec_id_hex.to_hex(),
        spec_id_preserved: true,
        iterations_completed: *iterations,
        bench_iters: *bench_iters,
        isa_tag: target_isa_tag.to_string(),
        baseline_code_bytes,
        best_code_bytes: best_code_final,
        code_bytes_saved: baseline_code_bytes.saturating_sub(best_code_final),
        baseline_ns_per_call,
        best_ns_per_call: best_ns_final,
        speedup_vs_baseline,
        best_profile,
        promoted_count,
        rejected_unsound_count,
        preserved_proof_admitted_incumbents: preserved_proof_admitted_count,
        world_root_blake3,
        pareto_egraph_root_blake3,
        frontier_len: final_frontier.len(),
        clang_o3_ns_per_call,
        speedup_vs_clang_o3,
        verdicts,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_evolve_receipt_blake3(&receipt);
    Ok(receipt)
}

// ============================================================================
// Autonomous Spec-to-Silicon Synthesis Foundry Loop
// ============================================================================

enum ExternalCandidateOutcome {
    Nssa(String),
    Malformed { raw_digest: String, reason: String },
}

struct ExternalCandidateSource {
    label: String,
    outcome: ExternalCandidateOutcome,
}

fn reject_symlink_ancestors(path: &Path, label: &str) -> Result<(), String> {
    let full = if path.is_absolute() {
        path.to_path_buf()
    } else {
        env::current_dir()
            .map_err(|e| format!("E_EVOLVE_IO: current_dir failed: {e}"))?
            .join(path)
    };
    let mut cur = PathBuf::new();
    for comp in full.components() {
        match comp {
            std::path::Component::RootDir => {
                cur.push(comp.as_os_str());
            }
            std::path::Component::Prefix(p) => {
                cur.push(p.as_os_str());
            }
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                cur.push("..");
                reject_symlink_if_exists_tagged(&cur, label, "E_EVOLVE_SYMLINK", "E_EVOLVE_IO")
                    .map_err(|(c, m)| format!("{c}: {m}"))?;
            }
            std::path::Component::Normal(seg) => {
                cur.push(seg);
                reject_symlink_if_exists_tagged(&cur, label, "E_EVOLVE_SYMLINK", "E_EVOLVE_IO")
                    .map_err(|(c, m)| format!("{c}: {m}"))?;
            }
        }
    }
    Ok(())
}

fn load_external_candidates_dir(dir: &Path) -> Result<Vec<ExternalCandidateSource>, String> {
    reject_symlink_ancestors(dir, "candidates dir")?;
    let meta = fs::symlink_metadata(dir)
        .map_err(|e| format!("E_EVOLVE_IO: stat `{}` failed: {e}", dir.display()))?;
    if !meta.file_type().is_dir() {
        return Err(format!(
            "E_EVOLVE_NOT_DIR: `--candidates-dir` `{}` must be a directory",
            dir.display()
        ));
    }
    let mut paths: Vec<PathBuf> = Vec::new();
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("E_EVOLVE_IO: read_dir `{}` failed: {e}", dir.display()))?;
    for entry_res in entries {
        let entry = entry_res.map_err(|e| format!("E_EVOLVE_IO: dir entry failed: {e}"))?;
        let p = entry.path();
        let ext = p.extension().and_then(|s| s.to_str()).unwrap_or("");
        if ext == "nssa" || ext == "nsrc" {
            paths.push(p);
        }
    }
    paths.sort();
    if paths.len() > MAX_FOUNDRY_EXTERNAL_CANDIDATES {
        return Err(format!(
            "E_EVOLVE_TOO_MANY_CANDIDATES: `{}` contains {} candidate files \
             (max {MAX_FOUNDRY_EXTERNAL_CANDIDATES})",
            dir.display(),
            paths.len()
        ));
    }
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let raw = read_nssa_bounded(&p)?;
        let stem = p
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("candidate")
            .to_string();
        let ext = p.extension().and_then(|s| s.to_str()).unwrap_or("");
        let outcome = if ext == "nsrc" {
            match lower_structured_to_nssa(&raw) {
                Ok(lowered) => ExternalCandidateOutcome::Nssa(lowered.nssa_source().to_string()),
                Err(e) => ExternalCandidateOutcome::Malformed {
                    raw_digest: blake3::hash(raw.as_bytes()).to_hex().to_string(),
                    reason: format!(
                        "{E_EVOLVE_CANDIDATE_UNSOUND}: structured candidate `{stem}` failed \
                         lowering: {}",
                        e.message()
                    ),
                },
            }
        } else {
            ExternalCandidateOutcome::Nssa(raw)
        };
        out.push(ExternalCandidateSource {
            label: format!("ext:{stem}"),
            outcome,
        });
    }
    Ok(out)
}

fn triage_candidate_ast_differential(
    candidate_label: &str,
    cand_prog: &StoreWorldSsaProgram,
    abi: &KernelAbiSpec,
    vectors: &[EvolveDiffVector],
    oracle: &[EvolveOutcome],
) -> Result<(), CounterexampleFeedback> {
    if cand_prog.arity() != 4 {
        return Err(CounterexampleFeedback {
            vector_index: 0,
            reason: format!(
                "{E_EVOLVE_CANDIDATE_UNSOUND}: candidate `{candidate_label}` arity {} != 4",
                cand_prog.arity()
            ),
            observed_rc: None,
            expected_rc: oracle.first().map(|o| o.rc),
            inputs: vectors
                .first()
                .map(build_vector_inputs_feedback)
                .unwrap_or_default(),
            z3_triage_summary: None,
        });
    }
    for (idx, (vec, exp)) in vectors.iter().zip(oracle.iter()).enumerate() {
        match eval_frozen_oracle(cand_prog, abi, vec) {
            Ok(obs) => {
                if obs != *exp {
                    return Err(CounterexampleFeedback {
                        vector_index: idx,
                        reason: format!(
                            "{E_EVOLVE_CANDIDATE_UNSOUND}: candidate `{candidate_label}` diverged \
                             in fast differential triage on vector {idx} \
                             (observed_rc={}, expected_rc={})",
                            obs.rc, exp.rc
                        ),
                        observed_rc: Some(obs.rc),
                        expected_rc: Some(exp.rc),
                        inputs: build_vector_inputs_feedback(vec),
                        z3_triage_summary: None,
                    });
                }
            }
            Err(e) => {
                return Err(CounterexampleFeedback {
                    vector_index: idx,
                    reason: format!(
                        "{E_EVOLVE_CANDIDATE_UNSOUND}: candidate `{candidate_label}` trapped in fast differential triage on vector {idx}: {e}"
                    ),
                    observed_rc: None,
                    expected_rc: Some(exp.rc),
                    inputs: build_vector_inputs_feedback(vec),
                    z3_triage_summary: None,
                });
            }
        }
    }
    Ok(())
}

fn try_z3_contract_triage(
    source: &str,
    cex: &mut CounterexampleFeedback,
    z3_queries_run: &mut usize,
) {
    let Ok(spec_block) = parse_contract_spec_block(source) else {
        return;
    };
    let z3_cfg = Z3OracleConfig::new().with_timeout_secs(2);
    if discover_z3_binary(&z3_cfg).is_none() {
        cex.z3_triage_summary = Some("z3_unavailable_differential_triage_only".to_string());
        return;
    }
    *z3_queries_run = z3_queries_run.saturating_add(1);
    match run_z3_contract_oracle(&spec_block, &z3_cfg) {
        Ok(report) => match report.verdict() {
            Z3OracleVerdict::Counterexample {
                bindings,
                failing_clause,
            } => {
                for (k, v) in bindings {
                    cex.inputs
                        .push((format!("z3:{k}"), i64::from_le_bytes(v.to_le_bytes())));
                }
                cex.z3_triage_summary = Some(format!("z3_counterexample:{failing_clause}"));
            }
            Z3OracleVerdict::UnsatHintOnly {
                checked_clauses,
                lean_hint_skeleton: _,
            } => {
                cex.z3_triage_summary = Some(format!("z3_unsat_clauses:{checked_clauses}"));
            }
            Z3OracleVerdict::Unknown { reason } => {
                cex.z3_triage_summary = Some(format!("z3_unknown:{reason}"));
            }
            Z3OracleVerdict::SolverUnavailable { searched: _ } => {
                cex.z3_triage_summary = Some("z3_unavailable".to_string());
            }
        },
        Err(e) => {
            cex.z3_triage_summary = Some(format!("z3_triage_err:{}", e.code));
        }
    }
}

/// Run the Autonomous Spec-to-Silicon Synthesis Foundry Loop (`noble evolve --synthesize`):
/// - Lock 1: Freeze `spec_id` / `ssa_blake3` (`E_SPEC_WRITE_FORBIDDEN` post-check).
/// - Multi-round candidate generation across the 4 lowering profiles + superopt schedule/peephole
///   exploration + optional external untrusted `.nssa`/`.nsrc` candidates (`--candidates-dir`).
/// - Millisecond differential boundary + optional Z3 `QF_BV` triage returning structured
///   [`CounterexampleFeedback`] (`Vec<(String, i64)>`) for every rejected candidate.
/// - Live Zen 5 hardware `PROT_NONE` + poisoned-stack (`0xA5A5A5A5DEADBEEF`) differential & timing
///   benchmark.
/// - O(1) `ByteArrayRef` verification (`< 500` CIC steps) + Gate-17 `verify_npkg_v3_embed_admitted`
///   replay + UCM Pareto frontier promotion + sealed [`SynthesisFoundryReceipt`].
pub fn run_autonomous_synthesis_foundry(
    config: &EvolveCliConfig,
) -> Result<SynthesisFoundryReceipt, String> {
    let EvolveCliConfig {
        kernel_path,
        store_dir,
        iterations: _,
        bench_iters,
        json: _,
        inject_mutant,
        clang_compare: _,
        prove_admitted,
        synthesize: _,
        max_rounds,
        z3_triage,
        compute_peer,
        candidates_dir,
    } = config;
    let rounds = (*max_rounds).clamp(1, 64);

    reject_symlink_if_exists_tagged(store_dir, "store dir", "E_EVOLVE_SYMLINK", "E_EVOLVE_IO")
        .map_err(|(c, m)| format!("{c}: {m}"))?;
    fs::create_dir_all(store_dir).map_err(|e| {
        format!(
            "E_EVOLVE_IO: failed creating `{}`: {e}",
            store_dir.display()
        )
    })?;
    let run_dir = store_dir.join("foundry-run");

    // Lock 1: Freeze canonical `.nssa` (`spec_id` / `ssa_blake3` pinned)
    let source = read_nssa_bounded(kernel_path)?;
    let frozen_prog = parse_store_world_ssa(&source).map_err(|e| format!("E_EVOLVE_PARSE: {e}"))?;
    if !frozen_prog.callees().is_empty()
        || !frozen_prog.sw_callees().is_empty()
        || !frozen_prog.sw_imports().is_empty()
    {
        return Err(format!(
            "E_EVOLVE_NON_LEAF: `{}` has external callees; foundry requires a leaf StoreWorld kernel",
            frozen_prog.fn_name()
        ));
    }
    if frozen_prog.arity() != 4 {
        return Err(format!(
            "E_EVOLVE_ARITY: `{}` must use 4-arg StoreWorld ABI (found arity={})",
            frozen_prog.fn_name(),
            frozen_prog.arity()
        ));
    }
    let (spec_id_bytes, contract_id, abi_id) = compute_store_world_4layer_identities(
        &frozen_prog,
        None,
        b"x86_64-avx2\0sysv_amd64_storeworld_4arg",
    )
    .map_err(|e| format!("E_EVOLVE_SPEC_ID: {e}"))?;
    let spec_id_hex = Blake3Hex32::from_bytes(spec_id_bytes);

    let abi = infer_kernel_abi_spec(&frozen_prog);
    let diff_vectors =
        generate_evolve_diff_vectors(&frozen_prog, &abi, DEFAULT_EVOLVE_DIFF_VECTORS);
    let mut oracle_outcomes = Vec::with_capacity(diff_vectors.len());
    for vec in &diff_vectors {
        oracle_outcomes.push(eval_frozen_oracle(&frozen_prog, &abi, vec)?);
    }

    let bench_len = abi.buf0_len.min(abi.buf1_len).min(256);
    let mut bench_vec = diff_vectors[0].clone();
    if frozen_prog.fn_name().contains("blake3") {
        bench_vec.op = 1;
        bench_vec.arg = 0;
    } else if frozen_prog.fn_name().contains("ct_verify")
        || frozen_prog.fn_name().contains("ct_root_eq")
    {
        bench_vec.op = 0;
        bench_vec.arg = 0;
    } else {
        bench_vec.op = 1;
        bench_vec.arg = bench_len as i64;
    }

    let bref_base_env = evolve_bytearray_ref_base_env()?;
    let target_isa_profile = NpkgCoreIsaProfile::X86_64Avx2;
    let target_isa_tag = target_isa_profile.as_str();

    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs"))
        .map_err(|e| format!("E_EVOLVE_STORE: {e}"))?;
    let write_barrier =
        StoreWriteBarrier::acquire(store_dir).map_err(|e| format!("E_EVOLVE_LOCK: {e}"))?;
    let world_lock = WorldStoreLock::acquire_under_barrier(store_dir, &write_barrier)
        .map_err(|e| format!("E_EVOLVE_LOCK: {e}"))?;
    let world_ref = AtomicWorldRootRef::open(store_dir.to_path_buf())
        .map_err(|e| format!("E_EVOLVE_STORE: {e}"))?;
    let initial_world_root = world_ref
        .read_current()
        .map_err(|e| format!("E_EVOLVE_STORE: {e}"))?;
    let mut current_world = match &initial_world_root {
        Some(root) => {
            Some(load_world_root(&sharded, root).map_err(|e| format!("E_EVOLVE_WORLD_LOAD: {e}"))?)
        }
        None => None,
    };
    let mut current_pareto_root = current_world
        .as_ref()
        .and_then(|w| w.pareto_egraph_root().cloned());

    let pre_proof_admitted_blobs: Vec<Blake3Hex32> = load_pareto_frontier(
        &sharded,
        current_pareto_root.as_ref(),
        &spec_id_hex,
        target_isa_tag,
    )
    .map_err(|e| format!("E_EVOLVE_FRONTIER_LOAD: {e}"))?
    .into_iter()
    .filter(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted)
    .map(|c| c.npkg_blob_blake3().clone())
    .collect();

    let external_sources = match candidates_dir {
        Some(dir) => load_external_candidates_dir(dir)?,
        None => Vec::new(),
    };

    let mut verdicts: Vec<EvolveCandidateVerdict> = Vec::new();
    let mut counterexamples: Vec<FoundryCandidateCounterexample> = Vec::new();
    let mut external_candidates_evaluated = 0usize;
    let mut sound_candidates_count = 0usize;
    let mut rejected_unsound_count = 0usize;
    let mut promoted_count = 0usize;
    let mut proof_admitted_promoted_count = 0usize;
    let mut z3_triage_queries = 0usize;
    let mut max_bytearray_ref_cic_steps = 0u64;
    let mut baseline_code_bytes = 0usize;
    let mut baseline_ns_per_call = 0.0f64;
    let mut best_code_bytes = usize::MAX;
    let mut best_ns_per_call = f64::INFINITY;
    let mut best_profile = LowerCandidateProfile::BaselineRegalloc.as_str().to_string();

    for round_idx in 0..rounds {
        let round_num = round_idx.saturating_add(1);
        let mut round_sources: Vec<(String, String, bool)> =
            vec![("frozen_spec".to_string(), source.clone(), false)];
        if round_idx == 0 {
            for ext in &external_sources {
                match &ext.outcome {
                    ExternalCandidateOutcome::Nssa(nssa) => {
                        round_sources.push((ext.label.clone(), nssa.clone(), true));
                    }
                    ExternalCandidateOutcome::Malformed { raw_digest, reason } => {
                        external_candidates_evaluated =
                            external_candidates_evaluated.saturating_add(1);
                        rejected_unsound_count = rejected_unsound_count.saturating_add(1);
                        let cex = CounterexampleFeedback {
                            vector_index: 0,
                            reason: reason.clone(),
                            observed_rc: None,
                            expected_rc: oracle_outcomes.first().map(|o| o.rc),
                            inputs: diff_vectors
                                .first()
                                .map(build_vector_inputs_feedback)
                                .unwrap_or_default(),
                            z3_triage_summary: None,
                        };
                        counterexamples.push(FoundryCandidateCounterexample {
                            round: round_num,
                            candidate_label: ext.label.clone(),
                            error_code: E_EVOLVE_CANDIDATE_UNSOUND.to_string(),
                            feedback: cex.clone(),
                        });
                        verdicts.push(EvolveCandidateVerdict {
                            profile: ext.label.clone(),
                            candidate_digest_blake3: raw_digest.clone(),
                            sound: false,
                            error_code: Some(E_EVOLVE_CANDIDATE_UNSOUND.to_string()),
                            vectors_tested: diff_vectors.len(),
                            vectors_passed: 0,
                            code_bytes: 0,
                            static_stack_bound_bytes: 0,
                            latency_ns_per_call: 0.0,
                            npkg_v3_blake3: None,
                            proof_table_blake3: None,
                            code_binding_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG.to_string(),
                            bytearray_ref_cic_steps: 0,
                            bytearray_ref_verify_us: 0,
                            isa_tag: target_isa_tag.to_string(),
                            admission_tier: "rejected_unsound".to_string(),
                            admitted_to_frontier: false,
                            evicted_dominated_count: 0,
                            peephole_fusions_total: 0,
                            swar_unrolled_4x_loops: 0,
                            simd_vector_sites: 0,
                            avx2_instructions_emitted: 0,
                            counterexample: Some(cex),
                        });
                    }
                }
            }
        }

        if round_idx == 0 && *inject_mutant {
            let hostile_code: [u8; 6] = [0xB8, 0x37, 0x13, 0x00, 0x00, 0xC3];
            match evaluate_candidate_against_oracle_detailed(
                &run_dir,
                "injected_hostile_mutant",
                &hostile_code,
                &abi,
                &diff_vectors,
                &oracle_outcomes,
            ) {
                Ok(_) => {
                    return Err(
                        "E_EVOLVE_MUTANT_SURVIVED: injected hostile candidate survived foundry"
                            .to_string(),
                    );
                }
                Err((_, mut cex)) => {
                    if *z3_triage {
                        try_z3_contract_triage(&source, &mut cex, &mut z3_triage_queries);
                    }
                    rejected_unsound_count = rejected_unsound_count.saturating_add(1);
                    counterexamples.push(FoundryCandidateCounterexample {
                        round: round_num,
                        candidate_label: "injected_hostile_mutant".to_string(),
                        error_code: E_EVOLVE_CANDIDATE_UNSOUND.to_string(),
                        feedback: cex.clone(),
                    });
                    verdicts.push(EvolveCandidateVerdict {
                        profile: "injected_hostile_mutant".to_string(),
                        candidate_digest_blake3: blake3::hash(&hostile_code).to_hex().to_string(),
                        sound: false,
                        error_code: Some(E_EVOLVE_CANDIDATE_UNSOUND.to_string()),
                        vectors_tested: diff_vectors.len(),
                        vectors_passed: 0,
                        code_bytes: hostile_code.len(),
                        static_stack_bound_bytes: 0,
                        latency_ns_per_call: 0.0,
                        npkg_v3_blake3: None,
                        proof_table_blake3: None,
                        code_binding_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG.to_string(),
                        bytearray_ref_cic_steps: 0,
                        bytearray_ref_verify_us: 0,
                        isa_tag: target_isa_tag.to_string(),
                        admission_tier: "rejected_unsound".to_string(),
                        admitted_to_frontier: false,
                        evicted_dominated_count: 0,
                        peephole_fusions_total: 0,
                        swar_unrolled_4x_loops: 0,
                        simd_vector_sites: 0,
                        avx2_instructions_emitted: 0,
                        counterexample: Some(cex),
                    });
                }
            }
        }

        for (src_label, src_nssa, is_external) in &round_sources {
            let mut candidate_matches_frozen_spec = !*is_external;
            if *is_external {
                external_candidates_evaluated = external_candidates_evaluated.saturating_add(1);
                let cand_prog = match parse_store_world_ssa(src_nssa) {
                    Ok(p) => p,
                    Err(e) => {
                        let cex = CounterexampleFeedback {
                            vector_index: 0,
                            reason: format!(
                                "{E_EVOLVE_CANDIDATE_UNSOUND}: external candidate `{src_label}` parse error: {e}"
                            ),
                            observed_rc: None,
                            expected_rc: oracle_outcomes.first().map(|o| o.rc),
                            inputs: diff_vectors
                                .first()
                                .map(build_vector_inputs_feedback)
                                .unwrap_or_default(),
                            z3_triage_summary: None,
                        };
                        rejected_unsound_count = rejected_unsound_count.saturating_add(1);
                        counterexamples.push(FoundryCandidateCounterexample {
                            round: round_num,
                            candidate_label: src_label.clone(),
                            error_code: E_EVOLVE_CANDIDATE_UNSOUND.to_string(),
                            feedback: cex.clone(),
                        });
                        verdicts.push(EvolveCandidateVerdict {
                            profile: src_label.clone(),
                            candidate_digest_blake3: blake3::hash(src_nssa.as_bytes())
                                .to_hex()
                                .to_string(),
                            sound: false,
                            error_code: Some(E_EVOLVE_CANDIDATE_UNSOUND.to_string()),
                            vectors_tested: diff_vectors.len(),
                            vectors_passed: 0,
                            code_bytes: 0,
                            static_stack_bound_bytes: 0,
                            latency_ns_per_call: 0.0,
                            npkg_v3_blake3: None,
                            proof_table_blake3: None,
                            code_binding_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG.to_string(),
                            bytearray_ref_cic_steps: 0,
                            bytearray_ref_verify_us: 0,
                            isa_tag: target_isa_tag.to_string(),
                            admission_tier: "rejected_unsound".to_string(),
                            admitted_to_frontier: false,
                            evicted_dominated_count: 0,
                            peephole_fusions_total: 0,
                            swar_unrolled_4x_loops: 0,
                            simd_vector_sites: 0,
                            avx2_instructions_emitted: 0,
                            counterexample: Some(cex),
                        });
                        continue;
                    }
                };
                candidate_matches_frozen_spec = cand_prog.ssa_blake3() == frozen_prog.ssa_blake3();
                if let Err(mut cex) = triage_candidate_ast_differential(
                    src_label,
                    &cand_prog,
                    &abi,
                    &diff_vectors,
                    &oracle_outcomes,
                ) {
                    if *z3_triage {
                        try_z3_contract_triage(src_nssa, &mut cex, &mut z3_triage_queries);
                    }
                    rejected_unsound_count = rejected_unsound_count.saturating_add(1);
                    counterexamples.push(FoundryCandidateCounterexample {
                        round: round_num,
                        candidate_label: src_label.clone(),
                        error_code: E_EVOLVE_CANDIDATE_UNSOUND.to_string(),
                        feedback: cex.clone(),
                    });
                    verdicts.push(EvolveCandidateVerdict {
                        profile: src_label.clone(),
                        candidate_digest_blake3: blake3::hash(src_nssa.as_bytes())
                            .to_hex()
                            .to_string(),
                        sound: false,
                        error_code: Some(E_EVOLVE_CANDIDATE_UNSOUND.to_string()),
                        vectors_tested: diff_vectors.len(),
                        vectors_passed: cex.vector_index,
                        code_bytes: 0,
                        static_stack_bound_bytes: 0,
                        latency_ns_per_call: 0.0,
                        npkg_v3_blake3: None,
                        proof_table_blake3: None,
                        code_binding_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG.to_string(),
                        bytearray_ref_cic_steps: 0,
                        bytearray_ref_verify_us: 0,
                        isa_tag: target_isa_tag.to_string(),
                        admission_tier: "rejected_unsound".to_string(),
                        admitted_to_frontier: false,
                        evicted_dominated_count: 0,
                        peephole_fusions_total: 0,
                        swar_unrolled_4x_loops: 0,
                        simd_vector_sites: 0,
                        avx2_instructions_emitted: 0,
                        counterexample: Some(cex),
                    });
                    continue;
                }
            }

            let portfolio = compile_store_world_ssa_portfolio(src_nssa, None)
                .map_err(|e| format!("E_EVOLVE_LOWER({src_label}): {e}"))?;

            for cand in &portfolio {
                let full_label = if *is_external {
                    format!("{src_label}:{}", cand.profile.as_str())
                } else {
                    cand.profile.as_str().to_string()
                };
                let eval_res = evaluate_candidate_against_oracle_detailed(
                    &run_dir,
                    &full_label,
                    &cand.artifact.text_bytes,
                    &abi,
                    &diff_vectors,
                    &oracle_outcomes,
                );
                let (vectors_tested, vectors_passed) = match eval_res {
                    Ok(counts) => counts,
                    Err((_, mut cex)) => {
                        if *z3_triage {
                            try_z3_contract_triage(src_nssa, &mut cex, &mut z3_triage_queries);
                        }
                        rejected_unsound_count = rejected_unsound_count.saturating_add(1);
                        counterexamples.push(FoundryCandidateCounterexample {
                            round: round_num,
                            candidate_label: full_label.clone(),
                            error_code: E_EVOLVE_CANDIDATE_UNSOUND.to_string(),
                            feedback: cex.clone(),
                        });
                        if round_idx == 0 {
                            verdicts.push(EvolveCandidateVerdict {
                                profile: full_label,
                                candidate_digest_blake3: cand.candidate_digest_blake3.clone(),
                                sound: false,
                                error_code: Some(E_EVOLVE_CANDIDATE_UNSOUND.to_string()),
                                vectors_tested: diff_vectors.len(),
                                vectors_passed: 0,
                                code_bytes: cand.artifact.text_len,
                                static_stack_bound_bytes: cand.artifact.static_stack_bound_bytes,
                                latency_ns_per_call: 0.0,
                                npkg_v3_blake3: None,
                                proof_table_blake3: None,
                                code_binding_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG.to_string(),
                                bytearray_ref_cic_steps: 0,
                                bytearray_ref_verify_us: 0,
                                isa_tag: target_isa_tag.to_string(),
                                admission_tier: "rejected_unsound".to_string(),
                                admitted_to_frontier: false,
                                evicted_dominated_count: 0,
                                peephole_fusions_total: cand
                                    .structural_witness
                                    .peephole_fusions_total,
                                swar_unrolled_4x_loops: cand
                                    .structural_witness
                                    .swar_unrolled_4x_loops,
                                simd_vector_sites: cand.structural_witness.simd_vector_sites,
                                avx2_instructions_emitted: cand
                                    .structural_witness
                                    .avx2_instructions_emitted,
                                counterexample: Some(cex),
                            });
                        }
                        continue;
                    }
                };

                let latency_ns = measure_candidate_ns_per_call(
                    &run_dir,
                    &cand.artifact.text_bytes,
                    &abi,
                    &bench_vec,
                    *bench_iters,
                )?;
                sound_candidates_count = sound_candidates_count.saturating_add(1);

                if !*is_external
                    && cand.profile == LowerCandidateProfile::BaselineRegalloc
                    && baseline_code_bytes == 0
                {
                    baseline_code_bytes = cand.artifact.text_len;
                    baseline_ns_per_call = latency_ns;
                }
                if cand.artifact.text_len < best_code_bytes {
                    best_code_bytes = cand.artifact.text_len;
                }
                if latency_ns < best_ns_per_call {
                    best_ns_per_call = latency_ns;
                    best_profile = full_label.clone();
                }

                // Track V15-P1: External candidates whose canonical alpha-normalized SSA differs
                // from `frozen_prog` may mint `ProofAdmitted` under `frozen_prog`'s `spec_id`
                // ONLY by discharging a Lean 4.35 `RelEquivIsaCert` proof (`cand ≡ frozen` AND
                // x86-64 machine bytes refine `cand` -> therefore refine `frozen`) replayed
                // through Gate-17 `FullIsaAdmit`. Any candidate failing relational equivalence
                // stays strictly `IntegrityAdmitted` (`step_bound = u64::MAX`, unable to evict
                // `ProofAdmitted` incumbents).
                let admitted = package_and_admit_candidate_npkg_v3(&CandidateAdmissionParams {
                    cand,
                    nssa_source: src_nssa,
                    frozen_nssa_source: &source,
                    candidate_matches_frozen_spec,
                    spec_id: spec_id_bytes,
                    contract_id,
                    abi_id,
                    bref_base_env,
                    isa_profile: target_isa_profile,
                    latency_ns_per_call: latency_ns,
                    prove_admitted: *prove_admitted,
                })?;
                max_bytearray_ref_cic_steps =
                    max_bytearray_ref_cic_steps.max(admitted.bytearray_ref_report.cic_steps());

                sharded
                    .put_blob_verified(&admitted.npkg_blob, &admitted.npkg_bytes)
                    .map_err(|e| format!("E_EVOLVE_STORE_PUT: {e}"))?;
                sharded
                    .put_blob_verified(&admitted.proof_table_blob, &admitted.proof_table_bytes)
                    .map_err(|e| format!("E_EVOLVE_STORE_PUT: {e}"))?;

                let is_proof_tier = matches!(
                    admitted.pareto_handle,
                    EvolveParetoCandidateHandle::ProofAdmitted(_)
                );
                let tier_label = admitted.pareto_handle.tier_label();
                let pareto_receipt = insert_evolve_pareto_handle(
                    &mut sharded,
                    current_pareto_root.as_ref(),
                    admitted.pareto_handle,
                )?;
                if pareto_receipt.admitted_to_frontier() {
                    promoted_count = promoted_count.saturating_add(1);
                    if is_proof_tier {
                        proof_admitted_promoted_count =
                            proof_admitted_promoted_count.saturating_add(1);
                    }
                    current_pareto_root = Some(pareto_receipt.new_pareto_root().clone());
                }

                if round_idx == 0 {
                    verdicts.push(EvolveCandidateVerdict {
                        profile: full_label,
                        candidate_digest_blake3: cand.candidate_digest_blake3.clone(),
                        sound: true,
                        error_code: None,
                        vectors_tested,
                        vectors_passed,
                        code_bytes: cand.artifact.text_len,
                        static_stack_bound_bytes: cand.artifact.static_stack_bound_bytes,
                        latency_ns_per_call: latency_ns,
                        npkg_v3_blake3: Some(admitted.npkg_blob.to_hex()),
                        proof_table_blake3: Some(admitted.proof_table_blob.to_hex()),
                        code_binding_layout: admitted
                            .bytearray_ref_report
                            .code_layout()
                            .to_string(),
                        bytearray_ref_cic_steps: admitted.bytearray_ref_report.cic_steps(),
                        bytearray_ref_verify_us: admitted.bytearray_ref_report.verify_us(),
                        isa_tag: target_isa_tag.to_string(),
                        admission_tier: tier_label.to_string(),
                        admitted_to_frontier: pareto_receipt.admitted_to_frontier(),
                        evicted_dominated_count: pareto_receipt.evicted_dominated_count(),
                        peephole_fusions_total: cand.structural_witness.peephole_fusions_total,
                        swar_unrolled_4x_loops: cand.structural_witness.swar_unrolled_4x_loops,
                        simd_vector_sites: cand.structural_witness.simd_vector_sites,
                        avx2_instructions_emitted: cand
                            .structural_witness
                            .avx2_instructions_emitted,
                        counterexample: None,
                    });
                }
            }
        }
    }

    // Re-read frozen spec from disk to enforce E_SPEC_WRITE_FORBIDDEN!
    let post_source = read_nssa_bounded(kernel_path)?;
    let post_prog =
        parse_store_world_ssa(&post_source).map_err(|e| format!("E_EVOLVE_POST_PARSE: {e}"))?;
    let (spec_id_after, _, _) = compute_store_world_4layer_identities(
        &post_prog,
        None,
        b"x86_64-avx2\0sysv_amd64_storeworld_4arg",
    )
    .map_err(|e| format!("E_EVOLVE_POST_SPEC_ID: {e}"))?;
    if spec_id_after != spec_id_bytes {
        return Err(format!(
            "{E_SPEC_WRITE_FORBIDDEN}: frozen spec_id mutated during synthesis foundry ({} -> {})",
            encode_hex(&spec_id_bytes),
            encode_hex(&spec_id_after)
        ));
    }

    let final_frontier = load_pareto_frontier(
        &sharded,
        current_pareto_root.as_ref(),
        &spec_id_hex,
        target_isa_tag,
    )
    .map_err(|e| format!("E_EVOLVE_FRONTIER_LOAD: {e}"))?;
    let preserved_proof_admitted_count = pre_proof_admitted_blobs
        .iter()
        .filter(|required_blob| {
            final_frontier.iter().any(|c| {
                c.admission_tier() == ParetoAdmissionTier::ProofAdmitted
                    && c.npkg_blob_blake3() == *required_blob
            })
        })
        .count();
    if proof_admitted_promoted_count == 0
        && preserved_proof_admitted_count != pre_proof_admitted_blobs.len()
    {
        return Err(
            "E_EVOLVE_TIER_VIOLATION: ProofAdmitted incumbent was evicted by lower tier"
                .to_string(),
        );
    }

    let pareto_egraph_root_blake3 = current_pareto_root
        .as_ref()
        .map(|h| h.to_hex())
        .unwrap_or_default();
    let world_root_blake3 = if let Some(new_pareto) = current_pareto_root.as_ref() {
        let prev_pareto = current_world
            .as_ref()
            .and_then(|w| w.pareto_egraph_root().cloned());
        if prev_pareto.as_ref() != Some(new_pareto) {
            let commit_input = match current_world.as_ref() {
                Some(parent) => WorldRootCommitInput::next_from(
                    parent,
                    parent.spec_subgraph_root().cloned(),
                    Some(new_pareto.clone()),
                    parent.equiv_edges_root().cloned(),
                    parent.vein_promotions_blob().cloned(),
                )
                .map_err(|e| format!("E_EVOLVE_WORLD_COMMIT: {e}"))?,
                None => WorldRootCommitInput::genesis(None, Some(new_pareto.clone()), None, None),
            };
            let committed = commit_world_root(&mut sharded, commit_input)
                .map_err(|e| format!("E_EVOLVE_WORLD_COMMIT: {e}"))?;
            world_ref
                .compare_and_swap_under_lock(&world_lock, initial_world_root.as_ref(), &committed)
                .map_err(|e| format!("E_EVOLVE_WORLD_CAS: {e}"))?;
            let root_hex = committed.world_root_blake3().to_hex();
            current_world = Some(committed);
            let _ = &current_world;
            root_hex
        } else {
            initial_world_root
                .as_ref()
                .map(|h| h.to_hex())
                .unwrap_or_default()
        }
    } else {
        initial_world_root
            .as_ref()
            .map(|h| h.to_hex())
            .unwrap_or_default()
    };

    let best_code_final = if best_code_bytes == usize::MAX {
        baseline_code_bytes
    } else {
        best_code_bytes
    };
    let best_ns_final = if best_ns_per_call.is_finite() {
        best_ns_per_call
    } else {
        baseline_ns_per_call
    };
    let speedup_vs_baseline = if best_ns_final > 0.0 && baseline_ns_per_call > 0.0 {
        baseline_ns_per_call / best_ns_final
    } else {
        1.0
    };

    let trust_role = if proof_admitted_promoted_count > 0 {
        "untrusted_synthesis_foundry_bytearray_ref_gate17_proof_admitted"
    } else {
        "untrusted_synthesis_foundry_bytearray_ref_gate17_integrity_admitted"
    };
    let mut receipt = SynthesisFoundryReceipt {
        schema: SYNTHESIS_FOUNDRY_RECEIPT_SCHEMA_V1.to_string(),
        trust_role: trust_role.to_string(),
        kernel_path: kernel_path.display().to_string(),
        fn_name: frozen_prog.fn_name().to_string(),
        spec_id: spec_id_hex.to_hex(),
        spec_id_preserved: true,
        rounds_completed: rounds,
        bench_iters: *bench_iters,
        z3_triage_enabled: *z3_triage,
        z3_triage_queries,
        compute_peer: compute_peer.clone(),
        prove_admitted: *prove_admitted,
        isa_tag: target_isa_tag.to_string(),
        external_candidates_evaluated,
        sound_candidates_count,
        rejected_unsound_count,
        promoted_count,
        preserved_proof_admitted_incumbents: preserved_proof_admitted_count,
        baseline_code_bytes,
        best_code_bytes: best_code_final,
        code_bytes_saved: baseline_code_bytes.saturating_sub(best_code_final),
        baseline_ns_per_call,
        best_ns_per_call: best_ns_final,
        speedup_vs_baseline,
        best_profile,
        max_bytearray_ref_cic_steps,
        world_root_blake3,
        pareto_egraph_root_blake3,
        frontier_len: final_frontier.len(),
        counterexamples,
        verdicts,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_synthesis_foundry_receipt_blake3(&receipt);
    Ok(receipt)
}
