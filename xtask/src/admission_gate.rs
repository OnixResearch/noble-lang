//! Gate 17: `.npkg` v3 admission stays bound to the exact code and the consumer's meaning.
//!
//! Audit findings C1/C2 were closed by making code binding a compile-time requirement:
//! `verify_npkg_v3_and_admit` takes an `NpkgV3AdmissionPolicy` whose statements and bindings
//! are required fields, only it mints `NpkgV3Admitted`, and RX sealing takes that type (or, in
//! the spec market and foundry, `NpkgV3CodeBound`). `compile_fail` doctests prove the types
//! reject the old shapes. This gate keeps all of that from being undone quietly:
//!
//! 1. Type tripwires: the policy fields stay required references, the proof types keep private
//!    fields and are minted only by their two functions, sealing APIs keep the proof types in
//!    their signatures, and the `compile_fail` proofs stay in place.
//! 2. Entry-point ledger: every non-test use of `verify_npkg_v3_and_admit` or
//!    `verify_npkg_v3_and_replay_code_bound` sits in a registered entry point, and each entry
//!    point's tests reference its refusal codes (swapped code, redefined meaning, missing
//!    binding or statement, unauthenticated where it authenticates).
//! 3. Ratchets: statement-only replay (`verify_npkg_v3_and_replay_nld1`) outside the core,
//!    every RX seal (`seal_rx_and_flush`), every direct use of the Verus W^X core's boolean seal
//!    (`wx_seal_rx_after_verify`) and unwitnessed TLB transition (`wx_mark_tlb_flushed`), and
//!    every minted OS seal or region are limited to reviewed sites, each with a reason, and
//!    stale entries fail too. Examples are scanned like production code: integrators copy them.
//! 4. Feature gates: the Cargo features that compile weaker paths (`unadmitted-raw-images`,
//!    `audited-os-exec-port`) stay out of every manifest but the reviewed ones, and the items
//!    they gate keep their `#[cfg]`.
//! 5. Non-Rust sources (C, headers, Python, TypeScript, JavaScript, Go) that name `PROT_EXEC`
//!    are listed file by file.
//!
//! Sources are read as text, but with literals and comments told apart (audit F3): a `//`
//! inside a string does not hide the rest of a line, a brace in a char literal does not end or
//! extend a `#[cfg(test)]` item, and a site belongs to the function whose body contains it, so
//! code after a function (a `macro_rules!`, a `const` function pointer) is `<module>` code.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::hygiene::{
    mask_rust_bytes, rel_str, rust_byte_classes, strip_cfg_test_and_line_comments, ByteClass,
};

/// An admission entry point and the refusal tests that must keep covering it.
pub struct AdmissionEntryPoint {
    pub file: &'static str,
    pub function: &'static str,
    pub tests: &'static [AttackTests],
}

/// Where an entry point's attack controls live.
pub enum AttackScope {
    /// The file's tests: from its first `#[cfg(test)]` or `#[cfg(all(test, ...))]` line, or the
    /// whole file under `tests/`. `use` lines and `//` comments do not count.
    Tests,
    /// Attack controls built into a production function (it fails unless each attack is refused
    /// with its code); the file's tests must call that function.
    BuiltInto(&'static str),
}

/// Refusal codes an entry point's attack controls must reference.
pub struct AttackTests {
    pub file: &'static str,
    pub scope: AttackScope,
    pub codes: &'static [&'static str],
}

const fn tests_in(file: &'static str, codes: &'static [&'static str]) -> AttackTests {
    AttackTests {
        file,
        scope: AttackScope::Tests,
        codes,
    }
}

/// A reviewed call site outside the typed admission path.
pub struct ReviewedSite {
    pub file: &'static str,
    pub function: &'static str,
    pub reason: &'static str,
}

/// A type or signature that carries the requirement.
pub struct TypeTripwire {
    pub file: &'static str,
    /// Item header, e.g. `pub fn verify_npkg_v3_and_admit` or `pub struct NpkgV3Admitted`.
    /// Functions are checked up to their body; structs include their body.
    pub item: &'static str,
    pub must_contain: &'static [&'static str],
    pub must_not_contain: &'static [&'static str],
    pub why: &'static str,
}

/// `compile_fail` doctests that prove the requirement, by file and error code.
pub struct CompileFailProof {
    pub file: &'static str,
    pub code: &'static str,
    pub min: usize,
}

const SWAP: &str = "E_NPKG_V3_CODE_BINDING_MISMATCH";
const MEANING: &str = "E_NPKG_V3_MEANING_CLOSURE_MISMATCH";
const MISSING_BINDING: &str = "E_NPKG_V3_BINDING_REQUIRED";
const MISSING_STATEMENT: &str = "E_NPKG_V3_UNBOUND_STATEMENT";
const UNAUTHENTICATED: &str = "E_NPKG_V3_UNAUTHENTICATED";

const CORE_FILE: &str = "crates/noble-verify-core/src/npkg_v3_core.rs";
const EVIDENCE_FILE: &str = "crates/noble-verify-core/src/evidence.rs";
const PORTS_FILE: &str = "crates/noble-verify-core/src/ports.rs";
const EMBED_FILE: &str = "crates/noble-embed/src/npkg_v3.rs";
const BAREMETAL_FILE: &str = "crates/noble-embed/src/baremetal_hotswap.rs";
const HOTSWAP_FILE: &str = "crates/noble-embed/src/spec_hotswap.rs";
const MARKET_FILE: &str = "crates/noble-store-core/src/spec_market.rs";
const FOUNDRY_FILE: &str = "tools/noble-iroh-store/src/foundry_daemon.rs";
const OS_EXEC_MEM_FILE: &str = "tools/noble-verify-abi/src/os_exec_memory.rs";
/// The foundry's live cycle runs its numbered attacks and fails unless each is refused.
const FOUNDRY_ATTACK_CYCLE: &str = "run_live_autonomous_foundry_cycle";

const ADMIT: &str = "verify_npkg_v3_and_admit";
const CODE_BOUND: &str = "verify_npkg_v3_and_replay_code_bound";
const REPLAY: &str = "verify_npkg_v3_and_replay_nld1";
const SEAL: &str = "seal_rx_and_flush";
const LEGACY_NPKG_VERIFY: &str = "verify_npkg_container_bytes";
const OS_SEAL_MINT: &str = "from_audited_os_seal";
const OS_REGION_MINT: &str = "from_audited_os_port";
const WX_SEAL: &str = "wx_seal_rx_after_verify";
const WX_FLUSH: &str = "wx_mark_tlb_flushed";
const MINT_AUTHORITY: &str = "mint_verified_authority";
/// The Verus W^X core defines the transitions (`noble-pcc-elf-core`) and re-exports them
/// (`noble-pcc-core`); uses inside those crates are its own proofs and tests, not sites.
const WX_CORE_PREFIXES: [&str; 2] = ["crates/noble-pcc-elf-core/", "crates/noble-pcc-core/"];
const STORE_LINKED_CORE_FILE: &str = "crates/noble-verify-core/src/store_linked.rs";
const MERKLE_WORLD_FILE: &str = "crates/noble-store-core/src/merkle_world.rs";

pub const ADMISSION_ENTRY_POINTS: &[AdmissionEntryPoint] = &[
    AdmissionEntryPoint {
        file: CORE_FILE,
        function: ADMIT,
        tests: &[tests_in(
            "crates/noble-verify-ext/tests/npkg_v3_code_binding.rs",
            &[
                SWAP,
                MEANING,
                MISSING_BINDING,
                MISSING_STATEMENT,
                UNAUTHENTICATED,
            ],
        )],
    },
    AdmissionEntryPoint {
        file: EMBED_FILE,
        function: "verify_npkg_v3_embed_admitted",
        tests: &[tests_in(
            "crates/noble-embed/tests/npkg_v3_admission_e2e.rs",
            &[
                SWAP,
                "EMBED_E_NPKG_V3_BINDING_REQUIRED",
                "EMBED_E_NPKG_V3_UNAUTHENTICATED",
                MISSING_BINDING,
                MISSING_STATEMENT,
                UNAUTHENTICATED,
            ],
        )],
    },
    AdmissionEntryPoint {
        file: "tools/noble-execd/src/admit.rs",
        function: "verify_npkg_v3_bytes_for_daemon",
        tests: &[tests_in(
            "tools/noble-execd/tests/execd_e2e.rs",
            &[SWAP, MISSING_BINDING, MISSING_STATEMENT],
        )],
    },
    AdmissionEntryPoint {
        file: "tools/noble-execd/src/agent_eval.rs",
        function: "admit_npkg_v3",
        tests: &[
            tests_in(
                "tools/noble-execd/tests/agent_eval_flagship_e2e.rs",
                &[SWAP, MEANING],
            ),
            tests_in(
                "tools/noble-execd/tests/agent_eval_refusal_e2e.rs",
                &[UNAUTHENTICATED],
            ),
        ],
    },
    AdmissionEntryPoint {
        file: "tools/noble-verify-abi/src/stdlib_cabi.rs",
        function: "noble_stdlib_admit_npkg_v3",
        tests: &[tests_in(
            "tools/noble-verify-abi/tests/stdlib_cabi_refusal_e2e.rs",
            &[
                "AbiStatus::NpkgV3CodeBindingMismatch",
                "AbiStatus::NpkgV3MeaningClosureMismatch",
                "AbiStatus::NpkgV3BindingRequired",
                "AbiStatus::NpkgV3Unauthenticated",
            ],
        )],
    },
    AdmissionEntryPoint {
        file: CORE_FILE,
        function: "verify_npkg_v3_and_admit_integrity_only",
        tests: &[tests_in(
            "tools/noble-verify-abi/tests/dogfood_d3_self_quine_e2e.rs",
            &["E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT"],
        )],
    },
    AdmissionEntryPoint {
        file: "tools/noble-verify-abi/src/dogfood_runtime.rs",
        function: "admit_and_seal_npkg_v3_integrity_only",
        tests: &[tests_in(
            "tools/noble-verify-abi/tests/dogfood_d3_self_quine_e2e.rs",
            &["E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT"],
        )],
    },
    AdmissionEntryPoint {
        file: "tools/noble-verify-abi/src/admit_minimal_bridge.rs",
        function: "noble_npkg_open_integrity_v3",
        tests: &[tests_in(
            "tools/noble-verify-abi/tests/admit_open_v3_e2e.rs",
            &[
                "AbiStatus::NpkgV3IntegrityOnlyNotIsaRefinement",
                "AbiStatus::NpkgV3CodeBindingMismatch",
            ],
        )],
    },
    AdmissionEntryPoint {
        file: "tools/noble-verify-abi/src/dogfood_runtime.rs",
        function: "admit_and_seal_npkg_v3",
        tests: &[tests_in(
            "tools/noble-verify-abi/tests/dogfood_d1_native_e2e.rs",
            &[
                SWAP,
                MEANING,
                MISSING_BINDING,
                MISSING_STATEMENT,
                UNAUTHENTICATED,
            ],
        )],
    },
    AdmissionEntryPoint {
        file: "tools/noble-iroh-store/src/superopt_market.rs",
        function: "submit_candidate_bao_stream",
        tests: &[tests_in(
            "tools/noble-iroh-store/tests/superopt_market_refusal_e2e.rs",
            &[SWAP, MISSING_BINDING, MISSING_STATEMENT],
        )],
    },
    AdmissionEntryPoint {
        file: "crates/noble-witness-check/src/con_ron_backstop.rs",
        function: "verify_npkg_v3_with_con_ron_backstop",
        tests: &[tests_in(
            "crates/noble-witness-check/tests/con_ron_online_backstop_e2e.rs",
            &[SWAP, MISSING_BINDING, MISSING_STATEMENT, UNAUTHENTICATED],
        )],
    },
    AdmissionEntryPoint {
        file: "crates/noble-witness-check/src/npkg_v3.rs",
        function: "run_verify_npkg_cli_dispatch",
        tests: &[tests_in(
            "tools/noble-iroh-store/tests/real_binary_witness_adapter_e2e.rs",
            &[
                SWAP,
                MEANING,
                MISSING_BINDING,
                MISSING_STATEMENT,
                UNAUTHENTICATED,
            ],
        )],
    },
    AdmissionEntryPoint {
        file: FOUNDRY_FILE,
        function: "evaluate_candidate",
        tests: &[AttackTests {
            file: FOUNDRY_FILE,
            scope: AttackScope::BuiltInto(FOUNDRY_ATTACK_CYCLE),
            codes: &[SWAP, MISSING_STATEMENT],
        }],
    },
    AdmissionEntryPoint {
        file: FOUNDRY_FILE,
        function: "build_npkg_v3_and_stream",
        tests: &[AttackTests {
            file: FOUNDRY_FILE,
            scope: AttackScope::BuiltInto(FOUNDRY_ATTACK_CYCLE),
            codes: &[SWAP, MISSING_STATEMENT],
        }],
    },
];

/// Statement-only replay outside `noble-verify-core`. Ratcheted to ONE standalone witness
/// reporting site; none can admit because admission needs `NpkgV3AdmissionPolicy` and sealing
/// needs a proof type.
pub const STATEMENT_ONLY_REPLAY_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: "crates/noble-witness-check/src/npkg_v3.rs",
    function: "verify_npkg_v3_with_nostd_replay",
    reason: "single standalone witness report; mints no admission and seals nothing",
}];

/// Every non-test function that seals pages RX (port implementations that only delegate to an
/// inner port are not sites). Ratcheted permanently to ONE single `SealPermit` funnel.
pub const RX_SEAL_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: CORE_FILE,
    function: "stage_and_seal_exec_port_with_permit",
    reason: "single canonical ExecMemoryPort RX-sealing funnel across the entire workspace; requires linear &SealPermit (compile_fail E0308) and re-checks sealed BLAKE3",
}];

/// Reviewed non-test sites in `crates/noble-embed/` that still invoke legacy v1/v2
/// `verify_npkg_container_bytes`. Ratcheted permanently to ZERO (`&[]`) — enforced by Gate 21.
pub const EMBED_LEGACY_NPKG_SITES: &[ReviewedSite] = &[];

/// Reviewed non-test sites allowed to mint `SealedExecRegion` via `from_audited_os_seal`.
pub const OS_SEAL_MINT_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: OS_EXEC_MEM_FILE,
    function: SEAL,
    reason:
        "audited POSIX mmap(RW)->mprotect(RX) + hardware AArch64/x86_64 I-cache coherency barrier",
}];

/// Reviewed non-test sites allowed to mint an `ExecRegionId` via `from_audited_os_port`.
pub const OS_REGION_MINT_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: OS_EXEC_MEM_FILE,
    function: "alloc_rw_pages",
    reason: "audited POSIX port: ids name regions it mapped RW itself",
}];

/// Direct calls of the Verus W^X core's boolean seal `wx_seal_rx_after_verify(slot,
/// admission_ok, bytes_hash_matched)` (audits F3 and F4). Ratcheted permanently to ONE single
/// private linear-`SealPermit` funnel inside `crates/noble-verify-core/src/npkg_v3_core.rs`
/// (Gate 21 enforces `WX_SEAL_SITES.len() == 1`). Every production caller must hold a linear
/// `SealPermit` minted from `NpkgV3Admitted`, `NpkgV3CodeBound`, or `NpkgV3IntegrityAdmitted`.
pub const WX_SEAL_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: CORE_FILE,
    function: "seal_slot_with_verified_permit",
    reason: "single repository-wide linear SealPermit funnel: permit is minted solely by NpkgV3Admitted / NpkgV3CodeBound / NpkgV3IntegrityAdmitted and staged bytes must match permit length & BLAKE3",
}];

/// Direct calls of the Verus W^X core's unwitnessed `wx_mark_tlb_flushed` (audit F4).
/// Ratcheted to ZERO sites across the entire repository (Gate 21 enforces `is_empty()`):
/// every production caller uses `wx_mark_tlb_flushed_with_witness` -> Verus-verified
/// `wx_mark_tlb_flushed_checked`, requiring an `IcacheFlushWitness` from an RX seal.
pub const WX_UNWITNESSED_FLUSH_SITES: &[ReviewedSite] = &[];

/// Reviewed non-test sites allowed to mint `ConsumerAuthorityToken` via
/// `ConsumerAdmissionPolicy::mint_verified_authority` (Fable 5.2 audit P1-1 ratchet).
pub const MINT_AUTHORITY_SITES: &[ReviewedSite] = &[
    ReviewedSite {
        file: "crates/noble-verify-ext/src/vcgen_refine_pipeline.rs",
        function: "mint_vcgen_authority",
        reason: "single VcGen pipeline funnel minting ConsumerAuthorityToken for statement construction and VerifiedTheoremRef replay",
    },
    ReviewedSite {
        file: "tools/noble-iroh-store/src/witness_adapter.rs",
        function: "mint_adapter_authority",
        reason: "single witness-adapter funnel minting ConsumerAuthorityToken after live noble-witness-check verification",
    },
];

/// Reviewed non-test files allowed to contain raw `mprotect(..., PROT_EXEC)`.
/// Ratcheted permanently to ONE single audited OS memory port (`tools/noble-verify-abi/src/os_exec_memory.rs`).
pub const RAW_MPROTECT_EXEC_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: OS_EXEC_MEM_FILE,
    function: SEAL,
    reason: "single audited OS ExecMemoryPort W^X RX seal followed immediately by AArch64/x86_64 I-cache barrier",
}];

pub const TYPE_TRIPWIRES: &[TypeTripwire] = &[
    TypeTripwire {
        file: CORE_FILE,
        item: "pub struct NpkgV3AdmissionPolicy",
        must_contain: &[
            "pub expected_statements: &'a BTreeMap<",
            "pub symbol_bindings: &'a BTreeMap<",
        ],
        must_not_contain: &["expected_statements: Option<", "symbol_bindings: Option<"],
        why: "admission statements and code bindings must stay required fields",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub struct NpkgV3CodeBound",
        must_contain: &["view: NpkgV3SpecVerifiedView<'a>,"],
        must_not_contain: &["pub "],
        why: "NpkgV3CodeBound must keep its single private field",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub struct NpkgV3Admitted",
        must_contain: &["code_bound: NpkgV3CodeBound<'a>,"],
        must_not_contain: &["pub "],
        why: "NpkgV3Admitted must keep its single private field",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub struct NpkgV3IntegrityAdmitted",
        must_contain: &["code_bound: NpkgV3CodeBound<'a>,"],
        must_not_contain: &["pub "],
        why: "NpkgV3IntegrityAdmitted must keep its single private field and stay distinct from NpkgV3Admitted",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub fn verify_npkg_v3_and_admit",
        must_contain: &[
            "policy: &NpkgV3AdmissionPolicy<'_>",
            "Result<NpkgV3Admitted<'a>, NpkgV3Error>",
        ],
        must_not_contain: &[],
        why: "admission must take NpkgV3AdmissionPolicy and return NpkgV3Admitted",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub fn verify_npkg_v3_and_replay_code_bound",
        must_contain: &[
            "policy: &NpkgV3AdmissionPolicy<'_>",
            "Result<NpkgV3CodeBound<'a>, NpkgV3Error>",
        ],
        must_not_contain: &[],
        why: "code-bound replay must take NpkgV3AdmissionPolicy and return NpkgV3CodeBound",
    },
    TypeTripwire {
        file: EMBED_FILE,
        item: "pub fn seal_admitted_npkg_v3_rx",
        must_contain: &["admitted: &NpkgV3Admitted<'_>"],
        must_not_contain: &[],
        why: "noble-embed RX sealing must take NpkgV3Admitted",
    },
    TypeTripwire {
        file: HOTSWAP_FILE,
        item: "fn seal_verified_code_rx",
        must_contain: &["admitted: &NpkgV3Admitted<'_>", "permit: &SealPermit"],
        must_not_contain: &["exec_code: &[u8]"],
        why: "hot-swap RX sealing must take NpkgV3Admitted and linear SealPermit, not raw bytes",
    },
    TypeTripwire {
        file: MARKET_FILE,
        item: "pub fn from_code_bound_replay",
        must_contain: &["code_bound: &NpkgV3CodeBound<'_>"],
        must_not_contain: &[],
        why: "spec-market replay evidence must come from NpkgV3CodeBound",
    },
    TypeTripwire {
        file: FOUNDRY_FILE,
        item: "pub struct HandleInstallPayload",
        must_contain: &["pub code_bound: &'a NpkgV3CodeBound<'a>,"],
        must_not_contain: &["&'a [u8]"],
        why: "foundry installs must carry NpkgV3CodeBound, not raw bytes",
    },
    TypeTripwire {
        file: PORTS_FILE,
        item: "pub struct IcacheFlushWitness",
        must_contain: &["barrier_kind: IcacheBarrierKind,"],
        must_not_contain: &["pub "],
        why: "IcacheFlushWitness must keep private fields so callers cannot forge an I-cache flush",
    },
    TypeTripwire {
        file: PORTS_FILE,
        item: "pub struct WxRegionTable",
        must_contain: &["regions: M<Id, WxTrackedRegion>,"],
        must_not_contain: &["pub "],
        why: "WxRegionTable must keep private fields so callers cannot forge W^X region state or bypass Verus transitions",
    },
    TypeTripwire {
        file: PORTS_FILE,
        item: "pub fn wx_mark_tlb_flushed_with_witness",
        must_contain: &["witness: &IcacheFlushWitness"],
        must_not_contain: &[],
        why: "TLB-flushed transition must require a sealed IcacheFlushWitness from RX sealing",
    },
    TypeTripwire {
        file: BAREMETAL_FILE,
        item: "pub fn load_admitted_npkg_v3",
        must_contain: &["admitted: &NpkgV3Admitted<'_>"],
        must_not_contain: &["npkg_bytes: &[u8]"],
        why: "bare-metal production .npkg loader must require NpkgV3Admitted, not raw bytes",
    },
    TypeTripwire {
        file: BAREMETAL_FILE,
        item: "pub fn mark_tlb_flushed",
        must_contain: &["flush: &IcacheFlushWitness"],
        must_not_contain: &[],
        why: "the bare-metal TLB-flushed transition must take a seal's IcacheFlushWitness (audit F4)",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub fn wx_seal_rx_for_admitted",
        must_contain: &["admitted: &NpkgV3Admitted<'_>", "staged_code: &[u8]"],
        must_not_contain: &[],
        why: "the typed W^X seal must take NpkgV3Admitted, not an admission boolean (audit F4)",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub struct SealPermit",
        must_contain: &[
            "exec_len: usize,",
            "exec_image_blake3: [u8; 32],",
            "provenance: SealPermitProvenance,",
        ],
        must_not_contain: &["pub "],
        why: "SealPermit must keep private fields so callers cannot forge an RX seal permit",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub fn wx_seal_rx_with_permit",
        must_contain: &["permit: &SealPermit", "staged_code: &[u8]"],
        must_not_contain: &["admission_ok: bool"],
        why: "permit-gated W^X RX sealing must take linear &SealPermit, never a boolean or raw bytes",
    },
    TypeTripwire {
        file: CORE_FILE,
        item: "pub fn stage_and_seal_exec_port_with_permit",
        must_contain: &["permit: &SealPermit", "staged_code: &[u8]"],
        must_not_contain: &["admission_ok: bool"],
        why: "canonical ExecMemoryPort RX-sealing funnel must require linear &SealPermit",
    },
    TypeTripwire {
        file: FOUNDRY_FILE,
        item: "fn seal_verified_code_rx",
        must_contain: &["permit: &SealPermit"],
        must_not_contain: &[],
        why: "foundry RX sealing must require linear &SealPermit before delegating to the canonical funnel",
    },
    TypeTripwire {
        file: BAREMETAL_FILE,
        item: "pub fn seal_rx_with_permit",
        must_contain: &["permit: &SealPermit", "capability: &AdmissionCapability"],
        must_not_contain: &[],
        why: "bare-metal permit-gated RX sealing must require linear &SealPermit and AdmissionCapability",
    },
    TypeTripwire {
        file: EVIDENCE_FILE,
        item: "pub struct VerifiedTheoremRef",
        must_contain: &[
            "theorem_ref: TheoremRef,",
            "replay_digest_blake3: [u8; 32],",
        ],
        must_not_contain: &["pub "],
        why: "VerifiedTheoremRef must keep private fields so callers cannot forge replay-backed theorem evidence",
    },
    TypeTripwire {
        file: EVIDENCE_FILE,
        item: "pub fn from_verified_replay",
        must_contain: &["verified_theorem: &VerifiedTheoremRef"],
        must_not_contain: &["theorem_ref: TheoremRef"],
        why: "replay-backed AdmissionCapability construction must require kernel-minted VerifiedTheoremRef",
    },
    TypeTripwire {
        file: STORE_LINKED_CORE_FILE,
        item: "pub struct StoreCasNode",
        must_contain: &["proof_admitted: bool,", "artifact_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "StoreCasNode must keep private fields so callers cannot forge a proof-admitted CAS DAG node outside .npkg v3",
    },
    TypeTripwire {
        file: EVIDENCE_FILE,
        item: "pub struct ConsumerAuthorityToken",
        must_contain: &["kind: AuthorityKind,", "statement_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "ConsumerAuthorityToken must keep private fields so callers cannot forge consumer-owned statement authority",
    },
    TypeTripwire {
        file: EVIDENCE_FILE,
        item: "pub struct AdmissionCapability",
        must_contain: &["profile: ReleaseProfile,", "capability_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "AdmissionCapability must keep private fields so callers cannot forge admission capabilities outside authorize()",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/release/receipt.rs",
        item: "pub struct ReleaseReceipt",
        must_contain: &["receipt_blake3: String"],
        must_not_contain: &["pub "],
        why: "ReleaseReceipt must keep private fields so external callers cannot forge Option B receipts",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/release/check.rs",
        item: "pub struct ReleaseEvidence",
        must_contain: &["export_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "ReleaseEvidence must keep private fields so external callers cannot forge triple-kernel evidence",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/release/option_b_sandbox.rs",
        item: "pub struct VerifiedOptionBExport",
        must_contain: &["base_closure_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedOptionBExport must keep private fields so external callers cannot forge verified Option B exports",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/release/spec_manifest.rs",
        item: "pub struct VerifiedSpecProfileManifest",
        must_contain: &["manifest_blake3_bytes: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedSpecProfileManifest must keep private fields so external callers cannot forge LMS-verified manifests",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/release/base_olean_stage.rs",
        item: "pub struct VerifiedBaseOleanStage",
        must_contain: &["staged_dir: String,"],
        must_not_contain: &["pub "],
        why: "VerifiedBaseOleanStage must keep private fields so external callers cannot forge staged base .olean closures",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/loader_image.rs",
        item: "pub struct LoaderImage",
        must_contain: &["bytes: Vec<u8>,", "image_blake3: [u8; 32],", "pt_loads: Vec<PtLoadEntry>,"],
        must_not_contain: &["pub "],
        why: "LoaderImage must keep private fields so external callers cannot forge validated ELF64 loader views",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/loader_image.rs",
        item: "pub struct RxRange",
        must_contain: &["image_blake3: [u8; 32],", "vaddr: u64,", "range_blake3: [u8; 32]"],
        must_not_contain: &["pub "],
        why: "RxRange must keep private fields so external callers cannot forge verified RX byte ranges",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/loader_image.rs",
        item: "pub struct VerifiedLmsDossierApproval",
        must_contain: &["dossier_blake3: String,", "lms_signature: VerifiedLmsSignature"],
        must_not_contain: &["pub "],
        why: "VerifiedLmsDossierApproval must keep private fields so external callers cannot forge LMS dossier approvals",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/pqc_lms.rs",
        item: "pub struct VerifiedLmsSignature",
        must_contain: &["root_hex: String,", "pubkey_blake3: String,", "signature_blake3: String"],
        must_not_contain: &["pub "],
        why: "VerifiedLmsSignature must keep private fields so external callers cannot forge LMS verification witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/pqc_lms.rs",
        item: "pub struct VerifiedHssAudit",
        must_contain: &["root_pubkey_blake3: String,", "level0_verification: VerifiedLmsSignature,", "level1_verification: VerifiedLmsSignature"],
        must_not_contain: &["pub "],
        why: "VerifiedHssAudit must keep private fields so external callers cannot forge HSS 2-level audit witnesses",
    },
    TypeTripwire {
        file: "crates/noble-witness-check/src/npkg.rs",
        item: "pub struct VerifiedNpkgWitness",
        must_contain: &["admitted: bool,", "independent_kernel_verified: bool,", "npkg_blake3: String,"],
        must_not_contain: &["pub "],
        why: "VerifiedNpkgWitness must keep private fields so external callers cannot forge admitted .npkg witnesses",
    },
    TypeTripwire {
        file: "crates/noble-witness-check/src/npkg/approval.rs",
        item: "pub struct VerifiedNpkgApprovalWitness",
        must_contain: &["spec_id: [u8; 32],", "so_blake3: [u8; 32],", "wx_clean: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedNpkgApprovalWitness must keep private fields so external callers cannot forge .npkg approval witnesses",
    },
    TypeTripwire {
        file: "crates/noble-witness-check/src/option_b.rs",
        item: "pub struct VerifiedOptionBExportWitness",
        must_contain: &["admitted: bool,", "independent_kernel_verified: bool,", "export_blake3: String,"],
        must_not_contain: &["pub "],
        why: "VerifiedOptionBExportWitness must keep private fields so external callers cannot forge Option B export witnesses",
    },
    TypeTripwire {
        file: "crates/noble-witness-check/src/npkg/pinned.rs",
        item: "pub struct PinnedSpecPolicy",
        must_contain: &["witness: WitnessPin,", "expected_abi_id: Option<[u8; 32]>,", "symbols: BTreeMap<String, PinnedSymbol>"],
        must_not_contain: &["pub "],
        why: "PinnedSpecPolicy must keep private fields so external callers cannot forge pinned spec manifests",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/npkg_v3_manifest_core.rs",
        item: "pub struct VerifiedManifestEntryWitness",
        must_contain: &["version: u32,", "symbol_digest: [u8; 32],", "meaning_digest: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedManifestEntryWitness must keep private fields so external callers cannot forge Verus manifest witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/option_b_receipt_core.rs",
        item: "pub struct VerifiedOptionBReceiptWitness",
        must_contain: &["nanoda_stack_bytes: u64,", "artifact_blake3: [u8; 32],", "export_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedOptionBReceiptWitness must keep private fields so external callers cannot forge Verus Option B receipt witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/option_b_base_stage_core.rs",
        item: "pub struct VerifiedBaseStagePolicyWitness",
        must_contain: &["dir_mode: u32,", "file_mode: u32,", "closure_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedBaseStagePolicyWitness must keep private fields so external callers cannot forge Verus base-stage policy witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/option_b_sandbox_policy_core.rs",
        item: "pub struct VerifiedSandboxPolicyWitness",
        must_contain: &["ro_mount_mask: u32,", "rw_mount_mask: u32,", "custody_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedSandboxPolicyWitness must keep private fields so external callers cannot forge Verus sandbox isolation witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_custody_core.rs",
        item: "pub struct VerifiedDepthWitness",
        must_contain: &["observed_rank: u8,", "required_rank: u8,"],
        must_not_contain: &["pub "],
        why: "VerifiedDepthWitness must keep private fields so external callers cannot forge Option B depth witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_custody_core.rs",
        item: "pub struct VerifiedStatementAuthorityWitness",
        must_contain: &["require_consumer: bool,", "is_consumer_generated: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedStatementAuthorityWitness must keep private fields so external callers cannot bypass consumer-generated statement authority",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_custody_core.rs",
        item: "pub struct VerifiedConRonJobsWitness",
        must_contain: &["jobs: u8,"],
        must_not_contain: &["pub "],
        why: "VerifiedConRonJobsWitness must keep private fields so external callers cannot bypass 1..=8 con-ron job bounds",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_custody_core.rs",
        item: "pub struct VerifiedOptionBCustodyWitness",
        must_contain: &["artifact_nonzero: bool,", "receipt_nonzero: bool,", "claim_matches_expected: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedOptionBCustodyWitness must keep private fields so external callers cannot forge 6-digest + 2-pin custody chain witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wasm_t2_admit_core.rs",
        item: "pub struct VerifiedWasmT2HeaderWitness",
        must_contain: &["module_len: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedWasmT2HeaderWitness must keep private fields so external callers cannot forge WASM T2 header witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wasm_t2_admit_core.rs",
        item: "pub struct VerifiedWasmT2DisclosureWitness",
        must_contain: &["tier: u8,", "disclosure_mask: u32,", "required_mask: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedWasmT2DisclosureWitness must keep private fields so external callers cannot omit mandatory HostJit/VerifiedInterp residual disclosures",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wasm_t2_admit_core.rs",
        item: "pub struct VerifiedWasmT2CustodyWitness",
        must_contain: &["module_digest_nonzero: bool,", "non_dev_ci_pubkey: bool,", "lms_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedWasmT2CustodyWitness must keep private fields so external callers cannot bypass WASM T2 LMS custody or dev-CI key firewall",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wasm_t2_admit_core.rs",
        item: "pub struct VerifiedWasmT2AdmitWitness",
        must_contain: &["header: VerifiedWasmT2HeaderWitness,", "disclosures: VerifiedWasmT2DisclosureWitness,", "custody: VerifiedWasmT2CustodyWitness,"],
        must_not_contain: &["pub "],
        why: "VerifiedWasmT2AdmitWitness must keep private fields so external callers cannot forge composite WASM T2 admission witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/reflective_promotion_core.rs",
        item: "pub struct VerifiedDepCutAblationWitness",
        must_contain: &["spec_nonzero: bool,", "irrelevant_cache_hit: bool,", "required_missing_rejected: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedDepCutAblationWitness must keep private fields so external callers cannot forge dependency-cut ablation witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/reflective_promotion_core.rs",
        item: "pub struct VerifiedPromotionGainWitness",
        must_contain: &["original_non_ws_bytes: u64,", "promoted_non_ws_bytes: u64,", "saved_non_ws_bytes: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedPromotionGainWitness must keep private fields so external callers cannot forge strictly subtractive promotion gain witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/reflective_promotion_core.rs",
        item: "pub struct VerifiedWhyProvenanceWitness",
        must_contain: &["copies: u64,", "est_removable_non_ws_bytes: u64,", "has_counterexample_if_removed: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedWhyProvenanceWitness must keep private fields so external callers cannot forge $ why provenance witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/lean_kernel_policy_core.rs",
        item: "pub struct VerifiedCicBudgetWitness",
        must_contain: &["fuel: u64,", "arena_nodes: u64,", "max_whnf_depth: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicBudgetWitness must keep private fields so external callers cannot forge bounded CIC replay budget witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/lean_kernel_policy_core.rs",
        item: "pub struct VerifiedCicOverlayWitness",
        must_contain: &["observed_axiom_mask: u32,", "base_closure_nonzero: bool,", "root_is_monomorphic_thm: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicOverlayWitness must keep private fields so external callers cannot bypass CIC overlay axiom isolation",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/lean_kernel_policy_core.rs",
        item: "pub struct VerifiedCicDeltaBindingWitness",
        must_contain: &["code_len: u64,", "code_digest_eq: bool,", "meaning_closure_eq: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicDeltaBindingWitness must keep private fields so external callers cannot forge code-bound delta-binding witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/elf_so_audit_core.rs",
        item: "pub struct VerifiedElfSoWxWitness",
        must_contain: &["exec_pt_load_count: u64,", "wx_clean: bool,", "dt_needed_count: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedElfSoWxWitness must keep private fields so external callers cannot forge ELF64 .so W^X/PT_DYNAMIC witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/elf_so_audit_core.rs",
        item: "pub struct VerifiedElfSoCoverageWitness",
        must_contain: &["exported_symbol_count: u64,", "trailing_padding_bytes: u64,", "unverified_text_bytes: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedElfSoCoverageWitness must keep private fields so external callers cannot forge ELF64 .so zero-gap coverage witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/elf_so_audit_core.rs",
        item: "pub struct VerifiedElfSoCustodyWitness",
        must_contain: &["so_digest_nonzero: bool,", "lms_verified: bool,", "static_only_no_dlopen: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedElfSoCustodyWitness must keep private fields so external callers cannot forge ELF64 .so detached custody witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cap_trampoline_core.rs",
        item: "pub struct VerifiedCapGrantWitness",
        must_contain: &["slot: u16,", "ops_mask: u8,", "active_grants_after: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedCapGrantWitness must keep private fields so external callers cannot forge capability grant-table admission witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cap_trampoline_core.rs",
        item: "pub struct VerifiedCapEffectWitness",
        must_contain: &["effect_op: u64,", "slot: u16,", "arg_len: u64,", "requires_host_grant: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedCapEffectWitness must keep private fields so external callers cannot forge typed capability effect authorization witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cap_trampoline_core.rs",
        item: "pub struct VerifiedCapKeyWitness",
        must_contain: &["key_len: u64,", "confined_relative_ascii: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedCapKeyWitness must keep private fields so external callers cannot forge confined capability path/key witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/linked_admission_core.rs",
        item: "pub struct VerifiedLinkedCalleeWitness",
        must_contain: &["code_len: u64,", "composed_stack_bytes: u64,", "call_depth_after: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedLinkedCalleeWitness must keep private fields so external callers cannot forge linked callee placement witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/linked_admission_core.rs",
        item: "pub struct VerifiedHotswapSubsumptionWitness",
        must_contain: &["new_generation: u64,", "new_stack_bytes: u64,", "new_ct_level: u8,"],
        must_not_contain: &["pub "],
        why: "VerifiedHotswapSubsumptionWitness must keep private fields so external callers cannot forge store hotswap subsumption witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/linked_admission_core.rs",
        item: "pub struct VerifiedQuorumUpgradeWitness",
        must_contain: &["profile_rank: u8,", "independent_kernels: u8,", "live_replayed: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedQuorumUpgradeWitness must keep private fields so external callers cannot forge triple-kernel quorum upgrade witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/stage1_boot_core.rs",
        item: "pub struct VerifiedStage1KernelWitness",
        must_contain: &["role_id: u8,", "code_len: u64,", "genesis_witness_count: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedStage1KernelWitness must keep private fields so external callers cannot forge Stage-1 kernel admission witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/stage1_boot_core.rs",
        item: "pub struct VerifiedStage1DispatchWitness",
        must_contain: &["role_id: u8,", "in_len: u64,", "out_len: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedStage1DispatchWitness must keep private fields so external callers cannot forge Stage-1 dispatch frame witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/stage1_boot_core.rs",
        item: "pub struct VerifiedStage1CutoverWitness",
        must_contain: &["role_id: u8,", "new_generation: u64,", "new_code_len: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedStage1CutoverWitness must keep private fields so external callers cannot forge Stage-1 hot-swap cutover witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/release/option_b_sandbox.rs",
        item: "pub struct OptionBSandboxPolicy",
        must_contain: &["cpu_seconds_cap: u64,", "wall_timeout_ms: u64,", "max_export_bytes: usize,"],
        must_not_contain: &["pub "],
        why: "OptionBSandboxPolicy must keep private fields so external callers cannot bypass Verus resource-limit validation",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/release/option_b_sandbox.rs",
        item: "pub struct OptionBReplayVerdict",
        must_contain: &["export_blake3: [u8; 32],", "nanoda_stack_size_bytes: u64,", "leanchecker_paranoid_passed: bool,"],
        must_not_contain: &["pub "],
        why: "OptionBReplayVerdict must keep private fields so external callers cannot forge triple-kernel replay verdicts",
    },
    TypeTripwire {
        file: "crates/noble-pcc/src/release/receipt.rs",
        item: "pub struct VerifiedLmsReceiptSignature",
        must_contain: &["live_replayed: bool,", "receipt_blake3: String,", "lms_signature: VerifiedLmsSignature"],
        must_not_contain: &["pub "],
        why: "VerifiedLmsReceiptSignature must keep private fields so external callers cannot forge offline LMS receipt authentications",
    },
    TypeTripwire {
        file: "crates/noble-embed/src/stage1_store_boot.rs",
        item: "pub struct Stage1AdmittedKernelHandle",
        must_contain: &["role: Stage1TcbRole,", "policy: Stage1DispatchPolicy,", "sealed_region: SealedExecRegion,"],
        must_not_contain: &["pub "],
        why: "Stage1AdmittedKernelHandle must keep private fields so external callers cannot forge Stage-0-admitted Stage-1 TCB kernel handles",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/cap_trampoline.rs",
        item: "pub struct GrantedCapHandle",
        must_contain: &["slot: u16,", "ops_mask: u8,"],
        must_not_contain: &["pub "],
        why: "GrantedCapHandle must keep private fields so external callers cannot forge capability-trampoline host grants",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/elf_view_core.rs",
        item: "pub struct VerifiedElfSectionTableWitness",
        must_contain: &["e_type: u16,", "shnum: usize,", "shstrndx: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedElfSectionTableWitness must keep private fields so external callers cannot forge ELF64 section-table bounds witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/elf_view_core.rs",
        item: "pub struct VerifiedPtDynamicPolicyWitness",
        must_contain: &["dyn_vaddr: u64,", "dyn_filesz: u64,", "mapped_bytes_equal: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedPtDynamicPolicyWitness must keep private fields so external callers cannot forge PT_DYNAMIC mapped-byte equality witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/elf_view_core.rs",
        item: "pub struct VerifiedStaticPvhPolicyWitness",
        must_contain: &["e_type: u16,", "all_paddr_eq_vaddr: bool,", "physical_non_overlap_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedStaticPvhPolicyWitness must keep private fields so external callers cannot forge static-PVH physical non-overlap witnesses",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/cap_trampoline_npkg.rs",
        item: "pub struct Stage0AdmittedShellStepKernel",
        must_contain: &["handle: Stage1AdmittedKernelHandle,", "port: &'a P,"],
        must_not_contain: &["pub "],
        why: "Stage0AdmittedShellStepKernel must keep private fields so external callers cannot forge Stage-0-admitted .npkg v3 shell step kernels",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        item: "pub struct Stage1PreAdmittedVerdict",
        must_contain: &["policy: Stage1DispatchPolicy,", "npkg_sym_count: u64,", "verdict_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "Stage1PreAdmittedVerdict must keep private fields so external callers cannot forge Stage-1 live 5-kernel pre-admission verdicts",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        item: "pub struct FirewallAllowPermit",
        must_contain: &["package_blake3: [u8; 32],", "generation: u64,", "remaining_budget: u64,"],
        must_not_contain: &["pub "],
        why: "FirewallAllowPermit must keep private fields so external callers cannot forge live .nssa firewall ALLOW permits",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        item: "pub struct FirewallHotSwapReceipt",
        must_contain: &["old_package_blake3: [u8; 32],", "old_region_revoked: bool,", "generation: u64,"],
        must_not_contain: &["pub "],
        why: "FirewallHotSwapReceipt must keep private fields so external callers cannot forge live firewall W^X hot-swap receipts",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/binary_delta_table_core.rs",
        item: "pub struct VerifiedNld1TableBoundsWitness",
        must_contain: &["version: u16,", "payload_len: usize,", "delta_decl_count: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedNld1TableBoundsWitness must keep private fields so external callers cannot forge NLD1 table bounds witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/binary_delta_table_core.rs",
        item: "pub struct VerifiedProducerLeanVersionWitness",
        must_contain: &["major: u16,", "minor: u16,", "patch: u16,"],
        must_not_contain: &["pub "],
        why: "VerifiedProducerLeanVersionWitness must keep private fields so external callers cannot forge Lean producer version witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/binary_delta_table_core.rs",
        item: "pub struct VerifiedBaseProfileAllowlistWitness",
        must_contain: &["entry_count: usize,", "strictly_ascending_ids: bool,", "unique_closures: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedBaseProfileAllowlistWitness must keep private fields so external callers cannot forge NLD1 base-profile allowlist witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/toolchain_loader_core.rs",
        item: "pub struct VerifiedToolchainPinWitness",
        must_contain: &["tool_kind: ToolchainToolKind,", "matches_release_pin: bool,", "enforced_pin: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedToolchainPinWitness must keep private fields so external callers cannot forge toolchain pin-custody witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/toolchain_loader_core.rs",
        item: "pub struct VerifiedLoaderRxRangeWitness",
        must_contain: &["vaddr: u64,", "file_offset: u64,", "slice_end: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedLoaderRxRangeWitness must keep private fields so external callers cannot forge LoaderImage RX slice witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/toolchain_loader_core.rs",
        item: "pub struct VerifiedDossierApprovalPolicyWitness",
        must_contain: &["dossier_blake3: [u8; 32],", "schema_verified: bool,", "signature_kind_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedDossierApprovalPolicyWitness must keep private fields so external callers cannot forge LMS dossier approval witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/witness_backstop_core.rs",
        item: "pub struct VerifiedNld1NdjsonRemapWitness",
        must_contain: &["name_base_offset: u64,", "total_decl_count: u64,", "output_bytes: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedNld1NdjsonRemapWitness must keep private fields so external callers cannot forge NLD1-to-NDJSON remap witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/witness_backstop_core.rs",
        item: "pub struct VerifiedConRonBackstopWitness",
        must_contain: &["con_ron_sha256_valid: bool,", "decls_checked: u64,", "replayed_symbol_count: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedConRonBackstopWitness must keep private fields so external callers cannot forge con-ron backstop replay witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/witness_backstop_core.rs",
        item: "pub struct VerifiedNpkgApprovalPolicyWitness",
        must_contain: &["envelope_version: u8,", "lms_typecode: u32,", "wx_clean: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedNpkgApprovalPolicyWitness must keep private fields so external callers cannot forge .npkg approval policy witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/ssa_merkle_roles_core.rs",
        item: "pub struct VerifiedSsaMerkleHeaderWitness",
        must_contain: &["arity: u32,", "num_slots: u32,", "ret_slot: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedSsaMerkleHeaderWitness must keep private fields so external callers cannot forge SSA Merkle header witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/ssa_merkle_roles_core.rs",
        item: "pub struct VerifiedSwImportRoleWitness",
        must_contain: &["arity: u8,", "readable_buf_count: u8,", "role_version_tag: u8,"],
        must_not_contain: &["pub "],
        why: "VerifiedSwImportRoleWitness must keep private fields so external callers cannot forge SwImportId role contract witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/ssa_merkle_roles_core.rs",
        item: "pub struct VerifiedSsaBuiltinCallWitness",
        must_contain: &["kind_tag: u8,", "leaf_idx: u8,", "static_stack_bytes: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedSsaBuiltinCallWitness must keep private fields so external callers cannot forge SSA builtin call witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/npkg_v3_parse_core.rs",
        item: "pub struct VerifiedNpkgV3HeaderLayoutWitness",
        must_contain: &["version: u32,", "total_file_len: u64,", "symtab_count: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedNpkgV3HeaderLayoutWitness must keep private fields so external callers cannot forge .npkg v3 header/section layout witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/npkg_v3_parse_core.rs",
        item: "pub struct VerifiedNpkgV3SymtabDepWitness",
        must_contain: &["symbol_count: usize,", "all_symbols_in_bounds: bool,", "exec_gaps_clean: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedNpkgV3SymtabDepWitness must keep private fields so external callers cannot forge .npkg v3 symtab/NDEP/NARC witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/npkg_v3_parse_core.rs",
        item: "pub struct VerifiedNpkgV3PolicyBindingWitness",
        must_contain: &["container_version: u32,", "host_arch_present: bool,", "authenticated: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedNpkgV3PolicyBindingWitness must keep private fields so external callers cannot forge .npkg v3 policy binding witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_dag_core.rs",
        item: "pub struct VerifiedExportDagMetaWitness",
        must_contain: &["version_major: u16,", "raw_export_bytes: usize,", "max_export_bytes: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedExportDagMetaWitness must keep private fields so external callers cannot forge Option B export metadata witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_dag_core.rs",
        item: "pub struct VerifiedExportDagDeclWitness",
        must_contain: &["decl_kind: ExportDeclKind,", "level_param_count: usize,", "safe_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedExportDagDeclWitness must keep private fields so external callers cannot forge Option B export declaration witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_dag_core.rs",
        item: "pub struct VerifiedBaseClosureAuditWitness",
        must_contain: &["axiom_mask: u8,", "decl_count: usize,", "closure_complete: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedBaseClosureAuditWitness must keep private fields so external callers cannot forge Option B base-closure audit witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/stmt_stage_core.rs",
        item: "pub struct VerifiedConsumerStmtSpecWitness",
        must_contain: &["artifact_len: usize,", "max_stack_bytes: u64,", "is_spec_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedConsumerStmtSpecWitness must keep private fields so external callers cannot forge consumer-owned Option B statement witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/stmt_stage_core.rs",
        item: "pub struct VerifiedLinkedCalleeStmtWitness",
        must_contain: &["callee_kind_tag: u8,", "target_offset: u64,", "placed_bytes_len: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedLinkedCalleeStmtWitness must keep private fields so external callers cannot forge linked-callee statement witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/stmt_stage_core.rs",
        item: "pub struct VerifiedBaseOleanManifestWitness",
        must_contain: &["schema_version_tag: u8,", "lean_path_verified: bool,", "manifest_digest_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedBaseOleanManifestWitness must keep private fields so external callers cannot forge base .olean manifest staging witnesses",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        item: "pub struct Stage1AdmittedFirewallKernel",
        must_contain: &["handle: Stage1AdmittedKernelHandle,", "generation: u64,"],
        must_not_contain: &["pub "],
        why: "Stage1AdmittedFirewallKernel must keep private fields so external callers cannot forge Stage-0-admitted .npkg v3 firewall kernels",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        item: "pub struct StoreRoutePermit",
        must_contain: &["package_blake3: [u8; 32],", "admitted_gen: u64,", "stack_bound_bytes: u64,"],
        must_not_contain: &["pub "],
        why: "StoreRoutePermit must keep private fields so external callers cannot forge live .nssa CAS store-routing permits",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        item: "pub struct StoreRouterHotSwapReceipt",
        must_contain: &["old_package_blake3: [u8; 32],", "old_region_revoked: bool,", "generation: u64,"],
        must_not_contain: &["pub "],
        why: "StoreRouterHotSwapReceipt must keep private fields so external callers cannot forge live store-router W^X hot-swap receipts",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_kernel_exec_core.rs",
        item: "pub struct VerifiedCicDefEqStepWitness",
        must_contain: &["steps_after: u64,", "depth: usize,", "structural_match: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicDefEqStepWitness must keep private fields so external callers cannot forge CIC def-eq step witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_kernel_exec_core.rs",
        item: "pub struct VerifiedCicInductiveDeclWitness",
        must_contain: &["decl_name: u32,", "num_params: u64,", "ctor_count: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicInductiveDeclWitness must keep private fields so external callers cannot forge CIC inductive declaration witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_kernel_exec_core.rs",
        item: "pub struct VerifiedCicTypeCheckEnvWitness",
        must_contain: &["checked_decls: usize,", "permitted_axiom_mask: u8,", "steps_used: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicTypeCheckEnvWitness must keep private fields so external callers cannot forge CIC environment typecheck witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/sandbox_preflight_core.rs",
        item: "pub struct VerifiedLeanPreflightWitness",
        must_contain: &["checked_bytes: usize,", "line_count: usize,", "preflight_passed: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedLeanPreflightWitness must keep private fields so external callers cannot forge Lean preflight scan witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/sandbox_preflight_core.rs",
        item: "pub struct VerifiedSandboxCrossingWitness",
        must_contain: &["verified_bytes: u64,", "max_bytes: u64,", "crossing_clean: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedSandboxCrossingWitness must keep private fields so external callers cannot forge sandbox output crossing witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/sandbox_preflight_core.rs",
        item: "pub struct VerifiedTripleKernelReplayWitness",
        must_contain: &["nanoda_stack_size_bytes: u64,", "con_ron_jobs: u8,", "leanchecker_paranoid_passed: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedTripleKernelReplayWitness must keep private fields so external callers cannot forge triple-kernel replay witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/evidence_admit_core.rs",
        item: "pub struct VerifiedEvidenceCustodyWitness",
        must_contain: &["independent_kernels: u8,", "nanoda_stack_size_bytes: u64,", "consumer_owned_statement: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedEvidenceCustodyWitness must keep private fields so external callers cannot forge evidence custody witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/evidence_admit_core.rs",
        item: "pub struct VerifiedTheoremBindingWitness",
        must_contain: &["checked_decls: usize,", "checked_theorems: usize,", "statement_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedTheoremBindingWitness must keep private fields so external callers cannot forge theorem binding witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/evidence_admit_core.rs",
        item: "pub struct VerifiedLinkedDagCompositionWitness",
        must_contain: &["depth: usize,", "composed_stack_bytes: u64,", "effective_isa_mask: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedLinkedDagCompositionWitness must keep private fields so external callers cannot forge linked-DAG composition witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/witness_verify_core.rs",
        item: "pub struct VerifiedWitnessNpkgPolicy",
        must_contain: &["auth_mode_code: u8,", "live_replay_required: bool,", "uncovered_text_bytes: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedWitnessNpkgPolicy must keep private fields so external callers cannot forge witness .npkg policy verdicts",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/witness_verify_core.rs",
        item: "pub struct VerifiedWitnessNpkgV3Gate",
        must_contain: &["release_mode: bool,", "dev_key_rejected: bool,", "independent_kernel_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedWitnessNpkgV3Gate must keep private fields so external callers cannot forge witness .npkg v3 gate verdicts",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/witness_verify_core.rs",
        item: "pub struct VerifiedWitnessOptionBGate",
        must_contain: &["manifest_ids_matched: bool,", "triple_kernel_quorum: bool,", "nanoda_stack_size_bytes: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedWitnessOptionBGate must keep private fields so external callers cannot forge witness Option B gate verdicts",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_typecheck_core.rs",
        item: "pub struct VerifiedCicInferWitness",
        must_contain: &["expr_id: u32,", "inferred_type_id: u32,", "checked_mode: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicInferWitness must keep private fields so external callers cannot forge CIC type-inference verdicts",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_typecheck_core.rs",
        item: "pub struct VerifiedCicRecursorWitness",
        must_contain: &["decl_name: u32,", "target_ind: u32,", "rules_checked: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicRecursorWitness must keep private fields so external callers cannot forge CIC recursor admissibility witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_typecheck_core.rs",
        item: "pub struct VerifiedCicDeltaCheckWitness",
        must_contain: &["base_closure_blake3: [u8; 32],", "delta_payload_blake3: [u8; 32],", "delta_checked_theorems: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicDeltaCheckWitness must keep private fields so external callers cannot forge CIC delta-check admission witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/optb_dag_env_core.rs",
        item: "pub struct VerifiedDagExprTableWitness",
        must_contain: &["name_count: usize,", "expr_count: usize,", "raw_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedDagExprTableWitness must keep private fields so external callers cannot forge Option B DAG table witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/optb_dag_env_core.rs",
        item: "pub struct VerifiedDagTheoremShapeWitness",
        must_contain: &["thm_name_id: u32,", "thm_type_blake3: [u8; 32],", "closure_complete: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedDagTheoremShapeWitness must keep private fields so external callers cannot forge Option B theorem-shape witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/optb_dag_env_core.rs",
        item: "pub struct VerifiedWitnessEnvelopeWitness",
        must_contain: &["has_allocation: bool,", "has_rewrite: bool,", "has_layout: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedWitnessEnvelopeWitness must keep private fields so external callers cannot forge witness-envelope custody witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_receipt_ledger_core.rs",
        item: "pub struct VerifiedBoundaryLedgerWitness",
        must_contain: &["is_option_b: bool,", "nanoda_stack_bytes: u64,", "digest_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedBoundaryLedgerWitness must keep private fields so external callers cannot forge boundary-ledger verification witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_receipt_ledger_core.rs",
        item: "pub struct VerifiedReceiptCustodyWitness",
        must_contain: &["artifact_blake3: [u8; 32],", "claim_id: [u8; 32],", "receipt_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedReceiptCustodyWitness must keep private fields so external callers cannot forge release-receipt custody witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_receipt_ledger_core.rs",
        item: "pub struct VerifiedReleaseCheckWitness",
        must_contain: &["artifact_blake3: [u8; 32],", "export_blake3: [u8; 32],", "consumer_stack_bound_eligible: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedReleaseCheckWitness must keep private fields so external callers cannot forge release-check admission witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/npkg_res_cli_core.rs",
        item: "pub struct VerifiedNpkgContainerWitness",
        must_contain: &["format: NpkgContainerFormat,", "total_file_len: u64,", "header_digest_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedNpkgContainerWitness must keep private fields so external callers cannot forge .npkg container structural witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/npkg_res_cli_core.rs",
        item: "pub struct VerifiedResourceBoundWitness",
        must_contain: &["unit_code: u8,", "no_placeholder_verified: bool,", "vars_declared_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedResourceBoundWitness must keep private fields so external callers cannot forge resource-bound proof witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/npkg_res_cli_core.rs",
        item: "pub struct VerifiedWitnessCliPolicyWitness",
        must_contain: &["schema_kind: ReceiptSchemaKindCore,", "nanoda_stack_size_bytes: u64,", "axioms_permitted: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedWitnessCliPolicyWitness must keep private fields so external callers cannot forge witness-check CLI policy witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_elf_cli_core.rs",
        item: "pub struct VerifiedPccCliPolicyWitness",
        must_contain: &["subcommand_tag: u8,", "arg_count: usize,", "supplied_pin_mask: u8,"],
        must_not_contain: &["pub "],
        why: "VerifiedPccCliPolicyWitness must keep private fields so external callers cannot forge PCC CLI policy witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_elf_cli_core.rs",
        item: "pub struct VerifiedToolchainPinWitness",
        must_contain: &["tool_kind_index: usize,", "matches_release_pin: bool,", "pin_enforced: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedToolchainPinWitness must keep private fields so external callers cannot forge toolchain pin witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_elf_cli_core.rs",
        item: "pub struct VerifiedSandboxOutputWitness",
        must_contain: &["export_blake3: [u8; 32],", "nanoda_stack_bytes: u64,", "crossing_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedSandboxOutputWitness must keep private fields so external callers cannot forge sandbox output witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/ssa_ast_recipe_core.rs",
        item: "pub struct VerifiedSsaParseWitness",
        must_contain: &["arity: usize,", "num_slots: usize,", "ret_slot: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedSsaParseWitness must keep private fields so external callers cannot forge .nssa parse witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/ssa_ast_recipe_core.rs",
        item: "pub struct VerifiedSsaMerkleWitness",
        must_contain: &["entry_pre_digest: [u8; 32],", "body_digest: [u8; 32],", "root_digest: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedSsaMerkleWitness must keep private fields so external callers cannot forge .nssa Merkle digest witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/ssa_ast_recipe_core.rs",
        item: "pub struct VerifiedRecipePlanWitness",
        must_contain: &["layer_digests_valid: bool,", "contract_match: bool,", "receipt_digest: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedRecipePlanWitness must keep private fields so external callers cannot forge recipe/WASM-T2 plan witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/store_lms_delta_core.rs",
        item: "pub struct VerifiedStoreCasDagWitness",
        must_contain: &["entry_count: u32,", "proof_admitted: bool,", "max_stack_bound_bytes: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedStoreCasDagWitness must keep private fields so external callers cannot forge Store CAS DAG witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/store_lms_delta_core.rs",
        item: "pub struct VerifiedLmsEnvelopeWitness",
        must_contain: &["levels: u32,", "is_dev_ci_key: bool,", "pubkey_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedLmsEnvelopeWitness must keep private fields so external callers cannot forge LMS/HSS envelope witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/store_lms_delta_core.rs",
        item: "pub struct VerifiedBinaryDeltaDecodeWitness",
        must_contain: &["wire_bytes_len: usize,", "expr_count: u32,", "decl_count: u32,"],
        must_not_contain: &["pub "],
        why: "VerifiedBinaryDeltaDecodeWitness must keep private fields so external callers cannot forge NLD1 binary-delta decode witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_ev_wc_core.rs",
        item: "pub struct VerifiedCicWhnfStepWitness",
        must_contain: &["steps_used: u64,", "max_steps: u64,", "permitted_axiom_mask: u8,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicWhnfStepWitness must keep private fields so external callers cannot forge CIC WHNF step witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_ev_wc_core.rs",
        item: "pub struct VerifiedEvidencePolicyWitness",
        must_contain: &["profile: CoreReleaseProfile,", "composed_stack_bytes: u64,", "checker_digest: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedEvidencePolicyWitness must keep private fields so external callers cannot forge evidence policy witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_ev_wc_core.rs",
        item: "pub struct VerifiedWitnessAuditVerdict",
        must_contain: &["admitted: bool,", "spec_verified: bool,", "statement_bound: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedWitnessAuditVerdict must keep private fields so external callers cannot forge witness audit verdicts",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_claim_spec_core.rs",
        item: "pub struct VerifiedClaimRegistryWitness",
        must_contain: &["claim_id: [u8; 32],", "spec_id: [u8; 32],", "artifact_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedClaimRegistryWitness must keep private fields so external callers cannot forge claim-registry witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_claim_spec_core.rs",
        item: "pub struct VerifiedSpecManifestWitness",
        must_contain: &["spec_id: [u8; 32],", "manifest_blake3: [u8; 32],", "max_stack_bytes: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedSpecManifestWitness must keep private fields so external callers cannot forge spec-manifest witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_claim_spec_core.rs",
        item: "pub struct VerifiedStmtBuilderWitness",
        must_contain: &["artifact_len: usize,", "max_stack_bytes: u64,", "is_spec_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedStmtBuilderWitness must keep private fields so external callers cannot forge Option B statement-builder witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pilot_port_res_core.rs",
        item: "pub struct VerifiedPilotBindingWitness",
        must_contain: &["artifact_blake3: [u8; 32],", "binding_blake3: [u8; 32],", "is_statement_bound: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedPilotBindingWitness must keep private fields so external callers cannot forge pilot-binding witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pilot_port_res_core.rs",
        item: "pub struct VerifiedExecPortPolicyWitness",
        must_contain: &["region_id_raw: u64,", "page_state: WxPageState,", "code_blake3: [u8; 32],"],
        must_not_contain: &["pub "],
        why: "VerifiedExecPortPolicyWitness must keep private fields so external callers cannot forge exec-port W^X policy witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pilot_port_res_core.rs",
        item: "pub struct VerifiedDeltaOverlayWitness",
        must_contain: &["base_closure_blake3: [u8; 32],", "base_decl_count: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedDeltaOverlayWitness must keep private fields so external callers cannot forge delta-overlay admission witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/dag_cic_env_core.rs",
        item: "pub struct VerifiedDagBuilderWitness",
        must_contain: &["raw_blake3: [u8; 32],", "expr_count: usize,", "decl_count: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedDagBuilderWitness must keep private fields so external callers cannot forge DAG builder witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/dag_cic_env_core.rs",
        item: "pub struct VerifiedCicEnvStateWitness",
        must_contain: &["base_decl_count: usize,", "permitted_axiom_mask: u8,", "steps_used: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicEnvStateWitness must keep private fields so external callers cannot forge CIC environment state witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/dag_cic_env_core.rs",
        item: "pub struct VerifiedEnvelopeCodecWitness",
        must_contain: &["present_section_mask: u8,", "digest_blake3: [u8; 32],", "eof_consumed: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedEnvelopeCodecWitness must keep private fields so external callers cannot forge witness-envelope codec witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/roles_ast_wc_core.rs",
        item: "pub struct VerifiedOsRolesWitness",
        must_contain: &["version: u8,", "arity: usize,", "consumes_permit: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedOsRolesWitness must keep private fields so external callers cannot forge .nssa os_roles witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/roles_ast_wc_core.rs",
        item: "pub struct VerifiedSsaAstStructureWitness",
        must_contain: &["arity: usize,", "frame_bytes: usize,", "static_stack_bound_bytes: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedSsaAstStructureWitness must keep private fields so external callers cannot forge .nssa AST structure witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/roles_ast_wc_core.rs",
        item: "pub struct VerifiedWitnessApprovalCore",
        must_contain: &["wx_clean: bool,", "axioms_permitted: bool,", "lms_authenticated: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedWitnessApprovalCore must keep private fields so external callers cannot forge witness approval witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/v3_delta_ev_core.rs",
        item: "pub struct VerifiedV3ReplayPlanWitness",
        must_contain: &["authenticated: bool,", "statement_bound: bool,", "code_bound: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedV3ReplayPlanWitness must keep private fields so external callers cannot forge .npkg v3 replay plan witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/v3_delta_ev_core.rs",
        item: "pub struct VerifiedDeltaReportWitness",
        must_contain: &["base_closure_blake3: [u8; 32],", "delta_payload_blake3: [u8; 32],", "code_bound_verified: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedDeltaReportWitness must keep private fields so external callers cannot forge binary delta replay witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/v3_delta_ev_core.rs",
        item: "pub struct VerifiedEvidenceDigestWitness",
        must_contain: &["digest_blake3: [u8; 32],", "checker_digest_blake3: [u8; 32],", "final_memory_ok: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedEvidenceDigestWitness must keep private fields so external callers cannot forge evidence digest witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/dag_cic_link_core.rs",
        item: "pub struct VerifiedDagDeclAuditWitness",
        must_contain: &["theorem_type_blake3: [u8; 32],", "closed_deps_verified: bool,", "decl_table_audited: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedDagDeclAuditWitness must keep private fields so external callers cannot forge Option B DAG audit witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/dag_cic_link_core.rs",
        item: "pub struct VerifiedCicDefEqCoreWitness",
        must_contain: &["checked_decls: usize,", "permitted_axiom_mask: u8,", "limits_validated: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedCicDefEqCoreWitness must keep private fields so external callers cannot forge CIC kernel report witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/dag_cic_link_core.rs",
        item: "pub struct VerifiedLinkedCallsiteWitness",
        must_contain: &["siblings_non_overlapping: bool,", "domains_subsumed: bool,", "leakage_checked: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedLinkedCallsiteWitness must keep private fields so external callers cannot forge linked callsite graph witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wc_pin_ssa_core.rs",
        item: "pub struct VerifiedPinnedManifestCore",
        must_contain: &["schema_version: u32,", "symbol_count: usize,", "all_stmt_pinned: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedPinnedManifestCore must keep private fields so external callers cannot forge pinned spec manifest v2 witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wc_pin_ssa_core.rs",
        item: "pub struct VerifiedConRonBackstopCore",
        must_contain: &["phase_tag: u8,", "sha256_valid: bool,", "replayed_symbol_count: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedConRonBackstopCore must keep private fields so external callers cannot forge con-ron backstop replay witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wc_pin_ssa_core.rs",
        item: "pub struct VerifiedSsaStmtCoreWitness",
        must_contain: &["arity: usize,", "frame_bytes: usize,", "static_stack_bound_bytes: usize,"],
        must_not_contain: &["pub "],
        why: "VerifiedSsaStmtCoreWitness must keep private fields so external callers cannot forge .nssa arena build witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_report_custody_core.rs",
        item: "pub struct VerifiedPccReportWitness",
        must_contain: &["image_blake3: [u8; 32],", "range_blake3: [u8; 32],", "all_checker_replayed: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedPccReportWitness must keep private fields so external callers cannot forge PCC report witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_report_custody_core.rs",
        item: "pub struct VerifiedCustodyChainWitness",
        must_contain: &["nix_store_anchored: bool,", "verified_pin_count: usize,", "unpinned_flags_clear: bool,"],
        must_not_contain: &["pub "],
        why: "VerifiedCustodyChainWitness must keep private fields so external callers cannot forge toolchain custody chain witnesses",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_report_custody_core.rs",
        item: "pub struct VerifiedBoundaryProbeWitness",
        must_contain: &["all_fully_verified: bool,", "total_obligations: u64,", "passed_obligations: u64,"],
        must_not_contain: &["pub "],
        why: "VerifiedBoundaryProbeWitness must keep private fields so external callers cannot forge Vermilion boundary probe witnesses",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        item: "pub struct Stage1AdmittedStoreRouterKernel",
        must_contain: &["handle: Stage1AdmittedKernelHandle,", "generation: u64,"],
        must_not_contain: &["pub "],
        why: "Stage1AdmittedStoreRouterKernel must keep private fields so external callers cannot forge Stage-0-admitted .npkg v3 store-router kernels",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct WorldRootSnapshot",
        must_contain: &[
            "world_root_blake3: Blake3Hex32,",
            "generation: u64,",
            "parent_world_root: Option<Blake3Hex32>,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "WorldRootSnapshot must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct SubgraphIndexReceipt",
        must_contain: &[
            "new_hamt_root: Blake3Hex32,",
            "nfd1_blob_blake3: Blake3Hex32,",
            "root_dag_digest: DagDigest,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "SubgraphIndexReceipt must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct ParetoCandidate",
        must_contain: &[
            "spec_id: Blake3Hex32,",
            "npkg_blob_blake3: Blake3Hex32,",
            "admission_tier: ParetoAdmissionTier,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "ParetoCandidate must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct AdmittedParetoCandidate",
        must_contain: &["candidate: ParetoCandidate,"],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "AdmittedParetoCandidate must keep its single private field so external callers cannot forge proof-admitted Pareto candidates",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub fn from_npkg_v3_admitted",
        must_contain: &["admitted: &NpkgV3Admitted<'_>", "npkg_bytes: &[u8]"],
        must_not_contain: &[],
        why: "AdmittedParetoCandidate construction must require live &NpkgV3Admitted and exact .npkg v3 bytes",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub fn insert_pareto_candidate",
        must_contain: &["candidate: AdmittedParetoCandidate"],
        must_not_contain: &["candidate: ParetoCandidate"],
        why: "production Pareto frontier insertion must require proof-carrying AdmittedParetoCandidate, never raw ParetoCandidate",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub fn insert_candidate",
        must_contain: &["candidate: AdmittedParetoCandidate"],
        must_not_contain: &["candidate: ParetoCandidate"],
        why: "ParetoFrontierTable::insert_candidate must require proof-carrying AdmittedParetoCandidate",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct ParetoCandidateReceipt",
        must_contain: &[
            "new_pareto_root: Blake3Hex32,",
            "frontier_key: Blake3Hex32,",
            "candidate_npkg_blake3: Blake3Hex32,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "ParetoCandidateReceipt must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct EquivEdgeRecord",
        must_contain: &[
            "lhs_spec: Blake3Hex32,",
            "rhs_spec: Blake3Hex32,",
            "edge_blob_blake3: Blake3Hex32,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "EquivEdgeRecord must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct EquivEdgeReceipt",
        must_contain: &[
            "new_equiv_root: Blake3Hex32,",
            "edge_key: Blake3Hex32,",
            "edge_blob_blake3: Blake3Hex32,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "EquivEdgeReceipt must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct ParetoCandidateMetrics",
        must_contain: &["step_bound: u64,", "ct_level: u8,", "dep_cut_mask: u64,"],
        must_not_contain: &["isa_tag", "code_bytes", "stack_bytes"],
        why: "ParetoCandidateMetrics must not accept caller-supplied isa_tag/code_bytes/stack_bytes (derived strictly from verified .npkg v3)",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub fn reconcile_world_from_peer_admitting",
        must_contain: &["Result<NpkgV3Admitted<'a>, StoreError>"],
        must_not_contain: &[],
        why: "reconcile_world_from_peer_admitting must require consumer-owned NpkgV3Admitted re-admission for any remote ProofAdmitted candidate",
    },
    TypeTripwire {
        file: MERKLE_WORLD_FILE,
        item: "pub struct ReconcileReceipt",
        must_contain: &[
            "blobs_transferred: usize,",
            "new_world_root: Blake3Hex32,",
            "new_generation: u64,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "ReconcileReceipt must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/bytearray_reflect_core.rs",
        item: "pub struct ByteArrayRefBindingWitness",
        must_contain: &[
            "code_len: u64,",
            "blake3_digest: [u8; 32],",
            "digest_matched: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "ByteArrayRefBindingWitness must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-ssa/src/structured_frontend.rs",
        item: "pub struct LoweredStructuredProgram",
        must_contain: &[
            "fn_name: String,",
            "nssa_source: String,",
            "ssa_blake3: Blake3Hex,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "LoweredStructuredProgram must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/rpc/protocol.rs",
        item: "pub struct VerifiedExecSession",
        must_contain: &[
            "is_authenticated: bool,",
            "is_execution_authorized: bool,",
            "is_live_replayed: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "VerifiedExecSession must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "tools/noble-execd/src/rpc/protocol.rs",
        item: "pub struct ExecJsonReceipt",
        must_contain: &[
            "admitted: bool,",
            "execution_authorized: bool,",
            "spec_verified: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "ExecJsonReceipt must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/evolve_cli.rs",
        item: "pub struct EvolvePromotionReceipt",
        must_contain: &[
            "spec_id: String,",
            "spec_id_preserved: bool,",
            "isa_tag: String,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "EvolvePromotionReceipt must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/release_bundle.rs",
        item: "pub struct VerifiedCodeBoundBundle",
        must_contain: &[
            "evidence_tier: &'static str,",
            "semantic_admission: bool,",
            "spec_verified: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "VerifiedCodeBoundBundle must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/ucm_prove_test_cli.rs",
        item: "pub struct BehavioralAutoProofWitness",
        must_contain: &[
            "checker_id: &'static str,",
            "step_bound: u64,",
            "toolchain_pinned: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "BehavioralAutoProofWitness must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_soundness_core.rs",
        item: "pub struct VerifiedPiAppWitness",
        must_contain: &[
            "fn_expr_id: u32,",
            "pi_dom_ty_id: u32,",
            "subst_cod_ty_id: u32,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "VerifiedPiAppWitness must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_soundness_core.rs",
        item: "pub struct VerifiedEnvExtensionWitness",
        must_contain: &[
            "base_len: usize,",
            "fresh_decl_id: u32,",
            "new_len: usize,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "VerifiedEnvExtensionWitness must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_soundness_core.rs",
        item: "pub struct VerifiedCicByteArrayAdmissionWitness",
        must_contain: &[
            "code_len: u64,",
            "code_digest: [u8; 32],",
            "bytearray_ref_bound: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "VerifiedCicByteArrayAdmissionWitness must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/evolve_cli.rs",
        item: "pub struct SynthesisFoundryReceipt",
        must_contain: &[
            "spec_id: String,",
            "spec_id_preserved: bool,",
            "rounds_completed: usize,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "SynthesisFoundryReceipt must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/native_refine_cli.rs",
        item: "pub struct ComposedExt6DagValidationReport",
        must_contain: &[
            "admitted: bool,",
            "execution_admitted: bool,",
            "acyclic_verified: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "ComposedExt6DagValidationReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/release_bundle.rs",
        item: "pub struct VerifiedByteArrayRefBundle",
        must_contain: &[
            "bytearray_ref_verified: bool,",
            "gate17_admitted: bool,",
            "max_cic_steps: u64,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "VerifiedByteArrayRefBundle must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/stdlib_ffi_pack.rs",
        item: "pub struct DropInPackAdmissionReport",
        must_contain: &[
            "admitted: bool,",
            "spec_verified: bool,",
            "npkg_blake3: String,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "DropInPackAdmissionReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/wasm_playground.rs",
        item: "pub struct PlaygroundResponse",
        must_contain: &[
            "lowered_nssa: String,",
            "ssa_blake3: String,",
            "z3_status: PlaygroundZ3Status,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "PlaygroundResponse must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-ssa/src/structured_frontend.rs",
        item: "pub struct LoweredStructuredUnit",
        must_contain: &[
            "entrypoint: String,",
            "topological_order: Vec<String>,",
            "structured_source_blake3: Blake3Hex,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "LoweredStructuredUnit must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-ssa/src/structured_frontend.rs",
        item: "pub struct ParSplitNativeDispatchPlan",
        must_contain: &[
            "parent_buf: String,",
            "total_len: u64,",
            "split_offset: u64,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "ParSplitNativeDispatchPlan must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "tools/noble-iroh-store/src/ucm_remote_compute.rs",
        item: "pub struct UcmRemoteEvolveReport",
        must_contain: &[
            "passed: bool,",
            "spec_id: String,",
            "cic_steps: u64,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "UcmRemoteEvolveReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "tools/noble-pack/src/verify_bundle.rs",
        item: "pub struct VerifyBundleSummary",
        must_contain: &[
            "admitted: bool,",
            "spec_verified: bool,",
            "independent_kernel_verified: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "VerifyBundleSummary must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/stdlib_ffi_pack.rs",
        item: "pub struct FfiPackVerifyReport",
        must_contain: &[
            "integrity_verified: bool,",
            "independent_kernel_verified: bool,",
            "admitted: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "FfiPackVerifyReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/stdlib_ffi_pack.rs",
        item: "pub struct CanonicalDropInSourcePinReport",
        must_contain: &[
            "admitted: bool,",
            "execution_admitted: bool,",
            "dropin_packs_source_blake3: String,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "CanonicalDropInSourcePinReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/stdlib_ffi_pack.rs",
        item: "pub struct CanonicalDropInPackBuildResult",
        must_contain: &[
            "build: DropInPackBuildResult,",
            "base_closure_blake3: String,",
            "toolchain_pinned: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "CanonicalDropInPackBuildResult must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/native_refine_cli.rs",
        item: "pub struct CanonicalIsaBasePinReport",
        must_contain: &[
            "admitted: bool,",
            "execution_admitted: bool,",
            "closure_blake3: String,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "CanonicalIsaBasePinReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/native_refine_cli.rs",
        item: "pub struct RelEquivElaboratedNld1Bundle",
        must_contain: &[
            "nld1_bytes: Vec<u8>,",
            "meaning_closure_blake3: [u8; 32],",
            "toolchain_pinned: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "RelEquivElaboratedNld1Bundle must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-tools/src/native_refine_cli.rs",
        item: "pub struct MultiIsaFatProofReport",
        must_contain: &[
            "base_closure_blake3: String,",
            "toolchain_pinned: bool,",
            "all_three_isas_verified: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MultiIsaFatProofReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-store-core/src/mantle_compat.rs",
        item: "pub struct MantleStoreEntryPath",
        must_contain: &[
            "hash_tag: String,",
            "package_name: String,",
            "hash_kind: MantleStoreHashKind,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MantleStoreEntryPath must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-store-core/src/mantle_compat.rs",
        item: "pub struct MantleProvV1StructuralRecord",
        must_contain: &[
            "version: u32,",
            "artifact_blake3: [u8; 32],",
            "hw_root_of_trust: MantleHwRootOfTrust,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MantleProvV1StructuralRecord must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-store-core/src/mantle_compat.rs",
        item: "pub struct MantleIrohBlobTicketRef",
        must_contain: &[
            "ticket_str: String,",
            "endpoint_id: [u8; 32],",
            "npkg_blake3: [u8; 32],",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MantleIrohBlobTicketRef must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-store-core/src/mantle_compat.rs",
        item: "pub struct MantleRepoManifestSummary",
        must_contain: &[
            "schema: String,",
            "devshell_nix_invocations_allowed: u64,",
            "manifest_blake3: Blake3Hex32,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MantleRepoManifestSummary must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "crates/noble-store-core/src/mantle_adapter.rs",
        item: "pub struct MantlePublishedNpkgV3",
        must_contain: &[
            "entry_dir: PathBuf,",
            "entry_name: String,",
            "npkg_blake3: Blake3Hex32,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MantlePublishedNpkgV3 must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "tools/noble-iroh-store/src/mantle_native_bridge.rs",
        item: "pub struct MantleAdoptedArtifactReport",
        must_contain: &[
            "schema: String,",
            "store_entry_path: PathBuf,",
            "origin_relocatable: bool,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MantleAdoptedArtifactReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "tools/noble-iroh-store/src/mantle_native_bridge.rs",
        item: "pub struct MantleTestCachedOutcome",
        must_contain: &[
            "test_name: String,",
            "key_digest: String,",
            "cache_hits: u64,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MantleTestCachedOutcome must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
    TypeTripwire {
        file: "tools/noble-iroh-store/src/mantle_native_bridge.rs",
        item: "pub struct MantleSbomReport",
        must_contain: &[
            "output_path: PathBuf,",
            "spec_version: String,",
            "sbom_blake3: Blake3Hex32,",
        ],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "MantleSbomReport must stay sealed against Deserialize, Default, pub fn new(, and public fields",
    },
];

pub const COMPILE_FAIL_PROOFS: &[CompileFailProof] = &[
    CompileFailProof {
        file: CORE_FILE,
        code: "E0063",
        min: 1,
    },
    CompileFailProof {
        file: CORE_FILE,
        code: "E0451",
        min: 4,
    },
    CompileFailProof {
        file: CORE_FILE,
        code: "E0308",
        min: 8,
    },
    CompileFailProof {
        file: CORE_FILE,
        code: "E0599",
        min: 1,
    },
    CompileFailProof {
        file: EVIDENCE_FILE,
        code: "E0451",
        min: 3,
    },
    CompileFailProof {
        file: EVIDENCE_FILE,
        code: "E0308",
        min: 2,
    },
    CompileFailProof {
        file: PORTS_FILE,
        code: "E0451",
        min: 2,
    },
    CompileFailProof {
        file: PORTS_FILE,
        code: "E0308",
        min: 1,
    },
    CompileFailProof {
        file: PORTS_FILE,
        code: "E0599",
        min: 1,
    },
    CompileFailProof {
        file: STORE_LINKED_CORE_FILE,
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: EMBED_FILE,
        code: "E0308",
        min: 2,
    },
    CompileFailProof {
        file: EMBED_FILE,
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: EMBED_FILE,
        code: "E0599",
        min: 1,
    },
    CompileFailProof {
        file: BAREMETAL_FILE,
        code: "E0308",
        min: 2,
    },
    CompileFailProof {
        file: BAREMETAL_FILE,
        code: "E0599",
        min: 1,
    },
    CompileFailProof {
        file: BAREMETAL_FILE,
        code: "E0061",
        min: 1,
    },
    CompileFailProof {
        file: MARKET_FILE,
        code: "E0308",
        min: 1,
    },
    CompileFailProof {
        file: FOUNDRY_FILE,
        code: "E0308",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-store-core/src/ouroboros_store.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-store-core/src/ouroboros_store.rs",
        code: "E0277",
        min: 2,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/ouroboros_binding_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/binary_delta_core.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/option_b_ndjson_core.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/npkg_v3_seal_core.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/ssa_definit_core.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/npkg_v3_manifest_core.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/option_b_receipt_core.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-witness-check/src/npkg/pinned.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc/src/release/receipt.rs",
        code: "E0451",
        min: 2,
    },
    CompileFailProof {
        file: "crates/noble-pcc/src/release/receipt.rs",
        code: "E0277",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc/src/release/check.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc/src/release/option_b_sandbox.rs",
        code: "E0451",
        min: 3,
    },
    CompileFailProof {
        file: "crates/noble-pcc/src/release/spec_manifest.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc/src/release/base_olean_stage.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/option_b_base_stage_core.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/option_b_sandbox_policy_core.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/option_b_sandbox_policy_core.rs",
        code: "E0277",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_custody_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wasm_t2_admit_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/reflective_promotion_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/lean_kernel_policy_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/elf_so_audit_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cap_trampoline_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/linked_admission_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/stage1_boot_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/elf_view_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/binary_delta_table_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/toolchain_loader_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/witness_backstop_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/ssa_merkle_roles_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/npkg_v3_parse_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/option_b_dag_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/stmt_stage_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_kernel_exec_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/sandbox_preflight_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/evidence_admit_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/witness_verify_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_typecheck_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/optb_dag_env_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_receipt_ledger_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/npkg_res_cli_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_elf_cli_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/ssa_ast_recipe_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/store_lms_delta_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_ev_wc_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_claim_spec_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pilot_port_res_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/dag_cic_env_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/roles_ast_wc_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/v3_delta_ev_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/dag_cic_link_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/wc_pin_ssa_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/pcc_report_custody_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc/src/loader_image.rs",
        code: "E0451",
        min: 3,
    },
    CompileFailProof {
        file: "crates/noble-pcc/src/pqc_lms.rs",
        code: "E0451",
        min: 2,
    },
    CompileFailProof {
        file: "crates/noble-witness-check/src/npkg.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-witness-check/src/npkg/approval.rs",
        code: "E0451",
        min: 2,
    },
    CompileFailProof {
        file: "crates/noble-witness-check/src/option_b.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "tools/noble-execd/src/admit.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "tools/noble-execd/src/admit.rs",
        code: "E0599",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-embed/src/stage1_store_boot.rs",
        code: "E0451",
        min: 3,
    },
    CompileFailProof {
        file: "crates/noble-embed/src/stage1_store_boot.rs",
        code: "E0599",
        min: 1,
    },
    CompileFailProof {
        file: "tools/noble-execd/src/cap_trampoline.rs",
        code: "E0451",
        min: 2,
    },
    CompileFailProof {
        file: "tools/noble-execd/src/cap_trampoline_npkg.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "tools/noble-execd/src/cap_trampoline_npkg.rs",
        code: "E0599",
        min: 1,
    },
    CompileFailProof {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        code: "E0451",
        min: 8,
    },
    CompileFailProof {
        file: "tools/noble-execd/src/stage1_admit_gate.rs",
        code: "E0599",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-verify-ext/src/flat_ssa_dag.rs",
        code: "E0451",
        min: 3,
    },
    CompileFailProof {
        file: "crates/noble-store-core/src/flat_dag_store.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: MERKLE_WORLD_FILE,
        code: "E0451",
        min: 8,
    },
    CompileFailProof {
        file: MERKLE_WORLD_FILE,
        code: "E0308",
        min: 5,
    },
    CompileFailProof {
        file: MERKLE_WORLD_FILE,
        code: "E0624",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-store-core/src/local_disk.rs",
        code: "E0308",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/bytearray_reflect_core.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-pcc-elf-core/src/tcb_parsers/cic_soundness_core.rs",
        code: "E0451",
        min: 5,
    },
    CompileFailProof {
        file: "crates/noble-ssa/src/structured_frontend.rs",
        code: "E0451",
        min: 3,
    },
    CompileFailProof {
        file: "crates/noble-ssa/src/par_split_mut.rs",
        code: "E0451",
        min: 5,
    },
    CompileFailProof {
        file: "tools/noble-execd/src/rpc/protocol.rs",
        code: "E0451",
        min: 2,
    },
    CompileFailProof {
        file: "crates/noble-tools/src/evolve_cli.rs",
        code: "E0451",
        min: 4,
    },
    CompileFailProof {
        file: "crates/noble-tools/src/release_bundle.rs",
        code: "E0451",
        min: 2,
    },
    CompileFailProof {
        file: "crates/noble-tools/src/ucm_prove_test_cli.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-tools/src/stdlib_ffi_pack.rs",
        code: "E0451",
        min: 6,
    },
    CompileFailProof {
        file: "crates/noble-tools/src/stdlib_ffi_pack.rs",
        code: "E0616",
        min: 2,
    },
    CompileFailProof {
        file: "crates/noble-tools/src/native_refine_cli.rs",
        code: "E0451",
        min: 3,
    },
    CompileFailProof {
        file: "crates/noble-tools/src/native_refine_cli.rs",
        code: "E0616",
        min: 3,
    },
    CompileFailProof {
        file: "tools/noble-pack/src/verify_bundle.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-tools/src/wasm_playground.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "tools/noble-iroh-store/src/ucm_remote_compute.rs",
        code: "E0451",
        min: 4,
    },
    CompileFailProof {
        file: "crates/noble-store-core/src/mantle_compat.rs",
        code: "E0451",
        min: 4,
    },
    CompileFailProof {
        file: "crates/noble-store-core/src/mantle_compat.rs",
        code: "E0616",
        min: 4,
    },
    CompileFailProof {
        file: "crates/noble-store-core/src/mantle_adapter.rs",
        code: "E0451",
        min: 1,
    },
    CompileFailProof {
        file: "crates/noble-store-core/src/mantle_adapter.rs",
        code: "E0616",
        min: 1,
    },
    CompileFailProof {
        file: "tools/noble-iroh-store/src/mantle_native_bridge.rs",
        code: "E0451",
        min: 3,
    },
    CompileFailProof {
        file: "tools/noble-iroh-store/src/mantle_native_bridge.rs",
        code: "E0616",
        min: 3,
    },
];

/// Proof/permit types and the ONLY functions allowed to build each with a struct literal.
const MINTS: &[(&str, &str, &[&str])] = &[
    (CORE_FILE, "NpkgV3CodeBound", &[CODE_BOUND]),
    (CORE_FILE, "NpkgV3Admitted", &[ADMIT]),
    (
        CORE_FILE,
        "NpkgV3IntegrityAdmitted",
        &["verify_npkg_v3_and_admit_integrity_only"],
    ),
    (
        CORE_FILE,
        "SealPermit",
        &[
            "mint_seal_permit",
            "mint_code_bound_seal_permit",
            "mint_integrity_seal_permit",
        ],
    ),
    (
        EVIDENCE_FILE,
        "VerifiedTheoremRef",
        &["from_checked_export", "from_binary_delta_report"],
    ),
    (
        MERKLE_WORLD_FILE,
        "WorldRootSnapshot",
        &["commit_world_root", "load_world_root"],
    ),
    (
        MERKLE_WORLD_FILE,
        "SubgraphIndexReceipt",
        &["index_flat_dag_subgraphs"],
    ),
    (MERKLE_WORLD_FILE, "ParetoCandidate", &["validated"]),
    (
        MERKLE_WORLD_FILE,
        "AdmittedParetoCandidate",
        &["from_npkg_v3_admitted"],
    ),
    (
        MERKLE_WORLD_FILE,
        "IntegrityAdmittedParetoCandidate",
        &["from_verified_view"],
    ),
    (
        MERKLE_WORLD_FILE,
        "ParetoCandidateReceipt",
        &["insert_pareto_candidate_inner"],
    ),
    (
        MERKLE_WORLD_FILE,
        "EquivEdgeRecord",
        &["lookup_equiv_edge", "decode_equiv_edge_for_key"],
    ),
    (
        MERKLE_WORLD_FILE,
        "EquivEdgeReceipt",
        &["record_equiv_edge"],
    ),
    (
        MERKLE_WORLD_FILE,
        "ReconcileReceipt",
        &["reconcile_world_from_peer_admitting"],
    ),
];

/// The full ledger the gate checks against.
pub struct Ledger<'l> {
    pub entry_points: &'l [AdmissionEntryPoint],
    pub replay_sites: &'l [ReviewedSite],
    pub seal_sites: &'l [ReviewedSite],
    pub embed_legacy_npkg_sites: &'l [ReviewedSite],
    pub os_seal_mint_sites: &'l [ReviewedSite],
    pub os_region_mint_sites: &'l [ReviewedSite],
    pub wx_seal_sites: &'l [ReviewedSite],
    pub wx_flush_sites: &'l [ReviewedSite],
    pub mint_authority_sites: &'l [ReviewedSite],
    pub raw_mprotect_exec_sites: &'l [ReviewedSite],
    pub tripwires: &'l [TypeTripwire],
    pub cfg_gated_items: &'l [CfgGatedItem],
    pub proofs: &'l [CompileFailProof],
}

pub const LEDGER: Ledger<'static> = Ledger {
    entry_points: ADMISSION_ENTRY_POINTS,
    replay_sites: STATEMENT_ONLY_REPLAY_SITES,
    seal_sites: RX_SEAL_SITES,
    embed_legacy_npkg_sites: EMBED_LEGACY_NPKG_SITES,
    os_seal_mint_sites: OS_SEAL_MINT_SITES,
    os_region_mint_sites: OS_REGION_MINT_SITES,
    wx_seal_sites: WX_SEAL_SITES,
    wx_flush_sites: WX_UNWITNESSED_FLUSH_SITES,
    mint_authority_sites: MINT_AUTHORITY_SITES,
    raw_mprotect_exec_sites: RAW_MPROTECT_EXEC_SITES,
    tripwires: TYPE_TRIPWIRES,
    cfg_gated_items: CFG_GATED_ITEMS,
    proofs: COMPILE_FAIL_PROOFS,
};

/// An item that must stay behind a `#[cfg]` attribute.
pub struct CfgGatedItem {
    pub file: &'static str,
    /// Item header as written, e.g. `pub fn from_audited_os_seal`.
    pub item: &'static str,
    /// The attribute, exactly as it must appear among the item's attributes.
    pub cfg: &'static str,
    pub why: &'static str,
}

pub const CFG_GATED_ITEMS: &[CfgGatedItem] = &[
    CfgGatedItem {
        file: PORTS_FILE,
        item: "pub fn from_audited_os_seal",
        cfg: "#[cfg(feature = \"audited-os-exec-port\")]",
        why: "it asserts a hardware I-cache barrier nobody checks; only the audited OS port may build with it (audit F4)",
    },
    CfgGatedItem {
        file: PORTS_FILE,
        item: "pub const fn from_audited_os_port",
        cfg: "#[cfg(feature = \"audited-os-exec-port\")]",
        why: "region ids of an audited OS port must not be forgeable elsewhere (audit F4)",
    },
];

/// A Cargo feature that compiles a weaker path, and the only manifests that may mention it.
pub struct FeatureGate {
    pub feature: &'static str,
    /// The declaring crate's manifest. There the feature may only be declared and listed in
    /// single-line `required-features`, never enabled by `default` or another feature.
    pub declared_in: &'static str,
    /// Manifests allowed to enable it on the declaring crate.
    pub enabled_by: &'static [&'static str],
    pub why: &'static str,
}

pub const FEATURE_GATES: &[FeatureGate] = &[FeatureGate {
    feature: "audited-os-exec-port",
    declared_in: "crates/noble-verify-core/Cargo.toml",
    enabled_by: &["tools/noble-verify-abi/Cargo.toml"],
    why: "mints SealedExecRegion and ExecRegionId that claim a hardware barrier (audit F4); only the audited OS port in noble-verify-abi",
}];

/// A non-Rust source file reviewed for the executable memory it maps.
pub struct ReviewedFile {
    pub file: &'static str,
    pub reason: &'static str,
}

/// Every C, header, Python, TypeScript, JavaScript and Go source under `crates/`, `tools/` and
/// `examples/` that names `PROT_EXEC` (audit F3). Permanently ratcheted to ZERO (`0`) non-Rust
/// files; all executable memory mapping funnels through the single audited Rust/Verus port.
pub const NON_RUST_EXEC_MAP_FILES: &[ReviewedFile] = &[];

/// Extensions of the non-Rust sources scanned for `PROT_EXEC`.
const NON_RUST_EXTS: [&str; 10] = ["c", "h", "cc", "cpp", "hpp", "py", "ts", "js", "mjs", "go"];

fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Integration tests, benches and `tests.rs` modules are test code.
pub fn is_test_path(path: &str) -> bool {
    path.contains("/tests/")
        || path.contains("/benches/")
        || path.ends_with("/tests.rs")
        || path.ends_with("_tests.rs")
}

/// Drops `use` declarations (including multi-line ones), so imports never count as uses.
/// Only matches `use` keywords that appear in `ByteClass::Code` (never inside multi-line strings).
pub fn strip_use_declarations(text: &str) -> String {
    let classes = rust_byte_classes(text);
    let mut out = Vec::new();
    let mut in_use = false;
    let mut off = 0usize;
    for line in text.split('\n') {
        let lead_ws = line.len() - line.trim_start().len();
        let s = &line[lead_ws..];
        let is_code_start = classes
            .get(off + lead_ws)
            .copied()
            .is_none_or(|c| c == ByteClass::Code);
        let starts_use = is_code_start
            && ["use ", "pub use ", "pub(crate) use ", "pub(super) use "]
                .iter()
                .any(|p| s.starts_with(p));
        if in_use || starts_use {
            in_use = !line.contains(';');
            out.push("");
        } else {
            out.push(line);
        }
        off = off.saturating_add(line.len()).saturating_add(1);
    }
    out.join("\n")
}

/// Production code of a source file: no `#[cfg(test)]` items, `//` comments or imports.
pub fn production_text(src: &str) -> String {
    strip_use_declarations(&strip_cfg_test_and_line_comments(src))
}

/// Test code of a file with imports and `//` comments removed: everything from its first test
/// attribute (inline tests), or the whole file when it has none (integration tests).
pub fn test_text(src: &str) -> String {
    let mut offset = 0usize;
    let mut start = 0usize;
    for line in src.split_inclusive('\n') {
        let s = line.trim();
        if s.starts_with("#[cfg(test)]") || s.starts_with("#[cfg(all(test,") {
            start = offset;
            break;
        }
        offset += line.len();
    }
    let tail = &src[start..];
    let body = mask_rust_bytes(tail, &rust_byte_classes(tail), ByteClass::Comment);
    strip_use_declarations(&body)
}

/// `text` with string and char literal contents blanked, byte offsets kept: what brace and
/// `fn` matching read, so a `{` or `fn ` inside a literal is never structure (audit F3).
pub fn structure_text(text: &str) -> String {
    mask_rust_bytes(text, &rust_byte_classes(text), ByteClass::Literal)
}

/// Names of all `fn` items declared in `text`, in order, with their byte offsets. Text inside
/// string and char literals is not searched.
pub fn declared_fns(text: &str) -> Vec<(&str, usize)> {
    declared_fns_in(text, &structure_text(text))
}

fn declared_fns_in<'a>(text: &'a str, structure: &str) -> Vec<(&'a str, usize)> {
    let bytes = structure.as_bytes();
    let mut out = Vec::new();
    let mut from = 0usize;
    while let Some(rel) = structure[from..].find("fn ") {
        let idx = from + rel;
        from = idx + 3;
        if idx > 0 && is_ident_byte(bytes[idx - 1]) {
            continue;
        }
        let name_start = idx + 3;
        let name_len = structure[name_start..]
            .bytes()
            .take_while(|&b| is_ident_byte(b))
            .count();
        if name_len > 0 {
            out.push((&text[name_start..name_start + name_len], idx));
        }
    }
    out
}

/// A function item with a body: its name and the offsets of its body's braces.
#[derive(Clone, Copy, Debug)]
struct FnSpan<'a> {
    name: &'a str,
    decl: usize,
    open: usize,
    close: usize,
}

/// Every `fn` item in `text` that has a body (trait method declarations ending in `;` have
/// none). The body starts at the first `{` outside the signature's parentheses and brackets.
fn fn_spans<'a>(text: &'a str, structure: &str) -> Vec<FnSpan<'a>> {
    let bytes = structure.as_bytes();
    let mut out = Vec::new();
    for (name, decl) in declared_fns_in(text, structure) {
        let mut depth = 0isize;
        let mut open = None;
        for (i, &b) in bytes.iter().enumerate().skip(decl) {
            match b {
                b'(' | b'[' => depth += 1,
                b')' | b']' => depth -= 1,
                b'{' if depth <= 0 => {
                    open = Some(i);
                    break;
                }
                b';' if depth <= 0 => break,
                _ => {}
            }
        }
        let Some(open) = open else {
            continue;
        };
        if let Some(close) = matching_delim(structure, open, b'{', b'}') {
            out.push(FnSpan {
                name,
                decl,
                open,
                close,
            });
        }
    }
    out
}

/// The innermost function whose body contains `pos`, or `None` for module-level code (items
/// after a function, `macro_rules!` bodies, `const` and `static` initializers).
fn enclosing_in<'a>(spans: &[FnSpan<'a>], pos: usize) -> Option<&'a str> {
    spans
        .iter()
        .filter(|span| span.open < pos && pos < span.close)
        .max_by_key(|span| span.open)
        .map(|span| span.name)
}

/// Name of the function whose body contains `pos` (audit F3: not merely the last `fn` declared
/// before it, which let a `macro_rules!` after a reviewed function borrow its review).
pub fn enclosing_fn(text: &str, pos: usize) -> Option<&str> {
    enclosing_in(&fn_spans(text, &structure_text(text)), pos)
}

/// Every use of the identifier `ident` (call, method call, path or function pointer) that is
/// not its own declaration, with the enclosing function. Mentions inside string literals count
/// too (conservative); attribution reads the literal-blanked structure.
pub fn ident_sites<'a>(text: &'a str, ident: &str) -> Vec<Option<&'a str>> {
    let bytes = text.as_bytes();
    let mut spans: Option<Vec<FnSpan<'a>>> = None;
    let mut out = Vec::new();
    let mut from = 0usize;
    while let Some(rel) = text[from..].find(ident) {
        let idx = from + rel;
        let end = idx + ident.len();
        from = end;
        let prev_ok = idx == 0 || !is_ident_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if !prev_ok || !next_ok {
            continue;
        }
        let before = text[..idx].trim_end();
        let declares = before.ends_with("fn")
            && (before.len() == 2 || !is_ident_byte(before.as_bytes()[before.len() - 3]));
        if declares {
            continue;
        }
        let spans = spans.get_or_insert_with(|| fn_spans(text, &structure_text(text)));
        out.push(enclosing_in(spans, idx));
    }
    out
}

/// Index of the `close_b` closing the `open_b` at `open`.
fn matching_delim(text: &str, open: usize, open_b: u8, close_b: u8) -> Option<usize> {
    let mut depth = 0usize;
    for (i, b) in text[open..].bytes().enumerate() {
        if b == open_b {
            depth += 1;
        } else if b == close_b {
            depth = depth.checked_sub(1)?;
            if depth == 0 {
                return Some(open + i);
            }
        }
    }
    None
}

/// Every non-declaration `mprotect(...)` site in `text` whose argument list contains `PROT_EXEC`
/// OR whose enclosing function references `PROT_EXEC` (prevents 2-line `let p = PROT_EXEC; mprotect(..., p)`
/// evasion).
pub fn mprotect_exec_sites<'a>(text: &'a str) -> Vec<Option<&'a str>> {
    let bytes = text.as_bytes();
    let spans = fn_spans(text, &structure_text(text));
    let mut out = Vec::new();
    let mut from = 0usize;
    while let Some(rel) = text[from..].find("mprotect") {
        let idx = from + rel;
        let end = idx + "mprotect".len();
        from = end;
        let prev_ok = idx == 0 || !is_ident_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if !prev_ok || !next_ok {
            continue;
        }
        let before = text[..idx].trim_end();
        let declares = before.ends_with("fn")
            && (before.len() == 2 || !is_ident_byte(before.as_bytes()[before.len() - 3]));
        if declares {
            continue;
        }
        let after = &text[end..];
        let trimmed = after.trim_start();
        if !trimmed.starts_with('(') {
            continue;
        }
        let open = end + (after.len() - trimmed.len());
        let Some(close) = matching_delim(text, open, b'(', b')') else {
            continue;
        };
        let args = &text[open..=close];
        let func = enclosing_in(&spans, idx);
        let direct_exec = contains_ident(args, "PROT_EXEC");
        let fn_binds_exec = func
            .and_then(|f| fn_body(text, f))
            .is_some_and(|body| contains_ident(body, "PROT_EXEC"));
        if direct_exec || fn_binds_exec {
            out.push(func);
        }
    }
    out
}

/// Whether `bytes[idx..idx + len]` sits on identifier word boundaries.
fn is_whole_word_at(bytes: &[u8], idx: usize, len: usize) -> bool {
    let end = idx + len;
    (idx == 0 || !is_ident_byte(bytes[idx - 1]))
        && (end == bytes.len() || !is_ident_byte(bytes[end]))
}

/// First whole-word byte offset of `needle` in `text`.
fn find_whole_word(text: &str, needle: &str) -> Option<usize> {
    let bytes = text.as_bytes();
    text.match_indices(needle)
        .find_map(|(idx, _)| is_whole_word_at(bytes, idx, needle.len()).then_some(idx))
}

/// Whether `text` contains `ident` as a whole identifier.
fn contains_ident(text: &str, ident: &str) -> bool {
    find_whole_word(text, ident).is_some()
}

/// `text` with BOTH comments AND string/char literals blanked to spaces while keeping exact
/// byte offsets aligned with `text`. Prevents string-literal or comment decoys from hijacking
/// item, attribute, `impl`, or `pub` lookups.
fn code_only_text(text: &str) -> String {
    let classes = rust_byte_classes(text);
    let no_comments = mask_rust_bytes(text, &classes, ByteClass::Comment);
    mask_rust_bytes(&no_comments, &classes, ByteClass::Literal)
}

/// Whether `ident` is followed by `as <name>` anywhere in live code (an import rename).
fn renamed_on_import(text: &str, ident: &str) -> bool {
    let code = code_only_text(text);
    let bytes = code.as_bytes();
    code.match_indices(ident).any(|(idx, _)| {
        let rest = code[idx + ident.len()..].trim_start();
        is_whole_word_at(bytes, idx, ident.len())
            && rest.starts_with("as")
            && rest[2..].starts_with(|c: char| c.is_whitespace())
    })
}

/// Text of an item: a function up to its body, a struct including its body.
/// Masks both comments and literals before locating `item` so string decoys cannot hijack lookup.
pub fn item_text<'a>(text: &'a str, item: &str) -> Option<&'a str> {
    let code = code_only_text(text);
    let start = find_whole_word(&code, item)?;
    let open = start + code[start..].find('{')?;
    if !item.contains("struct ") {
        return Some(&text[start..open]);
    }
    let close = matching_delim(&code, open, b'{', b'}')?;
    Some(&text[start..=close])
}

/// Body of the production function `name` (from its declaration to its closing brace).
pub fn fn_body<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    let span = fn_spans(text, &structure_text(text))
        .into_iter()
        .find(|span| span.name == name)?;
    Some(&text[span.decl..=span.close])
}

/// Split an `impl` header on the last whole-word `for` bounded by trailing ASCII whitespace
/// (handling multi-line `impl Trait\nfor\tTy` while ignoring HRTB `for<'a>`).
fn split_impl_for(header: &str) -> Option<(usize, usize)> {
    let bytes = header.as_bytes();
    header.rmatch_indices("for").find_map(|(idx, _)| {
        let end = idx + 3;
        let whole = is_whole_word_at(bytes, idx, 3);
        let trailing_ws = bytes
            .get(end)
            .copied()
            .is_some_and(|b| b.is_ascii_whitespace());
        (whole && trailing_ws).then_some((idx, end))
    })
}

/// `(header_before_for, body)` pairs for every `impl` block whose self type is `ty`.
fn impl_blocks_for<'a>(text: &'a str, ty: &str) -> Vec<(Option<&'a str>, &'a str)> {
    let code = code_only_text(text);
    let bytes = code.as_bytes();
    let mut out = Vec::new();
    for (idx, _) in code.match_indices("impl") {
        let end = idx + 4;
        if !is_whole_word_at(bytes, idx, 4) {
            continue;
        }
        let Some(open_rel) = code[idx..].find('{') else {
            continue;
        };
        let header_code = &code[end..idx + open_rel];
        let (trait_part, self_ty_code) = match split_impl_for(header_code) {
            Some((for_start, for_end)) => {
                (Some(&text[end..end + for_start]), &header_code[for_end..])
            }
            None => (None, header_code),
        };
        if !contains_ident(self_ty_code, ty) {
            continue;
        }
        if let Some(close) = matching_delim(&code, idx + open_rel, b'{', b'}') {
            out.push((trait_part, &text[idx + open_rel..=close]));
        }
    }
    out
}

/// Bodies of every `impl` block (inherent or trait) whose self type is `ty`.
pub fn impl_bodies_for<'a>(text: &'a str, ty: &str) -> Vec<&'a str> {
    impl_blocks_for(text, ty)
        .into_iter()
        .map(|(_, body)| body)
        .collect()
}

/// Outer `#[...]` attributes (single-line, same-line, or multi-line) directly preceding the
/// first non-comment, non-literal occurrence of `item` in `src`, or `None` when absent.
pub fn item_attributes(src: &str, item: &str) -> Option<Vec<String>> {
    let classes = rust_byte_classes(src);
    let no_comments = mask_rust_bytes(src, &classes, ByteClass::Comment);
    let code = mask_rust_bytes(&no_comments, &classes, ByteClass::Literal);
    let start = find_whole_word(&code, item)?;
    let bytes = src.as_bytes();
    let mut pos = start;
    let mut attrs = Vec::new();

    while pos > 0 {
        // Skip backward over ASCII whitespace and line/block comments.
        while pos > 0 {
            let prev = pos - 1;
            if classes[prev] == ByteClass::Comment
                || (classes[prev] == ByteClass::Code && bytes[prev].is_ascii_whitespace())
            {
                pos = prev;
            } else {
                break;
            }
        }
        if pos == 0 || classes[pos - 1] != ByteClass::Code || bytes[pos - 1] != b']' {
            break;
        }
        let close_bracket = pos - 1;
        let mut depth = 0usize;
        let mut scan = pos;
        let mut open_bracket = None;
        while scan > 0 {
            scan -= 1;
            if classes[scan] == ByteClass::Code {
                match bytes[scan] {
                    b']' => depth += 1,
                    b'[' => {
                        depth = depth.saturating_sub(1);
                        if depth == 0 {
                            open_bracket = Some(scan);
                            break;
                        }
                    }
                    _ => {}
                }
            }
        }
        let Some(open_idx) = open_bracket else {
            break;
        };
        // Locate preceding `#` (reject inner `#![...]` attributes).
        let mut hash_scan = open_idx;
        while hash_scan > 0 {
            let prev = hash_scan - 1;
            if classes[prev] == ByteClass::Comment
                || (classes[prev] == ByteClass::Code && bytes[prev].is_ascii_whitespace())
            {
                hash_scan = prev;
            } else {
                break;
            }
        }
        if hash_scan == 0
            || classes[hash_scan - 1] != ByteClass::Code
            || bytes[hash_scan - 1] != b'#'
        {
            break;
        }
        let hash_idx = hash_scan - 1;
        attrs.push(src[hash_idx..=close_bracket].trim().to_string());
        pos = hash_idx;
    }

    Some(attrs)
}

fn struct_violates_forbidden_needle(
    src: &str,
    prod: &str,
    tw_item: &str,
    body: &str,
    needle: &str,
) -> bool {
    if needle == "pub " {
        return contains_ident(&code_only_text(body), "pub");
    }
    if body.contains(needle) {
        return true;
    }
    let Some(ty_name) = tw_item
        .strip_prefix("pub struct ")
        .and_then(|rest| {
            rest.split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .next()
        })
        .filter(|name| !name.is_empty())
    else {
        return false;
    };
    match needle {
        "Deserialize" | "Default" => {
            let in_attr = item_attributes(src, tw_item)
                .is_some_and(|attrs| attrs.iter().any(|a| contains_ident(a, needle)));
            let in_trait_impl = impl_blocks_for(prod, ty_name)
                .iter()
                .any(|(tr, _)| tr.is_some_and(|t| contains_ident(t, needle)));
            in_attr || in_trait_impl
        }
        "pub fn new(" => impl_blocks_for(prod, ty_name)
            .iter()
            .any(|(_, impl_body)| impl_body.contains(needle)),
        _ => false,
    }
}

/// Type tripwires, minting checks and `compile_fail` proof counts.
pub fn check_types(files: &BTreeMap<String, String>, ledger: &Ledger<'_>) -> Vec<String> {
    let mut hits = Vec::new();
    for tw in ledger.tripwires {
        let mut push_weakened = |detail: String| {
            hits.push(format!(
                "E_ADMISSION_TYPE_WEAKENED: {} {detail} ({})",
                tw.file, tw.why
            ));
        };
        let Some(src) = files.get(tw.file) else {
            push_weakened("not found".to_string());
            continue;
        };
        let prod = production_text(src);
        let Some(item) = item_text(&prod, tw.item) else {
            push_weakened(format!(": `{}` not found", tw.item));
            continue;
        };
        let body = item.find('{').map_or(item, |p| &item[p..]);
        for needle in tw.must_contain {
            if !item.contains(needle) {
                push_weakened(format!(": `{}` lost `{needle}`", tw.item));
            }
        }
        for needle in tw.must_not_contain {
            if struct_violates_forbidden_needle(src, &prod, tw.item, body, needle) {
                push_weakened(format!(": `{}` contains `{needle}`", tw.item));
            }
        }
    }

    // Only the reviewed minting functions may build the proof/permit types: no struct literal
    // elsewhere, and no `Self { .. }` in any impl block for them (constructors, `From`, `Default`, ...).
    for &(file, ty, minters) in MINTS {
        let Some(src) = files.get(file) else {
            continue;
        };
        let prod = production_text(src);
        let allowed = minters.join("` / `");
        for func in ident_sites(&prod, ty)
            .into_iter()
            .zip(struct_literal_flags(&prod, ty))
            .filter_map(|(f, is_literal)| is_literal.then_some(f))
        {
            if !func.is_some_and(|f| minters.contains(&f)) {
                hits.push(format!(
                    "E_ADMISSION_FORGEABLE: {file}: `{}` builds `{ty}`; only `{allowed}` may",
                    func.unwrap_or("<module>")
                ));
            }
        }
        for (trait_part, body) in impl_blocks_for(&prod, ty) {
            for func in ident_sites(body, "Self")
                .into_iter()
                .zip(struct_literal_flags(body, "Self"))
                .filter_map(|(f, is_literal)| is_literal.then_some(f))
            {
                let allowed_inherent =
                    trait_part.is_none() && func.is_some_and(|f| minters.contains(&f));
                if !allowed_inherent {
                    hits.push(format!(
                        "E_ADMISSION_FORGEABLE: {file}: `{}` in an impl block for `{ty}` builds it with `Self {{ .. }}`; only `{allowed}` may",
                        func.unwrap_or("<module>")
                    ));
                }
            }
        }
    }

    for gated in ledger.cfg_gated_items {
        let Some(src) = files.get(gated.file) else {
            hits.push(format!(
                "E_ADMISSION_CFG_REMOVED: {} not found ({})",
                gated.file, gated.why
            ));
            continue;
        };
        match item_attributes(src, gated.item) {
            None => hits.push(format!(
                "E_ADMISSION_CFG_REMOVED: {}: `{}` not found ({})",
                gated.file, gated.item, gated.why
            )),
            Some(attrs) if !attrs.iter().any(|a| a == gated.cfg) => hits.push(format!(
                "E_ADMISSION_CFG_REMOVED: {}: `{}` lost `{}` ({})",
                gated.file, gated.item, gated.cfg, gated.why
            )),
            Some(_) => {}
        }
    }

    for proof in ledger.proofs {
        let fence = format!("```compile_fail,{}", proof.code);
        let found = files
            .get(proof.file)
            .map_or(0, |src| src.matches(&fence).count());
        if found < proof.min {
            hits.push(format!(
                "E_ADMISSION_PROOF_REMOVED: {}: expected at least {} `{fence}` doctest(s), found {found}",
                proof.file, proof.min
            ));
        }
    }
    hits
}

fn ends_with_keyword(before: &str, kw: &str) -> bool {
    before.ends_with(kw)
        && (before.len() == kw.len()
            || !is_ident_byte(before.as_bytes()[before.len() - kw.len() - 1]))
}

/// For each identifier site of `ty` (same order as [`ident_sites`]), whether it is a struct
/// literal (`Ty {` or `Ty{`), excluding `struct Ty {`, `impl Ty {`, `let Ty {` destructuring,
/// and type occurrences inside `fn` signatures (e.g. `fn f(&self) -> &Ty {`).
fn struct_literal_flags(text: &str, ty: &str) -> Vec<bool> {
    let bytes = text.as_bytes();
    let spans = fn_spans(text, &structure_text(text));
    let mut out = Vec::new();
    let mut from = 0usize;
    while let Some(rel) = text[from..].find(ty) {
        let idx = from + rel;
        let end = idx + ty.len();
        from = end;
        let prev_ok = idx == 0 || !is_ident_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if !prev_ok || !next_ok {
            continue;
        }
        let before = text[..idx].trim_end();
        if ends_with_keyword(before, "fn") {
            continue;
        }
        let in_fn_sig = spans.iter().any(|s| s.decl < idx && idx < s.open);
        let is_non_literal_ctx = in_fn_sig
            || ends_with_keyword(before, "struct")
            || ends_with_keyword(before, "impl")
            || ends_with_keyword(before, "let");
        let is_literal = !is_non_literal_ctx && text[end..].trim_start().starts_with('{');
        out.push(is_literal);
    }
    out
}

/// Entry-point ledger and ratchets over production code.
pub fn check_sites(files: &BTreeMap<String, String>, ledger: &Ledger<'_>) -> Vec<String> {
    let mut hits = Vec::new();

    for ep in ledger.entry_points {
        let Some(src) = files.get(ep.file) else {
            hits.push(format!(
                "E_ADMISSION_LEDGER_STALE: {} not found (entry point `{}`)",
                ep.file, ep.function
            ));
            continue;
        };
        let prod = production_text(src);
        if !declared_fns(&prod)
            .iter()
            .any(|(name, _)| *name == ep.function)
        {
            hits.push(format!(
                "E_ADMISSION_LEDGER_STALE: {}: entry point `fn {}` not found",
                ep.file, ep.function
            ));
        }
        for at in ep.tests {
            let Some(test_src) = files.get(at.file) else {
                hits.push(format!(
                    "E_ADMISSION_ATTACK_TESTS_MISSING: {} not found (entry point `{}`)",
                    at.file, ep.function
                ));
                continue;
            };
            let tests = test_text(test_src);
            let mut push_missing = |detail: String| {
                hits.push(format!(
                    "E_ADMISSION_ATTACK_TESTS_MISSING: {}: {detail}",
                    at.file
                ));
            };
            let (body, place) = match at.scope {
                AttackScope::Tests => (tests.clone(), "tests".to_string()),
                AttackScope::BuiltInto(func) => {
                    if !tests.contains(func) {
                        push_missing(format!(
                            "tests no longer call `{func}`, which holds the attack controls for `{}`",
                            ep.function
                        ));
                    }
                    let prod = production_text(test_src);
                    (
                        fn_body(&prod, func).unwrap_or("").to_string(),
                        format!("built-in attacks in `{func}`"),
                    )
                }
            };
            for code in at.codes {
                if !body.contains(code) {
                    push_missing(format!(
                        "{place} for `{}` must assert `{code}`",
                        ep.function
                    ));
                }
            }
        }
    }

    for (path, src) in files {
        // Examples are scanned: integrators copy them (audit F3).
        if is_test_path(path) {
            continue;
        }
        // A renamed import (`use ...::verify_npkg_v3_and_admit as go;`) would hide later calls
        // from the ledger, so guarded functions may not be renamed.
        let with_imports = strip_cfg_test_and_line_comments(src);
        for ident in [
            ADMIT,
            CODE_BOUND,
            REPLAY,
            SEAL,
            LEGACY_NPKG_VERIFY,
            OS_SEAL_MINT,
            OS_REGION_MINT,
            WX_SEAL,
            WX_FLUSH,
            "Deserialize",
            "Default",
        ] {
            if renamed_on_import(&with_imports, ident) {
                hits.push(format!(
                    "E_ADMISSION_ALIAS: {path}: `{ident}` is imported under another name; import it by name so gate 17 can see its call sites"
                ));
            }
        }
        let prod = production_text(src);
        for ident in [ADMIT, CODE_BOUND] {
            for func in ident_sites(&prod, ident) {
                let registered = func.is_some_and(|f| {
                    ledger
                        .entry_points
                        .iter()
                        .any(|ep| ep.file == path.as_str() && ep.function == f)
                });
                // The core's admission is built on its own code-bound replay.
                let core_layering = path == CORE_FILE && ident == CODE_BOUND && func == Some(ADMIT);
                if !registered && !core_layering {
                    hits.push(format!(
                        "E_ADMISSION_ENTRY_UNREGISTERED: {path}: `{}` uses `{ident}` but is not in xtask::admission_gate::ADMISSION_ENTRY_POINTS (register it with tests for its refusal codes)",
                        func.unwrap_or("<module>")
                    ));
                }
            }
        }
        if path != CORE_FILE {
            check_reviewed_ident_sites(
                &prod,
                path.as_str(),
                REPLAY,
                None,
                ledger.replay_sites,
                &mut hits,
                |f| {
                    format!(
                        "E_STATEMENT_ONLY_REPLAY_UNREVIEWED: {path}: `{f}` replays without the typed admission policy; use {ADMIT} or {CODE_BOUND}, or add a reviewed reporting site to STATEMENT_ONLY_REPLAY_SITES"
                    )
                },
            );
        }
        // A port implementation delegating to its inner port is not a sealing decision.
        check_reviewed_ident_sites(
            &prod,
            path.as_str(),
            SEAL,
            Some(SEAL),
            ledger.seal_sites,
            &mut hits,
            |f| {
                format!(
                    "E_RX_SEAL_UNREVIEWED: {path}: `{f}` seals pages RX outside the reviewed sites in RX_SEAL_SITES"
                )
            },
        );
        // Guard against new non-test legacy v1/v2 `verify_npkg_container_bytes` calls in noble-embed.
        if path.starts_with("crates/noble-embed/src/") {
            check_reviewed_ident_sites(
                &prod,
                path.as_str(),
                LEGACY_NPKG_VERIFY,
                None,
                ledger.embed_legacy_npkg_sites,
                &mut hits,
                |f| {
                    format!(
                        "E_EMBED_LEGACY_NPKG_UNREVIEWED: {path}: `{f}` invokes unreplayed legacy `{LEGACY_NPKG_VERIFY}` in noble-embed; migrate to `&NpkgV3Admitted` or register a non-admitting site in EMBED_LEGACY_NPKG_SITES"
                    )
                },
            );
        }
        // Guard `SealedExecRegion::from_audited_os_seal` so only audited OS memory ports mint OS seals.
        if path != PORTS_FILE {
            check_reviewed_ident_sites(
                &prod,
                path.as_str(),
                OS_SEAL_MINT,
                None,
                ledger.os_seal_mint_sites,
                &mut hits,
                |f| {
                    format!(
                        "E_OS_SEAL_UNREVIEWED: {path}: `{f}` calls `{OS_SEAL_MINT}` outside OS_SEAL_MINT_SITES"
                    )
                },
            );
            check_reviewed_ident_sites(
                &prod,
                path.as_str(),
                OS_REGION_MINT,
                None,
                ledger.os_region_mint_sites,
                &mut hits,
                |f| {
                    format!(
                        "E_OS_SEAL_UNREVIEWED: {path}: `{f}` calls `{OS_REGION_MINT}` outside OS_REGION_MINT_SITES"
                    )
                },
            );
        }
        // Direct uses of the Verus W^X core's boolean seal and unwitnessed TLB transition
        // (audits F3 and F4). The core's own crates define and re-export them.
        if !WX_CORE_PREFIXES.iter().any(|p| path.starts_with(p)) {
            for (ident, sites, list, code) in [
                (
                    WX_SEAL,
                    ledger.wx_seal_sites,
                    "WX_SEAL_SITES",
                    "E_WX_SEAL_UNREVIEWED",
                ),
                (
                    WX_FLUSH,
                    ledger.wx_flush_sites,
                    "WX_UNWITNESSED_FLUSH_SITES",
                    "E_WX_UNWITNESSED_FLUSH_UNREVIEWED",
                ),
            ] {
                check_reviewed_ident_sites(
                    &prod,
                    path.as_str(),
                    ident,
                    None,
                    sites,
                    &mut hits,
                    |f| format!("{code}: {path}: `{f}` calls `{ident}` outside {list}"),
                );
            }
        }
        // Guard `mint_verified_authority` outside `evidence.rs` (where it is defined) so no
        // crate can quietly fabricate `ConsumerAuthorityToken` / `AdmissionReceipt`s (audit P1-1).
        if path != EVIDENCE_FILE {
            check_reviewed_ident_sites(
                &prod,
                path.as_str(),
                MINT_AUTHORITY,
                None,
                ledger.mint_authority_sites,
                &mut hits,
                |f| {
                    format!(
                        "E_MINT_AUTHORITY_UNREVIEWED: {path}: `{f}` calls `{MINT_AUTHORITY}` outside MINT_AUTHORITY_SITES"
                    )
                },
            );
        }
        // Guard raw `mprotect(..., PROT_EXEC)` outside audited reviewed sites.
        for func in mprotect_exec_sites(&prod) {
            let reviewed = ledger.raw_mprotect_exec_sites.iter().any(|s| {
                s.file == path.as_str() && (s.function.is_empty() || func == Some(s.function))
            });
            if !reviewed {
                hits.push(format!(
                    "E_RAW_MPROTECT_EXEC_UNREVIEWED: {path}: `{}` invokes raw `mprotect(..., PROT_EXEC)` outside RAW_MPROTECT_EXEC_SITES",
                    func.unwrap_or("<module>")
                ));
            }
        }
    }

    for (kind, list, ident) in [
        ("STATEMENT_ONLY_REPLAY_SITES", ledger.replay_sites, REPLAY),
        ("RX_SEAL_SITES", ledger.seal_sites, SEAL),
        (
            "EMBED_LEGACY_NPKG_SITES",
            ledger.embed_legacy_npkg_sites,
            LEGACY_NPKG_VERIFY,
        ),
        (
            "OS_SEAL_MINT_SITES",
            ledger.os_seal_mint_sites,
            OS_SEAL_MINT,
        ),
        (
            "OS_REGION_MINT_SITES",
            ledger.os_region_mint_sites,
            OS_REGION_MINT,
        ),
        ("WX_SEAL_SITES", ledger.wx_seal_sites, WX_SEAL),
        (
            "WX_UNWITNESSED_FLUSH_SITES",
            ledger.wx_flush_sites,
            WX_FLUSH,
        ),
        (
            "MINT_AUTHORITY_SITES",
            ledger.mint_authority_sites,
            MINT_AUTHORITY,
        ),
    ] {
        for site in list {
            let live = files.get(site.file).is_some_and(|src| {
                ident_sites(&production_text(src), ident).contains(&Some(site.function))
            });
            if !live {
                hits.push(format!(
                    "E_ADMISSION_LEDGER_STALE: {kind}: `{}` in {} no longer uses `{ident}`; remove the entry",
                    site.function, site.file
                ));
            }
        }
    }
    for site in ledger.raw_mprotect_exec_sites {
        let live = files.get(site.file).is_some_and(|src| {
            let prod = production_text(src);
            let sites = mprotect_exec_sites(&prod);
            if site.function.is_empty() {
                !sites.is_empty()
            } else {
                sites.contains(&Some(site.function))
            }
        });
        if !live {
            hits.push(format!(
                "E_ADMISSION_LEDGER_STALE: RAW_MPROTECT_EXEC_SITES: `{}` in {} no longer invokes `mprotect(..., PROT_EXEC)`; remove the entry",
                if site.function.is_empty() { "<file>" } else { site.function },
                site.file
            ));
        }
    }
    // A call and its error message in one function are one site.
    let mut seen = std::collections::BTreeSet::new();
    hits.retain(|h| seen.insert(h.clone()));
    hits
}

/// All checks over `(repo-relative path, source)` pairs.
pub fn check_sources(files: &BTreeMap<String, String>, ledger: &Ledger<'_>) -> Vec<String> {
    let mut hits = check_types(files, ledger);
    hits.extend(check_sites(files, ledger));
    hits
}

fn walk_rs(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    walk_files(dir, &|name| name.ends_with(".rs"), out)
}

fn walk_files(
    dir: &Path,
    keep: &dyn Fn(&str) -> bool,
    out: &mut Vec<PathBuf>,
) -> Result<(), String> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("read_dir {} failed: {e}", dir.display()))?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .collect();
    entries.sort();
    for path in entries {
        let meta = fs::symlink_metadata(&path)
            .map_err(|e| format!("symlink_metadata {} failed: {e}", path.display()))?;
        if meta.file_type().is_symlink() {
            continue;
        }
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if meta.is_dir() {
            if matches!(name, "target" | ".git" | "node_modules") {
                continue;
            }
            walk_files(&path, keep, out)?;
        } else if meta.is_file() && keep(name) {
            out.push(path);
        }
    }
    Ok(())
}

/// Every `.rs` file under `crates/`, `tools/` and `examples/` that names a guarded function
/// or appears in the ledger, keyed by repo-relative path.
pub fn load_sources(root: &Path, ledger: &Ledger<'_>) -> Result<BTreeMap<String, String>, String> {
    let mut listed: Vec<&str> = Vec::new();
    for ep in ledger.entry_points {
        listed.push(ep.file);
        listed.extend(ep.tests.iter().map(|t| t.file));
    }
    listed.extend(ledger.replay_sites.iter().map(|s| s.file));
    listed.extend(ledger.seal_sites.iter().map(|s| s.file));
    listed.extend(ledger.embed_legacy_npkg_sites.iter().map(|s| s.file));
    listed.extend(ledger.os_seal_mint_sites.iter().map(|s| s.file));
    listed.extend(ledger.os_region_mint_sites.iter().map(|s| s.file));
    listed.extend(ledger.wx_seal_sites.iter().map(|s| s.file));
    listed.extend(ledger.wx_flush_sites.iter().map(|s| s.file));
    listed.extend(ledger.mint_authority_sites.iter().map(|s| s.file));
    listed.extend(ledger.raw_mprotect_exec_sites.iter().map(|s| s.file));
    listed.extend(ledger.tripwires.iter().map(|t| t.file));
    listed.extend(ledger.cfg_gated_items.iter().map(|g| g.file));
    listed.extend(ledger.proofs.iter().map(|p| p.file));

    let mut paths = Vec::new();
    for top in ["crates", "tools", "examples"] {
        let dir = root.join(top);
        if dir.is_dir() {
            walk_rs(&dir, &mut paths)?;
        }
    }
    let mut files = BTreeMap::new();
    for path in paths {
        let rel = rel_str(root, &path);
        let src = fs::read_to_string(&path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        let names_guarded = [
            ADMIT,
            CODE_BOUND,
            REPLAY,
            SEAL,
            LEGACY_NPKG_VERIFY,
            OS_SEAL_MINT,
            OS_REGION_MINT,
            WX_SEAL,
            WX_FLUSH,
            MINT_AUTHORITY,
            "mprotect",
        ]
        .iter()
        .any(|i| src.contains(i));
        if names_guarded || listed.contains(&rel.as_str()) {
            files.insert(rel, src);
        }
    }
    Ok(files)
}

/// Every `Cargo.toml` in the repository (root, `crates/`, `tools/`, `examples/`, `xtask/`),
/// keyed by repo-relative path.
pub fn load_manifests(root: &Path) -> Result<BTreeMap<String, String>, String> {
    let mut paths = Vec::new();
    let top = root.join("Cargo.toml");
    if top.is_file() {
        paths.push(top);
    }
    for dir in ["crates", "tools", "examples", "xtask"] {
        let d = root.join(dir);
        if d.is_dir() {
            walk_files(&d, &|name| name == "Cargo.toml", &mut paths)?;
        }
    }
    let mut out = BTreeMap::new();
    for path in paths {
        let src = fs::read_to_string(&path)
            .map_err(|e| format!("failed to read {}: {e}", path.display()))?;
        out.insert(rel_str(root, &path), src);
    }
    Ok(out)
}

/// `line` without a trailing TOML `#` comment (a `#` inside a quoted string is kept).
fn toml_code(line: &str) -> &str {
    let mut in_str: Option<char> = None;
    for (i, c) in line.char_indices() {
        match (in_str, c) {
            (None, '"' | '\'') => in_str = Some(c),
            (Some(q), _) if c == q => in_str = None,
            (None, '#') => return &line[..i],
            _ => {}
        }
    }
    line
}

/// Feature gates over every manifest (audits F1 and F4).
pub fn check_feature_gates(
    manifests: &BTreeMap<String, String>,
    gates: &[FeatureGate],
) -> Vec<String> {
    let mut hits = Vec::new();
    for gate in gates {
        let quoted = format!("\"{}\"", gate.feature);
        let slashed = format!("/{}\"", gate.feature);
        let mut declared = false;
        for (path, src) in manifests {
            let allowed_enabler = gate.enabled_by.contains(&path.as_str());
            let mut mentions = false;
            for line in src.lines() {
                let code = toml_code(line).trim();
                let names_it = code.contains(&quoted) || code.contains(&slashed);
                let declares = code.starts_with(gate.feature)
                    && code[gate.feature.len()..].trim_start().starts_with('=');
                if !names_it && !declares {
                    continue;
                }
                mentions = true;
                if path == gate.declared_in {
                    if declares {
                        declared = true;
                        continue;
                    }
                    if code.starts_with("required-features") && code.ends_with(']') {
                        continue;
                    }
                    hits.push(format!(
                        "E_ADMISSION_FEATURE_ENABLED: {path}: `{}` may only be declared and listed in single-line `required-features` here, not `{code}` ({})",
                        gate.feature, gate.why
                    ));
                } else if !allowed_enabler {
                    hits.push(format!(
                        "E_ADMISSION_FEATURE_ENABLED: {path}: enables `{}` (`{code}`); only {} may ({})",
                        gate.feature,
                        if gate.enabled_by.is_empty() {
                            "no manifest".to_string()
                        } else {
                            gate.enabled_by.join(", ")
                        },
                        gate.why
                    ));
                }
            }
            if allowed_enabler && !mentions {
                hits.push(format!(
                    "E_ADMISSION_LEDGER_STALE: FEATURE_GATES: {path} no longer enables `{}`; remove it from `enabled_by`",
                    gate.feature
                ));
            }
        }
        if !declared {
            hits.push(format!(
                "E_ADMISSION_LEDGER_STALE: FEATURE_GATES: `{}` is not declared in {}",
                gate.feature, gate.declared_in
            ));
        }
    }
    hits
}

/// Non-Rust sources under `crates/`, `tools/` and `examples/` that name `PROT_EXEC`, keyed by
/// repo-relative path.
pub fn load_non_rust_exec_sources(root: &Path) -> Result<BTreeMap<String, String>, String> {
    let keep = |name: &str| {
        name.rsplit_once('.')
            .is_some_and(|(_, ext)| NON_RUST_EXTS.contains(&ext))
    };
    let mut paths = Vec::new();
    for top in ["crates", "tools", "examples"] {
        let dir = root.join(top);
        if dir.is_dir() {
            walk_files(&dir, &keep, &mut paths)?;
        }
    }
    let mut out = BTreeMap::new();
    for path in paths {
        let Ok(src) = fs::read_to_string(&path) else {
            continue;
        };
        if src.contains("PROT_EXEC") {
            out.insert(rel_str(root, &path), src);
        }
    }
    Ok(out)
}

/// Every non-Rust `PROT_EXEC` source is reviewed, and every reviewed file still names it.
pub fn check_non_rust_exec(
    found: &BTreeMap<String, String>,
    reviewed: &[ReviewedFile],
) -> Vec<String> {
    let mut hits = Vec::new();
    for path in found.keys() {
        if !reviewed.iter().any(|r| r.file == path.as_str()) {
            hits.push(format!(
                "E_EXEC_MAP_UNREVIEWED: {path}: names `PROT_EXEC` but is not in NON_RUST_EXEC_MAP_FILES"
            ));
        }
    }
    for r in reviewed {
        if !found.contains_key(r.file) {
            hits.push(format!(
                "E_ADMISSION_LEDGER_STALE: NON_RUST_EXEC_MAP_FILES: {} no longer names `PROT_EXEC`; remove the entry",
                r.file
            ));
        }
    }
    hits
}

/// Runs the gate on the repository at `root`.
pub fn check_repo(root: &Path) -> Result<String, Vec<String>> {
    let files = load_sources(root, &LEDGER).map_err(|e| vec![e])?;
    let mut hits = check_sources(&files, &LEDGER);
    let manifests = load_manifests(root).map_err(|e| vec![e])?;
    hits.extend(check_feature_gates(&manifests, FEATURE_GATES));
    let non_rust = load_non_rust_exec_sources(root).map_err(|e| vec![e])?;
    hits.extend(check_non_rust_exec(&non_rust, NON_RUST_EXEC_MAP_FILES));
    if !hits.is_empty() {
        return Err(hits);
    }
    let proofs: usize = LEDGER.proofs.iter().map(|p| p.min).sum();
    Ok(format!(
        "{} typed entry points with refusal tests, {} type tripwires, {} cfg-gated items, {proofs} compile_fail proofs, {} reviewed statement-only replay sites, {} reviewed RX seal sites, {} reviewed W^X core seal sites, {} reviewed unwitnessed TLB flush sites, {} feature gates, {} reviewed non-Rust PROT_EXEC files",
        LEDGER.entry_points.len(),
        LEDGER.tripwires.len(),
        LEDGER.cfg_gated_items.len(),
        LEDGER.replay_sites.len(),
        LEDGER.seal_sites.len(),
        LEDGER.wx_seal_sites.len(),
        LEDGER.wx_flush_sites.len(),
        FEATURE_GATES.len(),
        NON_RUST_EXEC_MAP_FILES.len()
    ))
}

fn check_reviewed_ident_sites(
    prod: &str,
    path: &str,
    ident: &str,
    skip_func: Option<&str>,
    sites: &[ReviewedSite],
    hits: &mut Vec<String>,
    format_hit: impl Fn(&str) -> String,
) {
    for func in ident_sites(prod, ident) {
        if skip_func.is_some() && func == skip_func {
            continue;
        }
        let reviewed =
            func.is_some_and(|f| sites.iter().any(|s| s.file == path && s.function == f));
        if !reviewed {
            hits.push(format_hit(func.unwrap_or("<module>")));
        }
    }
}

/// `cargo xtask check-admission-binding`: runs gate 17 alone (sub-second; used by pre-commit).
pub fn run(args: &[String]) -> Result<(), String> {
    if crate::util::parse_no_args_help(
        args,
        "check-admission-binding",
        "Usage: cargo xtask check-admission-binding\n\nRuns hygiene gate 17 alone: typed .npkg v3 admission (required statement and code bindings, private proof types, compile_fail proofs), the admission entry-point ledger with refusal-code tests, and the reviewed statement-only replay and RX seal sites.",
    )? {
        return Ok(());
    }
    let root = crate::util::repo_root()?;
    match check_repo(&root) {
        Ok(summary) => {
            println!("[ADMISSION-BINDING PASS] {summary}");
            Ok(())
        }
        Err(hits) => crate::util::fail_with_violations(
            &hits,
            "",
            format!(
                ".npkg v3 admission binding gate failed ({} violation(s))",
                hits.len()
            ),
        ),
    }
}
