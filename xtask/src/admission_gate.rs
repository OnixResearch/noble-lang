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
    mask_rust_bytes, rust_byte_classes, strip_cfg_test_and_line_comments, ByteClass,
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
/// The Verus W^X core defines the transitions (`noble-pcc-elf-core`) and re-exports them
/// (`noble-pcc-core`); uses inside those crates are its own proofs and tests, not sites.
const WX_CORE_PREFIXES: [&str; 2] = ["crates/noble-pcc-elf-core/", "crates/noble-pcc-core/"];
const PVH_NSTO_FILE: &str = "crates/noble-embed/src/pvh_nsto_hotswap.rs";
const STORE_LINKED_FILE: &str = "tools/noble-execd/src/store_linked_port.rs";
const ZEROTRUST_DEMO_FILE: &str = "crates/noble-embed/examples/zerotrust_autoopt_hotswap.rs";

pub const ADMISSION_ENTRY_POINTS: &[AdmissionEntryPoint] = &[
    AdmissionEntryPoint {
        file: CORE_FILE,
        function: ADMIT,
        tests: &[tests_in(
            "crates/noble-verify-core/tests/npkg_v3_code_binding.rs",
            &[SWAP, MEANING, MISSING_BINDING, MISSING_STATEMENT, UNAUTHENTICATED],
        )],
    },
    AdmissionEntryPoint {
        file: EMBED_FILE,
        function: "verify_npkg_v3_embed_admitted",
        tests: &[
            tests_in(
                "crates/noble-embed/tests/npkg_v3_admission_e2e.rs",
                &[
                    SWAP,
                    "EMBED_E_NPKG_V3_BINDING_REQUIRED",
                    "EMBED_E_NPKG_V3_UNAUTHENTICATED",
                    MISSING_BINDING,
                    MISSING_STATEMENT,
                    UNAUTHENTICATED,
                ],
            ),
        ],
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
            tests_in("tools/noble-execd/src/agent_eval.rs", &[UNAUTHENTICATED]),
        ],
    },
    AdmissionEntryPoint {
        file: "tools/noble-verify-abi/src/stdlib_cabi.rs",
        function: "noble_stdlib_admit_npkg_v3",
        tests: &[tests_in(
            "tools/noble-verify-abi/src/stdlib_cabi.rs",
            &[
                "AbiStatus::NpkgV3CodeBindingMismatch",
                "AbiStatus::NpkgV3MeaningClosureMismatch",
                "AbiStatus::NpkgV3BindingRequired",
                "AbiStatus::NpkgV3Unauthenticated",
            ],
        )],
    },
    AdmissionEntryPoint {
        file: "tools/noble-iroh-store/src/superopt_market.rs",
        function: "submit_candidate_bao_stream",
        tests: &[tests_in(
            "tools/noble-iroh-store/src/superopt_market.rs",
            &[SWAP, MISSING_BINDING, MISSING_STATEMENT],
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

/// Statement-only replay outside `noble-verify-core`. These sites report; none can admit,
/// because admission needs `NpkgV3AdmissionPolicy` and sealing needs a proof type.
pub const STATEMENT_ONLY_REPLAY_SITES: &[ReviewedSite] = &[
    ReviewedSite {
        file: EMBED_FILE,
        function: "verify_npkg_v3_embed_nostd",
        reason: "reports a replay view; seal_admitted_npkg_v3_rx only takes NpkgV3Admitted",
    },
    ReviewedSite {
        file: "crates/noble-tools/src/workflow_cli.rs",
        function: "replay_npkg_v3_embedded_proofs",
        reason: "reports statement_bound/code_bound; `noble run` refuses unless both are true",
    },
    ReviewedSite {
        file: "crates/noble-witness-check/src/npkg_v3.rs",
        function: "verify_npkg_v3_with_nostd_replay",
        reason: "standalone witness report; mints no admission and seals nothing",
    },
    ReviewedSite {
        file: "crates/noble-witness-check/src/npkg_v3.rs",
        function: "run_verify_npkg_cli_dispatch",
        reason: "`verify-npkg` CLI report; mints no admission and seals nothing",
    },
    ReviewedSite {
        file: "tools/noble-verify-abi/src/lib.rs",
        function: "noble_abi_verify_npkg_v3",
        reason: "C ABI report; its `admitted` flag is view.admitted(), which needs statement and code binding",
    },
];

/// Every non-test function that seals pages RX (port implementations that only delegate to an
/// inner port are not sites).
pub const RX_SEAL_SITES: &[ReviewedSite] = &[
    ReviewedSite {
        file: EMBED_FILE,
        function: "seal_admitted_npkg_v3_rx",
        reason: "takes &NpkgV3Admitted (compile_fail doctest: a replay view is rejected)",
    },
    ReviewedSite {
        file: HOTSWAP_FILE,
        function: "seal_verified_code_rx",
        reason: "takes &NpkgV3Admitted from bind_initial, hotswap_from_bao_stream or rollback; re-checks the sealed BLAKE3",
    },
    ReviewedSite {
        file: FOUNDRY_FILE,
        function: "seal_verified_code_rx",
        reason: "seals HandleInstallPayload code, which carries &NpkgV3CodeBound (compile_fail doctest), or on rollback a snapshot of code installed that way; re-checks the sealed BLAKE3",
    },
    ReviewedSite {
        file: "crates/noble-tools/src/workflow_cli.rs",
        function: "cmd_workflow_run",
        reason: "`noble run` seals into SimulatedWxMemoryPort only after evaluate_admission_gate admits, which needs a statement- and code-bound NLD1 replay",
    },
    ReviewedSite {
        file: ZEROTRUST_DEMO_FILE,
        function: "stage_seal_flush_and_activate",
        reason: "zero-trust demo (feature unadmitted-raw-images): seals a SimulatedWxMemoryPort copy of the staged bytes so the bare-metal dispatcher records its TLB flush against that seal's I-cache witness; maps nothing",
    },
];

/// Reviewed non-test sites in `crates/noble-embed/` that still invoke legacy v1/v2
/// `verify_npkg_container_bytes`. Any new non-test use in `noble-embed` fails closed.
pub const EMBED_LEGACY_NPKG_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: "crates/noble-embed/src/npkg.rs",
    function: "verify_and_extract_npkg_provenance",
    reason: "pure semantic upgrade compatibility diff only; mints no admission and seals no RX pages",
}];

/// Reviewed non-test sites allowed to mint `SealedExecRegion` via `from_audited_os_seal`.
pub const OS_SEAL_MINT_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: OS_EXEC_MEM_FILE,
    function: SEAL,
    reason: "audited POSIX mmap(RW)->mprotect(RX) + hardware AArch64/x86_64 I-cache coherency barrier",
}];

/// Reviewed non-test sites allowed to mint an `ExecRegionId` via `from_audited_os_port`.
pub const OS_REGION_MINT_SITES: &[ReviewedSite] = &[ReviewedSite {
    file: OS_EXEC_MEM_FILE,
    function: "alloc_rw_pages",
    reason: "audited POSIX port: ids name regions it mapped RW itself",
}];

/// Direct calls of the Verus W^X core's boolean seal `wx_seal_rx_after_verify(slot,
/// admission_ok, bytes_hash_matched)` (audits F3 and F4). The core proves the page-state
/// machine for whatever two booleans it is given, so each caller is reviewed for where they
/// come from. A caller holding `NpkgV3Admitted` uses the typed `wx_seal_rx_for_admitted`.
pub const WX_SEAL_SITES: &[ReviewedSite] = &[
    ReviewedSite {
        file: CORE_FILE,
        function: "wx_seal_rx_with_permit",
        reason: "the linear SealPermit wrapper: permit is minted solely by NpkgV3Admitted::mint_seal_permit (Admitted provenance required) and staged bytes must match permit length & BLAKE3",
    },
    ReviewedSite {
        file: BAREMETAL_FILE,
        function: "seal_rx_after_verify",
        reason: "admission_ok needs the AdmissionCapability's artifact, capability and slot-binding digests to match a slot staged from a VerifiedBareMetalCodeImage, which default builds mint only from &NpkgV3Admitted; bytes re-hashed from the staged buffer",
    },
    ReviewedSite {
        file: FOUNDRY_FILE,
        function: "bind_initial",
        reason: "HandleInstallPayload carries &NpkgV3CodeBound (compile_fail doctest) of a candidate whose LMS signature evaluate_candidate checked; exec_text re-hashed",
    },
    ReviewedSite {
        file: FOUNDRY_FILE,
        function: "hotswap_verified_winner",
        reason: "HandleInstallPayload carries &NpkgV3CodeBound (compile_fail doctest) of a candidate whose LMS signature evaluate_candidate checked; exec_text re-hashed",
    },
    ReviewedSite {
        file: FOUNDRY_FILE,
        function: "rollback",
        reason: "re-seals a snapshot of code installed through HandleInstallPayload; snapshot re-hashed against its recorded image digest",
    },
    ReviewedSite {
        file: PVH_NSTO_FILE,
        function: "stage_seal_and_flush_wx",
        reason: "PIN-ONLY: NSTO v1 module checked by parse_and_verify_nsto_with_pins (structure and BLAKE3 pins), no proof replay; staged bytes re-hashed. Not .npkg admission (follow-up)",
    },
    ReviewedSite {
        file: STORE_LINKED_FILE,
        function: "seal_and_flush_mapped_wx",
        reason: "PIN-ONLY: NSTO v1 store-linked slot checked by parse_and_verify_nsto_with_pins (structure and BLAKE3 pins), no proof replay; staged bytes re-hashed before this call. Not .npkg admission (follow-up)",
    },
];

/// Direct calls of the Verus W^X core's unwitnessed `wx_mark_tlb_flushed` (audit F4). Everything
/// else uses `wx_mark_tlb_flushed_with_witness` -> Verus-verified `wx_mark_tlb_flushed_checked`,
/// which requires the `IcacheFlushWitness` of a seal of exactly the slot's bytes.
pub const WX_UNWITNESSED_FLUSH_SITES: &[ReviewedSite] = &[
    ReviewedSite {
        file: PVH_NSTO_FILE,
        function: "on_flush_tlb",
        reason: "default PvhWxTransitionPort hook for the pin-only NSTO path; a platform port overrides it with its TLB shootdown (follow-up: require a witness)",
    },
    ReviewedSite {
        file: STORE_LINKED_FILE,
        function: "on_flush_tlb",
        reason: "default ExecdWxTransitionPort hook for the pin-only NSTO store-linked path; a platform port overrides it (follow-up: require a witness)",
    },
];

/// Reviewed non-test files allowed to contain raw `mprotect(..., PROT_EXEC)` (either the audited
/// Rust OS memory port or existing C silicon parity/benchmark harness templates).
/// When `function` is non-empty, every call in that file must sit in that exact function.
pub const RAW_MPROTECT_EXEC_SITES: &[ReviewedSite] = &[
    ReviewedSite {
        file: OS_EXEC_MEM_FILE,
        function: SEAL,
        reason: "audited OS ExecMemoryPort W^X RX seal followed immediately by AArch64/x86_64 I-cache barrier",
    },
    ReviewedSite {
        file: "crates/noble-ci-gates/src/full_parser_refinement.rs",
        function: "",
        reason: "embedded C silicon parity harness template for parser refinement gate",
    },
    ReviewedSite {
        file: "crates/noble-lower/src/store_world_regalloc.rs",
        function: "",
        reason: "embedded C guarded silicon parity harness template",
    },
    ReviewedSite {
        file: "crates/noble-lower/src/store_world_superopt.rs",
        function: "",
        reason: "embedded C guarded silicon parity harness template",
    },
    ReviewedSite {
        file: "tools/noble-bench-suite/src/dogfood_scan_bench.rs",
        function: "",
        reason: "embedded C benchmark harness template",
    },
    ReviewedSite {
        file: "tools/noble-bench-suite/src/nostd_bench.rs",
        function: "",
        reason: "embedded C benchmark harness template",
    },
    ReviewedSite {
        file: "tools/noble-sqlite/src/npkg_vfs_runner.rs",
        function: "",
        reason: "embedded C VFS runner harness with pre-mprotect BLAKE3 verification",
    },
    ReviewedSite {
        file: "tools/noble-sqlite-bench/src/lib.rs",
        function: "",
        reason: "embedded C benchmark runner harness with pre-mprotect BLAKE3 verification",
    },
];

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
];

pub const COMPILE_FAIL_PROOFS: &[CompileFailProof] = &[
    CompileFailProof { file: CORE_FILE, code: "E0063", min: 1 },
    CompileFailProof { file: CORE_FILE, code: "E0451", min: 3 },
    CompileFailProof { file: CORE_FILE, code: "E0308", min: 6 },
    CompileFailProof { file: CORE_FILE, code: "E0599", min: 1 },
    CompileFailProof { file: EVIDENCE_FILE, code: "E0451", min: 1 },
    CompileFailProof { file: EVIDENCE_FILE, code: "E0308", min: 2 },
    CompileFailProof { file: PORTS_FILE, code: "E0451", min: 1 },
    CompileFailProof { file: PORTS_FILE, code: "E0308", min: 1 },
    CompileFailProof { file: PORTS_FILE, code: "E0599", min: 1 },
    CompileFailProof { file: EMBED_FILE, code: "E0308", min: 1 },
    CompileFailProof { file: BAREMETAL_FILE, code: "E0308", min: 2 },
    CompileFailProof { file: BAREMETAL_FILE, code: "E0599", min: 1 },
    CompileFailProof { file: BAREMETAL_FILE, code: "E0061", min: 1 },
    CompileFailProof { file: MARKET_FILE, code: "E0308", min: 1 },
    CompileFailProof { file: FOUNDRY_FILE, code: "E0308", min: 1 },
];

/// Proof/permit types and the ONLY functions allowed to build each with a struct literal.
const MINTS: &[(&str, &str, &[&str])] = &[
    (CORE_FILE, "NpkgV3CodeBound", &[CODE_BOUND]),
    (CORE_FILE, "NpkgV3Admitted", &[ADMIT]),
    (
        CORE_FILE,
        "SealPermit",
        &["mint_seal_permit", "mint_code_bound_seal_permit"],
    ),
    (
        EVIDENCE_FILE,
        "VerifiedTheoremRef",
        &["from_checked_export", "from_binary_delta_report"],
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
        file: BAREMETAL_FILE,
        item: "pub fn verify_unadmitted_raw_code_image",
        cfg: "#[cfg(any(test, feature = \"unadmitted-raw-images\"))]",
        why: "the raw-bytes bare-metal path replays no proof; default builds must not have it (audit F1)",
    },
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

pub const FEATURE_GATES: &[FeatureGate] = &[
    FeatureGate {
        feature: "unadmitted-raw-images",
        declared_in: "crates/noble-embed/Cargo.toml",
        enabled_by: &[],
        why: "stages raw bytes matched only against an AdmissionCapability digest (audit F1); only the zero-trust demo's own targets require it",
    },
    FeatureGate {
        feature: "audited-os-exec-port",
        declared_in: "crates/noble-verify-core/Cargo.toml",
        enabled_by: &["tools/noble-verify-abi/Cargo.toml"],
        why: "mints SealedExecRegion and ExecRegionId that claim a hardware barrier (audit F4); only the audited OS port in noble-verify-abi",
    },
];

/// A non-Rust source file reviewed for the executable memory it maps.
pub struct ReviewedFile {
    pub file: &'static str,
    pub reason: &'static str,
}

/// Every C, header, Python, TypeScript, JavaScript and Go source under `crates/`, `tools/` and
/// `examples/` that names `PROT_EXEC` (audit F3). A numeric protection argument is not
/// detected; review catches those.
pub const NON_RUST_EXEC_MAP_FILES: &[ReviewedFile] = &[
    ReviewedFile {
        file: "examples/ff-consumer-demo/demo.c",
        reason: "consumer demo: runs kernels through noble_npkg_open_unadmitted only when invoked with --run-unadmitted, and says so (audit F2)",
    },
    ReviewedFile {
        file: "examples/sdk-bun/noble_npkg.ts",
        reason: "Bun SDK: loadUnadmittedNpkg maps after container and hash checks only, named for it (audit F2)",
    },
    ReviewedFile {
        file: "examples/sdk-bun/noble_nsto.ts",
        reason: "Bun SDK: pin-only NSTO loader (structure and BLAKE3 pins, no proof replay)",
    },
    ReviewedFile {
        file: "examples/sdk-python/noble_npkg.py",
        reason: "Python SDK: load_unadmitted_npkg maps after container and hash checks only, named for it (audit F2)",
    },
    ReviewedFile {
        file: "examples/sdk-python/noble_nsto.py",
        reason: "Python SDK: pin-only NSTO loader (structure and BLAKE3 pins, no proof replay)",
    },
    ReviewedFile {
        file: "tools/noble-crypto-so/npkg_zero_copy_kats.c",
        reason: "out-of-TCB KAT and tamper suite over noble_npkg_open_unadmitted; counts PROT_EXEC maps on tamper",
    },
    ReviewedFile {
        file: "tools/noble-crypto-so/zen5_prot_none_fuzz.c",
        reason: "out-of-TCB silicon ABI fuzz harness (guard pages, poisoned stack)",
    },
    ReviewedFile {
        file: "tools/noble-pack/include/noble_npkg.h",
        reason: "C header loader: noble_npkg_open_unadmitted* map after container and hash checks only, named for it (audit F2)",
    },
    ReviewedFile {
        file: "tools/noble-pack/noble_exec_bench.c",
        reason: "out-of-TCB loader benchmark and tamper suite",
    },
    ReviewedFile {
        file: "tools/noble-pack/tests/noble_npkg_c_smoke.c",
        reason: "C header smoke and tamper test; asserts no PROT_EXEC map on tamper",
    },
    ReviewedFile {
        file: "tools/noble-rsi-factory/verify_reflective_parsers.c",
        reason: "out-of-TCB silicon parity harness for proved byte sequences",
    },
    ReviewedFile {
        file: "tools/noble-rsi-factory/zen5_gate_screen.c",
        reason: "out-of-TCB silicon screen and benchmark",
    },
    ReviewedFile {
        file: "tools/noble-rsi-factory/zen5_parse_screen.c",
        reason: "out-of-TCB silicon screen and benchmark",
    },
    ReviewedFile {
        file: "tools/noble-rsi-factory/zen5_rsi_screen.c",
        reason: "out-of-TCB silicon screen and benchmark",
    },
    ReviewedFile {
        file: "tools/noble-rust-to-nssa/harness/verify_asn1_cbor_zen5.c",
        reason: "out-of-TCB silicon parity harness for proved byte sequences",
    },
    ReviewedFile {
        file: "tools/noble-smp-crypto-pipeline/smp_crypto_pipeline_bench.c",
        reason: "out-of-TCB multi-core benchmark harness",
    },
    ReviewedFile {
        file: "tools/noble-smp-spsc-bench/smp_tso_spsc_bench.c",
        reason: "out-of-TCB multi-core stress harness",
    },
    ReviewedFile {
        file: "tools/noble-wasm-unikernel/verify-pure-os-wasm-peer.mjs",
        reason: "out-of-TCB cross-ISA differential harness",
    },
];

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
pub fn strip_use_declarations(text: &str) -> String {
    let mut out = Vec::new();
    let mut in_use = false;
    for line in text.lines() {
        let s = line.trim_start();
        let starts_use = ["use ", "pub use ", "pub(crate) use ", "pub(super) use "]
            .iter()
            .any(|p| s.starts_with(p));
        if in_use || starts_use {
            in_use = !line.contains(';');
            out.push("");
            continue;
        }
        out.push(line);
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
        if let Some(close) = matching_brace_in(structure, open) {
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

/// Index of the `)` closing the `(` at `open`.
fn matching_paren(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, b) in text[open..].bytes().enumerate() {
        match b {
            b'(' => depth += 1,
            b')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(open + i);
                }
            }
            _ => {}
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
        let Some(close) = matching_paren(text, open) else {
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

/// Index of the `}` closing the `{` at `open`, ignoring braces in literals and comments.
fn matching_brace(text: &str, open: usize) -> Option<usize> {
    matching_brace_in(&structure_text(text), open)
}

/// [`matching_brace`] over text whose literals are already blanked.
fn matching_brace_in(structure: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, b) in structure[open..].bytes().enumerate() {
        match b {
            b'{' => depth += 1,
            b'}' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(open + i);
                }
            }
            _ => {}
        }
    }
    None
}

/// Whether `text` contains `ident` as a whole identifier.
fn contains_ident(text: &str, ident: &str) -> bool {
    let bytes = text.as_bytes();
    text.match_indices(ident).any(|(idx, _)| {
        let end = idx + ident.len();
        (idx == 0 || !is_ident_byte(bytes[idx - 1])) && (end == bytes.len() || !is_ident_byte(bytes[end]))
    })
}

/// Whether `ident` is followed by `as <name>` anywhere (an import rename).
fn renamed_on_import(text: &str, ident: &str) -> bool {
    let bytes = text.as_bytes();
    text.match_indices(ident).any(|(idx, _)| {
        let end = idx + ident.len();
        let whole = (idx == 0 || !is_ident_byte(bytes[idx - 1]))
            && (end == bytes.len() || !is_ident_byte(bytes[end]));
        let rest = text[end..].trim_start();
        whole && rest.starts_with("as") && rest[2..].starts_with(|c: char| c.is_whitespace())
    })
}

/// Text of an item: a function up to its body, a struct including its body.
pub fn item_text<'a>(text: &'a str, item: &str) -> Option<&'a str> {
    let bytes = text.as_bytes();
    let mut from = 0usize;
    let start = loop {
        let idx = from + text[from..].find(item)?;
        let end = idx + item.len();
        from = end;
        let prev_ok = idx == 0 || !is_ident_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if prev_ok && next_ok {
            break idx;
        }
    };
    let open = start + text[start..].find('{')?;
    if !item.contains("struct ") {
        return Some(&text[start..open]);
    }
    let close = matching_brace(text, open)?;
    Some(&text[start..=close])
}

/// Body of the production function `name` (from its declaration to its closing brace).
pub fn fn_body<'a>(text: &'a str, name: &str) -> Option<&'a str> {
    let span = fn_spans(text, &structure_text(text))
        .into_iter()
        .find(|span| span.name == name)?;
    Some(&text[span.decl..=span.close])
}

/// Bodies of every `impl` block (inherent or trait) whose self type is `ty`.
pub fn impl_bodies_for<'a>(text: &'a str, ty: &str) -> Vec<&'a str> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    for (idx, _) in text.match_indices("impl") {
        let end = idx + 4;
        let is_word = (idx == 0 || !is_ident_byte(bytes[idx - 1]))
            && (end == bytes.len() || !is_ident_byte(bytes[end]));
        if !is_word {
            continue;
        }
        let Some(open_rel) = text[idx..].find('{') else {
            continue;
        };
        let header = &text[end..idx + open_rel];
        let self_ty = header.rsplit_once(" for ").map_or(header, |(_, target)| target);
        if !contains_ident(self_ty, ty) {
            continue;
        }
        if let Some(close) = matching_brace(text, idx + open_rel) {
            out.push(&text[idx + open_rel..=close]);
        }
    }
    out
}

/// The attribute lines directly above the first non-comment occurrence of `item` in `src`
/// (doc comments skipped), or `None` when the item is absent.
pub fn item_attributes(src: &str, item: &str) -> Option<Vec<String>> {
    let code = mask_rust_bytes(src, &rust_byte_classes(src), ByteClass::Comment);
    let bytes = code.as_bytes();
    let mut from = 0usize;
    let start = loop {
        let idx = from + code[from..].find(item)?;
        let end = idx + item.len();
        from = end;
        let prev_ok = idx == 0 || !is_ident_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if prev_ok && next_ok {
            break idx;
        }
    };
    let line_start = src[..start].rfind('\n').map_or(0, |p| p + 1);
    let mut attrs = Vec::new();
    for line in src[..line_start].lines().rev() {
        let t = line.trim();
        if t.starts_with("#[") {
            attrs.push(t.to_string());
        } else if !t.starts_with("//") {
            break;
        }
    }
    Some(attrs)
}

/// Type tripwires, minting checks and `compile_fail` proof counts.
pub fn check_types(files: &BTreeMap<String, String>, ledger: &Ledger<'_>) -> Vec<String> {
    let mut hits = Vec::new();
    for tw in ledger.tripwires {
        let Some(src) = files.get(tw.file) else {
            hits.push(format!("E_ADMISSION_TYPE_WEAKENED: {} not found ({})", tw.file, tw.why));
            continue;
        };
        let prod = production_text(src);
        let Some(item) = item_text(&prod, tw.item) else {
            hits.push(format!(
                "E_ADMISSION_TYPE_WEAKENED: {}: `{}` not found ({})",
                tw.file, tw.item, tw.why
            ));
            continue;
        };
        for needle in tw.must_contain {
            if !item.contains(needle) {
                hits.push(format!(
                    "E_ADMISSION_TYPE_WEAKENED: {}: `{}` lost `{needle}` ({})",
                    tw.file, tw.item, tw.why
                ));
            }
        }
        for needle in tw.must_not_contain {
            let body = item.find('{').map_or(item, |p| &item[p..]);
            if body.contains(needle) {
                hits.push(format!(
                    "E_ADMISSION_TYPE_WEAKENED: {}: `{}` contains `{needle}` ({})",
                    tw.file, tw.item, tw.why
                ));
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
        for body in impl_bodies_for(&prod, ty) {
            if struct_literal_flags(body, "Self").into_iter().any(|b| b) {
                hits.push(format!(
                    "E_ADMISSION_FORGEABLE: {file}: an impl block for `{ty}` builds it with `Self {{ .. }}`; only `{allowed}` may"
                ));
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
        let found = files.get(proof.file).map_or(0, |src| src.matches(&fence).count());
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
/// literal (`Ty {` or `Ty{`), excluding `struct Ty {`, `impl Ty {`, and `let Ty {` destructuring.
fn struct_literal_flags(text: &str, ty: &str) -> Vec<bool> {
    let bytes = text.as_bytes();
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
        let is_non_literal_ctx = ends_with_keyword(before, "struct")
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
        if !declared_fns(&prod).iter().any(|(name, _)| *name == ep.function) {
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
            let (body, place) = match at.scope {
                AttackScope::Tests => (tests.clone(), "tests".to_string()),
                AttackScope::BuiltInto(func) => {
                    if !tests.contains(func) {
                        hits.push(format!(
                            "E_ADMISSION_ATTACK_TESTS_MISSING: {}: tests no longer call `{func}`, which holds the attack controls for `{}`",
                            at.file, ep.function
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
                    hits.push(format!(
                        "E_ADMISSION_ATTACK_TESTS_MISSING: {}: {place} for `{}` must assert `{code}`",
                        at.file, ep.function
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
            for func in ident_sites(&prod, REPLAY) {
                let reviewed = func.is_some_and(|f| {
                    ledger
                        .replay_sites
                        .iter()
                        .any(|s| s.file == path.as_str() && s.function == f)
                });
                if !reviewed {
                    hits.push(format!(
                        "E_STATEMENT_ONLY_REPLAY_UNREVIEWED: {path}: `{}` replays without the typed admission policy; use {ADMIT} or {CODE_BOUND}, or add a reviewed reporting site to STATEMENT_ONLY_REPLAY_SITES",
                        func.unwrap_or("<module>")
                    ));
                }
            }
        }
        for func in ident_sites(&prod, SEAL) {
            // A port implementation delegating to its inner port is not a sealing decision.
            if func == Some(SEAL) {
                continue;
            }
            let reviewed = func.is_some_and(|f| {
                ledger
                    .seal_sites
                    .iter()
                    .any(|s| s.file == path.as_str() && s.function == f)
            });
            if !reviewed {
                hits.push(format!(
                    "E_RX_SEAL_UNREVIEWED: {path}: `{}` seals pages RX outside the reviewed sites in RX_SEAL_SITES",
                    func.unwrap_or("<module>")
                ));
            }
        }
        // Guard against new non-test legacy v1/v2 `verify_npkg_container_bytes` calls in noble-embed.
        if path.starts_with("crates/noble-embed/src/") {
            for func in ident_sites(&prod, LEGACY_NPKG_VERIFY) {
                let reviewed = func.is_some_and(|f| {
                    ledger
                        .embed_legacy_npkg_sites
                        .iter()
                        .any(|s| s.file == path.as_str() && s.function == f)
                });
                if !reviewed {
                    hits.push(format!(
                        "E_EMBED_LEGACY_NPKG_UNREVIEWED: {path}: `{}` invokes unreplayed legacy `{LEGACY_NPKG_VERIFY}` in noble-embed; migrate to `&NpkgV3Admitted` or register a non-admitting site in EMBED_LEGACY_NPKG_SITES",
                        func.unwrap_or("<module>")
                    ));
                }
            }
        }
        // Guard `SealedExecRegion::from_audited_os_seal` so only audited OS memory ports mint OS seals.
        if path != PORTS_FILE {
            for func in ident_sites(&prod, OS_SEAL_MINT) {
                let reviewed = func.is_some_and(|f| {
                    ledger
                        .os_seal_mint_sites
                        .iter()
                        .any(|s| s.file == path.as_str() && s.function == f)
                });
                if !reviewed {
                    hits.push(format!(
                        "E_OS_SEAL_UNREVIEWED: {path}: `{}` calls `{OS_SEAL_MINT}` outside OS_SEAL_MINT_SITES",
                        func.unwrap_or("<module>")
                    ));
                }
            }
        }
        if path != PORTS_FILE {
            for func in ident_sites(&prod, OS_REGION_MINT) {
                let reviewed = func.is_some_and(|f| {
                    ledger
                        .os_region_mint_sites
                        .iter()
                        .any(|s| s.file == path.as_str() && s.function == f)
                });
                if !reviewed {
                    hits.push(format!(
                        "E_OS_SEAL_UNREVIEWED: {path}: `{}` calls `{OS_REGION_MINT}` outside OS_REGION_MINT_SITES",
                        func.unwrap_or("<module>")
                    ));
                }
            }
        }
        // Direct uses of the Verus W^X core's boolean seal and unwitnessed TLB transition
        // (audits F3 and F4). The core's own crates define and re-export them.
        if !WX_CORE_PREFIXES.iter().any(|p| path.starts_with(p)) {
            for (ident, sites, list, code) in [
                (WX_SEAL, ledger.wx_seal_sites, "WX_SEAL_SITES", "E_WX_SEAL_UNREVIEWED"),
                (
                    WX_FLUSH,
                    ledger.wx_flush_sites,
                    "WX_UNWITNESSED_FLUSH_SITES",
                    "E_WX_UNWITNESSED_FLUSH_UNREVIEWED",
                ),
            ] {
                for func in ident_sites(&prod, ident) {
                    let reviewed = func.is_some_and(|f| {
                        sites.iter().any(|s| s.file == path.as_str() && s.function == f)
                    });
                    if !reviewed {
                        hits.push(format!(
                            "{code}: {path}: `{}` calls `{ident}` outside {list}",
                            func.unwrap_or("<module>")
                        ));
                    }
                }
            }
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
        ("EMBED_LEGACY_NPKG_SITES", ledger.embed_legacy_npkg_sites, LEGACY_NPKG_VERIFY),
        ("OS_SEAL_MINT_SITES", ledger.os_seal_mint_sites, OS_SEAL_MINT),
        ("OS_REGION_MINT_SITES", ledger.os_region_mint_sites, OS_REGION_MINT),
        ("WX_SEAL_SITES", ledger.wx_seal_sites, WX_SEAL),
        ("WX_UNWITNESSED_FLUSH_SITES", ledger.wx_flush_sites, WX_FLUSH),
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
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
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

/// Repo-relative path of `path`, with `/` separators.
fn rel_path(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .to_string_lossy()
        .replace('\\', "/")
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
        out.insert(rel_path(root, &path), src);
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
            out.insert(rel_path(root, &path), src);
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

/// `cargo xtask check-admission-binding`: runs gate 17 alone (sub-second; used by pre-commit).
pub fn run(args: &[String]) -> Result<(), String> {
    if let Some(first) = args.first() {
        if first == "-h" || first == "--help" {
            println!(
                "Usage: cargo xtask check-admission-binding\n\nRuns hygiene gate 17 alone: typed .npkg v3 admission (required statement and code bindings, private proof types, compile_fail proofs), the admission entry-point ledger with refusal-code tests, and the reviewed statement-only replay and RX seal sites."
            );
            return Ok(());
        }
        return Err(format!("unknown argument `{first}` for check-admission-binding"));
    }
    let root = crate::util::repo_root()?;
    match check_repo(&root) {
        Ok(summary) => {
            println!("[ADMISSION-BINDING PASS] {summary}");
            Ok(())
        }
        Err(hits) => {
            for hit in &hits {
                eprintln!("{hit}");
            }
            Err(format!(
                ".npkg v3 admission binding gate failed ({} violation(s))",
                hits.len()
            ))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::util::repo_root;
    use std::sync::OnceLock;

    fn repo_files() -> BTreeMap<String, String> {
        static FILES: OnceLock<BTreeMap<String, String>> = OnceLock::new();
        FILES
            .get_or_init(|| {
                let root = repo_root().expect("repo root");
                load_sources(&root, &LEDGER).expect("load sources")
            })
            .clone()
    }

    /// Applies `edit` to one real file and returns the gate's violations.
    fn mutate(path: &str, edit: impl FnOnce(&str) -> String) -> Vec<String> {
        let mut files = repo_files();
        let src = files.get(path).unwrap_or_else(|| panic!("{path} loaded"));
        let changed = edit(src);
        assert_ne!(&changed, src, "mutation of {path} must change the file");
        files.insert(path.to_string(), changed);
        check_sources(&files, &LEDGER)
    }

    fn replace_once(src: &str, from: &str, to: &str) -> String {
        assert!(src.contains(from), "expected `{from}` in source");
        src.replacen(from, to, 1)
    }

    const EMPTY_LEDGER: Ledger<'static> = Ledger {
        entry_points: &[],
        replay_sites: &[],
        seal_sites: &[],
        embed_legacy_npkg_sites: &[],
        os_seal_mint_sites: &[],
        os_region_mint_sites: &[],
        wx_seal_sites: &[],
        wx_flush_sites: &[],
        raw_mprotect_exec_sites: &[],
        tripwires: &[],
        cfg_gated_items: &[],
        proofs: &[],
    };

    fn assert_hit(hits: &[String], code: &str, needle: &str) {
        assert!(
            hits.iter().any(|h| h.starts_with(code) && h.contains(needle)),
            "expected {code} mentioning `{needle}`, got {hits:#?}"
        );
    }

    #[test]
    fn gate17_passes_on_repo() {
        let root = repo_root().expect("repo root");
        let summary = check_repo(&root).unwrap_or_else(|hits| panic!("{hits:#?}"));
        assert!(summary.contains("typed entry points"));
    }

    #[test]
    fn optional_bindings_field_is_caught() {
        let hits = mutate(CORE_FILE, |s| {
            replace_once(
                s,
                "pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,",
                "pub symbol_bindings: Option<&'a BTreeMap<(String, String), DeltaCodeBinding>>,",
            )
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "symbol_bindings");
    }

    #[test]
    fn public_proof_field_is_caught() {
        let hits = mutate(CORE_FILE, |s| {
            replace_once(
                s,
                "    code_bound: NpkgV3CodeBound<'a>,\n}",
                "    pub code_bound: NpkgV3CodeBound<'a>,\n}",
            )
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "NpkgV3Admitted");
    }

    #[test]
    fn extra_constructor_is_caught() {
        let hits = mutate(CORE_FILE, |s| {
            replace_once(
                s,
                "impl<'a> NpkgV3Admitted<'a> {\n",
                "impl<'a> NpkgV3Admitted<'a> {\n    pub fn trust(code_bound: NpkgV3CodeBound<'a>) -> Self { Self { code_bound } }\n",
            )
        });
        assert_hit(&hits, "E_ADMISSION_FORGEABLE", "impl block for `NpkgV3Admitted`");
    }

    #[test]
    fn struct_literal_outside_minter_is_caught() {
        let hits = mutate(CORE_FILE, |s| {
            format!(
                "{s}\npub fn shortcut<'a>(view: NpkgV3SpecVerifiedView<'a>) -> NpkgV3CodeBound<'a> {{\n    NpkgV3CodeBound {{ view }}\n}}\n"
            )
        });
        assert_hit(&hits, "E_ADMISSION_FORGEABLE", "shortcut");
    }

    #[test]
    fn trait_impl_minting_is_caught() {
        let hits = mutate(CORE_FILE, |s| {
            format!(
                "{s}\nimpl<'a> From<NpkgV3CodeBound<'a>> for NpkgV3Admitted<'a> {{\n    fn from(code_bound: NpkgV3CodeBound<'a>) -> Self {{\n        Self {{ code_bound }}\n    }}\n}}\n"
            )
        });
        assert_hit(&hits, "E_ADMISSION_FORGEABLE", "impl block for `NpkgV3Admitted`");
    }

    #[test]
    fn removed_compile_fail_proof_is_caught() {
        let hits = mutate(CORE_FILE, |s| s.replace("```compile_fail,E0451", "```ignore"));
        assert_hit(&hits, "E_ADMISSION_PROOF_REMOVED", "E0451");
    }

    #[test]
    fn raw_bytes_hotswap_seal_is_caught() {
        let hits = mutate(HOTSWAP_FILE, |s| {
            replace_once(s, "admitted: &NpkgV3Admitted<'_>,\n    expected", "exec_code: &[u8],\n    expected")
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "seal_verified_code_rx");
    }

    #[test]
    fn raw_bytes_foundry_payload_is_caught() {
        let hits = mutate(FOUNDRY_FILE, |s| {
            replace_once(
                s,
                "pub code_bound: &'a NpkgV3CodeBound<'a>,",
                "pub exec_code: &'a [u8],",
            )
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "HandleInstallPayload");
    }

    #[test]
    fn unregistered_admission_entry_is_caught() {
        let hits = mutate("tools/noble-execd/src/admit.rs", |s| {
            format!("pub fn admit_quietly(a: &[u8]) {{\n    let _ = verify_npkg_v3_and_admit(a);\n}}\n{s}")
        });
        assert_hit(&hits, "E_ADMISSION_ENTRY_UNREGISTERED", "admit_quietly");
    }

    #[test]
    fn function_pointer_alias_is_caught() {
        let hits = mutate("tools/noble-execd/src/admit.rs", |s| {
            format!("pub fn sneaky() {{\n    let f = noble_verify_core::npkg_v3_core::verify_npkg_v3_and_replay_code_bound;\n    let _ = f;\n}}\n{s}")
        });
        assert_hit(&hits, "E_ADMISSION_ENTRY_UNREGISTERED", "sneaky");
    }

    #[test]
    fn renamed_import_is_caught() {
        let hits = mutate("tools/noble-execd/src/admit.rs", |s| {
            format!("use noble_verify_core::npkg_v3_core::verify_npkg_v3_and_replay_nld1 as peek;\n{s}")
        });
        assert_hit(&hits, "E_ADMISSION_ALIAS", REPLAY);
    }

    #[test]
    fn dropped_attack_test_is_caught() {
        let hits = mutate("tools/noble-execd/tests/execd_e2e.rs", |s| {
            s.replace("E_NPKG_V3_CODE_BINDING_MISMATCH", "E_NPKG_V3_SOMETHING_ELSE")
        });
        assert_hit(&hits, "E_ADMISSION_ATTACK_TESTS_MISSING", "E_NPKG_V3_CODE_BINDING_MISMATCH");
    }

    #[test]
    fn dropped_builtin_foundry_attack_is_caught() {
        let hits = mutate(FOUNDRY_FILE, |s| {
            replace_once(
                s,
                "} if code == E_NPKG_V3_CODE_BINDING_MISMATCH => {}",
                "} if code == E_NPKG_V3_UNBOUND_STATEMENT => {}",
            )
        });
        assert_hit(&hits, "E_ADMISSION_ATTACK_TESTS_MISSING", "run_live_autonomous_foundry_cycle");
    }

    #[test]
    fn statement_only_replay_outside_core_is_caught() {
        let hits = mutate(EMBED_FILE, |s| {
            format!("pub fn peek(b: &[u8]) {{\n    let _ = verify_npkg_v3_and_replay_nld1(b);\n}}\n{s}")
        });
        assert_hit(&hits, "E_STATEMENT_ONLY_REPLAY_UNREVIEWED", "peek");
    }

    #[test]
    fn new_rx_seal_site_is_caught() {
        let hits = mutate("tools/noble-execd/src/admit.rs", |s| {
            format!("pub fn map_now<M: ExecMemoryPort>(mem: &mut M, r: ExecRegionId) {{\n    let _ = mem.seal_rx_and_flush(r);\n}}\n{s}")
        });
        assert_hit(&hits, "E_RX_SEAL_UNREVIEWED", "map_now");
    }

    #[test]
    fn stale_reviewed_site_is_caught() {
        let hits = mutate(EMBED_FILE, |s| {
            replace_once(
                s,
                "let view = verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, replay_policy)",
                "let view = replay_elsewhere(npkg_bytes, auth, replay_policy)",
            )
        });
        assert_hit(&hits, "E_ADMISSION_LEDGER_STALE", "verify_npkg_v3_embed_nostd");
    }

    #[test]
    fn tests_imports_comments_and_port_delegation_are_ignored() {
        let mut files = BTreeMap::new();
        files.insert(
            "crates/demo/src/lib.rs".to_string(),
            [
                "use noble_verify_core::npkg_v3_core::{",
                "    verify_npkg_v3_and_admit, verify_npkg_v3_and_replay_nld1,",
                "};",
                "// verify_npkg_v3_and_admit(x) in a comment",
                "fn verify_npkg_v3_and_admitted_count() -> usize { 0 }",
                "impl ExecMemoryPort for Wrapper {",
                "    fn seal_rx_and_flush(&mut self, r: ExecRegionId) -> R {",
                "        self.inner.seal_rx_and_flush(r)",
                "    }",
                "}",
                "#[cfg(test)]",
                "mod tests {",
                "    fn t() { verify_npkg_v3_and_admit(a); mem.seal_rx_and_flush(r); }",
                "}",
            ]
            .join("\n"),
        );
        files.insert(
            "crates/demo/tests/e2e.rs".to_string(),
            "fn t() { verify_npkg_v3_and_replay_nld1(a); mem.seal_rx_and_flush(r); }".to_string(),
        );
        let ledger = Ledger {
            entry_points: &[],
            ..EMPTY_LEDGER
        };
        assert_eq!(check_sites(&files, &ledger), Vec::<String>::new());
    }

    #[test]
    fn refusal_code_only_in_import_or_comment_does_not_count() {
        let mut files = BTreeMap::new();
        files.insert(
            "crates/demo/src/lib.rs".to_string(),
            "pub fn admit_demo() {}\n".to_string(),
        );
        files.insert(
            "crates/demo/tests/attacks.rs".to_string(),
            "use noble_verify_core::npkg_v3_core::E_NPKG_V3_CODE_BINDING_MISMATCH;\n// E_NPKG_V3_CODE_BINDING_MISMATCH\n#[test]\nfn swapped() {}\n".to_string(),
        );
        const ATTACKS: &[AttackTests] = &[tests_in("crates/demo/tests/attacks.rs", &[SWAP])];
        let entry = [AdmissionEntryPoint {
            file: "crates/demo/src/lib.rs",
            function: "admit_demo",
            tests: ATTACKS,
        }];
        let ledger = Ledger {
            entry_points: &entry,
            ..EMPTY_LEDGER
        };
        assert_hit(&check_sites(&files, &ledger), "E_ADMISSION_ATTACK_TESTS_MISSING", SWAP);
    }

    #[test]
    fn new_embed_legacy_npkg_call_is_caught() {
        let hits = mutate(BAREMETAL_FILE, |s| {
            format!("pub fn sneak_legacy(b: &[u8]) {{ let _ = verify_npkg_container_bytes(b); }}\n{s}")
        });
        assert_hit(&hits, "E_EMBED_LEGACY_NPKG_UNREVIEWED", "sneak_legacy");
    }

    #[test]
    fn new_raw_mprotect_exec_is_caught() {
        let hits = mutate(EMBED_FILE, |s| {
            format!(
                "pub fn sneak_rx(p: *mut u8, n: usize) {{ let f = PROT_READ | PROT_EXEC; mprotect(p, n, f); }}\n{s}"
            )
        });
        assert_hit(&hits, "E_RAW_MPROTECT_EXEC_UNREVIEWED", "sneak_rx");
    }

    #[test]
    fn unreviewed_os_seal_mint_is_caught() {
        let hits = mutate(EMBED_FILE, |s| {
            format!("pub fn forge_seal() {{ let _ = SealedExecRegion::from_audited_os_seal(); }}\n{s}")
        });
        assert_hit(&hits, "E_OS_SEAL_UNREVIEWED", "forge_seal");
    }

    #[test]
    fn public_icache_witness_field_is_caught() {
        let hits = mutate(PORTS_FILE, |s| {
            replace_once(
                s,
                "    barrier_kind: IcacheBarrierKind,\n}",
                "    pub barrier_kind: IcacheBarrierKind,\n}",
            )
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "IcacheFlushWitness");
    }


    // ---- Audit F3: shapes the text scan used to miss ----

    #[test]
    fn f3_url_string_before_a_seal_does_not_hide_it() {
        let hits = mutate("tools/noble-execd/src/admit.rs", |s| {
            format!(
                "pub fn map_after_url<M: ExecMemoryPort>(mem: &mut M, r: ExecRegionId) {{\n    let _u = \"https://example.invalid/x\"; let _ = mem.seal_rx_and_flush(r);\n}}\n{s}"
            )
        });
        assert_hit(&hits, "E_RX_SEAL_UNREVIEWED", "map_after_url");
    }

    #[test]
    fn f3_brace_in_a_test_char_literal_does_not_hide_later_code() {
        let hits = mutate("tools/noble-execd/src/admit.rs", |s| {
            format!(
                "{s}\n#[cfg(test)]\nconst OPEN: char = '{{';\n\npub fn after_test_const<M: ExecMemoryPort>(mem: &mut M, r: ExecRegionId) {{\n    let _ = mem.seal_rx_and_flush(r);\n}}\n"
            )
        });
        assert_hit(&hits, "E_RX_SEAL_UNREVIEWED", "after_test_const");
    }

    #[test]
    fn f3_test_attribute_and_item_on_one_line_end_there() {
        let text = "#[cfg(test)] mod tests;\npub fn prod() { seal_rx_and_flush(r); }\n";
        let prod = production_text(text);
        assert!(prod.contains("pub fn prod()"), "{prod}");
        assert_eq!(ident_sites(&prod, SEAL), vec![Some("prod")]);
    }

    #[test]
    fn f3_macro_after_a_reviewed_function_is_module_code() {
        let hits = mutate(EMBED_FILE, |s| {
            replace_once(
                s,
                "/// Admits `.npkg` v3 ([`verify_npkg_v3_embed_admitted`]",
                "macro_rules! seal_any {\n    ($m:expr, $r:expr) => {\n        $m.seal_rx_and_flush($r)\n    };\n}\n\n/// Admits `.npkg` v3 ([`verify_npkg_v3_embed_admitted`]",
            )
        });
        assert_hit(&hits, "E_RX_SEAL_UNREVIEWED", "<module>");
    }

    #[test]
    fn f3_boolean_wx_core_seal_is_caught() {
        let hits = mutate("tools/noble-execd/src/admit.rs", |s| {
            format!(
                "pub fn seal_by_hand(slot: WxPageSlot) {{\n    let _ = wx_seal_rx_after_verify(slot, true, true);\n}}\n{s}"
            )
        });
        assert_hit(&hits, "E_WX_SEAL_UNREVIEWED", "seal_by_hand");
    }

    #[test]
    fn f4_unwitnessed_tlb_flush_is_caught() {
        let hits = mutate(BAREMETAL_FILE, |s| {
            format!(
                "pub fn flush_by_hand(slot: WxPageSlot) {{\n    let _ = noble_pcc_elf_core::wx_hotswap_core::wx_mark_tlb_flushed(slot);\n}}\n{s}"
            )
        });
        assert_hit(&hits, "E_WX_UNWITNESSED_FLUSH_UNREVIEWED", "flush_by_hand");
    }

    #[test]
    fn f4_region_mint_outside_the_os_port_is_caught() {
        let hits = mutate(EMBED_FILE, |s| {
            format!("pub fn forge_region() {{ let _ = ExecRegionId::from_audited_os_port(7); }}\n{s}")
        });
        assert_hit(&hits, "E_OS_SEAL_UNREVIEWED", "forge_region");
    }

    #[test]
    fn f3_examples_are_scanned() {
        let hits = mutate(ZEROTRUST_DEMO_FILE, |s| {
            format!(
                "pub fn demo_seal<M: ExecMemoryPort>(mem: &mut M, r: ExecRegionId) {{\n    let _ = mem.seal_rx_and_flush(r);\n}}\n{s}"
            )
        });
        assert_hit(&hits, "E_RX_SEAL_UNREVIEWED", "demo_seal");
    }

    #[test]
    fn f1_raw_path_cfg_removed_is_caught() {
        let hits = mutate(BAREMETAL_FILE, |s| {
            replace_once(
                s,
                "    #[cfg(any(test, feature = \"unadmitted-raw-images\"))]\n    pub fn verify_unadmitted_raw_code_image",
                "    pub fn verify_unadmitted_raw_code_image",
            )
        });
        assert_hit(&hits, "E_ADMISSION_CFG_REMOVED", "verify_unadmitted_raw_code_image");
    }

    #[test]
    fn f4_unwitnessed_baremetal_flush_signature_is_caught() {
        let hits = mutate(BAREMETAL_FILE, |s| {
            replace_once(s, "        sealed: ManagedWxSlot,\n        flush: &IcacheFlushWitness,\n", "        sealed: ManagedWxSlot,\n")
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "mark_tlb_flushed");
    }

    // ---- Track A: SealPermit & replay-minted VerifiedTheoremRef mutation tripwires ----

    #[test]
    fn track_a_public_seal_permit_field_is_caught() {
        let hits = mutate(CORE_FILE, |s| {
            replace_once(
                s,
                "    exec_len: usize,\n    exec_image_blake3: [u8; 32],\n    provenance: SealPermitProvenance,\n}",
                "    pub exec_len: usize,\n    exec_image_blake3: [u8; 32],\n    provenance: SealPermitProvenance,\n}",
            )
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "SealPermit");
    }

    #[test]
    fn track_a_seal_permit_forged_outside_minter_is_caught() {
        let hits = mutate(CORE_FILE, |s| {
            format!(
                "{s}\npub fn forge_permit() -> SealPermit {{\n    SealPermit {{ exec_len: 4, exec_image_blake3: [0u8; 32], provenance: SealPermitProvenance::Admitted }}\n}}\n"
            )
        });
        assert_hit(&hits, "E_ADMISSION_FORGEABLE", "forge_permit");
    }

    #[test]
    fn track_a_seal_permit_impl_self_constructor_is_caught() {
        let hits = mutate(CORE_FILE, |s| {
            replace_once(
                s,
                "impl SealPermit {\n",
                "impl SealPermit {\n    pub fn trust_raw() -> Self { Self { exec_len: 4, exec_image_blake3: [0u8; 32], provenance: SealPermitProvenance::Admitted } }\n",
            )
        });
        assert_hit(&hits, "E_ADMISSION_FORGEABLE", "impl block for `SealPermit`");
    }

    #[test]
    fn track_a_public_verified_theorem_ref_field_is_caught() {
        let hits = mutate(EVIDENCE_FILE, |s| {
            replace_once(
                s,
                "    theorem_ref: TheoremRef,\n    replay_digest_blake3: [u8; 32],\n}",
                "    pub theorem_ref: TheoremRef,\n    replay_digest_blake3: [u8; 32],\n}",
            )
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "VerifiedTheoremRef");
    }

    #[test]
    fn track_a_verified_theorem_ref_forged_outside_replay_minter_is_caught() {
        let hits = mutate(EVIDENCE_FILE, |s| {
            format!(
                "{s}\npub fn forge_vref(theorem_ref: TheoremRef) -> VerifiedTheoremRef {{\n    VerifiedTheoremRef {{ theorem_ref, replay_digest_blake3: [0u8; 32] }}\n}}\n"
            )
        });
        assert_hit(&hits, "E_ADMISSION_FORGEABLE", "forge_vref");
    }

    #[test]
    fn track_a_weakening_from_verified_replay_to_raw_theorem_ref_is_caught() {
        let hits = mutate(EVIDENCE_FILE, |s| {
            replace_once(
                s,
                "        verified_theorem: &VerifiedTheoremRef,\n",
                "        theorem_ref: TheoremRef,\n",
            )
        });
        assert_hit(&hits, "E_ADMISSION_TYPE_WEAKENED", "from_verified_replay");
    }

    fn manifests(extra: &[(&str, &str)]) -> BTreeMap<String, String> {
        let root = repo_root().expect("repo root");
        let mut m = load_manifests(&root).expect("manifests");
        for (path, text) in extra {
            m.insert((*path).to_string(), (*text).to_string());
        }
        m
    }

    #[test]
    fn feature_gates_pass_on_repo() {
        assert_eq!(check_feature_gates(&manifests(&[]), FEATURE_GATES), Vec::<String>::new());
    }

    #[test]
    fn f1_dependency_enabling_raw_images_is_caught() {
        let m = manifests(&[(
            "tools/demo/Cargo.toml",
            "[dependencies]\nnoble-embed = { path = \"../../crates/noble-embed\", features = [\"unadmitted-raw-images\"] }\n",
        )]);
        assert_hit(
            &check_feature_gates(&m, FEATURE_GATES),
            "E_ADMISSION_FEATURE_ENABLED",
            "tools/demo/Cargo.toml",
        );
    }

    #[test]
    fn f1_default_feature_enabling_raw_images_is_caught() {
        let mut m = manifests(&[]);
        let embed = m.get_mut("crates/noble-embed/Cargo.toml").expect("embed manifest");
        *embed = embed.replacen("default = [\"std\"]", "default = [\"std\", \"unadmitted-raw-images\"]", 1);
        assert_hit(
            &check_feature_gates(&m, FEATURE_GATES),
            "E_ADMISSION_FEATURE_ENABLED",
            "crates/noble-embed/Cargo.toml",
        );
    }

    #[test]
    fn f4_second_crate_enabling_the_os_port_feature_is_caught() {
        let m = manifests(&[(
            "crates/demo/Cargo.toml",
            "[features]\nfast = [\"noble-verify-core/audited-os-exec-port\"]\n",
        )]);
        assert_hit(
            &check_feature_gates(&m, FEATURE_GATES),
            "E_ADMISSION_FEATURE_ENABLED",
            "crates/demo/Cargo.toml",
        );
    }

    #[test]
    fn non_rust_prot_exec_files_are_ledgered() {
        let root = repo_root().expect("repo root");
        let mut found = load_non_rust_exec_sources(&root).expect("non-Rust sources");
        assert_eq!(check_non_rust_exec(&found, NON_RUST_EXEC_MAP_FILES), Vec::<String>::new());
        found.insert(
            "tools/demo/loader.c".to_string(),
            "mprotect(p, n, PROT_READ | PROT_EXEC);".to_string(),
        );
        assert_hit(
            &check_non_rust_exec(&found, NON_RUST_EXEC_MAP_FILES),
            "E_EXEC_MAP_UNREVIEWED",
            "tools/demo/loader.c",
        );
    }

    #[test]
    fn lexer_tells_literals_comments_and_lifetimes_apart() {
        let src = "fn f<'a>(x: &'a str) -> char { let _u = \"a // b {\"; let c = '{'; let q = '\\''; let r = r#\"}\"#; /* { /* } */ */ c } // }";
        let classes = rust_byte_classes(src);
        let code: String = src
            .char_indices()
            .filter(|(i, _)| classes[*i] == ByteClass::Code)
            .map(|(_, c)| c)
            .collect();
        assert_eq!(code.matches('{').count(), 1, "{code}");
        assert_eq!(code.matches('}').count(), 1, "{code}");
        assert!(code.contains("<'a>(x: &'a str)"), "lifetimes are code: {code}");
        assert!(!code.contains("//"), "{code}");
    }

    #[test]
    fn helpers_find_enclosing_functions_and_skip_declarations() {
        let text = "fn outer() {\n    let x = verify_npkg_v3_and_admit(a);\n}\npub fn verify_npkg_v3_and_admit(b: u8) {}\nfn other() { verify_npkg_v3_and_admitted(c); }\n";
        assert_eq!(ident_sites(text, ADMIT), vec![Some("outer")]);
        assert_eq!(
            declared_fns(text).iter().map(|(n, _)| *n).collect::<Vec<_>>(),
            vec!["outer", "verify_npkg_v3_and_admit", "other"]
        );
        assert_eq!(
            item_text("pub struct A<'a> {\n    x: u8,\n}\nfn b() {}", "pub struct A"),
            Some("pub struct A<'a> {\n    x: u8,\n}")
        );
        assert!(is_test_path("crates/x/tests/a.rs"));
        assert!(is_test_path("crates/x/src/pcc/tests.rs"));
        assert!(!is_test_path("crates/x/src/lib.rs"));
    }
}
