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
//! 3. Ratchets: statement-only replay (`verify_npkg_v3_and_replay_nld1`) outside the core and
//!    every RX seal (`seal_rx_and_flush`) are limited to reviewed sites, each with a reason, and
//!    stale entries fail too.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use crate::hygiene::strip_cfg_test_and_line_comments;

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
                EMBED_FILE,
                &[SWAP, "EMBED_E_NPKG_V3_BINDING_REQUIRED", "EMBED_E_NPKG_V3_UNAUTHENTICATED"],
            ),
            tests_in(
                HOTSWAP_FILE,
                &[SWAP, MISSING_BINDING, MISSING_STATEMENT, UNAUTHENTICATED],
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
        file: "crates/noble-lower/src/package_so.rs",
        function: "",
        reason: "embedded C silicon parity and hot-swap test harness template",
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
        must_contain: &["admitted: &NpkgV3Admitted<'_>"],
        must_not_contain: &["exec_code: &[u8]"],
        why: "hot-swap RX sealing must take NpkgV3Admitted, not raw bytes",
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
];

pub const COMPILE_FAIL_PROOFS: &[CompileFailProof] = &[
    CompileFailProof { file: CORE_FILE, code: "E0063", min: 1 },
    CompileFailProof { file: CORE_FILE, code: "E0451", min: 2 },
    CompileFailProof { file: CORE_FILE, code: "E0308", min: 3 },
    CompileFailProof { file: PORTS_FILE, code: "E0451", min: 1 },
    CompileFailProof { file: PORTS_FILE, code: "E0308", min: 1 },
    CompileFailProof { file: EMBED_FILE, code: "E0308", min: 1 },
    CompileFailProof { file: BAREMETAL_FILE, code: "E0308", min: 1 },
    CompileFailProof { file: MARKET_FILE, code: "E0308", min: 1 },
    CompileFailProof { file: FOUNDRY_FILE, code: "E0308", min: 1 },
];

/// Proof types and the only function allowed to build each with a struct literal.
const MINTS: [(&str, &str); 2] = [("NpkgV3CodeBound", CODE_BOUND), ("NpkgV3Admitted", ADMIT)];

/// The full ledger the gate checks against.
pub struct Ledger<'l> {
    pub entry_points: &'l [AdmissionEntryPoint],
    pub replay_sites: &'l [ReviewedSite],
    pub seal_sites: &'l [ReviewedSite],
    pub embed_legacy_npkg_sites: &'l [ReviewedSite],
    pub os_seal_mint_sites: &'l [ReviewedSite],
    pub raw_mprotect_exec_sites: &'l [ReviewedSite],
    pub tripwires: &'l [TypeTripwire],
    pub proofs: &'l [CompileFailProof],
}

pub const LEDGER: Ledger<'static> = Ledger {
    entry_points: ADMISSION_ENTRY_POINTS,
    replay_sites: STATEMENT_ONLY_REPLAY_SITES,
    seal_sites: RX_SEAL_SITES,
    embed_legacy_npkg_sites: EMBED_LEGACY_NPKG_SITES,
    os_seal_mint_sites: OS_SEAL_MINT_SITES,
    raw_mprotect_exec_sites: RAW_MPROTECT_EXEC_SITES,
    tripwires: TYPE_TRIPWIRES,
    proofs: COMPILE_FAIL_PROOFS,
};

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
    let body: Vec<&str> = src[start..]
        .lines()
        .map(|l| l.find("//").map_or(l, |p| &l[..p]))
        .collect();
    strip_use_declarations(&body.join("\n"))
}

/// Names of all `fn` items declared in `text`, in order, with their byte offsets.
pub fn declared_fns(text: &str) -> Vec<(&str, usize)> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let mut from = 0usize;
    while let Some(rel) = text[from..].find("fn ") {
        let idx = from + rel;
        from = idx + 3;
        if idx > 0 && is_ident_byte(bytes[idx - 1]) {
            continue;
        }
        let name_start = idx + 3;
        let name_len = text[name_start..]
            .bytes()
            .take_while(|&b| is_ident_byte(b))
            .count();
        if name_len > 0 {
            out.push((&text[name_start..name_start + name_len], idx));
        }
    }
    out
}

/// Name of the last `fn` declared before `pos` (the enclosing function for ordinary code).
pub fn enclosing_fn(text: &str, pos: usize) -> Option<&str> {
    declared_fns(&text[..pos]).last().map(|(name, _)| *name)
}

/// Every use of the identifier `ident` (call, method call, path or function pointer) that is
/// not its own declaration, with the enclosing function.
pub fn ident_sites<'a>(text: &'a str, ident: &str) -> Vec<Option<&'a str>> {
    let bytes = text.as_bytes();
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
        out.push(enclosing_fn(text, idx));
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
        let func = enclosing_fn(text, idx);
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

/// Index of the `}` closing the `{` at `open`.
fn matching_brace(text: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (i, b) in text[open..].bytes().enumerate() {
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
    let (_, start) = declared_fns(text).into_iter().find(|(n, _)| *n == name)?;
    let open = start + text[start..].find('{')?;
    let close = matching_brace(text, open)?;
    Some(&text[start..=close])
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

    // Only the two minting functions may build the proof types: no struct literal elsewhere,
    // and no `Self { .. }` in any impl block for them (constructors, `From`, `Default`, ...).
    if let Some(core) = files.get(CORE_FILE) {
        let prod = production_text(core);
        for (ty, minter) in MINTS {
            for func in ident_sites(&prod, ty)
                .into_iter()
                .zip(struct_literal_flags(&prod, ty))
                .filter_map(|(f, is_literal)| is_literal.then_some(f))
            {
                if func != Some(minter) {
                    hits.push(format!(
                        "E_ADMISSION_FORGEABLE: {CORE_FILE}: `{}` builds `{ty}`; only `{minter}` may",
                        func.unwrap_or("<module>")
                    ));
                }
            }
            for body in impl_bodies_for(&prod, ty) {
                if body.contains("Self {") || body.contains("Self{") {
                    hits.push(format!(
                        "E_ADMISSION_FORGEABLE: {CORE_FILE}: an impl block for `{ty}` builds it with `Self {{ .. }}`; only `{minter}` may"
                    ));
                }
            }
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

/// For each identifier site of `ty` (same order as [`ident_sites`]), whether it is a struct
/// literal (`Ty {` or `Ty{`).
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
        if before.ends_with("fn")
            && (before.len() == 2 || !is_ident_byte(before.as_bytes()[before.len() - 3]))
        {
            continue;
        }
        let is_literal = !before.ends_with("struct") && text[end..].trim_start().starts_with('{');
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
        if is_test_path(path) || path.contains("/examples/") {
            continue;
        }
        // A renamed import (`use ...::verify_npkg_v3_and_admit as go;`) would hide later calls
        // from the ledger, so guarded functions may not be renamed.
        let with_imports = strip_cfg_test_and_line_comments(src);
        for ident in [ADMIT, CODE_BOUND, REPLAY, SEAL, LEGACY_NPKG_VERIFY, OS_SEAL_MINT] {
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
    hits
}

/// All checks over `(repo-relative path, source)` pairs.
pub fn check_sources(files: &BTreeMap<String, String>, ledger: &Ledger<'_>) -> Vec<String> {
    let mut hits = check_types(files, ledger);
    hits.extend(check_sites(files, ledger));
    hits
}

fn walk_rs(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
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
            walk_rs(&path, out)?;
        } else if meta.is_file() && name.ends_with(".rs") {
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
    listed.extend(ledger.raw_mprotect_exec_sites.iter().map(|s| s.file));
    listed.extend(ledger.tripwires.iter().map(|t| t.file));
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

/// Runs the gate on the repository at `root`.
pub fn check_repo(root: &Path) -> Result<String, Vec<String>> {
    let files = load_sources(root, &LEDGER).map_err(|e| vec![e])?;
    let hits = check_sources(&files, &LEDGER);
    if !hits.is_empty() {
        return Err(hits);
    }
    let proofs: usize = LEDGER.proofs.iter().map(|p| p.min).sum();
    Ok(format!(
        "{} typed entry points with refusal tests, {} type tripwires, {proofs} compile_fail proofs, {} reviewed statement-only replay sites, {} reviewed RX seal sites",
        LEDGER.entry_points.len(),
        LEDGER.tripwires.len(),
        LEDGER.replay_sites.len(),
        LEDGER.seal_sites.len()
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
            replay_sites: &[],
            seal_sites: &[],
            embed_legacy_npkg_sites: &[],
            os_seal_mint_sites: &[],
            raw_mprotect_exec_sites: &[],
            tripwires: &[],
            proofs: &[],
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
            replay_sites: &[],
            seal_sites: &[],
            embed_legacy_npkg_sites: &[],
            os_seal_mint_sites: &[],
            raw_mprotect_exec_sites: &[],
            tripwires: &[],
            proofs: &[],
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
