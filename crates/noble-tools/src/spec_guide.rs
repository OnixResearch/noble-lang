#![forbid(unsafe_code)]
//! First-Class Agent-Onboarding Specification Guide (`noble spec`).
//!
//! Strictly outside Noble's Trusted Computing Base (`#![forbid(unsafe_code)]`,
//! zero `#[allow(...)]`, zero `..` struct wildcards, zero execution admission).
//! Provides concise, machine-readable (`--json`) and human-readable text
//! onboarding guides for coding agents and engineers authoring verified Noble
//! artifacts.

use std::fmt;

use serde_json::{json, Value};

/// Frozen JSON schema identifier for `noble spec --json`.
pub const SPEC_GUIDE_SCHEMA_V1: &str = "noble-agent-spec-guide/v1";

/// Crate version surfaced in `noble spec --json`.
pub const SPEC_GUIDE_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Closed error code: invalid `--section` selector.
pub const E_NOBLE_SPEC_INVALID_SECTION: &str = "E_NOBLE_SPEC_INVALID_SECTION";

/// Closed error code: invalid CLI flags/arguments passed to `noble spec`.
pub const E_NOBLE_SPEC_USAGE: &str = "E_NOBLE_SPEC_USAGE";

/// Closed topic selector for `noble spec [--section <...>]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecGuideSection {
    All,
    Nssa,
    Identity,
    Npkg,
    Ratchets,
    Dst,
}

impl SpecGuideSection {
    /// Strict closed parser for `--section` values.
    pub fn parse(raw: &str) -> Result<Self, SpecGuideError> {
        match raw {
            "all" => Ok(Self::All),
            "nssa" => Ok(Self::Nssa),
            "identity" => Ok(Self::Identity),
            "npkg" => Ok(Self::Npkg),
            "ratchets" => Ok(Self::Ratchets),
            "dst" => Ok(Self::Dst),
            other => Err(SpecGuideError::invalid_section(other)),
        }
    }

    /// Canonical lowercase CLI string for this section.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::Nssa => "nssa",
            Self::Identity => "identity",
            Self::Npkg => "npkg",
            Self::Ratchets => "ratchets",
            Self::Dst => "dst",
        }
    }

    /// Ordered non-aggregate topic sections included when rendering `All`.
    pub const fn topic_sections() -> &'static [Self] {
        &[
            Self::Nssa,
            Self::Identity,
            Self::Npkg,
            Self::Ratchets,
            Self::Dst,
        ]
    }
}

/// Structured fail-closed error returned by `noble spec` argument parsing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecGuideError {
    pub code: &'static str,
    pub message: String,
    pub exit_code: u8,
}

impl SpecGuideError {
    pub fn invalid_section(raw: &str) -> Self {
        Self {
            code: E_NOBLE_SPEC_INVALID_SECTION,
            message: format!(
                "invalid --section `{raw}`; expected one of: all, nssa, identity, npkg, ratchets, dst"
            ),
            exit_code: 2,
        }
    }

    pub fn usage(message: impl Into<String>) -> Self {
        Self {
            code: E_NOBLE_SPEC_USAGE,
            message: message.into(),
            exit_code: 2,
        }
    }
}

impl fmt::Display for SpecGuideError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.code, self.message)
    }
}

impl std::error::Error for SpecGuideError {}

/// Output format for `noble spec`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecGuideFormat {
    Text,
    Json,
}

/// Parsed CLI action for `noble spec`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpecCliAction {
    Help,
    Render {
        section: SpecGuideSection,
        format: SpecGuideFormat,
    },
}

/// Parse CLI arguments for `noble spec [--json] [--section <all|nssa|identity|npkg|ratchets|dst>]`.
pub fn parse_spec_cli_args(args: &[String]) -> Result<SpecCliAction, SpecGuideError> {
    let mut format = SpecGuideFormat::Text;
    let mut section = SpecGuideSection::All;
    let mut section_set = false;
    let mut idx = 0usize;

    while idx < args.len() {
        let arg = args[idx].as_str();
        match arg {
            "-h" | "--help" => return Ok(SpecCliAction::Help),
            "--json" => {
                format = SpecGuideFormat::Json;
                idx += 1;
            }
            "--section" => {
                if section_set {
                    return Err(SpecGuideError::usage(
                        "duplicate --section flag for `noble spec`",
                    ));
                }
                let raw = args.get(idx + 1).ok_or_else(|| {
                    SpecGuideError::usage(
                        "--section requires a value (all|nssa|identity|npkg|ratchets|dst)",
                    )
                })?;
                section = SpecGuideSection::parse(raw)?;
                section_set = true;
                idx += 2;
            }
            other => {
                if let Some(raw) = other.strip_prefix("--section=") {
                    if section_set {
                        return Err(SpecGuideError::usage(
                            "duplicate --section flag for `noble spec`",
                        ));
                    }
                    if raw.is_empty() {
                        return Err(SpecGuideError::usage(
                            "--section= requires a non-empty value (all|nssa|identity|npkg|ratchets|dst)",
                        ));
                    }
                    section = SpecGuideSection::parse(raw)?;
                    section_set = true;
                    idx += 1;
                } else {
                    return Err(SpecGuideError::usage(format!(
                        "unknown argument `{other}` for `noble spec`"
                    )));
                }
            }
        }
    }

    Ok(SpecCliAction::Render { section, format })
}

/// Usage string for `noble spec --help`.
pub const SPEC_CLI_HELP: &str = "\
usage: noble spec [--json] [--section <all|nssa|identity|npkg|ratchets|dst>]\n\
\n\
Print the Noble agent-onboarding specification guide (strictly read-only; execution_admitted=false).\n\
\n\
Options:\n\
  --section <NAME>   Render a single topic section (default: all)\n\
                     Values: all, nssa, identity, npkg, ratchets, dst\n\
  --json             Emit machine-readable JSON (schema: noble-agent-spec-guide/v1)\n\
  -h, --help         Show this help text";

#[derive(Clone, Copy, Debug)]
struct SpecSectionDoc {
    id: &'static str,
    title: &'static str,
    summary: &'static str,
    invariants: &'static [&'static str],
    example_label: &'static str,
    example: &'static str,
    commands: &'static [&'static str],
    honest_boundary: &'static str,
}

#[derive(Clone, Copy, Debug)]
struct CommandCheatEntry {
    command: &'static str,
    purpose: &'static str,
    trust_role: &'static str,
}

const SECTION_NSSA: SpecSectionDoc = SpecSectionDoc {
    id: "nssa",
    title: "Pure Noble SSA (.nssa) Waist",
    summary: "Author verified hot paths strictly in canonical first-order .nssa; Lean 4.35 is the type theory and .nssa keeps refinement proofs cheap and compositional.",
    invariants: &[
        "First-order, total waist with explicit bounded `iterate` loops (zero unbounded recursion or hot-path heap allocation).",
        "Explicit linear `World` state and POD-only index/handle-addressed arenas (zero raw pointers stored in memory).",
        "Pre-wrap mathematical bounds checks, linear/affine ownership, and copy-out -> validate -> use volatile/DMA typestate (zero double-fetch).",
        "Hard refusals: ZERO tracing GC, ZERO async/await task runtimes, ZERO shared-memory multithreading, ZERO closures/stack polymorphism, ZERO unmonomorphized generics.",
        "Whole-input exhaustion (`E_CALL_TRAILING_SOURCE`), definite assignment, and alpha-normalized BLAKE3 canonical AST hashing (`noble-merkle-ssa/v1`).",
    ],
    example_label: "Minimal verified .nssa kernel (constant-time byte equality)",
    example: "\
fn bytes_eq(buf.u8 %a, buf.u8 %b, %n: i64) -> i64 {
  %diff = iterate %n (%i, %acc = 0) {
    %va = buf.load.u8 %a, %i
    %vb = buf.load.u8 %b, %i
    %x = i64.xor %va, %vb
    %next = i64.or %acc, %x
    yield %next
  }
  %eq = i64.eq %diff, 0
  ret %eq
}",
    commands: &[
        "noble check <FILE.nssa> [--json]",
        "noble guard-nssa <FILE.nssa> --fastvc [--json]",
        "noble view <FILE.nssa> --style rust",
    ],
    honest_boundary: "Static .nssa checks (`noble check` / `noble guard-nssa`) run in <50ms for shift-left feedback and NEVER admit execution (`execution_admitted=false`).",
};

const SECTION_IDENTITY: SpecSectionDoc = SpecSectionDoc {
    id: "identity",
    title: "4-Layer Content-Addressed BLAKE3 Identity & Honest Tiers",
    summary: "Every specification, portable contract, target ABI, and verified artifact is content-addressed across four decoupled BLAKE3-256 layers with explicit verification tiers.",
    invariants: &[
        "Layer 1 `spec_id` = BLAKE3(\"noble-spec/v1\", canon{pure_spec_ast, spec_sem_id}) — target/ISA-agnostic meaning.",
        "Layer 2 `contract_id` = BLAKE3(\"noble-contract/v1\", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region}).",
        "Layer 3 `abi_id` = BLAKE3(\"noble-abi/v1\", canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers}).",
        "Layer 4 `impl_cert` = { abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }.",
        "Honest Verification Tiers: `T1_NATIVE_BYTES`, `T1_RTL_HARDWARE`, `T2_PORTABLE_BYTECODE`, `T3_ACCEL_IR` — every `impl_cert` discloses residual TCB assumptions (OoO step bounds only, never fake x86 cycle-WCET; browser WASM JIT / GPU driver disclosed outside Lean TCB).",
        "Spec/Impl Author Separation: freeze `spec_id` via Dual-Spec Dossier (`100%` mutation kill rate, `E_SPEC_MUTANT_SURVIVED`) before implementation; impl agents MUST NEVER modify frozen specs (`E_SPEC_WRITE_FORBIDDEN`).",
    ],
    example_label: "4-layer derivation chain",
    example: "\
spec_id      = BLAKE3(\"noble-spec/v1\",     canon{pure_spec_ast, spec_sem_id})
contract_id  = BLAKE3(\"noble-contract/v1\", canon{spec_id, types, ownership, capabilities, sparse_grades, oom_success_region})
abi_id       = BLAKE3(\"noble-abi/v1\",      canon{contract_id, target, calling_conv, max_stack_bytes, allowed_clobbers})
impl_cert    = { abi_id, artifact_blake3, core_sem_id, target_sem_id, checker_id, verification_tier, residual_assumptions, isa_required }",
    commands: &[
        "noble version --json",
        "noble spec-breaker-gate <DOSSIER.json> --strict-redteam --json",
        "noble two-level-guard --json",
        "noble recipe cutoff --help",
    ],
    honest_boundary: "Renaming local SSA variables preserves `spec_id` and canonical AST BLAKE3; mutating semantics, target bytes, or ABI contracts invalidates downstream bindings fail-closed.",
};

const SECTION_NPKG: SpecSectionDoc = SpecSectionDoc {
    id: "npkg",
    title: "Single Executable Container (.npkg v3) & Typed W^X Admission",
    summary: "Executable wire bundles MUST be `.npkg` v3 ONLY (`NPKG\\x03\\x00\\x00\\x00`), carrying an embedded `NLD1` proof table (`NPTB`), mandatory consumer statements + `DeltaCodeBinding`, and SP 800-208 LMS/HSS authentication.",
    invariants: &[
        "Single executable wire format: `.npkg` v3 (`NPKG\\x03\\x00\\x00\\x00`, Gate 21). Unverified `.unpkg` (`UNPK\\x01\\x00\\x00\\x00`) is strictly non-executable (`E_UNPKG_EXECUTION_FORBIDDEN`).",
        "Embedded proof table (`NPTB`) carries deterministic `NLD1` binary Merkle-delta exports replayable by the `#![no_std]` CIC kernel (`NoStdLeanKernel`).",
        "Typed Admission (Gate 17): admit ONLY through the single `noble-verify-core` typed admission entry point taking `&NpkgV3AdmissionPolicy` with required consumer statements and `DeltaCodeBinding`s; only it mints private-field `NpkgV3Admitted` (or `NpkgV3CodeBound`).",
        "Linear W^X Sealing: map only the host ISA image (`native_exec_image`) into `RwNx`, verify exact code binding before `mprotect(RX)`, and seal strictly via the single linear `SealPermit` + `IcacheFlushWitness` funnel (`seal_slot_with_verified_permit`, zero unwitnessed TLB flushes).",
        "Post-Quantum Authentication: NIST SP 800-208 1/2-level LMS/HSS-SHAKE256 signatures (zero classical signature defaults) or strict `noble-pinned-spec-manifest/v2` keyless pins.",
    ],
    example_label: "Fail-closed .npkg v3 admission & W^X seal flow",
    example: concat!(
        ".npkg v3 (NPKG\\x03\\x00\\x00\\x00) + NPTB(NLD1 delta) + LMS/HSS auth\n",
        "  -> typed admission(bytes, auth, &NpkgV3AdmissionPolicy { expected_statements, symbol_bindings })\n",
        "  -> NpkgV3Admitted (private fields; zero raw-byte RX sealing)\n",
        "  -> stage RwNx -> SealPermit + seal_slot_with_verified_permit -> IcacheFlushWitness -> RxClean"
    ),
    commands: &[
        "noble inspect-npkg --npkg <ARTIFACT.npkg> [--json]",
        "noble delta verify --help",
        "noble verify <ARTIFACT.npkg>",
        "noble run <ARTIFACT.npkg>",
    ],
    honest_boundary: "Structural container inspection (`noble inspect-npkg`) and standalone delta replay (`noble delta verify`) report `execution_admitted=false` and NEVER replace full typed `.npkg` v3 admission (`NpkgV3AdmissionPolicy` -> `NpkgV3Admitted`) + triple-kernel PCC verification.",
};

const SECTION_RATCHETS: SpecSectionDoc = SpecSectionDoc {
    id: "ratchets",
    title: "22-Gate Hygiene, Zero-Headroom Ratchets & Subtractive TCB Hardening",
    summary: "Every change obeys monotonic downward ratcheting (`docs/ratchet-ledger.json`, Gate 22), triple-kernel Lean 4.35 + Verus verification, and the Five Forbidden Moves (`AGENTS.md §8`).",
    invariants: &[
        "22-Gate Hygiene (`cargo xtask check-tcb-hygiene`): enforces `#![forbid(unsafe_code)]`, zero `#[allow(...)]` safety-lint suppressions, zero `#[cfg(test)]` in `src/` (Gate 18), zero `innerHTML` in peer/site UI (Gate 4), `.mjs` ceiling `<= 28` (Gate 12), Gate 17 admission sites, Gate 21 `.npkg` v3 uniqueness, and Gate 22 ratchet ledger.",
        "Zero-Headroom Monotonic Ratchets (`cargo xtask ratchet-scorecard`): Gate 22 fails closed on unclaimed discrete headroom (`E_RATCHET_HEADROOM_UNCLAIMED`) and loosened ceilings (`E_RATCHET_LOOSENED`).",
        "Five Forbidden Moves (`AGENTS.md §8`): (1) no additive band-aids, (2) no compatibility shims/legacy fallbacks, (3) no forgeable `*Admitted`/`*Permit`/`*Witness` types, (4) no lint or ratchet cheating, (5) collapse & ratchet ONE choke-point slice per run.",
        "Triple-Kernel Lean 4.35 + Verus: canonical proofs allow ONLY `[\"propext\", \"Classical.choice\", \"Quot.sound\"]` (`0 sorryAx`, `0` native `bv_decide`), re-checked by `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`; `noble-pcc-core` checked by `cargo xtask verify-verus` (`--no-cheating`, `0` errors).",
        "Make Invalid States Unrepresentable: private-constructor newtypes, exhaustive closed enums, zero `..` struct wildcards in TCB digest/admission paths, and `compile_fail` non-forgery doctests.",
    ],
    example_label: "4-Phase Subtractive Hardening Loop",
    example: "\
1. Recon:    cargo xtask ratchet-scorecard
2. Collapse: shrink privileged sinks (N -> 1), shift invariants to private-field witness types, delete old paths
3. Ratchet:  tighten docs/ratchet-ledger.json immediately (zero unclaimed headroom)
4. Prove:    compile_fail non-forgery doctests + cargo xtask check-tcb-hygiene (22/22)",
    commands: &[
        "cargo xtask check-tcb-hygiene",
        "cargo xtask ratchet-scorecard",
        "cargo xtask verify-verus",
        "noble dogfood-gate --json",
    ],
    honest_boundary: "Hygiene and ratchet gates prevent TCB regressions and bypasses; they complement—and never substitute for—formal Lean 4.35 / Verus proofs and live Zen 5 `PROT_NONE` silicon fuzzing (>= 5,000 checks).",
};

const SECTION_DST: SpecSectionDoc = SpecSectionDoc {
    id: "dst",
    title: "ChaosControl Deterministic Simulation Testing (Pre-Proof DST)",
    summary: "Run deterministic KVM fault-injection and automatic counterexample shrinking before investing proof effort to falsify crash-recovery, W^X, and capability bugs in seconds.",
    invariants: &[
        "Deterministic pre-proof falsification (`noble-dst-ctl preflight-dst` + `workflows/noble-chaoscontrol-dst.ncl`) exercises `ca_fs` dual-bank crash safety, `cap_arena`, `linear_ring`, `elf64_loader`, and receipt-gated slot tables under deterministic KVM.",
        "Bare-metal Static-PVH deterministic replay (`workflows/noble-pvh-chaoscontrol-dst.ncl`) verifies paired same-seed bit-exact `serial_blake3`, `ram_blake3`, `virtual_tsc`, and `execution_digest` parity plus fail-closed tamper negative controls.",
        "Planted-bug negative controls (`skip_receipt_check`, `allow_downgrade`, `unsafe_inplace_commit`) prove the oracle catches real safety violations and shrinks failing traces to minimal reproducible steps.",
        "Lattice-First Orchestration: multi-stage DST campaigns execute as typed Lattice Nickel DAGs (`workflows/noble-chaoscontrol-dst.ncl`), never ad-hoc Bash loops.",
    ],
    example_label: "Pre-proof DST falsification & Lattice workflow",
    example: "\
noble-dst-ctl preflight-dst --seed 1337 --shrink
nickel typecheck workflows/noble-chaoscontrol-dst.ncl
lattice --config \"$LDIR/config.ncl\" --data-dir \"$LDIR/data\" import workflows/noble-chaoscontrol-dst.ncl
lattice --config \"$LDIR/config.ncl\" --data-dir \"$LDIR/data\" run noble-chaoscontrol-dst --allow-local-effects --output json",
    commands: &[
        "noble-dst-ctl preflight-dst --help",
        "nickel typecheck workflows/noble-chaoscontrol-dst.ncl",
        "nickel typecheck workflows/noble-pvh-chaoscontrol-dst.ncl",
    ],
    honest_boundary: "STRICTLY OUTSIDE NOBLE TCB: ChaosControl pre-proof DST falsification and shrinking catch bugs rapidly before proof engineering, but NEVER replace triple-kernel Lean 4.35 or Verus proofs and NEVER mint `ReleaseReceipt`s.",
};

const AGENT_ONBOARDING_PROMPT: &str = "\
You are authoring verified systems code in Noble (OnixResearch/noble-lang). Follow these laws strictly:
1. Author verified hot paths ONLY in pure first-order Noble SSA (.nssa): bounded `iterate` loops, explicit linear `World`, POD index/handle arenas, zero GC/threads/async/closures.
2. Preserve 4-layer BLAKE3 identity (`spec_id -> contract_id -> abi_id -> impl_cert`) and honest verification tiers (`T1`/`T2`/`T3`); NEVER modify a frozen `spec_id` or Dual-Spec Dossier.
3. Executable artifacts MUST be `.npkg` v3 (`NPKG\\x03\\x00\\x00\\x00`) with embedded `NLD1` proof tables (`NPTB`), consumer statements + `DeltaCodeBinding`, SP 800-208 LMS/HSS auth, and linear `SealPermit` + `IcacheFlushWitness` W^X sealing.
4. Rust crates MUST enforce `#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero `#[cfg(test)]` in `src/` (put tests in `tests/`), zero `..` wildcards in TCB code, and pass `cargo xtask check-tcb-hygiene` (22/22) + `cargo xtask ratchet-scorecard`.
5. Run `noble check` / `noble guard-nssa --fastvc` and pre-proof `noble-dst-ctl preflight-dst` (`workflows/noble-chaoscontrol-dst.ncl`) to falsify fast, then certify with triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB stack + `con-ron` + `leanchecker-paranoid`, 0 `sorryAx`, 0 `bv_decide`) and Verus (`cargo xtask verify-verus`).";

const COMMAND_CHEAT_SHEET: &[CommandCheatEntry] = &[
    CommandCheatEntry {
        command: "noble spec [--section <all|nssa|identity|npkg|ratchets|dst>] [--json]",
        purpose: "Print this agent-onboarding spec guide (text or JSON)",
        trust_role: "read-only onboarding (non-admitting)",
    },
    CommandCheatEntry {
        command: "noble check <FILE.nssa> [--json]",
        purpose: "Sub-50ms .nssa parse, alpha-BLAKE3, definite-assignment & linearity preflight",
        trust_role: "static preflight (execution_admitted=false)",
    },
    CommandCheatEntry {
        command: "noble guard-nssa <FILE.nssa> --fastvc [--json]",
        purpose: "Shift-left structural guard, FastVC pre-check & Valence cache lookup",
        trust_role: "static preflight (execution_admitted=false)",
    },
    CommandCheatEntry {
        command: "noble build-verified <FILE.nssa> [--json]",
        purpose: "Guarded FastVC + Valence cutoff + untrusted noble-lower codegen",
        trust_role: "untrusted build (never fabricates PCC verification)",
    },
    CommandCheatEntry {
        command: "noble inspect-npkg --npkg <FILE.npkg> [--json]",
        purpose: "Read-only structural inspection of a .npkg v3 container & NPTB header",
        trust_role: "read-only inspection (execution_admitted=false)",
    },
    CommandCheatEntry {
        command: "noble verify <FILE.npkg> / noble run <FILE.npkg>",
        purpose: "Fail-closed spec_verified admission and linear W^X RX sealing",
        trust_role: "typed .npkg v3 admission path",
    },
    CommandCheatEntry {
        command: "cargo xtask check-tcb-hygiene",
        purpose: "Run all 22 TCB hygiene, admission, container & ratchet gates",
        trust_role: "CI hygiene enforcement",
    },
    CommandCheatEntry {
        command: "cargo xtask ratchet-scorecard",
        purpose: "Audit zero-headroom monotonic ratchet ceilings (`docs/ratchet-ledger.json`)",
        trust_role: "subtractive TCB ratchet audit",
    },
    CommandCheatEntry {
        command: "cargo xtask verify-verus",
        purpose: "Verify `#![no_std]` `noble-pcc-core` with Verus (`--no-cheating`, 0 errors)",
        trust_role: "formal Verus TCB verification",
    },
    CommandCheatEntry {
        command: "noble-dst-ctl preflight-dst / workflows/noble-chaoscontrol-dst.ncl",
        purpose: "Deterministic KVM pre-proof DST fuzzing, replay & counterexample shrinking",
        trust_role: "pre-proof falsification (outside Lean/Verus TCB)",
    },
];

const HONEST_TRUST_BOUNDARY: &str = "Read-only developer & agent onboarding guide (`execution_admitted=false`). Static preflights, browser demos, and ChaosControl DST falsification live strictly outside Noble's TCB and NEVER replace triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`) or Verus proofs.";

fn doc_for_topic(section: SpecGuideSection) -> Option<&'static SpecSectionDoc> {
    match section {
        SpecGuideSection::All => None,
        SpecGuideSection::Nssa => Some(&SECTION_NSSA),
        SpecGuideSection::Identity => Some(&SECTION_IDENTITY),
        SpecGuideSection::Npkg => Some(&SECTION_NPKG),
        SpecGuideSection::Ratchets => Some(&SECTION_RATCHETS),
        SpecGuideSection::Dst => Some(&SECTION_DST),
    }
}

fn selected_docs(section: SpecGuideSection) -> Vec<&'static SpecSectionDoc> {
    match doc_for_topic(section) {
        Some(doc) => vec![doc],
        None => SpecGuideSection::topic_sections()
            .iter()
            .filter_map(|s| doc_for_topic(*s))
            .collect(),
    }
}

fn section_doc_to_json(doc: &SpecSectionDoc) -> Value {
    let SpecSectionDoc {
        id,
        title,
        summary,
        invariants,
        example_label,
        example,
        commands,
        honest_boundary,
    } = *doc;
    json!({
        "id": id,
        "title": title,
        "summary": summary,
        "invariants": invariants,
        "example_label": example_label,
        "example": example,
        "commands": commands,
        "honest_boundary": honest_boundary,
    })
}

/// Render the Noble agent-onboarding specification guide as structured JSON
/// (`schema: "noble-agent-spec-guide/v1"`).
pub fn render_spec_guide_json(section: SpecGuideSection) -> Value {
    let sections_json: Vec<Value> = selected_docs(section)
        .into_iter()
        .map(section_doc_to_json)
        .collect();
    let cheatsheet_json: Vec<Value> = COMMAND_CHEAT_SHEET
        .iter()
        .map(|entry| {
            let CommandCheatEntry {
                command,
                purpose,
                trust_role,
            } = *entry;
            json!({
                "command": command,
                "purpose": purpose,
                "trust_role": trust_role,
            })
        })
        .collect();

    json!({
        "schema": SPEC_GUIDE_SCHEMA_V1,
        "tool": "noble",
        "version": SPEC_GUIDE_VERSION,
        "section": section.as_str(),
        "execution_admitted": false,
        "honest_trust_boundary": HONEST_TRUST_BOUNDARY,
        "available_sections": ["all", "nssa", "identity", "npkg", "ratchets", "dst"],
        "sections": sections_json,
        "agent_onboarding_prompt": AGENT_ONBOARDING_PROMPT,
        "command_cheat_sheet": cheatsheet_json,
    })
}

/// Render the Noble agent-onboarding specification guide as clean terminal text.
pub fn render_spec_guide_text(section: SpecGuideSection) -> String {
    let docs = selected_docs(section);
    let mut out = String::new();
    out.push_str(&format!(
        "NOBLE AGENT-ONBOARDING SPECIFICATION GUIDE (v{}, section={})\n",
        SPEC_GUIDE_VERSION,
        section.as_str()
    ));
    out.push_str(&format!("Schema: {SPEC_GUIDE_SCHEMA_V1} | execution_admitted=false\n"));
    out.push_str(&format!("Trust Boundary: {HONEST_TRUST_BOUNDARY}\n"));

    for doc in docs {
        let SpecSectionDoc {
            id,
            title,
            summary,
            invariants,
            example_label,
            example,
            commands,
            honest_boundary,
        } = *doc;
        out.push_str("\n==============================================================================\n");
        out.push_str(&format!("[{id}] {title}\n"));
        out.push_str("==============================================================================\n");
        out.push_str(summary);
        out.push_str("\n\nInvariants:\n");
        for inv in invariants {
            out.push_str("  - ");
            out.push_str(inv);
            out.push('\n');
        }
        out.push_str(&format!("\n{example_label}:\n"));
        for line in example.lines() {
            out.push_str("    ");
            out.push_str(line);
            out.push('\n');
        }
        out.push_str("\nKey Commands:\n");
        for cmd in commands {
            out.push_str("  $ ");
            out.push_str(cmd);
            out.push('\n');
        }
        out.push_str(&format!("\nHonest Boundary: {honest_boundary}\n"));
    }

    out.push_str("\n==============================================================================\n");
    out.push_str("READY-TO-COPY AGENT ONBOARDING PROMPT\n");
    out.push_str("==============================================================================\n");
    out.push_str(AGENT_ONBOARDING_PROMPT);
    out.push('\n');

    out.push_str("\n==============================================================================\n");
    out.push_str("CANONICAL COMMAND CHEAT SHEET\n");
    out.push_str("==============================================================================\n");
    for entry in COMMAND_CHEAT_SHEET {
        let CommandCheatEntry {
            command,
            purpose,
            trust_role,
        } = *entry;
        out.push_str(&format!("  $ {command}\n    {purpose} [{trust_role}]\n"));
    }

    out
}
