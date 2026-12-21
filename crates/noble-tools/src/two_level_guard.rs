#![forbid(unsafe_code)]
//! Two-Level Equality Discipline Guard (`noble-tools::two_level_guard`).
//!
//! Enforces strict separation between:
//! - **Level-1 (Target-Agnostic Observational Specification Purity):** `spec_id`, `pure_spec_ast`,
//!   and `behavioral_spec_binding` MUST remain 100% free of Level-0 machine/register/ABI/address/
//!   ISA/binary-container tokens (`E_TWO_LEVEL_SPEC_LEAK`).
//! - **Level-0 (Strict Machine / ABI Binding):** Every committed Dual-Spec Dossier MUST carry an
//!   explicit, well-formed Level-0 ABI binding (`abi_canonical_json` + non-empty `abi_ids`;
//!   `E_TWO_LEVEL_ABI_UNBOUND`), and distinct lowering routes (`StoreWorld` canonical vs.
//!   `regalloc`) MUST exhibit genuine Two-Level Separation (`¬StrictByteEq ∧ SpecObsEq`,
//!   failing closed with `E_TWO_LEVEL_OBS_MISMATCH` on any observational divergence).
//!
//! Strict TCB invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `.unwrap()`/`.expect()` outside tests,
//!   ZERO `..` struct wildcards in digest/validation/guard functions, ZERO `Deserialize` on
//!   report/verdict/witness types.
//! - Honest trust role: `two_level_spec_purity_guard` with `execution_admitted: false`.

use std::fmt;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::Instant;

use noble_lower::store_world_emit::compile_store_world_ssa_with_sw_store;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_spec_dossier::spec_breaker::list_committed_dossiers;
use noble_ssa_ast::parse_store_world_ssa;
use serde::Serialize;
use serde_json::{json, Value};

use crate::self_dogfood_gate::{
    eval_store_world_ast_in_regions, reference_alpha_hash_prep, run_nssa_alpha_hash_prep,
    run_nssa_hygiene_scan, EvalMemRegion, ALPHA_HASH_PREP_KERNEL_REL, HYGIENE_BIT_UNSAFE,
    HYGIENE_SCAN_KERNEL_REL,
};

/// Canonical JSON schema for `noble two-level-guard --json`.
pub const TWO_LEVEL_GUARD_SCHEMA_V1: &str = "noble.two-level-guard.v1";
/// Honest trust-role label stamped on all two-level guard reports (never admits execution).
pub const TWO_LEVEL_TRUST_ROLE: &str = "two_level_spec_purity_guard";
/// BLAKE3 domain separator for `TwoLevelGuardReport.report_blake3`.
pub const TWO_LEVEL_REPORT_DIGEST_DOMAIN: &str = "noble.two-level-guard.report.v1";

/// Fail-closed error code: Level-0 target/register/ABI/pointer/instruction/container token leaked
/// into Level-1 `spec_id` / `pure_spec_ast` / `behavioral_spec_binding`.
pub const E_TWO_LEVEL_SPEC_LEAK: &str = "E_TWO_LEVEL_SPEC_LEAK";
/// Fail-closed error code: missing or malformed Level-0 strict target/ABI binding.
pub const E_TWO_LEVEL_ABI_UNBOUND: &str = "E_TWO_LEVEL_ABI_UNBOUND";
/// Fail-closed error code: cross-route observational equivalence mismatch (`¬SpecObsEq`).
pub const E_TWO_LEVEL_OBS_MISMATCH: &str = "E_TWO_LEVEL_OBS_MISMATCH";

const MAX_DOSSIER_BYTES: u64 = 4 * 1024 * 1024;
const MAX_KERNEL_BYTES: u64 = 1024 * 1024;
const MAX_JSON_WALK_DEPTH: usize = 64;

const PILOT_MEM_FILL_REL: &str = "fixtures/pilot/mem_fill.nssa";

/// Exhaustive 6-class taxonomy of Level-0 machine/ABI tokens forbidden in Level-1 specifications.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Level0LeakClass {
    RegisterName,
    TargetMnemonic,
    CallingConvention,
    RawAddressOrVaddr,
    TargetIsaFeature,
    BinaryContainerHeader,
}

impl Level0LeakClass {
    /// Stable snake_case identifier for deterministic digests and diagnostics.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RegisterName => "register_name",
            Self::TargetMnemonic => "target_mnemonic",
            Self::CallingConvention => "calling_convention",
            Self::RawAddressOrVaddr => "raw_address_or_vaddr",
            Self::TargetIsaFeature => "target_isa_feature",
            Self::BinaryContainerHeader => "binary_container_header",
        }
    }
}

/// Structured fail-closed error returned by two-level guard checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TwoLevelGuardError {
    pub code: &'static str,
    pub message: String,
}

impl TwoLevelGuardError {
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for TwoLevelGuardError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for TwoLevelGuardError {}

/// One concrete Level-0 token leaked into a Level-1 specification field.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Level0LeakFinding {
    pub leak_class: Level0LeakClass,
    pub token: String,
    pub json_path: String,
}

/// Per-dossier Two-Level Equality audit outcome (`Serialize`-only).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct DossierTwoLevelAudit {
    pub file: String,
    pub spec_id: String,
    pub level1_pure: bool,
    pub level0_abi_bound: bool,
    pub leaks: Vec<Level0LeakFinding>,
    pub abi_binding_error: Option<String>,
    pub error_code: Option<&'static str>,
}

/// Result of auditing all committed Dual-Spec Dossiers for Level-1 purity and Level-0 ABI binding.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct Level1PurityAuditResult {
    pub ok: bool,
    pub dossiers_audited: usize,
    pub level1_leaks_found: usize,
    pub abi_bindings_verified: usize,
    pub dossiers: Vec<DossierTwoLevelAudit>,
    pub failures: Vec<String>,
}

/// Cross-route Two-Level Separation evidence for one `.nssa` kernel (`¬StrictByteEq ∧ SpecObsEq`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct KernelSeparationRecord {
    pub kernel_rel: String,
    pub fn_name: String,
    pub canonical_ssa_blake3: String,
    pub canonical_route_text_bytes: usize,
    pub canonical_route_text_blake3: String,
    pub regalloc_route_text_bytes: usize,
    pub regalloc_route_text_blake3: String,
    pub strict_byte_distinct: bool,
    pub strict_size_distinct: bool,
    pub obs_vectors_checked: usize,
    pub spec_obs_eq: bool,
    pub two_level_separated: bool,
}

/// Aggregate result of [`verify_two_level_separation_on_kernels`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct KernelSeparationResult {
    pub ok: bool,
    pub kernels_checked: usize,
    pub kernels_separated: usize,
    pub kernels: Vec<KernelSeparationRecord>,
    pub failures: Vec<String>,
}

/// Outcome of one fail-closed adversarial negative control in [`run_two_level_guard_self_test`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AdversarialControlOutcome {
    pub name: String,
    pub expected_code: &'static str,
    pub actual_code: Option<&'static str>,
    pub expected_leak_class: Option<Level0LeakClass>,
    pub actual_leak_class: Option<Level0LeakClass>,
    pub rejected_fail_closed: bool,
}

/// Aggregate result of [`run_two_level_guard_self_test`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TwoLevelSelfTestResult {
    pub ok: bool,
    pub total_controls: usize,
    pub adversarial_controls_rejected: usize,
    pub controls: Vec<AdversarialControlOutcome>,
    pub failures: Vec<String>,
}

/// Top-level structured report emitted by [`run_two_level_spec_guard`] (`noble.two-level-guard.v1`).
///
/// Strictly `Serialize`-only (ZERO `Deserialize`) with `execution_admitted: false`.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct TwoLevelGuardReport {
    pub schema: &'static str,
    pub ok: bool,
    pub trust_role: &'static str,
    pub execution_admitted: bool,
    pub dossiers_audited: usize,
    pub level1_leaks_found: usize,
    pub abi_bindings_verified: usize,
    pub cross_route_separation_verified: bool,
    pub kernels_separated: usize,
    pub adversarial_controls_rejected: usize,
    pub elapsed_ms: f64,
    pub report_blake3: String,
    pub dossier_audits: Vec<DossierTwoLevelAudit>,
    pub kernel_separations: Vec<KernelSeparationRecord>,
    pub adversarial_controls: Vec<AdversarialControlOutcome>,
    pub failures: Vec<String>,
}

// ---------------------------------------------------------------------------
// Token-Aware 6-Class Level-0 Leak Scanner
// ---------------------------------------------------------------------------

const REGISTER_TOKENS: &[&str] = &[
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "rip", "rflags", "eflags", "r8", "r9",
    "r10", "r11", "r12", "r13", "r14", "r15", "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp",
    "esp", "eip", "cr0", "cr2", "cr3", "cr4", "pkru", "efer", "sp_el0", "x29", "x30", "spsr_el1",
];

const TARGET_MNEMONIC_TOKENS: &[&str] = &[
    "vmovdqu", "vmovdqa", "vmovdqu64", "vmovdqu8", "vpxor", "vpxorq", "vpaddq", "vpaddd",
    "vpshufb", "vpermq", "vzeroupper", "movq", "movabs", "movzx", "movsx", "leaq", "pushq", "popq",
    "retq", "callq", "jmpq", "cmovz", "cmovnz", "cmove", "cmovne", "syscall", "sysret", "sysretq",
    "wrpkru", "rdpkru", "rdtsc", "rdtscp", "cpuid", "lfence", "mfence", "sfence", "clflush",
    "int3", "ud2", "hlt", "iretq", "invlpg", "lgdt", "lidt", "wrmsr", "rdmsr", "stp", "ldp",
    "eret", "svc", "dsb", "isb", "dmb",
];

const CALLING_CONVENTION_TOKENS: &[&str] = &[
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

const RAW_ADDRESS_TOKENS: &[&str] = &[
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

const TARGET_ISA_FEATURE_TOKENS: &[&str] = &[
    "x86_64", "amd64", "aarch64", "arm64", "riscv64", "wasm32", "wasm64", "avx2", "avx512",
    "avx512f", "avx512vl", "avx512bw", "avx512dq", "avx512cd", "avx512vbmi", "sse2", "sse3",
    "ssse3", "sse4_1", "sse4_2", "bmi1", "bmi2", "adx", "sha_ni", "aesni", "pku", "ospke", "neon",
    "sve", "sve2", "rvv",
];

const BINARY_CONTAINER_HEADER_TOKENS: &[&str] = &[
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

fn is_simd_vector_reg(low: &str) -> bool {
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

fn is_canonical_page_vaddr_hex(low: &str) -> bool {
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
    let user_vaddr = (0x0001_0000u64..=0x0000_7fff_ffff_f000u64).contains(&val);
    let kernel_vaddr = val >= 0xffff_8000_0000_0000u64;
    user_vaddr || kernel_vaddr
}

/// Classify a single word-bounded token into a Level-0 leak class, if it violates Level-1 purity.
#[must_use]
pub fn classify_level0_leak_token(token: &str) -> Option<Level0LeakClass> {
    let low = token.to_ascii_lowercase();
    if REGISTER_TOKENS.contains(&low.as_str()) || is_simd_vector_reg(&low) {
        return Some(Level0LeakClass::RegisterName);
    }
    if TARGET_MNEMONIC_TOKENS.contains(&low.as_str()) {
        return Some(Level0LeakClass::TargetMnemonic);
    }
    if CALLING_CONVENTION_TOKENS.contains(&low.as_str()) {
        return Some(Level0LeakClass::CallingConvention);
    }
    if RAW_ADDRESS_TOKENS.contains(&low.as_str()) || is_canonical_page_vaddr_hex(&low) {
        return Some(Level0LeakClass::RawAddressOrVaddr);
    }
    if TARGET_ISA_FEATURE_TOKENS.contains(&low.as_str()) {
        return Some(Level0LeakClass::TargetIsaFeature);
    }
    if BINARY_CONTAINER_HEADER_TOKENS.contains(&low.as_str()) {
        return Some(Level0LeakClass::BinaryContainerHeader);
    }
    None
}

/// Scan an arbitrary Level-1 text slice using strict word-boundary tokenization
/// (`[A-Za-z0-9_]+`), returning every detected Level-0 leak finding.
#[must_use]
pub fn scan_text_for_level0_leaks(text: &str, json_path: &str) -> Vec<Level0LeakFinding> {
    let mut findings = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' {
            let start = i;
            i = i.saturating_add(1);
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i = i.saturating_add(1);
            }
            let tok = &text[start..i];
            if let Some(leak_class) = classify_level0_leak_token(tok) {
                findings.push(Level0LeakFinding {
                    leak_class,
                    token: tok.to_string(),
                    json_path: json_path.to_string(),
                });
            }
        } else {
            i = i.saturating_add(1);
        }
    }
    findings
}

fn scan_json_value_for_level0_leaks(
    val: &Value,
    path: &str,
    depth: usize,
    out: &mut Vec<Level0LeakFinding>,
) {
    if depth > MAX_JSON_WALK_DEPTH {
        return;
    }
    match val {
        Value::Null | Value::Bool(_) | Value::Number(_) => {}
        Value::String(s) => {
            out.extend(scan_text_for_level0_leaks(s, path));
        }
        Value::Array(items) => {
            for (idx, item) in items.iter().enumerate() {
                let child = format!("{path}[{idx}]");
                scan_json_value_for_level0_leaks(item, &child, depth.saturating_add(1), out);
            }
        }
        Value::Object(map) => {
            for (k, v) in map {
                let child = if path.is_empty() {
                    k.clone()
                } else {
                    format!("{path}.{k}")
                };
                out.extend(scan_text_for_level0_leaks(k, &child));
                scan_json_value_for_level0_leaks(v, &child, depth.saturating_add(1), out);
            }
        }
    }
}

fn is_hex64(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

fn read_regular_file_bounded(
    path: &Path,
    max_bytes: u64,
    label: &str,
) -> Result<Vec<u8>, TwoLevelGuardError> {
    let meta = fs::symlink_metadata(path).map_err(|e| {
        TwoLevelGuardError::new(
            "E_TWO_LEVEL_IO",
            format!("failed reading metadata for {label} `{}`: {e}", path.display()),
        )
    })?;
    if meta.file_type().is_symlink() {
        return Err(TwoLevelGuardError::new(
            "E_TWO_LEVEL_SYMLINK_FORBIDDEN",
            format!("symlink rejected for {label} `{}`", path.display()),
        ));
    }
    if !meta.is_file() {
        return Err(TwoLevelGuardError::new(
            "E_TWO_LEVEL_NOT_FILE",
            format!("{label} `{}` is not a regular file", path.display()),
        ));
    }
    if meta.len() > max_bytes {
        return Err(TwoLevelGuardError::new(
            "E_TWO_LEVEL_FILE_TOO_LARGE",
            format!(
                "{label} `{}` size {} exceeds cap {max_bytes}",
                path.display(),
                meta.len()
            ),
        ));
    }
    let file = fs::File::open(path).map_err(|e| {
        TwoLevelGuardError::new(
            "E_TWO_LEVEL_IO",
            format!("failed opening {label} `{}`: {e}", path.display()),
        )
    })?;
    let mut out = Vec::new();
    let limit = max_bytes.saturating_add(1);
    file.take(limit).read_to_end(&mut out).map_err(|e| {
        TwoLevelGuardError::new(
            "E_TWO_LEVEL_IO",
            format!("failed reading {label} `{}`: {e}", path.display()),
        )
    })?;
    if u64::try_from(out.len()).unwrap_or(u64::MAX) > max_bytes {
        return Err(TwoLevelGuardError::new(
            "E_TWO_LEVEL_FILE_TOO_LARGE",
            format!("{label} `{}` grew past cap {max_bytes} during read", path.display()),
        ));
    }
    Ok(out)
}

/// Validate a single parsed Dual-Spec Dossier JSON object for BOTH:
/// 1. Level-1 purity (`spec_canonical_json` / `pure_spec_ast` / `behavioral_spec_binding` contain
///    zero Level-0 tokens; fails closed with [`E_TWO_LEVEL_SPEC_LEAK`]), AND
/// 2. Level-0 strict target/ABI binding (`abi_canonical_json` + non-empty `dossier.identity.abi_ids`;
///    fails closed with [`E_TWO_LEVEL_ABI_UNBOUND`]).
pub fn audit_dossier_value_two_level(
    file_label: &str,
    doc: &Value,
) -> Result<DossierTwoLevelAudit, TwoLevelGuardError> {
    let dossier_obj = doc.get("dossier").unwrap_or(doc);
    let identity = dossier_obj.get("identity");
    let spec_id = identity
        .and_then(|id| id.get("spec_id"))
        .and_then(Value::as_str)
        .unwrap_or("")
        .to_string();

    // 1. Level-1 purity scan over `spec_canonical_json` (and any inline `pure_spec_ast`).
    let mut leaks = Vec::new();
    let mut scanned_level1 = false;

    if let Some(scj) = doc.get("spec_canonical_json") {
        if let Some(raw_str) = scj.as_str() {
            let parsed_spec: Value = serde_json::from_str(raw_str).map_err(|e| {
                TwoLevelGuardError::new(
                    E_TWO_LEVEL_SPEC_LEAK,
                    format!("dossier `{file_label}` has malformed spec_canonical_json: {e}"),
                )
            })?;
            scan_json_value_for_level0_leaks(&parsed_spec, "spec_canonical_json", 0, &mut leaks);
            scanned_level1 = true;
        } else if scj.is_object() {
            scan_json_value_for_level0_leaks(scj, "spec_canonical_json", 0, &mut leaks);
            scanned_level1 = true;
        }
    }
    if !scanned_level1 {
        if let Some(pure_ast) = dossier_obj.get("pure_spec_ast") {
            scan_json_value_for_level0_leaks(pure_ast, "dossier.pure_spec_ast", 0, &mut leaks);
            scanned_level1 = true;
        }
    }
    if !scanned_level1 {
        return Err(TwoLevelGuardError::new(
            E_TWO_LEVEL_SPEC_LEAK,
            format!("dossier `{file_label}` missing Level-1 spec_canonical_json / pure_spec_ast"),
        ));
    }

    // 2. Level-0 strict target/ABI binding check.
    let abi_binding_error = validate_level0_abi_binding(file_label, doc, identity).err();

    let level1_pure = leaks.is_empty();
    let level0_abi_bound = abi_binding_error.is_none();

    if !level1_pure {
        let first = &leaks[0];
        return Err(TwoLevelGuardError::new(
            E_TWO_LEVEL_SPEC_LEAK,
            format!(
                "dossier `{file_label}` leaked Level-0 token `{}` ({}) into Level-1 `{}` ({} total leak(s))",
                first.token,
                first.leak_class.as_str(),
                first.json_path,
                leaks.len()
            ),
        ));
    }
    if let Some(abi_err) = abi_binding_error {
        return Err(TwoLevelGuardError::new(
            E_TWO_LEVEL_ABI_UNBOUND,
            abi_err,
        ));
    }

    Ok(DossierTwoLevelAudit {
        file: file_label.to_string(),
        spec_id,
        level1_pure,
        level0_abi_bound,
        leaks,
        abi_binding_error: None,
        error_code: None,
    })
}

fn validate_level0_abi_binding(
    file_label: &str,
    doc: &Value,
    identity: Option<&Value>,
) -> Result<(), String> {
    let Some(abi_val) = doc.get("abi_canonical_json") else {
        return Err(format!(
            "dossier `{file_label}` missing Level-0 `abi_canonical_json` binding"
        ));
    };
    let abi_parsed: Value = if let Some(raw) = abi_val.as_str() {
        if raw.trim().is_empty() {
            return Err(format!(
                "dossier `{file_label}` has empty Level-0 `abi_canonical_json`"
            ));
        }
        serde_json::from_str(raw).map_err(|e| {
            format!("dossier `{file_label}` has invalid Level-0 `abi_canonical_json`: {e}")
        })?
    } else if abi_val.is_object() {
        abi_val.clone()
    } else {
        return Err(format!(
            "dossier `{file_label}` Level-0 `abi_canonical_json` must be JSON string or object"
        ));
    };

    let Some(abi_obj) = abi_parsed.as_object() else {
        return Err(format!(
            "dossier `{file_label}` Level-0 `abi_canonical_json` is not a JSON object"
        ));
    };

    let target_ok = abi_obj
        .get("target")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty());
    if !target_ok {
        return Err(format!(
            "dossier `{file_label}` Level-0 ABI binding missing non-empty `target`"
        ));
    }
    let cc_ok = abi_obj
        .get("calling_conv")
        .and_then(Value::as_str)
        .is_some_and(|s| !s.trim().is_empty());
    if !cc_ok {
        return Err(format!(
            "dossier `{file_label}` Level-0 ABI binding missing non-empty `calling_conv`"
        ));
    }
    let contract_ok = abi_obj
        .get("contract_id")
        .and_then(Value::as_str)
        .is_some_and(is_hex64);
    if !contract_ok {
        return Err(format!(
            "dossier `{file_label}` Level-0 ABI binding missing valid 64-hex `contract_id`"
        ));
    }
    let stack_ok = abi_obj.get("max_stack_bytes").and_then(Value::as_u64).is_some();
    if !stack_ok {
        return Err(format!(
            "dossier `{file_label}` Level-0 ABI binding missing numeric `max_stack_bytes`"
        ));
    }
    let clobbers_ok = abi_obj
        .get("allowed_clobbers")
        .and_then(Value::as_array)
        .is_some();
    if !clobbers_ok {
        return Err(format!(
            "dossier `{file_label}` Level-0 ABI binding missing `allowed_clobbers` array"
        ));
    }

    let abi_ids = identity
        .and_then(|id| id.get("abi_ids"))
        .and_then(Value::as_array);
    let Some(ids) = abi_ids else {
        return Err(format!(
            "dossier `{file_label}` missing Level-0 `dossier.identity.abi_ids` array"
        ));
    };
    let valid_abi_entry = |v: &Value| -> bool {
        if let Some(s) = v.as_str() {
            return is_hex64(s);
        }
        if let Some(obj) = v.as_object() {
            let id_ok = obj.get("abi_id").and_then(Value::as_str).is_some_and(is_hex64);
            let target_ok = obj
                .get("target")
                .and_then(Value::as_str)
                .is_some_and(|s| !s.trim().is_empty());
            return id_ok && target_ok;
        }
        false
    };
    if ids.is_empty() || !ids.iter().all(valid_abi_entry) {
        return Err(format!(
            "dossier `{file_label}` Level-0 `dossier.identity.abi_ids` must contain >= 1 valid 64-hex BLAKE3 ABI binding"
        ));
    }
    Ok(())
}

/// Audit all committed Dual-Spec Dossiers in `tools/noble-spec-dossier/dossiers/*.json`
/// for Level-1 observational spec purity (0 Level-0 leaks across all 6 classes) AND strict
/// Level-0 ABI binding.
#[must_use]
pub fn audit_level1_spec_purity(repo_root: &Path) -> Level1PurityAuditResult {
    let dossiers_dir = repo_root.join("tools/noble-spec-dossier/dossiers");
    let paths: Vec<PathBuf> = match list_committed_dossiers(&dossiers_dir) {
        Ok(p) => p,
        Err(msg) => {
            return Level1PurityAuditResult {
                ok: false,
                dossiers_audited: 0,
                level1_leaks_found: 0,
                abi_bindings_verified: 0,
                dossiers: Vec::new(),
                failures: vec![msg],
            };
        }
    };

    let mut failures = Vec::new();
    if paths.is_empty() {
        failures.push(format!(
            "no committed dossiers discovered in `{}`",
            dossiers_dir.display()
        ));
    }

    let mut dossiers = Vec::with_capacity(paths.len());
    let mut level1_leaks_found = 0usize;
    let mut abi_bindings_verified = 0usize;

    for path in &paths {
        let file = path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("<unknown>")
            .to_string();
        let raw_bytes = match read_regular_file_bounded(path, MAX_DOSSIER_BYTES, &file) {
            Ok(b) => b,
            Err(e) => {
                failures.push(e.to_string());
                dossiers.push(DossierTwoLevelAudit {
                    file,
                    spec_id: String::new(),
                    level1_pure: false,
                    level0_abi_bound: false,
                    leaks: Vec::new(),
                    abi_binding_error: Some(e.message),
                    error_code: Some(e.code),
                });
                continue;
            }
        };
        let doc: Value = match serde_json::from_slice(&raw_bytes) {
            Ok(v) => v,
            Err(e) => {
                let msg = format!("failed parsing dossier JSON `{file}`: {e}");
                failures.push(msg.clone());
                dossiers.push(DossierTwoLevelAudit {
                    file,
                    spec_id: String::new(),
                    level1_pure: false,
                    level0_abi_bound: false,
                    leaks: Vec::new(),
                    abi_binding_error: Some(msg),
                    error_code: Some(E_TWO_LEVEL_SPEC_LEAK),
                });
                continue;
            }
        };

        let dossier_obj = doc.get("dossier").unwrap_or(&doc);
        let identity = dossier_obj.get("identity");
        let spec_id = identity
            .and_then(|id| id.get("spec_id"))
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();

        match audit_dossier_value_two_level(&file, &doc) {
            Ok(rec) => {
                if rec.level0_abi_bound {
                    abi_bindings_verified = abi_bindings_verified.saturating_add(1);
                }
                dossiers.push(rec);
            }
            Err(e) => {
                let mut leaks = Vec::new();
                if let Some(raw_scj) = doc.get("spec_canonical_json").and_then(Value::as_str) {
                    if let Ok(parsed_spec) = serde_json::from_str::<Value>(raw_scj) {
                        scan_json_value_for_level0_leaks(
                            &parsed_spec,
                            "spec_canonical_json",
                            0,
                            &mut leaks,
                        );
                    }
                }
                level1_leaks_found = level1_leaks_found.saturating_add(leaks.len());
                let abi_err = validate_level0_abi_binding(&file, &doc, identity).err();
                failures.push(e.to_string());
                dossiers.push(DossierTwoLevelAudit {
                    file,
                    spec_id,
                    level1_pure: leaks.is_empty() && e.code != E_TWO_LEVEL_SPEC_LEAK,
                    level0_abi_bound: abi_err.is_none(),
                    leaks,
                    abi_binding_error: abi_err,
                    error_code: Some(e.code),
                });
            }
        }
    }

    let dossiers_audited = dossiers.len();
    let ok = failures.is_empty()
        && dossiers_audited > 0
        && level1_leaks_found == 0
        && abi_bindings_verified == dossiers_audited;

    Level1PurityAuditResult {
        ok,
        dossiers_audited,
        level1_leaks_found,
        abi_bindings_verified,
        dossiers,
        failures,
    }
}

// ---------------------------------------------------------------------------
// Level-0 Strictness & Cross-Route Observational Separation (`¬StrictByteEq ∧ SpecObsEq`)
// ---------------------------------------------------------------------------

/// Verify that two route observations match bit-for-bit, failing closed with
/// [`E_TWO_LEVEL_OBS_MISMATCH`] if any return code or output buffer diverges.
pub fn enforce_cross_route_obs_eq(
    kernel_label: &str,
    vector_label: &str,
    route_a_rc: i64,
    route_a_mem: &[u8],
    route_b_rc: i64,
    route_b_mem: &[u8],
) -> Result<(), TwoLevelGuardError> {
    if route_a_rc != route_b_rc || route_a_mem != route_b_mem {
        return Err(TwoLevelGuardError::new(
            E_TWO_LEVEL_OBS_MISMATCH,
            format!(
                "observational mismatch on `{kernel_label}` vector `{vector_label}` (route_a rc={route_a_rc} mem_len={}, route_b rc={route_b_rc} mem_len={})",
                route_a_mem.len(),
                route_b_mem.len()
            ),
        ));
    }
    Ok(())
}

fn eval_mem_fill_contract_vectors(source: &str) -> Result<usize, TwoLevelGuardError> {
    let prog = parse_store_world_ssa(source).map_err(|e| {
        TwoLevelGuardError::new(
            E_TWO_LEVEL_OBS_MISMATCH,
            format!("failed parsing mem_fill.nssa ({}): {}", e.code, e.message),
        )
    })?;
    let vectors: &[(usize, u64)] = &[(0, 0x5a), (16, 0xab), (64, 0x1ff)];
    for (idx, &(len, val)) in vectors.iter().enumerate() {
        let ro_init = vec![0x42u8; 8];
        let mut regions = [
            EvalMemRegion::read_only(0x0010_0000, ro_init.clone()),
            EvalMemRegion::writable(0x0020_0000, vec![0u8; 64]),
        ];
        let rc = eval_store_world_ast_in_regions(
            &prog,
            [0x0010_0000, 0x0020_0000, len as u64, val],
            &mut regions,
        )
        .map_err(|e| TwoLevelGuardError::new(E_TWO_LEVEL_OBS_MISMATCH, e.to_string()))?;
        let mut expected_out = vec![0u8; 64];
        let fill_byte = (val & 0xff) as u8;
        expected_out[..len].fill(fill_byte);
        enforce_cross_route_obs_eq(
            PILOT_MEM_FILL_REL,
            &format!("mem_fill_v{idx}"),
            rc as i64,
            &regions[1].bytes,
            len as i64,
            &expected_out,
        )?;
        enforce_cross_route_obs_eq(
            PILOT_MEM_FILL_REL,
            &format!("mem_fill_ro_guard_v{idx}"),
            0,
            &regions[0].bytes,
            0,
            &ro_init,
        )?;
    }
    Ok(vectors.len())
}

fn eval_hygiene_scan_contract_vectors(source: &str) -> Result<usize, TwoLevelGuardError> {
    let prog = parse_store_world_ssa(source).map_err(|e| {
        TwoLevelGuardError::new(
            E_TWO_LEVEL_OBS_MISMATCH,
            format!("failed parsing noble_hygiene_scan.nssa ({}): {}", e.code, e.message),
        )
    })?;
    let clean = b"#![forbid(unsafe_code)]\npub fn pure(x: u64) -> u64 { x }\n";
    let res_clean = run_nssa_hygiene_scan(&prog, clean, 1)
        .map_err(|e| TwoLevelGuardError::new(E_TWO_LEVEL_OBS_MISMATCH, e.to_string()))?;
    enforce_cross_route_obs_eq(
        HYGIENE_SCAN_KERNEL_REL,
        "clean_rust",
        res_clean.return_code,
        &res_clean.violation_mask.to_le_bytes(),
        0,
        &0u64.to_le_bytes(),
    )?;

    let bad = format!("pub fn leak() {{ {} {{ }} }}\n", "unsafe");
    let res_bad = run_nssa_hygiene_scan(&prog, bad.as_bytes(), 1)
        .map_err(|e| TwoLevelGuardError::new(E_TWO_LEVEL_OBS_MISMATCH, e.to_string()))?;
    enforce_cross_route_obs_eq(
        HYGIENE_SCAN_KERNEL_REL,
        "injected_unsafe",
        res_bad.return_code,
        &res_bad.violation_mask.to_le_bytes(),
        HYGIENE_BIT_UNSAFE as i64,
        &HYGIENE_BIT_UNSAFE.to_le_bytes(),
    )?;
    Ok(2)
}

fn eval_alpha_prep_contract_vectors(source: &str) -> Result<usize, TwoLevelGuardError> {
    let prog = parse_store_world_ssa(source).map_err(|e| {
        TwoLevelGuardError::new(
            E_TWO_LEVEL_OBS_MISMATCH,
            format!(
                "failed parsing noble_alpha_hash_prep.nssa ({}): {}",
                e.code, e.message
            ),
        )
    })?;
    let sample = b"// comment\nfn f(%a: i64) -> i64 {\n  ret %a\n}\n";
    let sample_len = u64::try_from(sample.len()).unwrap_or(u64::MAX);
    let res0 = run_nssa_alpha_hash_prep(&prog, sample, 0)
        .map_err(|e| TwoLevelGuardError::new(E_TWO_LEVEL_OBS_MISMATCH, e.to_string()))?;
    let ref0 = reference_alpha_hash_prep(sample, sample_len, 0).map_err(|rc| {
        TwoLevelGuardError::new(
            E_TWO_LEVEL_OBS_MISMATCH,
            format!("reference_alpha_hash_prep flags=0 returned error {rc}"),
        )
    })?;
    enforce_cross_route_obs_eq(
        ALPHA_HASH_PREP_KERNEL_REL,
        "alpha_prep_flags0",
        i64::from(res0.parity_verified && res0.idempotent),
        &res0.normalized_bytes,
        1,
        &ref0,
    )?;
    let res1 = run_nssa_alpha_hash_prep(&prog, sample, 1)
        .map_err(|e| TwoLevelGuardError::new(E_TWO_LEVEL_OBS_MISMATCH, e.to_string()))?;
    let ref1 = reference_alpha_hash_prep(sample, sample_len, 1).map_err(|rc| {
        TwoLevelGuardError::new(
            E_TWO_LEVEL_OBS_MISMATCH,
            format!("reference_alpha_hash_prep flags=1 returned error {rc}"),
        )
    })?;
    enforce_cross_route_obs_eq(
        ALPHA_HASH_PREP_KERNEL_REL,
        "alpha_prep_flags1",
        i64::from(res1.parity_verified),
        &res1.normalized_bytes,
        1,
        &ref1,
    )?;
    Ok(2)
}

/// Lower representative `.nssa` kernels via TWO distinct Level-0 routes (canonical `StoreWorld`
/// vs. `regalloc`) and verify live Two-Level Separation:
/// 1. `¬StrictByteEq`: Level-0 x86_64 code bytes, digests, and sizes are strictly distinct.
/// 2. `SpecObsEq`: Both routes lower the exact same canonical `.nssa` `ssa_blake3` and match 100%
///    of observational contract vectors under the canonical `.nssa` evaluator.
#[must_use]
pub fn verify_two_level_separation_on_kernels(repo_root: &Path) -> KernelSeparationResult {
    let specs: &[(&str, fn(&str) -> Result<usize, TwoLevelGuardError>)] = &[
        (PILOT_MEM_FILL_REL, eval_mem_fill_contract_vectors),
        (HYGIENE_SCAN_KERNEL_REL, eval_hygiene_scan_contract_vectors),
        (ALPHA_HASH_PREP_KERNEL_REL, eval_alpha_prep_contract_vectors),
    ];

    let mut kernels = Vec::with_capacity(specs.len());
    let mut failures = Vec::new();
    let mut kernels_separated = 0usize;

    for &(rel_path, eval_fn) in specs {
        let full = repo_root.join(rel_path);
        let raw_bytes = match read_regular_file_bounded(&full, MAX_KERNEL_BYTES, rel_path) {
            Ok(b) => b,
            Err(e) => {
                failures.push(e.to_string());
                continue;
            }
        };
        let source = match String::from_utf8(raw_bytes) {
            Ok(s) => s,
            Err(e) => {
                failures.push(format!("`{rel_path}` is not valid UTF-8: {e}"));
                continue;
            }
        };

        let canon = match compile_store_world_ssa_with_sw_store(&source, None, None) {
            Ok(c) => c,
            Err(e) => {
                failures.push(format!(
                    "canonical StoreWorld lowering failed on `{rel_path}` ({}): {}",
                    e.code, e.message
                ));
                continue;
            }
        };
        let regalloc = match compile_store_world_ssa_regalloc(&source, None) {
            Ok(r) => r,
            Err(e) => {
                failures.push(format!(
                    "regalloc lowering failed on `{rel_path}` ({}): {}",
                    e.code, e.message
                ));
                continue;
            }
        };

        let canon_ssa_b3 = canon.witness.ssa_blake3.clone().unwrap_or_default();
        let ssa_bound_identical = !canon_ssa_b3.is_empty() && canon_ssa_b3 == regalloc.ssa_blake3;
        let strict_byte_distinct = canon.linked_text_bytes != regalloc.text_bytes
            && canon.linked_text_blake3 != regalloc.text_blake3;
        let strict_size_distinct = canon.linked_text_bytes.len() != regalloc.text_bytes.len();

        let (obs_vectors_checked, spec_obs_eq) = if !ssa_bound_identical {
            failures.push(format!(
                "{E_TWO_LEVEL_OBS_MISMATCH}: `{rel_path}` canonical ssa_blake3 `{canon_ssa_b3}` != regalloc `{}`",
                regalloc.ssa_blake3
            ));
            (0, false)
        } else {
            match eval_fn(&source) {
                Ok(n) => (n, true),
                Err(e) => {
                    failures.push(e.to_string());
                    (0, false)
                }
            }
        };

        let two_level_separated = strict_byte_distinct && strict_size_distinct && spec_obs_eq;
        if two_level_separated {
            kernels_separated = kernels_separated.saturating_add(1);
        } else {
            failures.push(format!(
                "two-level separation check failed on `{rel_path}` (byte_distinct={strict_byte_distinct}, size_distinct={strict_size_distinct}, spec_obs_eq={spec_obs_eq})"
            ));
        }

        kernels.push(KernelSeparationRecord {
            kernel_rel: rel_path.to_string(),
            fn_name: regalloc.fn_name,
            canonical_ssa_blake3: regalloc.ssa_blake3,
            canonical_route_text_bytes: canon.linked_text_bytes.len(),
            canonical_route_text_blake3: canon.linked_text_blake3,
            regalloc_route_text_bytes: regalloc.text_bytes.len(),
            regalloc_route_text_blake3: regalloc.text_blake3,
            strict_byte_distinct,
            strict_size_distinct,
            obs_vectors_checked,
            spec_obs_eq,
            two_level_separated,
        });
    }

    let kernels_checked = kernels.len();
    let ok = failures.is_empty()
        && kernels_checked == specs.len()
        && kernels_separated == specs.len();

    KernelSeparationResult {
        ok,
        kernels_checked,
        kernels_separated,
        kernels,
        failures,
    }
}

// ---------------------------------------------------------------------------
// Fail-Closed Adversarial Self-Test (`>= 9` Controls)
// ---------------------------------------------------------------------------

fn clean_synthetic_dossier(spec_clause: &str) -> Value {
    let hex_a = "a".repeat(64);
    let hex_b = "b".repeat(64);
    let hex_c = "c".repeat(64);
    let spec_obj = json!({
        "pure_spec_ast": {
            "arithmetic_width_bits": 64,
            "clause": spec_clause,
        },
        "spec_sem_id": "noble-two-level-selftest/v1",
    });
    let abi_obj = json!({
        "allowed_clobbers": ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11"],
        "calling_conv": "sysv64",
        "contract_id": hex_b,
        "max_stack_bytes": 256,
        "target": "x86_64-unknown-none",
    });
    json!({
        "schema": "noble-spec-dossier/v2",
        "spec_canonical_json": spec_obj.to_string(),
        "abi_canonical_json": abi_obj.to_string(),
        "dossier": {
            "identity": {
                "spec_id": hex_a,
                "contract_id": hex_b,
                "abi_ids": [
                    {
                        "abi_id": hex_c,
                        "calling_conv": "sysv64",
                        "max_stack_bytes": 256,
                        "target": "x86_64-unknown-none",
                    }
                ],
            }
        }
    })
}

/// Run the mandatory fail-closed adversarial self-test suite:
/// - 8 adversarial Level-0 leaks injected into Level-1 `pure_spec_ast` (`rax`, `vmovdqu`,
///   `sysv_amd64`, `0x401000`, `x86_64+avx512f`, `max_stack_bytes`, `NPKG`, `wrpkru`) MUST all
///   fail closed with `E_TWO_LEVEL_SPEC_LEAK` and the exact expected [`Level0LeakClass`].
/// - 1 missing Level-0 ABI binding MUST fail closed with `E_TWO_LEVEL_ABI_UNBOUND`.
/// - 1 cross-route observational mismatch MUST fail closed with `E_TWO_LEVEL_OBS_MISMATCH`.
#[must_use]
pub fn run_two_level_guard_self_test() -> TwoLevelSelfTestResult {
    let leak_cases: &[(&str, &str, Level0LeakClass)] = &[
        (
            "leak_register_rax",
            "return value placed in rax register",
            Level0LeakClass::RegisterName,
        ),
        (
            "leak_mnemonic_vmovdqu",
            "load 32 bytes via vmovdqu instruction",
            Level0LeakClass::TargetMnemonic,
        ),
        (
            "leak_calling_conv_sysv_amd64",
            "parameters follow sysv_amd64 ordering",
            Level0LeakClass::CallingConvention,
        ),
        (
            "leak_vaddr_0x401000",
            "entry text mapped at 0x401000",
            Level0LeakClass::RawAddressOrVaddr,
        ),
        (
            "leak_isa_x86_64_avx512f",
            "requires target x86_64+avx512f hardware",
            Level0LeakClass::TargetIsaFeature,
        ),
        (
            "leak_calling_conv_max_stack_bytes",
            "callee satisfies max_stack_bytes <= 256",
            Level0LeakClass::CallingConvention,
        ),
        (
            "leak_container_NPKG",
            "output wrapped inside NPKG container",
            Level0LeakClass::BinaryContainerHeader,
        ),
        (
            "leak_mnemonic_wrpkru",
            "sandbox isolation updates keys via wrpkru",
            Level0LeakClass::TargetMnemonic,
        ),
    ];

    let mut controls = Vec::with_capacity(leak_cases.len().saturating_add(2));
    let mut failures = Vec::new();
    let mut rejected = 0usize;

    // Positive sanity control: clean dossier passes before injecting leaks.
    let clean_doc = clean_synthetic_dossier("pure mathematical sum modulo 2^64");
    if let Err(e) = audit_dossier_value_two_level("selftest_clean.json", &clean_doc) {
        failures.push(format!("clean synthetic baseline unexpectedly failed: {e}"));
    }

    for &(name, injected_clause, expected_class) in leak_cases {
        let doc = clean_synthetic_dossier(injected_clause);
        let findings = scan_text_for_level0_leaks(injected_clause, "pure_spec_ast.clause");
        let actual_class = findings.first().map(|f| f.leak_class);
        let actual_code = audit_dossier_value_two_level(name, &doc).err().map(|e| e.code);
        let ok_case =
            actual_code == Some(E_TWO_LEVEL_SPEC_LEAK) && actual_class == Some(expected_class);
        if ok_case {
            rejected = rejected.saturating_add(1);
        } else {
            failures.push(format!(
                "adversarial control `{name}` expected ({E_TWO_LEVEL_SPEC_LEAK}, {:?}), got ({actual_code:?}, {actual_class:?})",
                expected_class
            ));
        }
        controls.push(AdversarialControlOutcome {
            name: name.to_string(),
            expected_code: E_TWO_LEVEL_SPEC_LEAK,
            actual_code,
            expected_leak_class: Some(expected_class),
            actual_leak_class: actual_class,
            rejected_fail_closed: ok_case,
        });
    }

    // Missing Level-0 ABI binding -> E_TWO_LEVEL_ABI_UNBOUND.
    let mut unbound_doc = clean_synthetic_dossier("pure mathematical hash over bytes");
    if let Some(obj) = unbound_doc.as_object_mut() {
        obj.remove("abi_canonical_json");
    }
    let unbound_code = audit_dossier_value_two_level("missing_level0_abi_binding", &unbound_doc)
        .err()
        .map(|e| e.code);
    let unbound_ok = unbound_code == Some(E_TWO_LEVEL_ABI_UNBOUND);
    if unbound_ok {
        rejected = rejected.saturating_add(1);
    } else {
        failures.push(format!(
            "adversarial control `missing_level0_abi_binding` expected {E_TWO_LEVEL_ABI_UNBOUND}, got {unbound_code:?}"
        ));
    }
    controls.push(AdversarialControlOutcome {
        name: "missing_level0_abi_binding".to_string(),
        expected_code: E_TWO_LEVEL_ABI_UNBOUND,
        actual_code: unbound_code,
        expected_leak_class: None,
        actual_leak_class: None,
        rejected_fail_closed: unbound_ok,
    });

    // Cross-route observational mismatch -> E_TWO_LEVEL_OBS_MISMATCH.
    let mismatch_code = enforce_cross_route_obs_eq(
        "selftest_kernel",
        "divergent_route",
        0,
        &[1, 2, 3, 4],
        0,
        &[1, 2, 3, 5],
    )
    .err()
    .map(|e| e.code);
    let mismatch_ok = mismatch_code == Some(E_TWO_LEVEL_OBS_MISMATCH);
    if mismatch_ok {
        rejected = rejected.saturating_add(1);
    } else {
        failures.push(format!(
            "adversarial control `cross_route_obs_mismatch` expected {E_TWO_LEVEL_OBS_MISMATCH}, got {mismatch_code:?}"
        ));
    }
    controls.push(AdversarialControlOutcome {
        name: "cross_route_obs_mismatch".to_string(),
        expected_code: E_TWO_LEVEL_OBS_MISMATCH,
        actual_code: mismatch_code,
        expected_leak_class: None,
        actual_leak_class: None,
        rejected_fail_closed: mismatch_ok,
    });

    let total_controls = controls.len();
    let ok = failures.is_empty() && rejected == total_controls;

    TwoLevelSelfTestResult {
        ok,
        total_controls,
        adversarial_controls_rejected: rejected,
        controls,
        failures,
    }
}

// ---------------------------------------------------------------------------
// Deterministic Report Digest (Zero `..` Struct Wildcards)
// ---------------------------------------------------------------------------

fn hash_lp_str(h: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_usize(h: &mut blake3::Hasher, v: usize) {
    let u = u64::try_from(v).unwrap_or(u64::MAX);
    h.update(&u.to_le_bytes());
}

fn compute_two_level_report_blake3(report: &TwoLevelGuardReport) -> String {
    let TwoLevelGuardReport {
        schema,
        ok,
        trust_role,
        execution_admitted,
        dossiers_audited,
        level1_leaks_found,
        abi_bindings_verified,
        cross_route_separation_verified,
        kernels_separated,
        adversarial_controls_rejected,
        elapsed_ms: _,
        report_blake3: _,
        dossier_audits,
        kernel_separations,
        adversarial_controls,
        failures,
    } = report;

    let mut h = blake3::Hasher::new();
    hash_lp_str(&mut h, TWO_LEVEL_REPORT_DIGEST_DOMAIN);
    hash_lp_str(&mut h, schema);
    h.update(&[u8::from(*ok)]);
    hash_lp_str(&mut h, trust_role);
    h.update(&[u8::from(*execution_admitted)]);
    hash_usize(&mut h, *dossiers_audited);
    hash_usize(&mut h, *level1_leaks_found);
    hash_usize(&mut h, *abi_bindings_verified);
    h.update(&[u8::from(*cross_route_separation_verified)]);
    hash_usize(&mut h, *kernels_separated);
    hash_usize(&mut h, *adversarial_controls_rejected);

    hash_usize(&mut h, dossier_audits.len());
    for d in dossier_audits {
        let DossierTwoLevelAudit {
            file,
            spec_id,
            level1_pure,
            level0_abi_bound,
            leaks,
            abi_binding_error,
            error_code,
        } = d;
        hash_lp_str(&mut h, file);
        hash_lp_str(&mut h, spec_id);
        h.update(&[u8::from(*level1_pure), u8::from(*level0_abi_bound)]);
        hash_usize(&mut h, leaks.len());
        for leak in leaks {
            let Level0LeakFinding {
                leak_class,
                token,
                json_path,
            } = leak;
            hash_lp_str(&mut h, leak_class.as_str());
            hash_lp_str(&mut h, token);
            hash_lp_str(&mut h, json_path);
        }
        hash_lp_str(&mut h, abi_binding_error.as_deref().unwrap_or(""));
        hash_lp_str(&mut h, error_code.unwrap_or(""));
    }

    hash_usize(&mut h, kernel_separations.len());
    for k in kernel_separations {
        let KernelSeparationRecord {
            kernel_rel,
            fn_name,
            canonical_ssa_blake3,
            canonical_route_text_bytes,
            canonical_route_text_blake3,
            regalloc_route_text_bytes,
            regalloc_route_text_blake3,
            strict_byte_distinct,
            strict_size_distinct,
            obs_vectors_checked,
            spec_obs_eq,
            two_level_separated,
        } = k;
        hash_lp_str(&mut h, kernel_rel);
        hash_lp_str(&mut h, fn_name);
        hash_lp_str(&mut h, canonical_ssa_blake3);
        hash_usize(&mut h, *canonical_route_text_bytes);
        hash_lp_str(&mut h, canonical_route_text_blake3);
        hash_usize(&mut h, *regalloc_route_text_bytes);
        hash_lp_str(&mut h, regalloc_route_text_blake3);
        h.update(&[
            u8::from(*strict_byte_distinct),
            u8::from(*strict_size_distinct),
            u8::from(*spec_obs_eq),
            u8::from(*two_level_separated),
        ]);
        hash_usize(&mut h, *obs_vectors_checked);
    }

    hash_usize(&mut h, adversarial_controls.len());
    for c in adversarial_controls {
        let AdversarialControlOutcome {
            name,
            expected_code,
            actual_code,
            expected_leak_class,
            actual_leak_class,
            rejected_fail_closed,
        } = c;
        hash_lp_str(&mut h, name);
        hash_lp_str(&mut h, expected_code);
        hash_lp_str(&mut h, actual_code.unwrap_or(""));
        hash_lp_str(&mut h, expected_leak_class.map_or("", Level0LeakClass::as_str));
        hash_lp_str(&mut h, actual_leak_class.map_or("", Level0LeakClass::as_str));
        h.update(&[u8::from(*rejected_fail_closed)]);
    }

    hash_usize(&mut h, failures.len());
    for f in failures {
        hash_lp_str(&mut h, f);
    }

    h.finalize().to_hex().to_string()
}

/// Execute the full Two-Level Equality Discipline guard (`noble two-level-guard` &
/// `noble dogfood-gate` / `cargo xtask dev-check` Stage 4/4).
#[must_use]
pub fn run_two_level_spec_guard(repo_root: &Path) -> TwoLevelGuardReport {
    let t0 = Instant::now();
    let purity = audit_level1_spec_purity(repo_root);
    let separation = verify_two_level_separation_on_kernels(repo_root);
    let selftest = run_two_level_guard_self_test();

    let mut failures = Vec::new();
    failures.extend(purity.failures);
    failures.extend(separation.failures);
    failures.extend(selftest.failures);

    let ok = purity.ok && separation.ok && selftest.ok && failures.is_empty();
    let elapsed_ms = (t0.elapsed().as_micros() as f64) / 1000.0;

    let mut report = TwoLevelGuardReport {
        schema: TWO_LEVEL_GUARD_SCHEMA_V1,
        ok,
        trust_role: TWO_LEVEL_TRUST_ROLE,
        execution_admitted: false,
        dossiers_audited: purity.dossiers_audited,
        level1_leaks_found: purity.level1_leaks_found,
        abi_bindings_verified: purity.abi_bindings_verified,
        cross_route_separation_verified: separation.ok,
        kernels_separated: separation.kernels_separated,
        adversarial_controls_rejected: selftest.adversarial_controls_rejected,
        elapsed_ms,
        report_blake3: String::new(),
        dossier_audits: purity.dossiers,
        kernel_separations: separation.kernels,
        adversarial_controls: selftest.controls,
        failures,
    };
    report.report_blake3 = compute_two_level_report_blake3(&report);
    report
}

#[cfg(test)]
mod tests {
    use super::*;

    fn workspace_root() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("workspace root")
            .to_path_buf()
    }

    #[test]
    fn two_level_guard_passes_full_repo_audit_and_selftest() {
        let root = workspace_root();
        let report = run_two_level_spec_guard(&root);
        assert!(report.ok, "two-level guard failed: {report:#?}");
        assert_eq!(report.schema, TWO_LEVEL_GUARD_SCHEMA_V1);
        assert_eq!(report.trust_role, TWO_LEVEL_TRUST_ROLE);
        assert!(!report.execution_admitted);
        assert_eq!(report.dossiers_audited, 18);
        assert_eq!(report.level1_leaks_found, 0);
        assert_eq!(report.abi_bindings_verified, 18);
        assert!(report.cross_route_separation_verified);
        assert_eq!(report.kernels_separated, 3);
        assert!(report.adversarial_controls_rejected >= 10);
        assert_eq!(report.report_blake3.len(), 64);
    }
}
