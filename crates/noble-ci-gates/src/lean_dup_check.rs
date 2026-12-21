#![forbid(unsafe_code)]
//! Single-definition-per-core-type CI gate for Lean proof modules (`lean-core-uniqueness`).
//!
//! Historical context: 58 of 567 Lean type names were defined in two or more proof files at
//! `01fc4a7`. This gate enforces a strict one-way downward ratchet:
//! 1. **Single-Owner Core Type Registry (`CORE_TYPE_OWNERS`):** every canonical core model type
//!    and bridge predicate MUST be defined in its single authoritative `.lean` file and NOWHERE
//!    else (`E_LEAN_DUPLICATE_CORE_TYPE`, `E_LEAN_MISSING_CORE_TYPE`).
//! 2. **Frozen Legacy Duplicate Allowlist (`LEGACY_FROZEN_CORE_TYPES`):** pre-existing duplicated
//!    core type names may never gain a new defining file (only shrink over time as old models are
//!    retired).
//! 3. **Active Core Proof Closure Zero-Duplicate Guard (`ACTIVE_CORE_PROOF_FILES`):** no
//!    `inductive` or `structure` type name may be declared in two or more files across the active
//!    core semantics, validator, flag-safety, and semantic-bridge proof modules.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::Serialize;

/// Default relative directory containing Noble's Lean proof modules.
pub const DEFAULT_PROOF_DIR_REL: &str = "verification/gpu-lower/proofs";

/// Canonical single-owner core model types and bridge invariants.
/// Each entry `(type_name, authoritative_file)` MUST be declared in `authoritative_file` and in
/// NO other `.lean` file under `verification/gpu-lower/proofs/`.
pub const CORE_TYPE_OWNERS: &[(&str, &str)] = &[
    // Core architectural flag, register, instruction & machine state types
    ("Reg", "X86_64MemSem.lean"),
    ("Flags", "X86_64MemSem.lean"),
    ("X86Flags", "X86_64RegAllocSem.lean"),
    ("X86Inst", "X86_64RegAllocSem.lean"),
    ("RALinkedState", "X86_64RegAllocLinkedSem.lean"),
    ("RALinkedCallee", "X86_64RegAllocLinkedSem.lean"),
    ("LinkedX86Inst", "X86_64RegAllocLinkedSem.lean"),
    ("StrictRALinkedState", "X86_64FlagSafety.lean"),
    ("FlagSafeCfgRA", "X86_64FlagSafety.lean"),
    // Core NobleRegionMachine + Step 3A validator contract types
    ("Region", "NobleRegionMachine.lean"),
    ("ImageBound", "NobleRegionMachine.lean"),
    ("LayoutConstants", "NobleRegionMachine.lean"),
    ("FinalMem", "NobleNativeRefineMem.lean"),
    ("Returned", "NobleNativeRefinePath.lean"),
    // Step 4 semantic bridge state relation, program class & 7 explicit invariants
    ("BridgeStateRel", "NobleRegionBridge.lean"),
    ("BridgeInvariants", "NobleRegionBridge.lean"),
    ("BridgeProgramClass", "NobleRegionBridge.lean"),
    ("FlagLivenessInv", "NobleRegionBridge.lean"),
    ("MemPermInv", "NobleRegionBridge.lean"),
    ("InitReadInv", "NobleRegionBridge.lean"),
    ("StackRepInv", "NobleRegionBridge.lean"),
    ("RetContInv", "NobleRegionBridge.lean"),
    ("FaultInv", "NobleRegionBridge.lean"),
    ("ResourceAccInv", "NobleRegionBridge.lean"),
    // Leap #1 / D2 equation-based CFG & RegAlloc witness validator contract types
    ("SourceCfg", "NobleCfgRegAllocValid.lean"),
    ("TargetCfg", "NobleCfgRegAllocValid.lean"),
    ("CfgReshapeWitness", "NobleCfgRegAllocValid.lean"),
    ("RegAllocEntriesWitness", "NobleCfgRegAllocValid.lean"),
];

/// Frozen historical multi-file core types (one-way downward ratchet: zero new files permitted).
/// Removing a file from the actual tree is allowed; adding any new file fails closed with
/// `E_LEAN_DUPLICATE_CORE_TYPE`.
pub const LEGACY_FROZEN_CORE_TYPES: &[(&str, &[&str])] = &[
    ("Gpr", &["NobleReflectiveExecCertSem.lean", "X86_64RegAllocSem.lean"]),
    ("Layout", &["NobleNativeMachine.lean", "NobleRegionMachine.lean"]),
    ("Cpu", &["NobleBlocksMachine.lean", "NobleNativeMachine.lean", "NobleRegionMachine.lean"]),
    ("Call", &["NobleBlocksMachine.lean", "NobleNativeMachine.lean", "NobleRegionMachine.lean"]),
    ("CalleeContract", &["NobleBaseDefs.lean", "X86_64CallLinkSem.lean"]),
    ("MemRange", &["NobleBaseDefs.lean", "NobleMemSem.lean"]),
    ("AluOp", &["X86_64MemSem.lean", "X86_64RegAllocSem.lean"]),
    ("CondCode", &["X86_64MemSem.lean", "X86_64RegAllocSem.lean"]),
    ("ShiftOp", &["X86_64MemSem.lean", "X86_64RegAllocSem.lean"]),
    ("LoadWidth", &["NobleBaseDefs.lean", "X86_64CallLinkSem.lean"]),
    ("StoreWidth", &["NobleBaseDefs.lean", "X86_64StoreWorldSem.lean"]),
    ("World", &["NobleBaseDefs.lean", "X86_64StoreWorldSem.lean"]),
    ("MemAbiInitState", &["NobleBaseDefs.lean", "X86_64MemSem.lean"]),
    ("MemRegionClass", &["NobleBaseDefs.lean", "X86_64StoreWorldSem.lean"]),
    ("ScalarBinOp", &["NobleBaseDefs.lean", "X86_64CallLinkSem.lean"]),
    ("LinkEntry", &["NobleBaseDefs.lean", "X86_64CallLinkSem.lean"]),
];

/// Active core semantics, validator, flag-safety, and bridge modules within which NO
/// `inductive` or `structure` type name may be defined twice.
pub const ACTIVE_CORE_PROOF_FILES: &[&str] = &[
    "NobleRegionMachine.lean",
    "NobleRegionBridge.lean",
    "NobleNativeRefine.lean",
    "NobleNativeRefineMem.lean",
    "NobleNativeRefinePath.lean",
    "NobleNativeRefineSound.lean",
    "NobleNativeRefineWalk.lean",
    "X86_64FlagSafety.lean",
    "X86_64RegAllocLinkedSem.lean",
    "X86_64RegAllocSem.lean",
    "X86_64InclusiveAccounting.lean",
    "NobleLeakageContract.lean",
    "NobleRewriteTrace.lean",
    "NobleNssaVcGen.lean",
    "NobleModelMigrations.lean",
    "NobleE2ESpecToBytes.lean",
    "NobleProofChainAlgebra.lean",
    "NobleZeroTrustAutoOpt.lean",
    "NobleSystemMasterE2E.lean",
    "NobleFullParserUniversal.lean",
    "NobleLitFindFirstMatch.lean",
    "NobleAeadUniversalE2E.lean",
    "NobleCnsa2UniversalChannelE2E.lean",
    "NobleCompanionLinkSoundSem.lean",
    "NobleOsRolesLoopSoundSem.lean",
    "NobleAffineConservationSem.lean",
    "NobleAeadStreamingUniversal.lean",
    "NobleFullParserRelocatable.lean",
    "NobleRoPtImmutabilitySem.lean",
    "LeanExportCicSpec.lean",
    "NobleAeadStreamingNative.lean",
    "NobleCtCompositionClosed.lean",
    "NobleFullParserShippedReloc.lean",
    "Aarch64Wave50Refinement.lean",
    "NobleNativeRefineExt2.lean",
    "NobleScalarLevComplete.lean",
    "NobleRtlNetlistExtract.lean",
    "NobleCoreWasmModuleSem.lean",
    "NobleLapSymbolicRoundtrip.lean",
    "NobleProtocolUniversal.lean",
    "Aarch64CryptoParseUniversal.lean",
    "NobleCorpusModularBridge.lean",
    "NobleEvidenceMonotonicity.lean",
    "NobleKernelFuelMonotonicity.lean",
    "NobleRewriteCtMonotonicity.lean",
    "NobleLifecycleMonotonicity.lean",
    "NobleStandardsSpecLib.lean",
    "Aarch64NativeRefine.lean",
    "NobleAarch64FleetByteProof.lean",
    "Riscv64EncodingDiff.lean",
    "Riscv64LowerRefinement.lean",
    "IsaSailAslCorrespondence.lean",
    "NobleFastVcSound.lean",
    "NobleNativeRefineExt3.lean",
    "NobleZkAirSem.lean",
    "NobleCfgRegAllocValid.lean",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum LeanDeclKind {
    Inductive,
    Structure,
    Abbrev,
    Def,
    Class,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LeanDeclSite {
    pub file: String,
    pub line: usize,
    pub kind: LeanDeclKind,
    pub name: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CoreTypeViolation {
    pub code: String,
    pub type_name: String,
    pub expected_files: Vec<String>,
    pub actual_files: Vec<String>,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LeanCoreUniquenessReport {
    pub schema: String,
    pub proof_dir: String,
    pub files_scanned: usize,
    pub core_types_checked: usize,
    pub legacy_frozen_checked: usize,
    pub active_core_types_checked: usize,
    pub violations: Vec<CoreTypeViolation>,
}

/// Strip Lean line comments (`-- ...`) and nested block comments (`/- ... -/`), preserving
/// newline positions so reported line numbers remain exact.
pub fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::with_capacity(len);
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_string = false;

    while i < len {
        let b = bytes[i];
        if block_depth > 0 {
            if b == b'/' && i + 1 < len && bytes[i + 1] == b'-' {
                block_depth += 1;
                out.push(' ');
                out.push(' ');
                i += 2;
            } else if b == b'-' && i + 1 < len && bytes[i + 1] == b'/' {
                block_depth -= 1;
                out.push(' ');
                out.push(' ');
                i += 2;
            } else if b == b'\n' {
                out.push('\n');
                i += 1;
            } else {
                out.push(' ');
                i += 1;
            }
            continue;
        }

        if in_string {
            if b == b'\\' && i + 1 < len {
                out.push(' ');
                if bytes[i + 1] == b'\n' {
                    out.push('\n');
                } else {
                    out.push(' ');
                }
                i += 2;
            } else if b == b'"' {
                in_string = false;
                out.push('"');
                i += 1;
            } else if b == b'\n' {
                out.push('\n');
                i += 1;
            } else {
                out.push(' ');
                i += 1;
            }
            continue;
        }

        if b == b'/' && i + 1 < len && bytes[i + 1] == b'-' {
            block_depth = 1;
            out.push(' ');
            out.push(' ');
            i += 2;
        } else if b == b'-' && i + 1 < len && bytes[i + 1] == b'-' {
            while i < len && bytes[i] != b'\n' {
                out.push(' ');
                i += 1;
            }
        } else if b == b'"' {
            in_string = true;
            out.push('"');
            i += 1;
        } else if b.is_ascii() {
            out.push(char::from(b));
            i += 1;
        } else {
            // Preserve valid UTF-8 characters outside comments/strings.
            let ch = src[i..].chars().next().unwrap_or(' ');
            out.push(ch);
            i += ch.len_utf8();
        }
    }

    out
}

fn is_lean_ident_start(ch: char) -> bool {
    ch.is_ascii_alphabetic() || ch == '_'
}

fn is_lean_ident_continue(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_' || ch == '\'' || ch == '.'
}

/// Extract top-level Lean declaration sites (`inductive`, `structure`, `abbrev`, `def`, `class`)
/// from a single `.lean` source file.
pub fn scan_lean_declarations(file_name: &str, src: &str) -> Vec<LeanDeclSite> {
    let cleaned = strip_lean_comments(src);
    let mut sites = Vec::new();

    for (idx, raw_line) in cleaned.lines().enumerate() {
        let trimmed = raw_line.trim_start();
        if trimmed.is_empty() {
            continue;
        }
        // Only inspect top-level (non-indented) declarations or declarations prefixed by
        // Lean attributes/visibility modifiers (`private`, `protected`, `noncomputable`, `@[...]`).
        let mut tokens = trimmed.split_whitespace();
        let mut decl_kind: Option<LeanDeclKind> = None;

        for tok in tokens.by_ref() {
            if tok.starts_with("@[") {
                // Skip simple single-token attributes like `@[simp]`.
                if tok.ends_with(']') {
                    continue;
                }
                break;
            }
            match tok {
                "private" | "protected" | "noncomputable" | "partial" | "unsafe" => continue,
                "inductive" => {
                    decl_kind = Some(LeanDeclKind::Inductive);
                    break;
                }
                "structure" => {
                    decl_kind = Some(LeanDeclKind::Structure);
                    break;
                }
                "abbrev" => {
                    decl_kind = Some(LeanDeclKind::Abbrev);
                    break;
                }
                "def" => {
                    decl_kind = Some(LeanDeclKind::Def);
                    break;
                }
                "class" => {
                    decl_kind = Some(LeanDeclKind::Class);
                    break;
                }
                _ => break,
            }
        }

        let Some(kind) = decl_kind else {
            continue;
        };
        let Some(raw_name) = tokens.next() else {
            continue;
        };
        let ident: String = raw_name
            .chars()
            .take_while(|c| is_lean_ident_continue(*c))
            .collect();
        if ident.is_empty() {
            continue;
        }
        let first_ch = ident.chars().next().unwrap_or('_');
        if !is_lean_ident_start(first_ch) {
            continue;
        }
        // Skip qualified method/lemma definitions like `Layout.frame` or `Cons.set` so only
        // base type/predicate declarations are indexed.
        if ident.contains('.') {
            continue;
        }
        sites.push(LeanDeclSite {
            file: file_name.to_string(),
            line: idx + 1,
            kind,
            name: ident,
        });
    }

    sites
}

/// Run the single-definition-per-core-type check over all `.lean` files in `proof_dir`.
pub fn check_lean_core_uniqueness(
    proof_dir: &Path,
) -> Result<LeanCoreUniquenessReport, String> {
    let entries = fs::read_dir(proof_dir).map_err(|e| {
        format!(
            "E_LEAN_PROOF_DIR_READ: failed reading proof directory {}: {e}",
            proof_dir.display()
        )
    })?;

    let mut lean_paths: Vec<PathBuf> = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| {
            format!(
                "E_LEAN_PROOF_DIR_READ: failed reading entry in {}: {e}",
                proof_dir.display()
            )
        })?;
        let path = entry.path();
        if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("lean") {
            lean_paths.push(path);
        }
    }
    lean_paths.sort();

    if lean_paths.is_empty() {
        return Err(format!(
            "E_LEAN_PROOF_DIR_EMPTY: no .lean files found in {}",
            proof_dir.display()
        ));
    }

    let mut all_decls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut active_type_decls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let active_set: BTreeSet<&str> = ACTIVE_CORE_PROOF_FILES.iter().copied().collect();

    for path in &lean_paths {
        let file_name = path
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| format!("E_LEAN_NON_UTF8_PATH: {}", path.display()))?;
        let src = fs::read_to_string(path).map_err(|e| {
            format!(
                "E_LEAN_SOURCE_READ: failed reading {}: {e}",
                path.display()
            )
        })?;
        let sites = scan_lean_declarations(file_name, &src);
        let is_active = active_set.contains(file_name);
        for site in sites {
            all_decls
                .entry(site.name.clone())
                .or_default()
                .insert(site.file.clone());
            if is_active
                && matches!(
                    site.kind,
                    LeanDeclKind::Inductive | LeanDeclKind::Structure
                )
            {
                active_type_decls
                    .entry(site.name)
                    .or_default()
                    .insert(site.file);
            }
        }
    }

    let mut violations = Vec::new();

    // 1. Check strict single-owner core types.
    for &(type_name, owner_file) in CORE_TYPE_OWNERS {
        let actual: Vec<String> = all_decls
            .get(type_name)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        if actual.is_empty() {
            violations.push(CoreTypeViolation {
                code: "E_LEAN_MISSING_CORE_TYPE".to_string(),
                type_name: type_name.to_string(),
                expected_files: vec![owner_file.to_string()],
                actual_files: actual,
                detail: format!(
                    "canonical core type `{type_name}` missing from authoritative owner `{owner_file}`"
                ),
            });
        } else if actual.len() > 1 || actual.first().map(String::as_str) != Some(owner_file) {
            violations.push(CoreTypeViolation {
                code: "E_LEAN_DUPLICATE_CORE_TYPE".to_string(),
                type_name: type_name.to_string(),
                expected_files: vec![owner_file.to_string()],
                actual_files: actual.clone(),
                detail: format!(
                    "canonical core type `{type_name}` must be defined ONLY in `{owner_file}`, found in [{}]",
                    actual.join(", ")
                ),
            });
        }
    }

    // 2. Check frozen legacy duplicate core types (one-way downward ratchet: zero new files).
    for &(type_name, allowed_files) in LEGACY_FROZEN_CORE_TYPES {
        let allowed_set: BTreeSet<&str> = allowed_files.iter().copied().collect();
        if let Some(found) = all_decls.get(type_name) {
            let unauthorized: Vec<String> = found
                .iter()
                .filter(|f| !allowed_set.contains(f.as_str()))
                .cloned()
                .collect();
            if !unauthorized.is_empty() {
                violations.push(CoreTypeViolation {
                    code: "E_LEAN_DUPLICATE_CORE_TYPE".to_string(),
                    type_name: type_name.to_string(),
                    expected_files: allowed_files.iter().map(|s| (*s).to_string()).collect(),
                    actual_files: found.iter().cloned().collect(),
                    detail: format!(
                        "legacy core type `{type_name}` gained unauthorized new definition(s) in [{}] (frozen set: [{}])",
                        unauthorized.join(", "),
                        allowed_files.join(", ")
                    ),
                });
            }
        }
    }

    // 3. Check zero duplicate inductive/structure types across the active core proof set.
    for (type_name, files) in &active_type_decls {
        if files.len() > 1 {
            let actual: Vec<String> = files.iter().cloned().collect();
            violations.push(CoreTypeViolation {
                code: "E_LEAN_DUPLICATE_CORE_TYPE".to_string(),
                type_name: type_name.clone(),
                expected_files: vec![actual[0].clone()],
                actual_files: actual.clone(),
                detail: format!(
                    "active core proof type `{type_name}` is defined in {} active core modules: [{}]",
                    actual.len(),
                    actual.join(", ")
                ),
            });
        }
    }

    Ok(LeanCoreUniquenessReport {
        schema: "noble-lean-core-uniqueness/v1".to_string(),
        proof_dir: proof_dir.display().to_string(),
        files_scanned: lean_paths.len(),
        core_types_checked: CORE_TYPE_OWNERS.len(),
        legacy_frozen_checked: LEGACY_FROZEN_CORE_TYPES.len(),
        active_core_types_checked: active_type_decls.len(),
        violations,
    })
}

/// CLI entrypoint for `noble-ci-gates lean-core-uniqueness [--proof-dir <DIR>] [--json]`.
pub fn run_lean_core_uniqueness_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut proof_dir_override: Option<PathBuf> = None;
    let mut json_mode = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--proof-dir" => {
                let Some(val) = args.get(i + 1) else {
                    return Err(
                        "E_CLI_UNKNOWN_ARG: `--proof-dir` requires a directory value".to_string(),
                    );
                };
                if val.is_empty() || val.starts_with('-') {
                    return Err(format!(
                        "E_CLI_UNKNOWN_ARG: invalid `--proof-dir` value `{val}`"
                    ));
                }
                proof_dir_override = Some(PathBuf::from(val));
                i += 2;
            }
            "--json" => {
                json_mode = true;
                i += 1;
            }
            other => {
                return Err(format!(
                    "E_CLI_UNKNOWN_ARG: unknown argument `{other}` for `lean-core-uniqueness`"
                ));
            }
        }
    }
    let proof_dir = proof_dir_override.unwrap_or_else(|| repo_root.join(DEFAULT_PROOF_DIR_REL));

    let report = check_lean_core_uniqueness(&proof_dir)?;

    if json_mode {
        let rendered = serde_json::to_string_pretty(&report)
            .map_err(|e| format!("failed serializing JSON report: {e}"))?;
        println!("{rendered}");
    }

    if !report.violations.is_empty() {
        let summary: Vec<String> = report
            .violations
            .iter()
            .map(|v| format!("{}: {}", v.code, v.detail))
            .collect();
        return Err(format!(
            "E_LEAN_DUPLICATE_CORE_TYPE: {} core-type uniqueness violation(s):\n  - {}",
            report.violations.len(),
            summary.join("\n  - ")
        ));
    }

    if !json_mode {
        println!(
            "PASS: lean-core-uniqueness ({} .lean files scanned, {} single-owner core types verified, {} frozen legacy core types enforced, {} active core types unique, 0 violations)",
            report.files_scanned,
            report.core_types_checked,
            report.legacy_frozen_checked,
            report.active_core_types_checked
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{create_private_temp_dir, remove_dir_all_checked};

    fn populate_minimal_valid_proof_dir(dir: &Path) -> Result<(), String> {
        let mut by_file: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        for &(ty, owner) in CORE_TYPE_OWNERS {
            by_file.entry(owner).or_default().push(ty);
        }
        for (file, types) in by_file {
            let mut body = String::new();
            for ty in types {
                body.push_str(&format!("structure {ty} where\n  x : Nat\n\n"));
            }
            fs::write(dir.join(file), body)
                .map_err(|e| format!("failed writing {file}: {e}"))?;
        }
        Ok(())
    }

    #[test]
    fn strip_comments_ignores_commented_declarations() {
        let src = "\
-- structure X86Flags where
/-
  inductive Region where
  /- nested structure BridgeStateRel -/
-/
structure RealType where
  val : Nat
";
        let sites = scan_lean_declarations("Test.lean", src);
        assert_eq!(sites.len(), 1);
        assert_eq!(sites[0].name, "RealType");
        assert_eq!(sites[0].kind, LeanDeclKind::Structure);
        assert_eq!(sites[0].line, 6);
    }

    #[test]
    fn minimal_single_owner_dir_passes() {
        let tmp = create_private_temp_dir("noble-lean-dup-pass").expect("temp dir");
        let res = (|| -> Result<(), String> {
            populate_minimal_valid_proof_dir(&tmp)?;
            let report = check_lean_core_uniqueness(&tmp)?;
            assert!(
                report.violations.is_empty(),
                "expected 0 violations, got {:?}",
                report.violations
            );
            assert_eq!(report.core_types_checked, CORE_TYPE_OWNERS.len());
            Ok(())
        })();
        let _ = remove_dir_all_checked(&tmp);
        res.expect("minimal valid proof dir must pass");
    }

    #[test]
    fn duplicate_single_owner_core_type_fails_closed() {
        let tmp = create_private_temp_dir("noble-lean-dup-neg1").expect("temp dir");
        let res = (|| -> Result<(), String> {
            populate_minimal_valid_proof_dir(&tmp)?;
            fs::write(
                tmp.join("RogueDuplicate.lean"),
                "structure X86Flags where\n  zf : Bool\n",
            )
            .map_err(|e| format!("write rogue: {e}"))?;
            let report = check_lean_core_uniqueness(&tmp)?;
            assert!(
                report.violations.iter().any(|v| {
                    v.code == "E_LEAN_DUPLICATE_CORE_TYPE" && v.type_name == "X86Flags"
                }),
                "expected E_LEAN_DUPLICATE_CORE_TYPE for X86Flags, got {:?}",
                report.violations
            );
            let cli_err = run_lean_core_uniqueness_cli(
                &tmp,
                &[
                    "--proof-dir".to_string(),
                    tmp.to_string_lossy().into_owned(),
                ],
            );
            assert!(cli_err.is_err());
            assert!(
                cli_err.unwrap_err().contains("E_LEAN_DUPLICATE_CORE_TYPE"),
                "CLI must fail closed with E_LEAN_DUPLICATE_CORE_TYPE"
            );
            Ok(())
        })();
        let _ = remove_dir_all_checked(&tmp);
        res.expect("duplicate core type test");
    }

    #[test]
    fn duplicate_frozen_legacy_type_in_new_file_fails_closed() {
        let tmp = create_private_temp_dir("noble-lean-dup-neg2").expect("temp dir");
        let res = (|| -> Result<(), String> {
            populate_minimal_valid_proof_dir(&tmp)?;
            fs::write(
                tmp.join("NewModelWithDupAluOp.lean"),
                "inductive AluOp where\n  | add\n",
            )
            .map_err(|e| format!("write rogue aluop: {e}"))?;
            let report = check_lean_core_uniqueness(&tmp)?;
            assert!(
                report.violations.iter().any(|v| {
                    v.code == "E_LEAN_DUPLICATE_CORE_TYPE" && v.type_name == "AluOp"
                }),
                "expected E_LEAN_DUPLICATE_CORE_TYPE for legacy frozen AluOp, got {:?}",
                report.violations
            );
            Ok(())
        })();
        let _ = remove_dir_all_checked(&tmp);
        res.expect("legacy frozen duplicate test");
    }

    #[test]
    fn duplicate_type_across_active_core_modules_fails_closed() {
        let tmp = create_private_temp_dir("noble-lean-dup-neg3").expect("temp dir");
        let res = (|| -> Result<(), String> {
            populate_minimal_valid_proof_dir(&tmp)?;
            let extra = "\nstructure AccidentalSharedHelper where\n  n : Nat\n";
            let mut bridge_src = fs::read_to_string(tmp.join("NobleRegionBridge.lean"))
                .map_err(|e| format!("read bridge: {e}"))?;
            bridge_src.push_str(extra);
            fs::write(tmp.join("NobleRegionBridge.lean"), bridge_src)
                .map_err(|e| format!("write bridge: {e}"))?;
            let mut flag_src = fs::read_to_string(tmp.join("X86_64FlagSafety.lean"))
                .map_err(|e| format!("read flags: {e}"))?;
            flag_src.push_str(extra);
            fs::write(tmp.join("X86_64FlagSafety.lean"), flag_src)
                .map_err(|e| format!("write flags: {e}"))?;

            let report = check_lean_core_uniqueness(&tmp)?;
            assert!(
                report.violations.iter().any(|v| {
                    v.code == "E_LEAN_DUPLICATE_CORE_TYPE"
                        && v.type_name == "AccidentalSharedHelper"
                }),
                "expected active-core duplicate violation, got {:?}",
                report.violations
            );
            Ok(())
        })();
        let _ = remove_dir_all_checked(&tmp);
        res.expect("active core duplicate test");
    }

    #[test]
    fn cli_rejects_unknown_flags_fail_closed() {
        let tmp = create_private_temp_dir("noble-lean-dup-cli-neg").expect("temp dir");
        let err = run_lean_core_uniqueness_cli(&tmp, &["--unknown-flag".to_string()])
            .expect_err("unknown CLI flag MUST fail closed");
        assert!(
            err.contains("E_CLI_UNKNOWN_ARG"),
            "expected E_CLI_UNKNOWN_ARG, got `{err}`"
        );
        let missing_val = run_lean_core_uniqueness_cli(&tmp, &["--proof-dir".to_string()])
            .expect_err("--proof-dir without value MUST fail closed");
        assert!(
            missing_val.contains("E_CLI_UNKNOWN_ARG"),
            "expected E_CLI_UNKNOWN_ARG on missing --proof-dir value, got `{missing_val}`"
        );
        let _ = remove_dir_all_checked(&tmp);
    }
}
