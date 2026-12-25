#![forbid(unsafe_code)]
//! Gate 23: Ouroboros Self-Hosted Store CI & Monotonic Ratchet Enforcement.
//!
//! Statically and fail-closed audits all five pillars of Noble's Ouroboros
//! Self-Hosted Store architecture using std-only lexers (zero external crate
//! dependencies, zero `unsafe`, zero lint suppressions, zero in-module test blocks):
//!
//! 1. **Lean 4.35 Ouroboros Proof Pillar** (`NobleOuroborosDagFunctor.lean`):
//!    zero bypass tokens (`sorry`, `admit`, `axiom`, `native_decide`,
//!    `bv_decide`, `partial`, `unsafe`, `inductive`, `structure`) and all 6
//!    canonical theorems exported.
//! 2. **Verus Genesis Binding Pillar** (`ouroboros_binding_core.rs` +
//!    `tools/noble-pcc-self/`): module registered in `noble-pcc-elf-core`,
//!    zero proof bypasses/unsafe/allows, all 4 Verus genesis symbols defined,
//!    `canonical_admit_code_bound_genesis` wired in `tools/noble-pcc-self/src/lib.rs`,
//!    and `tools/noble-pcc-self/src/` strictly `< 1,500` prod code lines.
//! 3. **Noble Store Self-Host DAG Pillar** (`ouroboros_store.rs` + production
//!    CLI wiring): module registered in `noble-store-core`, zero `.nsto` wire
//!    magic / `unsafe` / lint suppressions, `OUROBOROS_STORE_TCB_NODE_COUNT >= 10`,
//!    all 5 canonical store types/functions defined, `>= 3` `compile_fail`
//!    doctests, and active production callers in both `tools/noble-iroh-store/src/`
//!    (`ouroboros-bootstrap`) and `crates/noble-tools/src/` (`ouroboros`).
//! 4. **Flake Triple-Kernel Registration Pillar** (`flake.nix`):
//!    `lean-tk-ouroboros-dag-functor` covers `NobleOuroborosDagFunctor` and is
//!    exported in `checks.${system}`.
//! 5. **Lattice DAG Deployment Pillar** (`workflows/noble-ddc-bootstrap.ncl`):
//!    zero hardcoded host paths (`/home/`, `/Users/`, `/tmp/`) and all DDC +
//!    Ouroboros deployment stages wired into the fail-closed gate.

use std::fs;
use std::path::{Path, PathBuf};

pub const LEAN_OUROBOROS_FILE_REL: &str =
    "verification/gpu-lower/proofs/NobleOuroborosDagFunctor.lean";
pub const VERUS_OUROBOROS_FILE_REL: &str =
    "crates/noble-pcc-elf-core/src/ouroboros_binding_core.rs";
pub const VERUS_ELF_CORE_LIB_REL: &str = "crates/noble-pcc-elf-core/src/lib.rs";
pub const PCC_SELF_LIB_REL: &str = "tools/noble-pcc-self/src/lib.rs";
pub const PCC_SELF_SRC_DIR_REL: &str = "tools/noble-pcc-self/src";
pub const PCC_SELF_MAX_PROD_LOC: usize = 1_500;

pub const STORE_OUROBOROS_FILE_REL: &str = "crates/noble-store-core/src/ouroboros_store.rs";
pub const STORE_CORE_LIB_REL: &str = "crates/noble-store-core/src/lib.rs";
pub const IROH_STORE_SRC_DIR_REL: &str = "tools/noble-iroh-store/src";
pub const NOBLE_TOOLS_SRC_DIR_REL: &str = "crates/noble-tools/src";

pub const FLAKE_NIX_REL: &str = "flake.nix";
pub const FLAKE_OUROBOROS_CHECK_ATTR: &str = "lean-tk-ouroboros-dag-functor";
pub const FLAKE_OUROBOROS_LEAN_MODULE: &str = "NobleOuroborosDagFunctor";

pub const WORKFLOW_DDC_BOOTSTRAP_REL: &str = "workflows/noble-ddc-bootstrap.ncl";

pub const OUROBOROS_STORE_TCB_NODES_MIN: usize = 64;
pub const OUROBOROS_COMPILE_FAIL_MIN: usize = 8;

pub const REQUIRED_LEAN_THEOREMS: &[&str] = &[
    "dag_compose_sound",
    "dag_subgraph_hotswap_preserves_root",
    "ouroboros_inductive_soundness",
    "ouroboros_fixed_point_sound",
    "ouroboros_6node_verifier_dag_blake3_hotswap_exact",
    "neg_circular_ouroboros_without_genesis_refuted",
    "ouroboros_18node_store_dag_blake3_hotswap_exact",
    "ouroboros_single_funnel_zero_c_exec_equiv",
    "ouroboros_gen4_multi_isa_chain_sound",
    "ouroboros_self_verified_manifest_fixed_point",
    "neg_ouroboros_bypass_c_prot_exec_refuted",
    "neg_ouroboros_18node_missing_node_refuted",
    "ouroboros_22node_store_dag_blake3_hotswap_exact",
    "ouroboros_zero_script_typed_bundle_sound",
    "ouroboros_gen5_multi_isa_chain_sound",
    "ouroboros_22node_manifest_fixed_point",
    "neg_ouroboros_shell_shim_bypass_refuted",
    "neg_ouroboros_22node_missing_node_refuted",
    "ouroboros_26node_store_dag_blake3_hotswap_exact",
    "ouroboros_verus_nld1_shiftleft_equiv",
    "ouroboros_gen6_multi_isa_chain_sound",
    "ouroboros_26node_manifest_fixed_point",
    "neg_ouroboros_nld1_bad_magic_refuted",
    "neg_ouroboros_26node_missing_node_refuted",
    "ouroboros_30node_store_dag_blake3_hotswap_exact",
    "ouroboros_verus_ndjson_shiftleft_equiv",
    "ouroboros_gen7_multi_isa_chain_sound",
    "ouroboros_30node_manifest_fixed_point",
    "neg_ouroboros_ndjson_dup_key_or_ctrl_refuted",
    "neg_ouroboros_30node_missing_node_refuted",
    "ouroboros_34node_store_dag_blake3_hotswap_exact",
    "ouroboros_verus_seal_precond_shiftleft_equiv",
    "ouroboros_gen8_multi_isa_chain_sound",
    "ouroboros_34node_manifest_fixed_point",
    "neg_ouroboros_seal_wrong_isa_or_oob_sym_refuted",
    "neg_ouroboros_34node_missing_node_refuted",
    "ouroboros_40node_store_dag_blake3_hotswap_exact",
    "ouroboros_verus_ssa_definit_shiftleft_equiv",
    "ouroboros_gen9_multi_isa_chain_sound",
    "ouroboros_40node_manifest_fixed_point",
    "neg_ouroboros_ssa_uninit_or_interleaved_abi_refuted",
    "neg_ouroboros_40node_missing_node_refuted",
    "ouroboros_46node_store_dag_blake3_hotswap_exact",
    "ouroboros_verus_manifest_v2_shiftleft_equiv",
    "ouroboros_gen10_multi_isa_chain_sound",
    "ouroboros_46node_manifest_fixed_point",
    "neg_ouroboros_manifest_bad_ver_or_dup_id_refuted",
    "neg_ouroboros_46node_missing_node_refuted",
    "ouroboros_52node_store_dag_blake3_hotswap_exact",
    "ouroboros_verus_receipt_quorum_shiftleft_equiv",
    "ouroboros_gen11_multi_isa_chain_sound",
    "ouroboros_52node_manifest_fixed_point",
    "neg_ouroboros_receipt_bad_stack_or_quorum_refuted",
    "neg_ouroboros_52node_missing_node_refuted",
    "ouroboros_58node_store_dag_blake3_hotswap_exact",
    "ouroboros_verus_base_stage_shiftleft_equiv",
    "ouroboros_gen12_multi_isa_chain_sound",
    "ouroboros_58node_manifest_fixed_point",
    "neg_ouroboros_base_stage_writable_or_raw_path_refuted",
    "neg_ouroboros_58node_missing_node_refuted",
    "ouroboros_64node_store_dag_blake3_hotswap_exact",
    "ouroboros_verus_sandbox_policy_shiftleft_equiv",
    "ouroboros_gen13_multi_isa_chain_sound",
    "ouroboros_64node_manifest_fixed_point",
    "neg_ouroboros_sandbox_isolation_or_mount_overlap_refuted",
    "neg_ouroboros_64node_missing_node_refuted",
    "ouroboros_parametric_any_dag_hotswap_preserves_root",
    "ouroboros_parametric_kgen_chain_monotone_sound",
    "ouroboros_parametric_manifest_coverage_complete",
    "neg_ouroboros_parametric_generation_rollback_refuted",
    "ouroboros_world_dependency_cut_invariant",
    "neg_ouroboros_world_required_dep_removed_refuted",
    "ouroboros_reflective_store_extraction_preserves_root",
    "neg_ouroboros_reflective_extraction_spec_drift_refuted",
];

pub const REQUIRED_VERUS_FUNCTIONS: &[&str] = &[
    "verify_genesis_delta_code_binding",
    "verify_ouroboros_step_refinement",
    "verify_ouroboros_four_way_fixedpoint",
    "verify_ouroboros_dag_chain_composition",
    "verify_ouroboros_multi_isa_parity",
    "verify_ouroboros_manifest_merkle_root",
];

pub const REQUIRED_VERUS_TYPES: &[&str] = &[
    "GenesisCodeBoundWitness",
    "OuroborosDagChainWitness",
    "OuroborosMultiIsaWitness",
    "OuroborosManifestRootWitness",
];

pub const REQUIRED_PCC_SELF_SYMBOL: &str = "canonical_admit_code_bound_genesis";

pub const REQUIRED_STORE_TYPES: &[&str] = &[
    "GenesisAnchor",
    "OuroborosStoreNode",
    "OuroborosDagSnapshot",
    "OuroborosFixedPointReceipt",
];

pub const REQUIRED_STORE_FUNCTIONS: &[&str] = &["hotswap_node_zero_reproof"];

pub const REQUIRED_WORKFLOW_DDC_STAGES: &[&str] = &[
    "ddc-stage0-clang-gcc",
    "facade-loc-and-baremetal",
    "four-way-ddc-zen5-parity",
    "verify-abi-minimal-bridge",
];

pub const REQUIRED_WORKFLOW_OUROBOROS_STAGES: &[&str] = &[
    "ouroboros-verus-genesis",
    "ouroboros-lean-functor",
    "ouroboros-store-deploy",
];

const FORBIDDEN_LEAN_KEYWORDS: &[&str] = &[
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "bv_decide",
    "partial",
    "unsafe",
    "inductive",
    "structure",
];

const FORBIDDEN_VERUS_WORDS: &[&str] = &["assume", "admit", "external_body", "unsafe"];

const FORBIDDEN_HOST_PATHS: &[&str] = &["/home/", "/Users/", "/tmp/"];

const FORBIDDEN_ALLOW_OUTER: &str = concat!("#[", "allow");
const FORBIDDEN_ALLOW_INNER: &str = concat!("#![", "allow");

const FORBIDDEN_NSTO_WIRE_PATTERNS: &[&str] = &[
    concat!("b\"", "NS", "TO\""),
    concat!("b\"", "ns", "to\""),
    concat!("\"NS", "TO\""),
    concat!("\".", "nsto\""),
    concat!("NS", "TO_MAGIC"),
    "[0x4e, 0x53, 0x54, 0x4f]",
    "[0x4E, 0x53, 0x54, 0x4F]",
    "[b'N', b'S', b'T', b'O']",
    concat!("parse_and_verify_", "nsto"),
    concat!("build_", "nsto_bytes"),
    concat!("Ns", "toArtifact"),
];

/// Summary emitted when all 5 Ouroboros self-hosted store pillars pass Gate 23.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OuroborosGateSummary {
    pub lean_theorems_checked: usize,
    pub verus_symbols_checked: usize,
    pub store_nodes_count: usize,
    pub compile_fail_proofs_found: usize,
    pub workflow_stages_checked: usize,
}

/// Parses `OUROBOROS_STORE_TCB_NODE_COUNT` from `crates/noble-store-core/src/ouroboros_store.rs`
/// so `docs/ratchet-ledger.json` can monotonically ratchet `ouroboros_store_tcb_nodes_min >= 10`.
///
/// Returns `0` (fail-closed) if the file is missing, unreadable, or the constant is not a valid
/// decimal integer literal.
pub fn count_ouroboros_store_nodes(root: &Path) -> usize {
    let path = root.join(STORE_OUROBOROS_FILE_REL);
    let Ok(src) = fs::read_to_string(&path) else {
        return 0;
    };
    parse_ouroboros_store_node_count(&src).unwrap_or(0)
}

/// Statically and fail-closed audits all 5 Ouroboros pillars from repository files.
pub fn check_ouroboros_ratchet(root: &Path) -> Result<OuroborosGateSummary, Vec<String>> {
    let mut violations = Vec::new();

    let lean_theorems_checked = audit_lean_ouroboros_pillar(root, &mut violations);
    let verus_symbols_checked = audit_verus_genesis_pillar(root, &mut violations);
    let (store_nodes_count, compile_fail_proofs_found) =
        audit_store_self_host_pillar(root, &mut violations);
    audit_flake_ouroboros_pillar(root, &mut violations);
    let workflow_stages_checked = audit_workflow_dag_pillar(root, &mut violations);

    if violations.is_empty() {
        Ok(OuroborosGateSummary {
            lean_theorems_checked,
            verus_symbols_checked,
            store_nodes_count,
            compile_fail_proofs_found,
            workflow_stages_checked,
        })
    } else {
        Err(violations)
    }
}

/// Gate 23 adapter matching `xtask/src/hygiene.rs`'s `fn(&Path) -> Result<String, String>`
/// signature.
pub fn gate23_ouroboros_self_host_ratchet(root: &Path) -> Result<String, String> {
    match check_ouroboros_ratchet(root) {
        Ok(summary) => Ok(format!(
            "23/23 Ouroboros self-hosted store ratchet clean (lean_theorems={}, verus_symbols={}, store_nodes={} >= {}, compile_fail_proofs={} >= {}, workflow_stages={})",
            summary.lean_theorems_checked,
            summary.verus_symbols_checked,
            summary.store_nodes_count,
            OUROBOROS_STORE_TCB_NODES_MIN,
            summary.compile_fail_proofs_found,
            OUROBOROS_COMPILE_FAIL_MIN,
            summary.workflow_stages_checked
        )),
        Err(violations) => {
            for v in &violations {
                eprintln!("{v}");
            }
            Err(format!(
                "Ouroboros self-hosted store ratchet failed ({} violation(s))",
                violations.len()
            ))
        }
    }
}

// ============================================================================
// Pillar 1: Lean 4.35 Ouroboros Proof Pillar
// ============================================================================

fn audit_lean_ouroboros_pillar(root: &Path, violations: &mut Vec<String>) -> usize {
    let path = root.join(LEAN_OUROBOROS_FILE_REL);
    let src = match fs::read_to_string(&path) {
        Ok(text) => text,
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_LEAN_MISSING: failed reading `{LEAN_OUROBOROS_FILE_REL}`: {e}"
            ));
            return 0;
        }
    };

    let code = strip_lean_comments_and_strings(&src);

    for &kw in FORBIDDEN_LEAN_KEYWORDS {
        if contains_lean_word(&code, kw) {
            violations.push(format!(
                "E_OUROBOROS_LEAN_BYPASS: `{LEAN_OUROBOROS_FILE_REL}` contains forbidden Lean token `{kw}`"
            ));
        }
    }

    let mut checked = 0usize;
    for &thm in REQUIRED_LEAN_THEOREMS {
        if has_lean_theorem_decl(&code, thm) {
            checked += 1;
        } else {
            violations.push(format!(
                "E_OUROBOROS_LEAN_THEOREM_MISSING: `{LEAN_OUROBOROS_FILE_REL}` missing required theorem `{thm}`"
            ));
        }
    }
    checked
}

// ============================================================================
// Pillar 2: Verus Genesis Binding Pillar
// ============================================================================

fn audit_verus_genesis_pillar(root: &Path, violations: &mut Vec<String>) -> usize {
    let mut symbols_checked = 0usize;

    // 2a. Verify `ouroboros_binding_core.rs` exists, has zero bypass/unsafe/allow, and defines symbols.
    let verus_path = root.join(VERUS_OUROBOROS_FILE_REL);
    match fs::read_to_string(&verus_path) {
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_VERUS_MISSING: failed reading `{VERUS_OUROBOROS_FILE_REL}`: {e}"
            ));
        }
        Ok(src) => {
            let code_no_strings = strip_rust_comments(&src, true);

            for &word in FORBIDDEN_VERUS_WORDS {
                if contains_ident_word(&code_no_strings, word) {
                    violations.push(format!(
                        "E_OUROBOROS_VERUS_FORBIDDEN: `{VERUS_OUROBOROS_FILE_REL}` contains forbidden token `{word}`"
                    ));
                }
            }
            if contains_allow_attr(&code_no_strings) {
                violations.push(format!(
                    "E_OUROBOROS_VERUS_ALLOW: `{VERUS_OUROBOROS_FILE_REL}` contains forbidden lint suppression attribute"
                ));
            }

            for &fn_name in REQUIRED_VERUS_FUNCTIONS {
                if has_rust_item_decl(&code_no_strings, "fn", fn_name) {
                    symbols_checked += 1;
                } else {
                    violations.push(format!(
                        "E_OUROBOROS_VERUS_SYMBOL_MISSING: `{VERUS_OUROBOROS_FILE_REL}` missing required function `{fn_name}`"
                    ));
                }
            }
            for &ty_name in REQUIRED_VERUS_TYPES {
                if has_rust_item_decl(&code_no_strings, "struct", ty_name)
                    || has_rust_item_decl(&code_no_strings, "enum", ty_name)
                {
                    symbols_checked += 1;
                } else {
                    violations.push(format!(
                        "E_OUROBOROS_VERUS_SYMBOL_MISSING: `{VERUS_OUROBOROS_FILE_REL}` missing required type `{ty_name}`"
                    ));
                }
            }
        }
    }

    // 2b. Verify module registration in `crates/noble-pcc-elf-core/src/lib.rs`.
    let elf_lib_path = root.join(VERUS_ELF_CORE_LIB_REL);
    match fs::read_to_string(&elf_lib_path) {
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_VERUS_LIB_IO: failed reading `{VERUS_ELF_CORE_LIB_REL}`: {e}"
            ));
        }
        Ok(lib_src) => {
            let lib_code = strip_rust_comments(&lib_src, true);
            if !has_rust_mod_decl(&lib_code, "ouroboros_binding_core") {
                violations.push(format!(
                    "E_OUROBOROS_VERUS_UNREGISTERED: `{VERUS_ELF_CORE_LIB_REL}` does not register `pub mod ouroboros_binding_core;`"
                ));
            }
        }
    }

    // 2c. Verify `tools/noble-pcc-self/src/lib.rs` wires `canonical_admit_code_bound_genesis`.
    let pcc_self_lib_path = root.join(PCC_SELF_LIB_REL);
    match fs::read_to_string(&pcc_self_lib_path) {
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_GENESIS_LIB_IO: failed reading `{PCC_SELF_LIB_REL}`: {e}"
            ));
        }
        Ok(lib_src) => {
            let lib_code = strip_rust_comments(&lib_src, true);
            if contains_ident_word(&lib_code, REQUIRED_PCC_SELF_SYMBOL) {
                symbols_checked += 1;
            } else {
                violations.push(format!(
                    "E_OUROBOROS_GENESIS_UNWIRED: `{PCC_SELF_LIB_REL}` does not wire `{REQUIRED_PCC_SELF_SYMBOL}`"
                ));
            }
        }
    }

    // 2d. Enforce `tools/noble-pcc-self/src/` < 1,500 prod code lines.
    let pcc_self_src = root.join(PCC_SELF_SRC_DIR_REL);
    match count_dir_prod_loc(&pcc_self_src) {
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_GENESIS_LOC_IO: failed counting prod LOC under `{PCC_SELF_SRC_DIR_REL}`: {e}"
            ));
        }
        Ok(loc) => {
            if loc >= PCC_SELF_MAX_PROD_LOC {
                violations.push(format!(
                    "E_OUROBOROS_GENESIS_LOC_EXCEEDED: `{PCC_SELF_SRC_DIR_REL}` prod LOC {loc} >= ceiling {PCC_SELF_MAX_PROD_LOC}"
                ));
            }
        }
    }

    symbols_checked
}

// ============================================================================
// Pillar 3: Noble Store Self-Host DAG Pillar
// ============================================================================

fn audit_store_self_host_pillar(root: &Path, violations: &mut Vec<String>) -> (usize, usize) {
    let mut store_nodes_count = 0usize;
    let mut compile_fail_proofs_found = 0usize;

    // 3a. Audit `crates/noble-store-core/src/ouroboros_store.rs`.
    let store_path = root.join(STORE_OUROBOROS_FILE_REL);
    match fs::read_to_string(&store_path) {
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_STORE_MISSING: failed reading `{STORE_OUROBOROS_FILE_REL}`: {e}"
            ));
        }
        Ok(src) => {
            let code_keep_strings = strip_rust_comments(&src, false);
            let code_no_strings = strip_rust_comments(&src, true);

            for &pat in FORBIDDEN_NSTO_WIRE_PATTERNS {
                if code_keep_strings.contains(pat) {
                    violations.push(format!(
                        "E_OUROBOROS_STORE_SECONDARY_MAGIC: `{STORE_OUROBOROS_FILE_REL}` contains forbidden secondary-container wire magic `{pat}`"
                    ));
                }
            }
            if contains_ident_word(&code_no_strings, "unsafe") {
                violations.push(format!(
                    "E_OUROBOROS_STORE_UNSAFE: `{STORE_OUROBOROS_FILE_REL}` contains forbidden `unsafe` token"
                ));
            }
            if contains_allow_attr(&code_no_strings) {
                violations.push(format!(
                    "E_OUROBOROS_STORE_ALLOW: `{STORE_OUROBOROS_FILE_REL}` contains forbidden lint suppression attribute"
                ));
            }

            match parse_ouroboros_store_node_count(&src) {
                None => {
                    violations.push(format!(
                        "E_OUROBOROS_STORE_NODE_COUNT_MISSING: `{STORE_OUROBOROS_FILE_REL}` missing integer constant `OUROBOROS_STORE_TCB_NODE_COUNT`"
                    ));
                }
                Some(count) => {
                    store_nodes_count = count;
                    if count < OUROBOROS_STORE_TCB_NODES_MIN {
                        violations.push(format!(
                            "E_OUROBOROS_STORE_NODE_COUNT_LOW: `OUROBOROS_STORE_TCB_NODE_COUNT` = {count} < required minimum {OUROBOROS_STORE_TCB_NODES_MIN}"
                        ));
                    }
                }
            }

            for &ty_name in REQUIRED_STORE_TYPES {
                if !has_rust_item_decl(&code_no_strings, "struct", ty_name)
                    && !has_rust_item_decl(&code_no_strings, "enum", ty_name)
                {
                    violations.push(format!(
                        "E_OUROBOROS_STORE_SYMBOL_MISSING: `{STORE_OUROBOROS_FILE_REL}` missing required type `{ty_name}`"
                    ));
                }
            }
            for &fn_name in REQUIRED_STORE_FUNCTIONS {
                if !has_rust_item_decl(&code_no_strings, "fn", fn_name) {
                    violations.push(format!(
                        "E_OUROBOROS_STORE_SYMBOL_MISSING: `{STORE_OUROBOROS_FILE_REL}` missing required function `{fn_name}`"
                    ));
                }
            }

            compile_fail_proofs_found = count_compile_fail_doctests(&src);
            if compile_fail_proofs_found < OUROBOROS_COMPILE_FAIL_MIN {
                violations.push(format!(
                    "E_OUROBOROS_STORE_COMPILE_FAIL_LOW: `{STORE_OUROBOROS_FILE_REL}` has {compile_fail_proofs_found} compile_fail doctest(s) (< required minimum {OUROBOROS_COMPILE_FAIL_MIN})"
                ));
            }
        }
    }

    // 3b. Verify registration in `crates/noble-store-core/src/lib.rs`.
    let store_lib_path = root.join(STORE_CORE_LIB_REL);
    match fs::read_to_string(&store_lib_path) {
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_STORE_LIB_IO: failed reading `{STORE_CORE_LIB_REL}`: {e}"
            ));
        }
        Ok(lib_src) => {
            let lib_code = strip_rust_comments(&lib_src, true);
            if !has_rust_mod_decl(&lib_code, "ouroboros_store") {
                violations.push(format!(
                    "E_OUROBOROS_STORE_UNREGISTERED: `{STORE_CORE_LIB_REL}` does not register `pub mod ouroboros_store;`"
                ));
            }
        }
    }

    // 3c. Verify active production caller + `ouroboros-bootstrap` subcommand in `tools/noble-iroh-store/src/`.
    audit_prod_caller_dir(
        root,
        IROH_STORE_SRC_DIR_REL,
        "ouroboros-bootstrap",
        true,
        violations,
    );

    // 3d. Verify active production caller + `ouroboros` subcommand in `crates/noble-tools/src/`.
    audit_prod_caller_dir(
        root,
        NOBLE_TOOLS_SRC_DIR_REL,
        "ouroboros",
        false,
        violations,
    );

    (store_nodes_count, compile_fail_proofs_found)
}

fn audit_prod_caller_dir(
    root: &Path,
    rel_dir: &str,
    required_subcommand: &str,
    skip_bare_lib_reexport: bool,
    violations: &mut Vec<String>,
) {
    let dir = root.join(rel_dir);
    let mut files = Vec::new();
    if let Err(e) = collect_rs_files(&dir, &mut files) {
        violations.push(format!(
            "E_OUROBOROS_CALLER_IO: failed walking `{rel_dir}`: {e}"
        ));
        return;
    }

    let quoted_subcmd = format!("\"{required_subcommand}\"");
    let mut saw_subcmd = false;
    let mut saw_store_wiring = false;

    for file in &files {
        let Ok(src) = fs::read_to_string(file) else {
            continue;
        };
        let code_keep_strings = strip_rust_comments(&src, false);
        let code_no_strings = strip_rust_comments(&src, true);

        if code_keep_strings.contains(&quoted_subcmd) {
            saw_subcmd = true;
        }

        let is_crate_lib = file
            .strip_prefix(&dir)
            .ok()
            .and_then(|p| p.to_str())
            == Some("lib.rs");
        if skip_bare_lib_reexport && is_crate_lib {
            continue;
        }

        if contains_ident_word(&code_no_strings, "ouroboros_store")
            || contains_ident_word(&code_no_strings, "OuroborosDagSnapshot")
            || contains_ident_word(&code_no_strings, "GenesisAnchor")
            || contains_ident_word(&code_no_strings, "OuroborosFixedPointReceipt")
            || code_keep_strings.contains("\"ouroboros-bootstrap\"")
        {
            saw_store_wiring = true;
        }
    }

    if !saw_subcmd {
        violations.push(format!(
            "E_OUROBOROS_CLI_MISSING: `{rel_dir}` missing required production CLI subcommand `{required_subcommand}`"
        ));
    }
    if !saw_store_wiring {
        violations.push(format!(
            "E_OUROBOROS_CALLER_UNWIRED: `{rel_dir}` has no active production wiring to `ouroboros_store`"
        ));
    }
}

// ============================================================================
// Pillar 4: Flake Triple-Kernel Registration Pillar
// ============================================================================

fn audit_flake_ouroboros_pillar(root: &Path, violations: &mut Vec<String>) {
    let flake_path = root.join(FLAKE_NIX_REL);
    let src = match fs::read_to_string(&flake_path) {
        Ok(text) => text,
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_FLAKE_IO: failed reading `{FLAKE_NIX_REL}`: {e}"
            ));
            return;
        }
    };

    let cleaned = strip_hash_line_comments(&src);

    match extract_nix_attr_brace_block(&cleaned, FLAKE_OUROBOROS_CHECK_ATTR) {
        None => {
            violations.push(format!(
                "E_OUROBOROS_FLAKE_CHECK_MISSING: `{FLAKE_OUROBOROS_CHECK_ATTR} = mkLeanTripleKernelCheck {{ ... }}` missing from `{FLAKE_NIX_REL}`"
            ));
        }
        Some(block) => {
            let needle = format!("name = \"{FLAKE_OUROBOROS_LEAN_MODULE}\";");
            if !block.contains(&needle) {
                violations.push(format!(
                    "E_OUROBOROS_FLAKE_MODULE_MISSING: `{FLAKE_OUROBOROS_CHECK_ATTR}` in `{FLAKE_NIX_REL}` does not cover `{FLAKE_OUROBOROS_LEAN_MODULE}`"
                ));
            }
        }
    }

    match extract_flake_checks_body(&cleaned) {
        None => {
            violations.push(format!(
                "E_OUROBOROS_FLAKE_CHECKS_MISSING: could not locate `checks.${{system}}` block in `{FLAKE_NIX_REL}`"
            ));
        }
        Some(checks_body) => {
            if !contains_nix_attr_word(checks_body, FLAKE_OUROBOROS_CHECK_ATTR) {
                violations.push(format!(
                    "E_OUROBOROS_FLAKE_EXPORT_MISSING: `{FLAKE_OUROBOROS_CHECK_ATTR}` is not exported in `checks.${{system}}` in `{FLAKE_NIX_REL}`"
                ));
            }
        }
    }
}

// ============================================================================
// Pillar 5: Lattice DAG Deployment Pillar
// ============================================================================

fn audit_workflow_dag_pillar(root: &Path, violations: &mut Vec<String>) -> usize {
    let wf_path = root.join(WORKFLOW_DDC_BOOTSTRAP_REL);
    let src = match fs::read_to_string(&wf_path) {
        Ok(text) => text,
        Err(e) => {
            violations.push(format!(
                "E_OUROBOROS_WORKFLOW_IO: failed reading `{WORKFLOW_DDC_BOOTSTRAP_REL}`: {e}"
            ));
            return 0;
        }
    };

    for &forbidden_path in FORBIDDEN_HOST_PATHS {
        if src.contains(forbidden_path) {
            violations.push(format!(
                "E_OUROBOROS_WORKFLOW_HOST_PATH: `{WORKFLOW_DDC_BOOTSTRAP_REL}` contains forbidden hardcoded host path `{forbidden_path}`"
            ));
        }
    }

    let code = strip_hash_line_comments(&src);
    let mut stages_checked = 0usize;

    for &stage in REQUIRED_WORKFLOW_DDC_STAGES {
        let quoted = format!("\"{stage}\"");
        if code.contains(&quoted) {
            stages_checked += 1;
        } else {
            violations.push(format!(
                "E_OUROBOROS_WORKFLOW_STAGE_MISSING: `{WORKFLOW_DDC_BOOTSTRAP_REL}` missing preserved DDC stage `{stage}`"
            ));
        }
    }

    for &stage in REQUIRED_WORKFLOW_OUROBOROS_STAGES {
        let quoted = format!("\"{stage}\"");
        if code.contains(&quoted) {
            stages_checked += 1;
        } else {
            violations.push(format!(
                "E_OUROBOROS_WORKFLOW_STAGE_MISSING: `{WORKFLOW_DDC_BOOTSTRAP_REL}` missing required Ouroboros stage `{stage}`"
            ));
        }
    }

    if !code.contains("merge_node") || !code.contains("condition_node") {
        violations.push(format!(
            "E_OUROBOROS_WORKFLOW_GATE_MISSING: `{WORKFLOW_DDC_BOOTSTRAP_REL}` must wire native Lattice `merge_node` + `condition_node` fail-closed gate"
        ));
    }

    stages_checked
}

// ============================================================================
// Pure Lexing & Parsing Helpers (std-only)
// ============================================================================

fn is_ascii_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

fn is_lean_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

fn contains_ident_word(haystack: &str, word: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = haystack[from..].find(word) {
        let idx = from + rel;
        let end = idx + word.len();
        let prev_ok = idx == 0 || !is_ascii_ident_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_ascii_ident_byte(bytes[end]);
        if prev_ok && next_ok {
            return true;
        }
        from = idx + 1;
    }
    false
}

fn contains_lean_word(haystack: &str, word: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = haystack[from..].find(word) {
        let idx = from + rel;
        let end = idx + word.len();
        let prev_ok = idx == 0 || !is_lean_ident_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_lean_ident_byte(bytes[end]);
        if prev_ok && next_ok {
            return true;
        }
        from = idx + 1;
    }
    false
}

fn contains_allow_attr(code: &str) -> bool {
    code.contains(FORBIDDEN_ALLOW_OUTER) || code.contains(FORBIDDEN_ALLOW_INNER)
}

/// Strip Lean `-- ...` line comments, nested `/- ... -/` block comments, and `"..."` string
/// literals while preserving newlines.
fn strip_lean_comments_and_strings(src: &str) -> String {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;

    while i < n {
        let ch = chars[i];
        // Line comment `-- ...`.
        if ch == '-' && i + 1 < n && chars[i + 1] == '-' {
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment `/- ... -/`.
        if ch == '/' && i + 1 < n && chars[i + 1] == '-' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '-' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '-' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if chars[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        // String literal `"..."`.
        if ch == '"' {
            out.push(' ');
            i += 1;
            while i < n {
                let c = chars[i];
                if c == '\\' {
                    i += 2;
                    continue;
                }
                if c == '\n' {
                    out.push('\n');
                }
                i += 1;
                if c == '"' {
                    break;
                }
            }
            out.push(' ');
            continue;
        }
        out.push(ch);
        i += 1;
    }
    out
}

/// Verify that comment-stripped Lean code declares a non-private `theorem <name>` or `lemma <name>`.
fn has_lean_theorem_decl(code: &str, name: &str) -> bool {
    let bytes = code.as_bytes();
    for kw in ["theorem", "lemma"] {
        let mut from = 0usize;
        while let Some(rel) = code[from..].find(kw) {
            let idx = from + rel;
            let after_kw = idx + kw.len();
            let prev_ok = idx == 0 || !is_lean_ident_byte(bytes[idx - 1]);
            if prev_ok && after_kw < bytes.len() && bytes[after_kw].is_ascii_whitespace() {
                // Reject `private theorem <name>` so exported API theorems stay public.
                let prefix_trimmed = code[..idx].trim_end();
                let is_private = prefix_trimmed.ends_with("private")
                    && (prefix_trimmed.len() == "private".len()
                        || !is_lean_ident_byte(
                            prefix_trimmed.as_bytes()[prefix_trimmed.len() - "private".len() - 1],
                        ));
                if !is_private {
                    let rest = code[after_kw..].trim_start();
                    if let Some(after_name) = rest.strip_prefix(name) {
                        let boundary_ok = after_name.is_empty()
                            || !is_lean_ident_byte(after_name.as_bytes()[0]);
                        if boundary_ok {
                            return true;
                        }
                    }
                }
            }
            from = idx + 1;
        }
    }
    false
}

/// Strip Rust `//` and nested `/* ... */` comments; when `mask_strings` is true, also replace
/// string/raw-string/char literal contents with spaces while preserving newlines.
fn strip_rust_comments(src: &str, mask_strings: bool) -> String {
    let chars: Vec<char> = src.chars().collect();
    let n = chars.len();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;

    while i < n {
        let ch = chars[i];
        // Line comment.
        if ch == '/' && i + 1 < n && chars[i + 1] == '/' {
            while i < n && chars[i] != '\n' {
                i += 1;
            }
            continue;
        }
        // Nested block comment.
        if ch == '/' && i + 1 < n && chars[i + 1] == '*' {
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if chars[i] == '/' && i + 1 < n && chars[i + 1] == '*' {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && i + 1 < n && chars[i + 1] == '/' {
                    depth -= 1;
                    i += 2;
                } else {
                    if chars[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
            continue;
        }
        // Raw string literal: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`.
        let is_raw_start = (ch == 'r'
            || ((ch == 'b' || ch == 'c') && i + 1 < n && chars[i + 1] == 'r'))
            && (i == 0 || !(chars[i - 1].is_ascii_alphanumeric() || chars[i - 1] == '_'));
        if is_raw_start {
            let mut j = i + if ch == 'r' { 1 } else { 2 };
            let mut hashes = 0usize;
            while j < n && chars[j] == '#' {
                hashes += 1;
                j += 1;
            }
            if j < n && chars[j] == '"' {
                if !mask_strings {
                    for c in &chars[i..=j] {
                        out.push(*c);
                    }
                } else {
                    out.push(' ');
                }
                j += 1;
                while j < n {
                    let c = chars[j];
                    if !mask_strings {
                        out.push(c);
                    } else if c == '\n' {
                        out.push('\n');
                    }
                    if c == '"' {
                        let mut matched = 0usize;
                        while matched < hashes
                            && j + 1 + matched < n
                            && chars[j + 1 + matched] == '#'
                        {
                            matched += 1;
                        }
                        if matched == hashes {
                            if !mask_strings {
                                for k in 1..=matched {
                                    out.push(chars[j + k]);
                                }
                            } else {
                                out.push(' ');
                            }
                            j += matched + 1;
                            break;
                        }
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
        }
        // Byte/C string literal prefix `b"..."` / `c"..."`.
        if (ch == 'b' || ch == 'c')
            && i + 1 < n
            && chars[i + 1] == '"'
            && (i == 0 || !(chars[i - 1].is_ascii_alphanumeric() || chars[i - 1] == '_'))
        {
            if !mask_strings {
                out.push(ch);
                out.push('"');
            } else {
                out.push(' ');
            }
            i += 2;
            while i < n {
                let c = chars[i];
                if c == '\\' {
                    if !mask_strings {
                        out.push(c);
                        if i + 1 < n {
                            out.push(chars[i + 1]);
                        }
                    }
                    i += if i + 1 < n { 2 } else { 1 };
                    continue;
                }
                if !mask_strings {
                    out.push(c);
                } else if c == '\n' {
                    out.push('\n');
                }
                i += 1;
                if c == '"' {
                    break;
                }
            }
            if mask_strings {
                out.push(' ');
            }
            continue;
        }
        // Normal string literal `"..."`.
        if ch == '"' {
            if !mask_strings {
                out.push(ch);
            } else {
                out.push(' ');
            }
            i += 1;
            while i < n {
                let c = chars[i];
                if c == '\\' {
                    if !mask_strings {
                        out.push(c);
                        if i + 1 < n {
                            out.push(chars[i + 1]);
                        }
                    }
                    i += if i + 1 < n { 2 } else { 1 };
                    continue;
                }
                if !mask_strings {
                    out.push(c);
                } else if c == '\n' {
                    out.push('\n');
                }
                i += 1;
                if c == '"' {
                    break;
                }
            }
            if mask_strings {
                out.push(' ');
            }
            continue;
        }
        // Character literal (do not consume lifetimes like `'static`).
        if ch == '\'' {
            if i + 2 < n && chars[i + 1] == '\\' {
                let mut j = i + 2;
                let mut steps = 0usize;
                while j < n && chars[j] != '\n' && chars[j] != '\'' && steps < 10 {
                    j += 1;
                    steps += 1;
                }
                if j < n && chars[j] == '\'' {
                    if !mask_strings {
                        for c in &chars[i..=j] {
                            out.push(*c);
                        }
                    } else {
                        out.push(' ');
                    }
                    i = j + 1;
                    continue;
                }
            } else if i + 2 < n
                && chars[i + 1] != '\n'
                && chars[i + 1] != '\''
                && chars[i + 2] == '\''
            {
                if !mask_strings {
                    out.push(chars[i]);
                    out.push(chars[i + 1]);
                    out.push(chars[i + 2]);
                } else {
                    out.push(' ');
                }
                i += 3;
                continue;
            }
        }

        out.push(ch);
        i += 1;
    }

    out
}

/// Checks whether comment-stripped Rust code declares `<keyword> <name>` (e.g. `fn foo`,
/// `struct Bar`, `enum Baz`).
fn has_rust_item_decl(code: &str, keyword: &str, name: &str) -> bool {
    let bytes = code.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = code[from..].find(keyword) {
        let idx = from + rel;
        let after_kw = idx + keyword.len();
        let prev_ok = idx == 0 || !is_ascii_ident_byte(bytes[idx - 1]);
        if prev_ok && after_kw < bytes.len() && bytes[after_kw].is_ascii_whitespace() {
            let rest = code[after_kw..].trim_start();
            if let Some(after_name) = rest.strip_prefix(name) {
                let next_ok =
                    after_name.is_empty() || !is_ascii_ident_byte(after_name.as_bytes()[0]);
                if next_ok {
                    return true;
                }
            }
        }
        from = idx + 1;
    }
    false
}

/// Checks whether comment-stripped Rust `lib.rs` registers `mod <mod_name>;`.
fn has_rust_mod_decl(code: &str, mod_name: &str) -> bool {
    let bytes = code.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = code[from..].find("mod") {
        let idx = from + rel;
        let after_kw = idx + "mod".len();
        let prev_ok = idx == 0 || !is_ascii_ident_byte(bytes[idx - 1]);
        if prev_ok && after_kw < bytes.len() && bytes[after_kw].is_ascii_whitespace() {
            let rest = code[after_kw..].trim_start();
            if let Some(after_name) = rest.strip_prefix(mod_name) {
                if after_name.trim_start().starts_with(';') {
                    return true;
                }
            }
        }
        from = idx + 1;
    }
    false
}

/// Parses `const OUROBOROS_STORE_TCB_NODE_COUNT: usize = <N>;` from Rust source.
fn parse_ouroboros_store_node_count(src: &str) -> Option<usize> {
    let code = strip_rust_comments(src, true);
    let bytes = code.as_bytes();
    let mut from = 0usize;
    let ident = "OUROBOROS_STORE_TCB_NODE_COUNT";

    while let Some(rel) = code[from..].find(ident) {
        let idx = from + rel;
        let end = idx + ident.len();
        let prev_ok = idx == 0 || !is_ascii_ident_byte(bytes[idx - 1]);
        let next_ok = end == bytes.len() || !is_ascii_ident_byte(bytes[end]);
        if prev_ok && next_ok {
            let before = code[..idx].trim_end();
            let preceded_by_const = before.ends_with("const")
                && (before.len() == "const".len()
                    || !is_ascii_ident_byte(before.as_bytes()[before.len() - "const".len() - 1]));
            if preceded_by_const {
                let after = &code[end..];
                let eq_pos = after.find('=')?;
                let rhs = after[eq_pos + 1..].trim_start();
                let mut digits = String::new();
                for ch in rhs.chars() {
                    if ch.is_ascii_digit() {
                        digits.push(ch);
                    } else if ch == '_' && !digits.is_empty() {
                        continue;
                    } else {
                        break;
                    }
                }
                if !digits.is_empty() {
                    return digits.parse::<usize>().ok();
                }
            }
        }
        from = idx + 1;
    }
    None
}

/// Counts `compile_fail` doctest code fences inside `///` or `//!` doc comments.
fn count_compile_fail_doctests(src: &str) -> usize {
    let mut count = 0usize;
    let mut in_fence = false;

    for line in src.lines() {
        let trimmed = line.trim_start();
        let doc_body = if let Some(rest) = trimmed.strip_prefix("///") {
            rest.trim()
        } else if let Some(rest) = trimmed.strip_prefix("//!") {
            rest.trim()
        } else {
            in_fence = false;
            continue;
        };

        if let Some(after_ticks) = doc_body.strip_prefix("```") {
            if in_fence {
                in_fence = false;
            } else {
                in_fence = true;
                let info = after_ticks.trim();
                if info.split([',', ' ', '\t']).any(|tok| tok == "compile_fail") {
                    count += 1;
                }
            }
        }
    }
    count
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("read_dir `{}` failed: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry under `{}`: {e}", dir.display()))?;
        let path = entry.path();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if path.is_dir() {
            if matches!(name_str.as_ref(), "target" | "tests" | "examples" | "benches" | ".git") {
                continue;
            }
            collect_rs_files(&path, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            out.push(path);
        }
    }
    out.sort();
    Ok(())
}

/// Counts non-empty, non-comment production lines across all `.rs` files under `dir`,
/// matching `tools/noble-pcc-self/tests/minimal_admitter_parity.rs`.
fn count_dir_prod_loc(dir: &Path) -> Result<usize, String> {
    let mut files = Vec::new();
    collect_rs_files(dir, &mut files)?;
    if files.is_empty() {
        return Err(format!("no .rs files found under `{}`", dir.display()));
    }
    let mut total = 0usize;
    for path in &files {
        let src = fs::read_to_string(path)
            .map_err(|e| format!("read `{}` failed: {e}", path.display()))?;
        let stripped = strip_rust_comments(&src, false);
        total += stripped
            .lines()
            .filter(|line| !line.trim().is_empty())
            .count();
    }
    Ok(total)
}

fn strip_hash_line_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    for line in src.lines() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with('#') {
            out.push_str(line);
        }
        out.push('\n');
    }
    out
}

fn contains_nix_attr_word(haystack: &str, attr: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut from = 0usize;
    while let Some(rel) = haystack[from..].find(attr) {
        let idx = from + rel;
        let end = idx + attr.len();
        let prev_ok =
            idx == 0 || !(is_ascii_ident_byte(bytes[idx - 1]) || bytes[idx - 1] == b'-');
        let next_ok =
            end == bytes.len() || !(is_ascii_ident_byte(bytes[end]) || bytes[end] == b'-');
        if prev_ok && next_ok {
            return true;
        }
        from = idx + 1;
    }
    false
}

fn extract_nix_attr_brace_block<'a>(src: &'a str, attr: &str) -> Option<&'a str> {
    let mut offset = 0usize;
    for line in src.split_inclusive('\n') {
        let trimmed = line.trim_start();
        if let Some(after_attr) = trimmed.strip_prefix(attr) {
            let after_attr_trim = after_attr.trim_start();
            if let Some(after_eq) = after_attr_trim.strip_prefix('=') {
                if after_eq.trim_start().starts_with("mkLeanTripleKernelCheck") {
                    let tail = &src[offset..];
                    let open = tail.find('{')?;
                    let bytes = tail.as_bytes();
                    let mut depth = 0usize;
                    let mut in_str = false;
                    let mut escaped = false;
                    let mut i = open;
                    while i < bytes.len() {
                        let b = bytes[i];
                        if in_str {
                            if escaped {
                                escaped = false;
                            } else if b == b'\\' {
                                escaped = true;
                            } else if b == b'"' {
                                in_str = false;
                            }
                        } else if b == b'"' {
                            in_str = true;
                        } else if b == b'{' {
                            depth += 1;
                        } else if b == b'}' {
                            depth = depth.saturating_sub(1);
                            if depth == 0 {
                                return Some(&tail[open..=i]);
                            }
                        }
                        i += 1;
                    }
                    return None;
                }
            }
        }
        offset += line.len();
    }
    None
}

fn extract_flake_checks_body(flake_src: &str) -> Option<&str> {
    let marker = "checks.${system}";
    let start = flake_src.find(marker)?;
    let after_marker = &flake_src[start + marker.len()..];
    let eq_pos = after_marker.find('=')?;
    let after_eq = &after_marker[eq_pos + 1..];
    let open_brace = after_eq.find('{')?;
    let body_start = start + marker.len() + eq_pos + 1 + open_brace + 1;
    let rest = &flake_src[body_start..];

    let mut offset = 0usize;
    for line in rest.split_inclusive('\n') {
        if line.trim() == "};" {
            return Some(&rest[..offset]);
        }
        offset += line.len();
    }
    None
}
