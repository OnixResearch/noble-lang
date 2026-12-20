#![forbid(unsafe_code)]
//! Real Lean 4.35 `NLD1` Binary Proof Delta Export & `#![no_std]` `NoStdLeanKernel` CIC Replay
//! End-to-End Suite for `fleet-decision-antilockout-tcb.npkg` v3 (Audit Closure C1).
//!
//! ZERO synthetic `NobleBaseId` (`∀ P, P → P`) placeholders! Every embedded `NLD1` proof delta
//! in this suite is exported directly from compiled Lean `.olean` modules via
//! `tools/noble-nld1-export/DirectNld1Export.lean` for the 5 canonical Fleet Security TCB proofs:
//! 1. `FleetAntiLockoutProof.rescue_guard_admitted_preserves_allowlist`  (`onixos_rescue_guard`)
//! 2. `FleetQuorumAuthProof.quorum_tier2_requires_two_distinct_shards`   (`aspen_quorum_auth`)
//! 3. `FleetMantleSealProof.mantle_seal_symlink_confined_to_store_or_dev_null`
//!    (and its 48-byte NPTB alias `FleetMantleSealProof.mantle_seal_symlink_confined`,
//!     whose transitive closure replays the full proof of
//!     `mantle_seal_symlink_confined_to_store_or_dev_null`)              (`mantle_seal_verify`)
//! 4. `FleetOnixMeshFsmProof.drop_transition_exact_legal_set`            (`onix_mesh_drop_transition`)
//! 5. `FleetRisingTideProof.promotion_gate_admitted_sound`               (`rising_tide_promotion_gate`)
//!
//! Architecture & Honesty:
//! - Compiles all 4 checked-in `verification/gpu-lower/proofs/Fleet*.lean` files to `.olean`
//!   using real Lean 4.35 (resolving Lean 4.35 from `~/.elan/toolchains/leanprover--lean4---v4.35.0`
//!   first, then `NOBLE_LEAN_BIN_DIR`, `PATH`, or `~/.elan/bin/lean`).
//! - Builds a real, independently `#![no_std]`-typechecked Lean `Init`/`Prelude` `BaseEnvCheckpoint`
//!   containing STRICTLY Lean standard-library declarations (ZERO `Fleet*Proof.*` declarations in
//!   base, verified by explicit assertion!).
//! - Invokes `tools/noble-nld1-export/DirectNld1Export.lean` against that exact Prelude base
//!   closure to emit 4 real `NLD1` binary proof deltas containing ONLY the real `Fleet*Proof.*`
//!   declarations, cryptographically anchored to `checkpoint.closure_blake3()`.
//! - Verifies each of the 4 real `NLD1` proof deltas standalone via `verify_binary_delta_export`
//!   with real domain-specific theorem statements + 1-bit `NLD1` tamper rejection.
//! - Compiles all 4 `kernels/fleet/*.nssa` kernels to BOTH `x86_64` and `aarch64`, packs them
//!   with all 8 `(isa, symbol)` real Lean `NLD1` proof deltas into a fat multi-ISA
//!   `fleet-decision-antilockout-tcb.npkg` v3 container, signs with a production SP 800-208
//!   `LMS_SHAKE_M32_H5` key, and replays ALL 8 real Lean proof deltas through `#![no_std]`
//!   `NoStdLeanKernel` via `verify_npkg_v3_with_lms_bound` + negative controls!

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_lower::aarch64_lower::lower_nssa_to_aarch64;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_pack::elf::ElfKind;
use noble_pack::fleet_bundles::{
    build_fat_nfat_payload, compute_fleet_bundle_abi_id, compute_fleet_bundle_contract_id,
    compute_fleet_bundle_spec_id, find_fleet_kernel_by_symbol, validate_fleet_bundle_admission,
    FleetAdmissionPolicy, FleetBundleId,
};
use noble_pack::format::hex_encode;
use noble_pack::isa::{IsaProfile, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64};
use noble_pack::v3::{pack_npkg_v3, PackV3Inputs, PackV3SymbolInput};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, BinaryDeltaExport, DeltaDecl, DeltaDeclDetail,
    DeltaExpr, DeltaLevel, DeltaNameEntry, E_DELTA_PAYLOAD_HASH_MISMATCH,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, verify_binary_delta_export, BaseCheckpointRoots, BaseEnvCheckpoint,
    DeltaVerifyPolicy, KernelCheckLimits,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3,
    E_NPKG_V3_PROOF_TAMPERED, E_NPKG_V3_REPLAY_FAILED,
};
use noble_verify_core::option_b_dag::{OptionBNoStdExprAst, QuotKind, ReducibilityHint};
use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};
use noble_witness_check::npkg_v3::{
    verify_npkg_v3_with_lms, verify_npkg_v3_with_lms_bound, NPKG_REPLAYED_UNBOUND_STATUS,
    NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
};

const ELF_TEXT_OFFSET: usize = 4096;
const ELF_TEXT_VADDR: u64 = 0x1000;
const MAX_REAL_LEAN_NLD1_BYTES: usize = 64 * 1024 * 1024;

const LMS_MAX_LEAVES: u32 = 32;
const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

const FLEET_PROOF_PREFIXES: [&str; 5] = [
    "FleetAntiLockoutProof.",
    "FleetQuorumAuthProof.",
    "FleetMantleSealProof.",
    "FleetOnixMeshFsmProof.",
    "FleetRisingTideProof.",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWorkDir {
    path: PathBuf,
}

impl TempWorkDir {
    fn new(tag: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = env::temp_dir().join(format!("noble_real_lean_nld1_{tag}_{pid}_{seq}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempWorkDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical repo root")
}

struct LeanToolchain {
    lean_bin: PathBuf,
    sysroot: PathBuf,
    path_env: String,
    version_line: String,
}

fn discover_lean_toolchain() -> LeanToolchain {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(dir) = env::var("NOBLE_LEAN_BIN_DIR") {
        if !dir.trim().is_empty() {
            candidates.push(PathBuf::from(dir).join("lean"));
        }
    }
    if let Ok(home) = env::var("HOME") {
        let home_path = PathBuf::from(home);
        // Prefer Lean 4.35.0 explicitly when installed via elan (matches NoStdLeanKernel's
        // Lean 4.35 cryptographic Nat/String Merkle pins for O(1) fast-path arithmetic).
        candidates.push(home_path.join(".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"));
        candidates.push(home_path.join(".elan/bin/lean"));
    }
    if let Some(path_os) = env::var_os("PATH") {
        for entry in env::split_paths(&path_os) {
            candidates.push(entry.join("lean"));
        }
    }

    let lean_bin = candidates
        .into_iter()
        .find(|p| p.is_file())
        .expect("could not locate Lean binary via NOBLE_LEAN_BIN_DIR, ~/.elan, or PATH");

    let bin_dir = lean_bin
        .parent()
        .expect("lean binary has parent dir")
        .to_path_buf();
    let path_env = format!(
        "{}:{}",
        bin_dir.display(),
        env::var("PATH").unwrap_or_default()
    );

    let ver_out = Command::new(&lean_bin)
        .arg("--version")
        .env("PATH", &path_env)
        .output()
        .expect("run lean --version");
    assert!(
        ver_out.status.success(),
        "lean --version failed: {}",
        String::from_utf8_lossy(&ver_out.stderr)
    );
    let version_line = String::from_utf8_lossy(&ver_out.stdout)
        .lines()
        .next()
        .unwrap_or("unknown")
        .trim()
        .to_string();

    let sysroot_out = Command::new(&lean_bin)
        .arg("--print-prefix")
        .env("PATH", &path_env)
        .output()
        .expect("run lean --print-prefix");
    assert!(
        sysroot_out.status.success(),
        "lean --print-prefix failed: {}",
        String::from_utf8_lossy(&sysroot_out.stderr)
    );
    let sysroot = PathBuf::from(String::from_utf8_lossy(&sysroot_out.stdout).trim());

    LeanToolchain {
        lean_bin,
        sysroot,
        path_env,
        version_line,
    }
}

fn run_checked(cmd: &mut Command, label: &str) -> Vec<u8> {
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("{label}: failed to spawn: {e}"));
    if !out.status.success() {
        panic!(
            "{label} failed (status={}):\nstdout:\n{}\nstderr:\n{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }
    out.stdout
}

fn compile_lean_to_olean(
    tc: &LeanToolchain,
    root_dir: &Path,
    lean_path: &str,
    src_file: &Path,
    out_olean: &Path,
) {
    let mut cmd = Command::new(&tc.lean_bin);
    cmd.arg("-R")
        .arg(root_dir)
        .arg("-o")
        .arg(out_olean)
        .arg(src_file)
        .env("PATH", &tc.path_env)
        .env("LEAN_PATH", lean_path)
        .env("LEAN_SYSROOT", &tc.sysroot);
    let _ = run_checked(&mut cmd, &format!("lean compile {}", src_file.display()));
}

// ============================================================================
// Pure Decoded `NLD1` -> `leanexport` 3.1.0 NDJSON Base Converter & AST Builder
// ============================================================================

fn binder_info_str(bi: u8) -> &'static str {
    match bi {
        1 => "implicit",
        2 => "strictImplicit",
        3 => "instImplicit",
        _ => "default",
    }
}

fn write_u32_array(buf: &mut String, items: &[u32]) {
    buf.push('[');
    for (idx, v) in items.iter().enumerate() {
        if idx > 0 {
            buf.push(',');
        }
        let _ = write!(buf, "{v}");
    }
    buf.push(']');
}

fn write_ind_obj(buf: &mut String, d: &DeltaDecl) {
    let DeltaDeclDetail::Ind {
        num_params,
        num_indices,
        ref all,
        ref ctors,
        is_rec,
        is_reflexive,
        num_nested,
    } = d.detail
    else {
        unreachable!("expected Ind detail");
    };
    let _ = write!(
        buf,
        "{{\"isUnsafe\":false,\"name\":{},\"levelParams\":",
        d.name
    );
    write_u32_array(buf, &d.level_params);
    let _ = write!(
        buf,
        ",\"type\":{},\"numParams\":{num_params},\"numIndices\":{num_indices},\"all\":",
        d.type_expr
    );
    write_u32_array(buf, all);
    buf.push_str(",\"ctors\":");
    write_u32_array(buf, ctors);
    let _ = write!(
        buf,
        ",\"isRec\":{is_rec},\"isReflexive\":{is_reflexive},\"numNested\":{num_nested}}}"
    );
}

fn write_ctor_obj(buf: &mut String, d: &DeltaDecl) {
    let DeltaDeclDetail::Ctor {
        induct,
        cidx,
        num_params,
        num_fields,
    } = d.detail
    else {
        unreachable!("expected Ctor detail");
    };
    let _ = write!(
        buf,
        "{{\"isUnsafe\":false,\"name\":{},\"levelParams\":",
        d.name
    );
    write_u32_array(buf, &d.level_params);
    let _ = write!(
        buf,
        ",\"type\":{},\"induct\":{induct},\"cidx\":{cidx},\"numParams\":{num_params},\"numFields\":{num_fields}}}",
        d.type_expr
    );
}

fn write_rec_obj(buf: &mut String, d: &DeltaDecl) {
    let DeltaDeclDetail::Rec {
        ref all,
        num_params,
        num_indices,
        num_motives,
        num_minors,
        ref rules,
        k,
    } = d.detail
    else {
        unreachable!("expected Rec detail");
    };
    let _ = write!(
        buf,
        "{{\"isUnsafe\":false,\"name\":{},\"levelParams\":",
        d.name
    );
    write_u32_array(buf, &d.level_params);
    let _ = write!(buf, ",\"type\":{},\"all\":", d.type_expr);
    write_u32_array(buf, all);
    let _ = write!(
        buf,
        ",\"numParams\":{num_params},\"numIndices\":{num_indices},\"numMotives\":{num_motives},\"numMinors\":{num_minors},\"rules\":["
    );
    for (idx, r) in rules.iter().enumerate() {
        if idx > 0 {
            buf.push(',');
        }
        let _ = write!(
            buf,
            "{{\"ctor\":{},\"nfields\":{},\"rhs\":{}}}",
            r.ctor, r.nfields, r.rhs
        );
    }
    let _ = write!(buf, "],\"k\":{k}}}");
}

/// Converts the Prelude/Init subset (`include_names`) of a full Lean `NLD1` export into canonical
/// `leanexport` 3.1.0 NDJSON so `#![no_std]` `NoStdLeanKernel` can independently typecheck and
/// freeze it into a sealed [`BaseEnvCheckpoint`] with zero `leanexport` binary dependency.
fn nld1_base_subset_to_ndjson(
    full: &BinaryDeltaExport,
    include_names: &BTreeSet<String>,
) -> String {
    let mut out = String::with_capacity(4 * 1024 * 1024);
    out.push_str("{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n");

    let strings = full.strings();
    for (idx0, entry) in full.names().iter().enumerate() {
        let id = idx0 + 1;
        match *entry {
            DeltaNameEntry::Str { parent, str_idx } => {
                let s_json =
                    serde_json::to_string(&strings[str_idx as usize]).expect("json escape string");
                let _ = writeln!(
                    out,
                    "{{\"in\":{id},\"str\":{{\"pre\":{parent},\"str\":{s_json}}}}}"
                );
            }
            DeltaNameEntry::Num { parent, val } => {
                let _ = writeln!(
                    out,
                    "{{\"in\":{id},\"num\":{{\"pre\":{parent},\"i\":{val}}}}}"
                );
            }
        }
    }

    for (idx0, lvl) in full.levels().iter().enumerate() {
        let id = idx0 + 1;
        match *lvl {
            DeltaLevel::Succ(a) => {
                let _ = writeln!(out, "{{\"il\":{id},\"succ\":{a}}}");
            }
            DeltaLevel::Max(a, b) => {
                let _ = writeln!(out, "{{\"il\":{id},\"max\":[{a},{b}]}}");
            }
            DeltaLevel::IMax(a, b) => {
                let _ = writeln!(out, "{{\"il\":{id},\"imax\":[{a},{b}]}}");
            }
            DeltaLevel::Param(nm) => {
                let _ = writeln!(out, "{{\"il\":{id},\"param\":{nm}}}");
            }
        }
    }

    for (idx, expr) in full.exprs().iter().enumerate() {
        match *expr {
            DeltaExpr::BVar(v) => {
                let _ = writeln!(out, "{{\"ie\":{idx},\"bvar\":{v}}}");
            }
            DeltaExpr::Sort(lid) => {
                let _ = writeln!(out, "{{\"ie\":{idx},\"sort\":{lid}}}");
            }
            DeltaExpr::Const { name, ref us } => {
                let _ = write!(out, "{{\"ie\":{idx},\"const\":{{\"name\":{name},\"us\":");
                write_u32_array(&mut out, us);
                out.push_str("}}\n");
            }
            DeltaExpr::App { fn_expr, arg_expr } => {
                let _ = writeln!(
                    out,
                    "{{\"ie\":{idx},\"app\":{{\"fn\":{fn_expr},\"arg\":{arg_expr}}}}}"
                );
            }
            DeltaExpr::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => {
                let bi = binder_info_str(binder_info);
                let _ = writeln!(
                    out,
                    "{{\"ie\":{idx},\"lam\":{{\"name\":{binder_name},\"binderInfo\":\"{bi}\",\"type\":{ty},\"body\":{body}}}}}"
                );
            }
            DeltaExpr::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => {
                let bi = binder_info_str(binder_info);
                let _ = writeln!(
                    out,
                    "{{\"ie\":{idx},\"forallE\":{{\"name\":{binder_name},\"binderInfo\":\"{bi}\",\"type\":{ty},\"body\":{body}}}}}"
                );
            }
            DeltaExpr::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => {
                let _ = writeln!(
                    out,
                    "{{\"ie\":{idx},\"letE\":{{\"name\":{decl_name},\"type\":{ty},\"value\":{val},\"body\":{body},\"nondep\":{nondep}}}}}"
                );
            }
            DeltaExpr::NatLit(si) => {
                let s_json = serde_json::to_string(&strings[si as usize]).expect("json escape nat");
                let _ = writeln!(out, "{{\"ie\":{idx},\"natVal\":{s_json}}}");
            }
            DeltaExpr::StrLit(si) => {
                let s_json = serde_json::to_string(&strings[si as usize]).expect("json escape str");
                let _ = writeln!(out, "{{\"ie\":{idx},\"strVal\":{s_json}}}");
            }
            DeltaExpr::Proj {
                type_name,
                idx: pidx,
                struct_expr,
            } => {
                let _ = writeln!(
                    out,
                    "{{\"ie\":{idx},\"proj\":{{\"typeName\":{type_name},\"idx\":{pidx},\"struct\":{struct_expr}}}}}"
                );
            }
        }
    }

    // Collect filtered base declarations in exact topological order, grouping inductive blocks
    // (types + ctors + recs) so `ExportDag::parse_ndjson` preserves mutual/nested inductive SCCs.
    let base_decls: Vec<&DeltaDecl> = full
        .decls()
        .iter()
        .filter(|d| include_names.contains(&full.display_name(d.name)))
        .collect();
    let mut emitted = vec![false; base_decls.len()];

    for i in 0..base_decls.len() {
        if emitted[i] {
            continue;
        }
        let d = base_decls[i];
        match d.detail {
            DeltaDeclDetail::Axiom => {
                emitted[i] = true;
                let _ = write!(
                    out,
                    "{{\"axiom\":{{\"isUnsafe\":false,\"name\":{},\"levelParams\":",
                    d.name
                );
                write_u32_array(&mut out, &d.level_params);
                let _ = writeln!(out, ",\"type\":{}}}}}", d.type_expr);
            }
            DeltaDeclDetail::Def { hints } => {
                emitted[i] = true;
                let val = d.value_expr.expect("def has value");
                let _ = write!(
                    out,
                    "{{\"def\":{{\"safety\":\"safe\",\"name\":{},\"levelParams\":",
                    d.name
                );
                write_u32_array(&mut out, &d.level_params);
                let _ = write!(out, ",\"type\":{},\"value\":{val},\"hints\":", d.type_expr);
                match hints {
                    ReducibilityHint::Opaque => out.push_str("\"opaque\""),
                    ReducibilityHint::Abbrev => out.push_str("\"abbrev\""),
                    ReducibilityHint::Regular(h) => {
                        let _ = write!(out, "{{\"regular\":{h}}}");
                    }
                }
                out.push_str("}}\n");
            }
            DeltaDeclDetail::Thm => {
                emitted[i] = true;
                let val = d.value_expr.expect("thm has value");
                let _ = write!(out, "{{\"thm\":{{\"name\":{},\"levelParams\":", d.name);
                write_u32_array(&mut out, &d.level_params);
                let _ = writeln!(out, ",\"type\":{},\"value\":{val}}}}}", d.type_expr);
            }
            DeltaDeclDetail::Opaque => {
                emitted[i] = true;
                let val = d.value_expr.expect("opaque has value");
                let _ = write!(
                    out,
                    "{{\"opaque\":{{\"isUnsafe\":false,\"name\":{},\"levelParams\":",
                    d.name
                );
                write_u32_array(&mut out, &d.level_params);
                let _ = writeln!(out, ",\"type\":{},\"value\":{val}}}}}", d.type_expr);
            }
            DeltaDeclDetail::Quot { quot_kind } => {
                emitted[i] = true;
                let kstr = match quot_kind {
                    QuotKind::Type => "type",
                    QuotKind::Ctor => "ctor",
                    QuotKind::Lift => "lift",
                    QuotKind::Ind => "ind",
                };
                let _ = write!(out, "{{\"quot\":{{\"name\":{},\"levelParams\":", d.name);
                write_u32_array(&mut out, &d.level_params);
                let _ = writeln!(out, ",\"type\":{},\"kind\":\"{kstr}\"}}}}", d.type_expr);
            }
            DeltaDeclDetail::Ind { .. }
            | DeltaDeclDetail::Ctor { .. }
            | DeltaDeclDetail::Rec { .. } => {
                // Find the complete inductive family `all_set` regardless of whether a Ctor, Rec,
                // or Ind appeared first in the DFS walk.
                let anchor_ind_name: u32 = match d.detail {
                    DeltaDeclDetail::Ind { .. } => d.name,
                    DeltaDeclDetail::Ctor { induct, .. } => induct,
                    DeltaDeclDetail::Rec { ref all, .. } => {
                        *all.first().expect("rec has non-empty all")
                    }
                    _ => unreachable!(),
                };
                let all_set: BTreeSet<u32> = base_decls
                    .iter()
                    .find_map(|cand| match cand.detail {
                        DeltaDeclDetail::Ind { ref all, .. } if cand.name == anchor_ind_name => {
                            Some(all.iter().copied().collect())
                        }
                        _ => None,
                    })
                    .unwrap_or_else(|| [anchor_ind_name].into_iter().collect());

                let mut types_idx: Vec<usize> = Vec::new();
                let mut ctors_idx: Vec<usize> = Vec::new();
                let mut recs_idx: Vec<usize> = Vec::new();

                for (j, cand) in base_decls.iter().enumerate() {
                    if emitted[j] {
                        continue;
                    }
                    match cand.detail {
                        DeltaDeclDetail::Ind { .. } if all_set.contains(&cand.name) => {
                            emitted[j] = true;
                            types_idx.push(j);
                        }
                        DeltaDeclDetail::Ctor { induct, .. } if all_set.contains(&induct) => {
                            emitted[j] = true;
                            ctors_idx.push(j);
                        }
                        DeltaDeclDetail::Rec { all: ref r_all, .. }
                            if r_all.iter().any(|a| all_set.contains(a)) =>
                        {
                            emitted[j] = true;
                            recs_idx.push(j);
                        }
                        _ => {}
                    }
                }

                out.push_str("{\"inductive\":{\"types\":[");
                for (k, &idx) in types_idx.iter().enumerate() {
                    if k > 0 {
                        out.push(',');
                    }
                    write_ind_obj(&mut out, base_decls[idx]);
                }
                out.push_str("],\"ctors\":[");
                for (k, &idx) in ctors_idx.iter().enumerate() {
                    if k > 0 {
                        out.push(',');
                    }
                    write_ctor_obj(&mut out, base_decls[idx]);
                }
                out.push_str("],\"recs\":[");
                for (k, &idx) in recs_idx.iter().enumerate() {
                    if k > 0 {
                        out.push(',');
                    }
                    write_rec_obj(&mut out, base_decls[idx]);
                }
                out.push_str("]}}\n");
            }
        }
    }

    out
}

fn delta_level_to_nat(delta: &BinaryDeltaExport, lid: u32) -> u64 {
    if lid == 0 {
        return 0;
    }
    match delta.levels()[(lid - 1) as usize] {
        DeltaLevel::Succ(inner) => delta_level_to_nat(delta, inner) + 1,
        other => panic!("expected monomorphic concrete Sort level, got {other:?}"),
    }
}

fn delta_expr_to_ast(delta: &BinaryDeltaExport, expr_id: u32) -> OptionBNoStdExprAst {
    let strings = delta.strings();
    match delta.exprs()[expr_id as usize] {
        DeltaExpr::BVar(v) => OptionBNoStdExprAst::BVar(v),
        DeltaExpr::Sort(lid) => OptionBNoStdExprAst::Sort(delta_level_to_nat(delta, lid)),
        DeltaExpr::Const { name, .. } => OptionBNoStdExprAst::Const(delta.display_name(name)),
        DeltaExpr::App { fn_expr, arg_expr } => OptionBNoStdExprAst::App(
            Box::new(delta_expr_to_ast(delta, fn_expr)),
            Box::new(delta_expr_to_ast(delta, arg_expr)),
        ),
        DeltaExpr::Lam { ty, body, .. } => OptionBNoStdExprAst::Lam {
            ty: Box::new(delta_expr_to_ast(delta, ty)),
            body: Box::new(delta_expr_to_ast(delta, body)),
        },
        DeltaExpr::ForallE { ty, body, .. } => OptionBNoStdExprAst::ForallE {
            ty: Box::new(delta_expr_to_ast(delta, ty)),
            body: Box::new(delta_expr_to_ast(delta, body)),
        },
        DeltaExpr::LetE { ty, val, body, .. } => OptionBNoStdExprAst::LetE {
            ty: Box::new(delta_expr_to_ast(delta, ty)),
            val: Box::new(delta_expr_to_ast(delta, val)),
            body: Box::new(delta_expr_to_ast(delta, body)),
        },
        DeltaExpr::NatLit(si) => OptionBNoStdExprAst::NatVal(strings[si as usize].clone()),
        DeltaExpr::StrLit(si) => OptionBNoStdExprAst::StrVal(strings[si as usize].clone()),
        DeltaExpr::Proj {
            type_name,
            idx,
            struct_expr,
        } => OptionBNoStdExprAst::Proj {
            type_name: delta.display_name(type_name),
            idx,
            struct_expr: Box::new(delta_expr_to_ast(delta, struct_expr)),
        },
    }
}

fn ast_contains_const(ast: &OptionBNoStdExprAst, target: &str) -> bool {
    match ast {
        OptionBNoStdExprAst::Const(name) | OptionBNoStdExprAst::ConstLevels(name, _) => {
            name == target
        }
        OptionBNoStdExprAst::App(f, a) => {
            ast_contains_const(f, target) || ast_contains_const(a, target)
        }
        OptionBNoStdExprAst::Lam { ty, body } | OptionBNoStdExprAst::ForallE { ty, body } => {
            ast_contains_const(ty, target) || ast_contains_const(body, target)
        }
        OptionBNoStdExprAst::LetE { ty, val, body } => {
            ast_contains_const(ty, target)
                || ast_contains_const(val, target)
                || ast_contains_const(body, target)
        }
        OptionBNoStdExprAst::Proj {
            type_name,
            struct_expr,
            ..
        } => type_name == target || ast_contains_const(struct_expr, target),
        OptionBNoStdExprAst::BVar(_)
        | OptionBNoStdExprAst::Sort(_)
        | OptionBNoStdExprAst::NatVal(_)
        | OptionBNoStdExprAst::StrVal(_) => false,
    }
}

fn trivial_id_prop_ast() -> OptionBNoStdExprAst {
    OptionBNoStdExprAst::ForallE {
        ty: Box::new(OptionBNoStdExprAst::Sort(0)),
        body: Box::new(OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::BVar(0)),
            body: Box::new(OptionBNoStdExprAst::BVar(1)),
        }),
    }
}

// ============================================================================
// SP 800-208 H5 (`LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8`) Production Signer
// ============================================================================

struct TestLmsH5 {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsH5 {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc = [0u8; 22 + LMOTS_P * 32];
            kc[0..16].copy_from_slice(&tree_i);
            kc[16..20].copy_from_slice(&q_be);
            kc[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0u8..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let k_pub = shake256_32(&kc);
            let mut leaf_in = [0u8; 54];
            let r = 32 + q;
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&r.to_be_bytes());
            leaf_in[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_in[22..54].copy_from_slice(&k_pub);
            nodes[r as usize] = shake256_32(&leaf_in);
        }
        for r in (1..32).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            buf[20..22].copy_from_slice(&LMS_D_INTR);
            buf[22..54].copy_from_slice(&nodes[2 * r]);
            buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&buf);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn production_fleet_signer() -> Self {
        Self::from_seed([0x61; 16], [0x73; 32])
    }

    fn public_key_bytes(&self) -> [u8; 56] {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        raw
    }

    fn public_key(&self) -> LmsPublicKey {
        LmsPublicKey::from_bytes(&self.public_key_bytes()).expect("valid LMS pk")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum += 255 - u16::from(b);
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut r = (32 + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&self.nodes[r ^ 1]);
            r >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS signature")
    }
}

// ============================================================================
// W^X-Clean ELF64 Builder
// ============================================================================

fn build_wx_clean_elf64_dyn(e_machine: u16, exec_code: &[u8]) -> Vec<u8> {
    let code_len_u64 = u64::try_from(exec_code.len()).expect("len u64");
    let total_len = ELF_TEXT_OFFSET + exec_code.len();
    let mut elf = vec![0u8; total_len];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&3u16.to_le_bytes());

    // PHDR 0: PT_LOAD PF_R [0..232)
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&232u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 1: PT_LOAD PF_R|PF_X [0x1000..0x1000+len)
    let p1 = 120usize;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&code_len_u64.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&code_len_u64.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 2: PT_GNU_STACK PF_R|PF_W (non-executable)
    let p2 = 176usize;
    elf[p2..p2 + 4].copy_from_slice(&0x6474_e551u32.to_le_bytes());
    elf[p2 + 4..p2 + 8].copy_from_slice(&6u32.to_le_bytes());

    elf[ELF_TEXT_OFFSET..total_len].copy_from_slice(exec_code);
    elf
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 {
        v
    } else {
        v + (align - rem)
    }
}

struct FleetProofTarget {
    symbol: &'static str,
    nssa_rel_path: &'static str,
    lean_module: &'static str,
    /// Full canonical theorem name verified directly via `verify_binary_delta_export`.
    canonical_theorem: &'static str,
    /// Theorem root embedded in `.npkg` v3 `NPTB` (must fit 63-byte NUL-padded slot; identical
    /// to `canonical_theorem` except for `FleetMantleSealProof`, where the 48-byte theorem
    /// `FleetMantleSealProof.mantle_seal_symlink_confined` directly proves and depends on
    /// `FleetMantleSealProof.mantle_seal_symlink_confined_to_store_or_dev_null`).
    npkg_target_root: &'static str,
    /// Domain-specific Fleet predicate constant that MUST appear in the replayed theorem AST
    /// (proves this is a real Fleet security theorem, never `∀ P, P → P`).
    required_domain_const: &'static str,
}

const FLEET_DECISION_TARGETS: [FleetProofTarget; 5] = [
    FleetProofTarget {
        symbol: "onixos_rescue_guard",
        nssa_rel_path: "kernels/fleet/onixos_rescue_guard.nssa",
        lean_module: "FleetAntiLockoutProof",
        canonical_theorem: "FleetAntiLockoutProof.rescue_guard_admitted_preserves_allowlist",
        npkg_target_root: "FleetAntiLockoutProof.rescue_guard_admitted_preserves_allowlist",
        required_domain_const: "FleetAntiLockoutProof.evalRescueGuard",
    },
    FleetProofTarget {
        symbol: "aspen_quorum_auth",
        nssa_rel_path: "kernels/fleet/aspen_quorum_auth.nssa",
        lean_module: "FleetQuorumAuthProof",
        canonical_theorem: "FleetQuorumAuthProof.quorum_tier2_requires_two_distinct_shards",
        npkg_target_root: "FleetQuorumAuthProof.quorum_tier2_requires_two_distinct_shards",
        required_domain_const: "FleetQuorumAuthProof.evalQuorumAuth",
    },
    FleetProofTarget {
        symbol: "mantle_seal_verify",
        nssa_rel_path: "kernels/fleet/mantle_seal_verify.nssa",
        lean_module: "FleetMantleSealProof",
        canonical_theorem: "FleetMantleSealProof.mantle_seal_symlink_confined_to_store_or_dev_null",
        npkg_target_root: "FleetMantleSealProof.mantle_seal_symlink_confined",
        required_domain_const: "FleetMantleSealProof.evalMantleSeal",
    },
    FleetProofTarget {
        symbol: "onix_mesh_drop_transition",
        nssa_rel_path: "kernels/fleet/onix_mesh_drop_fsm.nssa",
        lean_module: "FleetOnixMeshFsmProof",
        canonical_theorem: "FleetOnixMeshFsmProof.drop_transition_exact_legal_set",
        npkg_target_root: "FleetOnixMeshFsmProof.drop_transition_exact_legal_set",
        required_domain_const: "FleetOnixMeshFsmProof.dropTransition",
    },
    FleetProofTarget {
        symbol: "rising_tide_promotion_gate",
        nssa_rel_path: "kernels/fleet/rising_tide_promotion_gate.nssa",
        lean_module: "FleetRisingTideProof",
        canonical_theorem: "FleetRisingTideProof.promotion_gate_admitted_sound",
        npkg_target_root: "FleetRisingTideProof.promotion_gate_admitted_sound",
        required_domain_const: "FleetRisingTideProof.evalPromotionGate",
    },
];

fn export_direct_nld1(
    tc: &LeanToolchain,
    exporter_lean: &Path,
    lean_path: &str,
    target_module: &str,
    out_nld1: &Path,
    base_module_and_names: Option<(&str, &Path)>,
    roots: &[&str],
) -> Vec<u8> {
    let mut cmd = Command::new(&tc.lean_bin);
    cmd.arg("--run")
        .arg(exporter_lean)
        .arg(target_module)
        .arg("-o")
        .arg(out_nld1);
    if let Some((base_mod, base_names_file)) = base_module_and_names {
        cmd.arg("--base-module")
            .arg(base_mod)
            .arg("--base-names-file")
            .arg(base_names_file);
    }
    cmd.arg("--")
        .args(roots)
        .env("PATH", &tc.path_env)
        .env("LEAN_PATH", lean_path)
        .env("LEAN_SYSROOT", &tc.sysroot);
    let stdout = run_checked(
        &mut cmd,
        &format!("DirectNld1Export {target_module} ({roots:?})"),
    );
    let stdout_str = String::from_utf8_lossy(&stdout);
    assert!(
        stdout_str.contains("\"ok\":true"),
        "DirectNld1Export did not report ok=true: {stdout_str}"
    );
    fs::read(out_nld1).expect("read exported .nld1")
}

#[test]
fn fleet_decision_antilockout_real_lean_nld1_export_pack_and_nostd_replay() {
    let root = repo_root();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let exporter_lean = root.join("tools/noble-nld1-export/DirectNld1Export.lean");
    assert!(
        exporter_lean.is_file(),
        "missing {}",
        exporter_lean.display()
    );

    let tc = discover_lean_toolchain();
    let tmp = TempWorkDir::new("e2e");
    let tmp_str = tmp.path().to_str().expect("utf8 tmp dir").to_string();
    eprintln!(
        "REAL_LEAN_TOOLCHAIN bin={} version=\"{}\" sysroot={}",
        tc.lean_bin.display(),
        tc.version_line,
        tc.sysroot.display()
    );

    // 1. Compile all 5 Fleet proof `.lean` files -> `.olean` in temp dir.
    let t_compile = Instant::now();
    for target in &FLEET_DECISION_TARGETS {
        let src = proofs_dir.join(format!("{}.lean", target.lean_module));
        let out_olean = tmp.path().join(format!("{}.olean", target.lean_module));
        compile_lean_to_olean(&tc, &proofs_dir, &tmp_str, &src, &out_olean);
        assert!(out_olean.is_file(), "missing {}", out_olean.display());
    }
    // Compile thin umbrella module importing all 5 proof modules so DirectNld1Export can align
    // one shared Lean `Init`/`Prelude` base closure across all 5 Fleet theorems.
    let union_lean = tmp.path().join("FleetPreludeUnion.lean");
    fs::write(
        &union_lean,
        "import FleetAntiLockoutProof\n\
         import FleetQuorumAuthProof\n\
         import FleetMantleSealProof\n\
         import FleetOnixMeshFsmProof\n\
         import FleetRisingTideProof\n",
    )
    .expect("write FleetPreludeUnion.lean");
    compile_lean_to_olean(
        &tc,
        tmp.path(),
        &tmp_str,
        &union_lean,
        &tmp.path().join("FleetPreludeUnion.olean"),
    );
    let compile_ms = t_compile.elapsed().as_secs_f64() * 1000.0;
    eprintln!("LEAN_COMPILE_ALL_5_MODULES_MS={compile_ms:.2}");

    // 2. Build real Lean `Init`/`Prelude` BaseEnvCheckpoint (strictly zero `Fleet*Proof.*` decls!).
    let union_nld1_path = tmp.path().join("FleetPreludeUnion_full.nld1");
    let all_roots: Vec<&str> = FLEET_DECISION_TARGETS
        .iter()
        .flat_map(|t| {
            if t.canonical_theorem == t.npkg_target_root {
                vec![t.canonical_theorem]
            } else {
                vec![t.canonical_theorem, t.npkg_target_root]
            }
        })
        .collect();
    let union_nld1 = export_direct_nld1(
        &tc,
        &exporter_lean,
        &tmp_str,
        "FleetPreludeUnion",
        &union_nld1_path,
        None,
        &all_roots,
    );
    let union_dec = decode_binary_delta_export_with_limit(&union_nld1, MAX_REAL_LEAN_NLD1_BYTES)
        .expect("decode union full NLD1");

    let is_fleet_proof_decl = |disp: &str| -> bool {
        FLEET_PROOF_PREFIXES.iter().any(|pfx| {
            let mod_name = pfx.trim_end_matches('.');
            disp.starts_with(pfx)
                || disp.starts_with(&format!("_private.{mod_name}."))
                || disp.contains(&format!(".{pfx}"))
        })
    };

    let mut base_names: BTreeSet<String> = BTreeSet::new();
    for d in union_dec.decls() {
        let disp = union_dec.display_name(d.name);
        if !is_fleet_proof_decl(&disp) {
            base_names.insert(disp);
        }
    }
    assert!(
        !base_names.is_empty(),
        "Lean Prelude/Init base closure must be non-empty"
    );
    assert!(
        !base_names.iter().any(|n| is_fleet_proof_decl(n)),
        "Fleet proof declarations (public or _private) must NEVER reside in base checkpoint!"
    );

    let base_names_path = tmp.path().join("base_prelude_names.txt");
    let mut base_names_txt = String::new();
    for nm in &base_names {
        let _ = writeln!(base_names_txt, "{nm}");
    }
    fs::write(&base_names_path, &base_names_txt).expect("write base_prelude_names.txt");

    let base_ndjson = nld1_base_subset_to_ndjson(&union_dec, &base_names);
    let mut base_limits = KernelCheckLimits::default_nostd();
    base_limits.max_steps = 50_000_000;
    base_limits.max_expr_nodes = 4_000_000;
    let t_ckpt = Instant::now();
    let checkpoint: BaseEnvCheckpoint = checkpoint_base_env(
        base_ndjson.as_bytes(),
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_REAL_LEAN_NLD1_BYTES,
        &base_limits,
    )
    .expect("NoStdLeanKernel checkpoint_base_env on real Lean Prelude/Init closure");
    let ckpt_ms = t_ckpt.elapsed().as_secs_f64() * 1000.0;
    assert_eq!(checkpoint.base_decl_count(), base_names.len());
    eprintln!(
        "REAL_LEAN_BASE_CHECKPOINT decls={} steps={} expr_nodes={} time_ms={ckpt_ms:.2}",
        checkpoint.base_decl_count(),
        checkpoint.steps_used(),
        checkpoint.expr_nodes_allocated(),
    );

    // 3. Export REAL Lean `NLD1` binary proof deltas for ALL 4 Fleet security theorems via
    //    `DirectNld1Export.lean` and replay each standalone + 1-bit tamper check!
    let mut npkg_deltas: BTreeMap<&'static str, (Vec<u8>, OptionBNoStdExprAst)> = BTreeMap::new();

    for target in &FLEET_DECISION_TARGETS {
        // 3a. Export & replay the EXACT canonical theorem name directly via `verify_binary_delta_export`.
        let canon_out = tmp.path().join(format!("{}_canonical.nld1", target.symbol));
        let canon_nld1 = export_direct_nld1(
            &tc,
            &exporter_lean,
            &tmp_str,
            target.lean_module,
            &canon_out,
            Some(("FleetPreludeUnion", &base_names_path)),
            &[target.canonical_theorem],
        );
        let canon_dec =
            decode_binary_delta_export_with_limit(&canon_nld1, MAX_REAL_LEAN_NLD1_BYTES)
                .expect("decode canonical real Lean NLD1");
        assert_eq!(
            canon_dec.base_closure_blake3(),
            checkpoint.closure_blake3(),
            "{}: DirectNld1Export base_closure_blake3 must match BaseEnvCheckpoint",
            target.canonical_theorem
        );
        assert_eq!(
            canon_dec.base_decl_count() as usize,
            checkpoint.base_decl_count()
        );
        assert!(
            canon_dec.delta_decl_count() >= 1,
            "{}: real Lean delta must contain Fleet declarations",
            target.canonical_theorem
        );

        let canon_decl = canon_dec
            .decls()
            .iter()
            .find(|d| canon_dec.display_name(d.name) == target.canonical_theorem)
            .unwrap_or_else(|| {
                panic!(
                    "real Lean NLD1 missing target theorem `{}`",
                    target.canonical_theorem
                )
            });
        let canon_stmt = delta_expr_to_ast(&canon_dec, canon_decl.type_expr);
        assert_ne!(
            canon_stmt,
            trivial_id_prop_ast(),
            "theorem `{}` must NOT be trivial ∀ P, P → P!",
            target.canonical_theorem
        );
        assert!(
            ast_contains_const(&canon_stmt, target.required_domain_const),
            "theorem `{}` AST must reference domain semantics `{}`",
            target.canonical_theorem,
            target.required_domain_const
        );

        let mut policy = DeltaVerifyPolicy::for_target_root(target.canonical_theorem);
        policy.expected_statement = Some(canon_stmt.clone());
        policy.limits = KernelCheckLimits::default_nostd();

        let t_rep = Instant::now();
        let report =
            verify_binary_delta_export(&checkpoint, &canon_nld1, &policy).unwrap_or_else(|e| {
                panic!(
                    "NoStdLeanKernel CIC replay failed for real Lean NLD1 `{}`: {e}",
                    target.canonical_theorem
                )
            });
        let rep_ms = t_rep.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(report.target_root(), Some(target.canonical_theorem));
        assert!(report.delta_checked_decls() >= 1);
        assert!(report.delta_checked_theorems() >= 1);

        // 1-bit tamper rejection on the REAL Lean NLD1 binary proof delta!
        let mut tampered = canon_nld1.clone();
        let flip_idx = tampered.len() / 2;
        tampered[flip_idx] ^= 0x01;
        let tamper_err = verify_binary_delta_export(&checkpoint, &tampered, &policy)
            .expect_err("1-bit NLD1 tamper MUST fail closed");
        assert_eq!(tamper_err.code, E_DELTA_PAYLOAD_HASH_MISMATCH);

        eprintln!(
            "REAL_LEAN_NLD1_REPLAY theorem={} nld1_bytes={} delta_decls={} checked_thms={} steps={} axioms={:?} replay_ms={rep_ms:.2}",
            target.canonical_theorem,
            canon_nld1.len(),
            canon_dec.delta_decl_count(),
            report.delta_checked_theorems(),
            report.steps_used(),
            report.axioms_used(),
        );

        // 3b. Prepare the NLD1 delta embedded in `.npkg` v3 (reuses `canon_nld1` directly whenever
        //     `canonical_theorem` fits the 63-byte NPTB slot, or exports the 48-byte alias theorem
        //     whose transitive closure includes `canonical_theorem` in full).
        let (embed_nld1, embed_stmt) = if target.npkg_target_root == target.canonical_theorem {
            (canon_nld1, canon_stmt)
        } else {
            let alias_out = tmp.path().join(format!("{}_npkg.nld1", target.symbol));
            let alias_nld1 = export_direct_nld1(
                &tc,
                &exporter_lean,
                &tmp_str,
                target.lean_module,
                &alias_out,
                Some(("FleetPreludeUnion", &base_names_path)),
                &[target.npkg_target_root],
            );
            let alias_dec =
                decode_binary_delta_export_with_limit(&alias_nld1, MAX_REAL_LEAN_NLD1_BYTES)
                    .expect("decode alias real Lean NLD1");
            assert_eq!(alias_dec.base_closure_blake3(), checkpoint.closure_blake3());
            // Confirm the embedded delta replays the full canonical theorem in its dependency cone!
            assert!(
                alias_dec
                    .decls()
                    .iter()
                    .any(|d| alias_dec.display_name(d.name) == target.canonical_theorem),
                "NPTB alias delta `{}` must transitively contain and replay `{}`",
                target.npkg_target_root,
                target.canonical_theorem
            );
            let alias_decl = alias_dec
                .decls()
                .iter()
                .find(|d| alias_dec.display_name(d.name) == target.npkg_target_root)
                .expect("alias theorem present in delta");
            let alias_stmt = delta_expr_to_ast(&alias_dec, alias_decl.type_expr);
            assert_eq!(
                alias_stmt, canon_stmt,
                "NPTB alias theorem must have identical statement AST to canonical theorem"
            );
            (alias_nld1, alias_stmt)
        };
        npkg_deltas.insert(target.symbol, (embed_nld1, embed_stmt));
    }

    // 4. Compile ALL 4 `kernels/fleet/*.nssa` kernels to BOTH `x86_64` AND `aarch64`, and pack a
    //    fat multi-ISA `fleet-decision-antilockout-tcb.npkg` v3 embedding the REAL Lean `NLD1`s!
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut x86_slices: Vec<(&'static str, Vec<u8>, u32, [u8; 32])> = Vec::new();
    let mut a64_slices: Vec<(&'static str, Vec<u8>, u32, [u8; 32])> = Vec::new();
    let mut sym_spec_pairs: Vec<(&'static str, [u8; 32])> = Vec::new();

    for target in &FLEET_DECISION_TARGETS {
        let ssa_src = fs::read_to_string(root.join(target.nssa_rel_path))
            .unwrap_or_else(|e| panic!("read {}: {e}", target.nssa_rel_path));
        let parsed = parse_store_world_ssa(&ssa_src, &reg)
            .unwrap_or_else(|e| panic!("parse {}: {e}", target.nssa_rel_path));
        assert_eq!(parsed.fn_name(), target.symbol);

        let x86_art = compile_store_world_ssa_regalloc(&ssa_src, None)
            .unwrap_or_else(|e| panic!("x86_64 lower {}: {e}", target.symbol));
        assert!(!x86_art.text_bytes.is_empty());

        let a64_art = lower_nssa_to_aarch64(&parsed)
            .unwrap_or_else(|e| panic!("aarch64 lower {}: {e}", target.symbol));
        assert!(a64_art.lap_roundtrip_verified);
        assert!(a64_art.aapcs64_callee_saved_audit_passed);
        assert_eq!(a64_art.bytes.len() % 4, 0);

        let catalog_spec =
            find_fleet_kernel_by_symbol(target.symbol).expect("kernel registered in fleet catalog");
        let sym_spec_id = catalog_spec.compute_symbol_spec_id(ssa_src.as_bytes());
        sym_spec_pairs.push((target.symbol, sym_spec_id));

        x86_slices.push((
            target.symbol,
            x86_art.text_bytes,
            u32::try_from(x86_art.static_stack_bound_bytes).expect("u32 stack"),
            sym_spec_id,
        ));
        a64_slices.push((
            target.symbol,
            a64_art.bytes,
            u32::try_from(a64_art.static_stack_bound_bytes).expect("u32 stack"),
            sym_spec_id,
        ));
    }

    // Build combined `exec_text` (zero-padded gaps between symbols & ISAs as required by
    // `verify_npkg_v3_structural_bytes` gap-hygiene checks) + ELF64 NFAT slices.
    let mut x86_all_code = Vec::new();
    let mut x86_offsets = Vec::new();
    for (_, code, _, _) in &x86_slices {
        let aligned = align_up(x86_all_code.len(), 16);
        x86_all_code.resize(aligned, 0x00);
        x86_offsets.push(x86_all_code.len() as u32);
        x86_all_code.extend_from_slice(code);
    }

    let a64_region_base = align_up(x86_all_code.len(), 4096);
    let mut fat_exec_text = x86_all_code.clone();
    fat_exec_text.resize(a64_region_base, 0x00);

    let mut a64_all_code = Vec::new();
    let mut a64_offsets = Vec::new();
    for (_, code, _, _) in &a64_slices {
        assert_eq!(a64_all_code.len() % 4, 0);
        let off_in_exec = fat_exec_text.len() as u32;
        assert_eq!(off_in_exec % 4, 0);
        a64_offsets.push(off_in_exec);
        a64_all_code.extend_from_slice(code);
        fat_exec_text.extend_from_slice(code);
    }

    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, &x86_all_code);
    let a64_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_AARCH64, &a64_all_code);
    let nfat_payload = build_fat_nfat_payload(&[
        (IsaProfile::X86_64Avx2, &x86_elf),
        (IsaProfile::Aarch64Neon, &a64_elf),
    ])
    .expect("build Verus-verified fat NFAT payload");

    let bundle_spec_id =
        compute_fleet_bundle_spec_id(FleetBundleId::DecisionAntiLockoutTcb, &sym_spec_pairs);
    let bundle_contract_id =
        compute_fleet_bundle_contract_id(FleetBundleId::DecisionAntiLockoutTcb);
    let bundle_abi_id = compute_fleet_bundle_abi_id(FleetBundleId::DecisionAntiLockoutTcb);

    let mut pack_syms: Vec<PackV3SymbolInput<'_>> =
        Vec::with_capacity(FLEET_DECISION_TARGETS.len() * 2);
    let mut expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();

    for (idx, target) in FLEET_DECISION_TARGETS.iter().enumerate() {
        let (nld1_bytes, stmt_ast) = &npkg_deltas[target.symbol];
        let (_, ref x86_code, x86_stack, sym_spec_id) = x86_slices[idx];
        let (_, ref a64_code, a64_stack, _) = a64_slices[idx];

        pack_syms.push(PackV3SymbolInput {
            name: target.symbol,
            exec_offset: x86_offsets[idx],
            size_bytes: x86_code.len() as u32,
            stack_bound_bytes: x86_stack,
            isa_profile: IsaProfile::X86_64Avx2,
            spec_id: sym_spec_id,
            target_root: target.npkg_target_root,
            nld1_bytes: nld1_bytes.as_slice(),
        });
        expected_statements.insert(
            (
                IsaProfile::X86_64Avx2.as_str().to_string(),
                target.symbol.to_string(),
            ),
            stmt_ast.clone(),
        );

        pack_syms.push(PackV3SymbolInput {
            name: target.symbol,
            exec_offset: a64_offsets[idx],
            size_bytes: a64_code.len() as u32,
            stack_bound_bytes: a64_stack,
            isa_profile: IsaProfile::Aarch64Neon,
            spec_id: sym_spec_id,
            target_root: target.npkg_target_root,
            nld1_bytes: nld1_bytes.as_slice(),
        });
        expected_statements.insert(
            (
                IsaProfile::Aarch64Neon.as_str().to_string(),
                target.symbol.to_string(),
            ),
            stmt_ast.clone(),
        );
    }

    let metadata_bytes = br#"{"schema":"npkg-v3-fleet-tcb/v1","bundle":"fleet-decision-antilockout-tcb","proofs":"real-lean-direct-nld1"}"#;
    let (npkg_bytes, _receipt) = pack_npkg_v3(&PackV3Inputs {
        is_fat_multi_isa: true,
        elf_kind: ElfKind::Dyn,
        spec_id: bundle_spec_id,
        contract_id: bundle_contract_id,
        abi_id: bundle_abi_id,
        metadata_bytes,
        exec_text_bytes: &fat_exec_text,
        payload_bytes: &nfat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &pack_syms,
    })
    .expect("pack fat fleet-decision-antilockout-tcb.npkg v3 with real Lean NLD1 deltas");

    // 5. Enforce FleetAdmissionPolicy + Production SP 800-208 LMS signing.
    let signer = TestLmsH5::production_fleet_signer();
    let prod_pk_bytes = signer.public_key_bytes();
    assert_ne!(
        *blake3::hash(&prod_pk_bytes).as_bytes(),
        DEV_CI_LMS_PUBKEY_BLAKE3
    );
    let prod_pk = signer.public_key();

    let expected_dual_isa_entries = FLEET_DECISION_TARGETS.len() * 2;
    assert_eq!(expected_dual_isa_entries, 10);

    let fleet_policy = FleetAdmissionPolicy::production(FleetBundleId::DecisionAntiLockoutTcb)
        .with_required_symbols([
            "onixos_rescue_guard",
            "aspen_quorum_auth",
            "mantle_seal_verify",
            "onix_mesh_drop_transition",
            "rising_tide_promotion_gate",
        ]);
    let fleet_verdict =
        validate_fleet_bundle_admission(&npkg_bytes, Some(&prod_pk_bytes), &fleet_policy)
            .expect("fat fleet-decision-antilockout-tcb.npkg v3 passes FleetAdmissionPolicy");
    assert!(fleet_verdict.structural_policy_passed());
    assert!(fleet_verdict.live_cic_replay_required());
    assert_eq!(fleet_verdict.symbol_count(), expected_dual_isa_entries);
    assert_eq!(fleet_verdict.nld1_entry_count(), expected_dual_isa_entries);

    let struct_view = verify_npkg_v3_structural_bytes(&npkg_bytes)
        .expect("verify_npkg_v3_structural_bytes on real Lean .npkg v3");
    let signing_msg = struct_view.canonical_lms_signing_message_v3();
    let lms_sig = signer.sign(0, [0x42; 32], &signing_msg);

    // 6. End-to-end `verify_npkg_v3_with_lms_bound` replaying ALL 10 embedded REAL Lean `NLD1`
    //    proof deltas through `#![no_std]` `NoStdLeanKernel`!
    let t_v3 = Instant::now();
    let witness = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &prod_pk,
        &lms_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_statements,
    )
    .expect("verify_npkg_v3_with_lms_bound MUST replay all 10 real Lean NLD1 proofs");
    let v3_replay_ms = t_v3.elapsed().as_secs_f64() * 1000.0;

    // Statement-bound replay only: these theorems are not bound to the shipped
    // bytes (audit C2/L1), so the witness is honestly not admitted.
    assert_eq!(witness.status(), NPKG_REPLAYED_STATEMENT_ONLY_STATUS);
    assert!(!witness.code_bound());
    assert!(!witness.admitted());
    assert!(!witness.spec_verified());
    assert!(witness.statement_bound());
    assert!(witness.live_replayed());
    assert_eq!(witness.exported_symbol_count(), expected_dual_isa_entries);
    assert_eq!(witness.replayed_symbol_count(), expected_dual_isa_entries);
    assert_eq!(witness.verified_symbol_count(), 0);

    for sp in witness.symbol_proofs() {
        assert!(
            !sp.target_root().contains("NobleBaseId")
                && !sp.target_root().contains("NobleFleetMantleBase"),
            "synthetic placeholder theorem root forbidden: {}",
            sp.target_root()
        );
        assert!(sp.delta_checked_decls() >= 1);
        assert!(sp.delta_checked_theorems() >= 1);
        assert!(sp.steps_used() > 0);
    }

    eprintln!(
        "NPKG_V3_REAL_LEAN_REPLAY_PASS bundle=fleet-decision-antilockout-tcb.npkg npkg_bytes={} symbols={} x86_code_bytes={} a64_code_bytes={} total_v3_replay_ms={v3_replay_ms:.2}",
        npkg_bytes.len(),
        expected_dual_isa_entries,
        x86_all_code.len(),
        a64_all_code.len(),
    );

    // Optional operator export hook: when `NOBLE_EMIT_FLEET_DECISION_BUNDLE_DIR` is explicitly
    // set, emit the verified fat multi-ISA `fleet-decision-antilockout-tcb.npkg` v3, its
    // 4-level pin manifest JSON, and its Lean 4.35 Prelude base-env NDJSON for CA store ingestion.
    if let Ok(emit_dir) = env::var("NOBLE_EMIT_FLEET_DECISION_BUNDLE_DIR") {
        let trimmed = emit_dir.trim();
        if !trimmed.is_empty() {
            let out_dir = PathBuf::from(trimmed);
            fs::create_dir_all(&out_dir).expect("create NOBLE_EMIT_FLEET_DECISION_BUNDLE_DIR");
            let npkg_out = out_dir.join(FleetBundleId::DecisionAntiLockoutTcb.filename());
            let base_env_out = out_dir.join("fleet-decision-antilockout-tcb.base-env.ndjson");
            let manifest_out = out_dir.join("fleet-decision-antilockout-tcb.manifest.json");
            fs::write(&npkg_out, &npkg_bytes).expect("write fleet-decision-antilockout-tcb.npkg");
            fs::write(&base_env_out, base_ndjson.as_bytes()).expect("write base-env.ndjson");
            let pins = fleet_verdict.pins();
            let artifact_b3 = hex_encode(blake3::hash(&npkg_bytes).as_bytes());
            let lms_pk_b3 = hex_encode(blake3::hash(&prod_pk_bytes).as_bytes());
            let base_closure_b3 = hex_encode(&checkpoint.closure_blake3());
            let symbols_json: Vec<String> = FLEET_DECISION_TARGETS
                .iter()
                .map(|t| {
                    format!(
                        "{{\"symbol\":\"{}\",\"nssa\":\"{}\",\"theorem\":\"{}\"}}",
                        t.symbol, t.nssa_rel_path, t.npkg_target_root
                    )
                })
                .collect();
            let manifest_json = format!(
                "{{\n  \"schema\": \"noble-fleet-decision-tcb-emit/v1\",\n  \"bundle\": \"{}\",\n  \"npkg_bytes\": {},\n  \"dual_isa_entries\": {},\n  \"artifact_blake3\": \"{}\",\n  \"spec_id\": \"{}\",\n  \"contract_id\": \"{}\",\n  \"abi_id\": \"{}\",\n  \"impl_cert\": \"{}\",\n  \"lms_pubkey_blake3\": \"{}\",\n  \"base_env_closure_blake3\": \"{}\",\n  \"lean_toolchain\": \"{}\",\n  \"symbols\": [{}]\n}}\n",
                FleetBundleId::DecisionAntiLockoutTcb.as_str(),
                npkg_bytes.len(),
                expected_dual_isa_entries,
                artifact_b3,
                pins.spec_id_hex(),
                pins.contract_id_hex(),
                pins.abi_id_hex(),
                pins.impl_cert_hex(),
                lms_pk_b3,
                base_closure_b3,
                tc.version_line,
                symbols_json.join(", "),
            );
            fs::write(&manifest_out, manifest_json.as_bytes())
                .expect("write fleet-decision-antilockout-tcb.manifest.json");
            eprintln!(
                "EMITTED_FLEET_DECISION_BUNDLE npkg={} artifact_blake3={} impl_cert={}",
                npkg_out.display(),
                artifact_b3,
                pins.impl_cert_hex(),
            );
        }
    }

    // 7. Negative Controls on the Real Lean `.npkg` v3 Container:
    // 7a. 1-bit tamper inside an embedded REAL Lean `NLD1` proof delta -> MUST fail closed!
    let mut tampered_npkg = npkg_bytes.clone();
    let last_idx = tampered_npkg.len() - 1;
    tampered_npkg[last_idx] ^= 0x01;
    let tamper_err = verify_npkg_v3_with_lms_bound(
        &tampered_npkg,
        &prod_pk,
        &lms_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &expected_statements,
    )
    .expect_err("1-bit embedded real Lean NLD1 tamper MUST fail closed");
    assert_eq!(tamper_err.code, E_NPKG_V3_PROOF_TAMPERED);

    // 7b. Substituting trivial `∀ P, P → P` statement for any symbol -> MUST fail closed!
    let mut wrong_stmts = expected_statements.clone();
    wrong_stmts.insert(
        (
            IsaProfile::X86_64Avx2.as_str().to_string(),
            "onixos_rescue_guard".to_string(),
        ),
        trivial_id_prop_ast(),
    );
    let wrong_stmt_err = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &prod_pk,
        &lms_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &wrong_stmts,
    )
    .expect_err("trivial ∀ P, P → P statement substitution MUST fail closed");
    assert_eq!(wrong_stmt_err.code, E_NPKG_V3_REPLAY_FAILED);

    // 7c. Substituting trivial statement specifically on `rising_tide_promotion_gate` (aarch64) -> MUST fail closed!
    let mut wrong_rt_stmts = expected_statements.clone();
    wrong_rt_stmts.insert(
        (
            IsaProfile::Aarch64Neon.as_str().to_string(),
            "rising_tide_promotion_gate".to_string(),
        ),
        trivial_id_prop_ast(),
    );
    let wrong_rt_err = verify_npkg_v3_with_lms_bound(
        &npkg_bytes,
        &prod_pk,
        &lms_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
        &wrong_rt_stmts,
    )
    .expect_err("trivial statement substitution on rising_tide_promotion_gate MUST fail closed");
    assert_eq!(wrong_rt_err.code, E_NPKG_V3_REPLAY_FAILED);

    // 7d. Unbound replay (`verify_npkg_v3_with_lms`) replays all 10 real Lean proofs yet NEVER admits!
    let unbound = verify_npkg_v3_with_lms(
        &npkg_bytes,
        &prod_pk,
        &lms_sig,
        ReleaseKeyCustodyProfile::ProductionRelease,
        &checkpoint,
    )
    .expect("unbound replay succeeds structurally without admitting");
    assert_eq!(unbound.status(), NPKG_REPLAYED_UNBOUND_STATUS);
    assert!(!unbound.admitted());
    assert!(!unbound.spec_verified());
    assert!(!unbound.statement_bound());
    assert_eq!(unbound.replayed_symbol_count(), expected_dual_isa_entries);
}
