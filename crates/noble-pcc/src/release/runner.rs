#![forbid(unsafe_code)]
//! Private Triple-Kernel Runner & Export Theorem-Type Verifier (`crates/noble-pcc/src/release/runner.rs`).
//!
//! Strictly private (`mod runner;` inside `release/mod.rs` — NEVER `pub`!):
//! - Owns `DualKernelObservation` with ZERO `pub` or `pub(crate)` constructors outside `release/`.
//! - Executes pinned `lean`, `leanexport`, `nanoda_bin` (strict `8_388_608`-byte stack,
//!   `unpermitted_axiom_hard_error: true`, `unsafe_permit_all_axioms: false`),
//!   `con-ron --verified --jobs=1` (Aeneas-verified independent Rust kernel veto on the exact
//!   immutable `export_path`; an ADDITIONAL veto that NEVER replaces `ExportDag`, `#print axioms`,
//!   `nanoda_bin` 8 MiB hard axiom errors, or `leanchecker-paranoid --fresh`), and
//!   `leanchecker-paranoid --fresh` in a scrubbed environment (`env_clear()`, pinned `LEAN_SYSROOT`,
//!   minimal `PATH`, strict staged `LEAN_PATH`) with bounded output capture failing closed on
//!   truncation, timeout, or nonzero exit.
//! - Parses the ACTUAL `leanexport` NDJSON consumed by `nanoda_bin` and `con-ron` and verifies:
//!   1. Every required theorem exists as a monomorphic `thm` (`levelParams == []`) whose
//!      exported Lean `type` AST matches the consumer-derived `ExpectedTheoremSpec` (NOT merely
//!      declaration name, nonzero declaration count, or successful exit!).
//!   2. Every required artifact byte-list `def` in the exported NDJSON decodes byte-for-byte to
//!      the exact artifact bytes bound by `BoundObligation`.
//!   3. Every exported `axiom` is strictly in `RELEASE_PERMITTED_AXIOMS`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead as _, BufReader, Read};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::rc::Rc;
use std::thread;
use std::time::{Duration, Instant};

use crate::pcc_elf::apply_scrubbed_lean_env_with_paths;
use crate::pcc_linked::VerifiedOleanBytes;

use super::custody::{
    AdmittedBaseClosure, PinnedToolchain, ReleaseDenial, SourceSnapshot,
    RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS,
};

/// Maximum captured stdout/stderr bytes for diagnostic subprocesses (`lean`, `nanoda_bin`,
/// `leanchecker-paranoid`) — 16 MiB. Exceeding this cap fails closed!
pub(super) const MAX_RELEASE_DIAG_OUTPUT_BYTES: usize = 16 * 1024 * 1024;

/// Maximum captured stdout bytes for `leanexport` NDJSON proof closures — 256 MiB.
/// Exceeding this cap fails closed!
pub(super) const MAX_RELEASE_EXPORT_OUTPUT_BYTES: usize = 256 * 1024 * 1024;

/// Maximum expression DAG traversal depth when verifying exported theorem types.
const MAX_EXPORT_EXPR_DEPTH: usize = 2048;

/// Maximum decoded artifact byte-list length inside an exported `def` (256 KiB + headroom).
const MAX_DECODED_EXPORT_BYTES: usize = 512 * 1024;

/// Strictly private triple-kernel observation minted ONLY by `run_private_dual_kernel_check`.
///
/// - NO `Deserialize`
/// - NO `Default`
/// - ZERO `pub` or `pub(crate)` constructors outside `crates/noble-pcc/src/release/`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct DualKernelObservation {
    pub(super) lean_exit_ok: bool,
    pub(super) lean_ms: u64,
    pub(super) nanoda_passed: bool,
    pub(super) nanoda_ms: u64,
    pub(super) nanoda_stack_size_bytes: u64,
    pub(super) nanoda_declarations_checked: usize,
    pub(super) con_ron_passed: bool,
    pub(super) con_ron_ms: u64,
    pub(super) con_ron_declarations_checked: usize,
    pub(super) leanchecker_paranoid_passed: bool,
    pub(super) leanchecker_paranoid_ms: u64,
    pub(super) leanexport_ms: u64,
    pub(super) exported_bytes: usize,
    pub(super) export_format_version: String,
    pub(super) export_blake3: [u8; 32],
    pub(super) axioms: Vec<String>,
    pub(super) verified_theorems: Vec<String>,
}

/// Family-specific Lean failure error code mapping so negative controls retain exact codes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LeanFailureFamily {
    Leaf,
    Linked,
    StoreWorld,
    StoreWorldRegalloc,
    StoreWorldRegallocLinked,
}

/// Expected shape of a leading `forallE` binder type in an exported Lean theorem.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ExpectedBinderSpec {
    /// Binder type is an arrow (`A → B`) whose domain/codomain mention all `required_consts`.
    Arrow { required_consts: Vec<String> },
    /// Binder type head constant equals `head_const` (unfolding `App`), and its sub-expression
    /// mentions all `required_consts`.
    AppHead {
        head_const: String,
        required_consts: Vec<String>,
    },
    /// Binder type is `LE.le Nat _ <expected_lhs_nat> _`, binding an exact `Nat` lower bound.
    NatLeLowerBound { expected_lhs_nat: u64 },
    /// Binder type matches an exact structural `ExpectedExprSpec` (auditing every applied operand).
    ExactExpr(ExpectedExprSpec),
}

/// Structural expression matcher for verifying exact Lean `type` operands inside `ExportDag`
/// (e.g., BOTH LHS and RHS of `Eq _ lhs rhs`, preventing tautologies such as `post.rax = post.rax`
/// or `init.rbx0 = init.rbx0` from passing an `Eq`-head-only check).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ExpectedExprSpec {
    /// Exact constant (no arguments), e.g. `Bool.true` or `swChildEntryPre_0`.
    Const(String),
    /// Exact De Bruijn variable `BVar(idx)` (distinguishes `post` vs `init` vs `spec` vs `addr`).
    BVar(u64),
    /// Exact `Nat` literal decoded via `decode_nat_val`.
    NatLit(u64),
    /// Any concrete `Nat` literal decodable via `decode_nat_val` (rejects variables/tautologies).
    AnyNatLit,
    /// Exact `String` literal decoded from `ExportExpr::StrVal`.
    StrLit(String),
    /// Exact `BitVec` literal (`BitVec.ofNat width val` or `OfNat.ofNat (BitVec width) val _`).
    BitVecLit { width: u64, val: u64 },
    /// Proof-irrelevant `Prop` witness or typeclass-instance argument placeholder (used strictly
    /// for non-semantic slots such as `instLENat` or `harity : swArityOkB ... = true`).
    ProofOrInstanceWildcard,
    /// Application whose head constant equals `head_const`, verifying optional exact arity,
    /// exact trailing arguments (`tail_args`), and optional required constants anywhere inside.
    App {
        head_const: String,
        exact_arity: Option<usize>,
        tail_args: Vec<ExpectedExprSpec>,
        required_consts: Vec<String>,
    },
    /// Application whose head is `BVar(fn_bvar)` (e.g. `initRegs r`), verifying exact args.
    BVarApp {
        fn_bvar: u64,
        args: Vec<ExpectedExprSpec>,
    },
}

/// Expected shape of one conjunct in a right-nested `And` conjunction chain inside a theorem body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ExpectedConjunctSpec {
    /// Conjunct head constant equals `head_const` (unfolding `App`), and its sub-expression
    /// mentions all `required_consts`.
    AppHead {
        head_const: String,
        required_consts: Vec<String>,
    },
    /// Conjunct matches an exact structural `ExpectedExprSpec` (auditing every applied operand).
    ExactExpr(ExpectedExprSpec),
    /// Exact `Eq _ lhs rhs` conjunct verifying BOTH `lhs` AND `rhs` operands structurally.
    /// Rejects tautologies (`post.rax = post.rax`, `init.rbx0 = init.rbx0`, swapped operands,
    /// wrong projections, wrong De Bruijn variables) with `E_RELEASE_THEOREM_TYPE_MISMATCH`.
    EqOperands {
        lhs: ExpectedExprSpec,
        rhs: ExpectedExprSpec,
    },
    /// `∀ ...` (exact `binder_count` foralls) whose body is `Eq _ lhs rhs`, checking required
    /// constants AND BOTH `lhs` AND `rhs` operands structurally.
    ForallEqOperands {
        binder_count: usize,
        required_consts: Vec<String>,
        lhs: ExpectedExprSpec,
        rhs: ExpectedExprSpec,
    },
    /// Conjunct is `LE.le Nat _ lhs <expected_rhs_nat>`, binding an exact `Nat` upper bound
    /// and optionally verifying `lhs` (e.g., `post.maxStackUsed`) structurally.
    NatLeUpperBound {
        expected_lhs: Option<ExpectedExprSpec>,
        expected_rhs_nat: u64,
        required_consts: Vec<String>,
    },
    /// Conjunct is `head_const ... <arg_idx == expected_nat> ...` (e.g. `StackMemDisjoint _ stack _ _`).
    AppWithNatArg {
        head_const: String,
        nat_arg_index: usize,
        expected_nat: u64,
        required_consts: Vec<String>,
    },
    /// Conjunct is a `forallE` mentioning all `required_consts`.
    Forall { required_consts: Vec<String> },
}

/// Consumer-derived expected Lean theorem signature verified directly on the `leanexport` NDJSON
/// consumed by `nanoda_bin`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ExpectedTheoremSpec {
    /// Exact `Eq (List UInt8) <lhs_const> <rhs_const>` with `levelParams == []`.
    ExactListUInt8Eq {
        name: String,
        lhs_const: String,
        rhs_const: String,
    },
    /// Exact monomorphic `Eq (<ty_head_const> ...) <lhs_const> <rhs_const>` with `levelParams == []`
    /// (e.g. `NobleNvmeConnectedE2E.osNvmeQueueSwProg = swParsedProg`).
    ExactConstEq {
        name: String,
        ty_head_const: String,
        lhs_const: String,
        rhs_const: String,
    },
    /// Exact monomorphic `Eq (<ty_head_const> ...) <lhs> <rhs>` auditing arbitrary structured
    /// expression operands via `verify_expr_spec` with `levelParams == []`.
    ExactEqExpr {
        name: String,
        ty_head_const: String,
        lhs: ExpectedExprSpec,
        rhs: ExpectedExprSpec,
    },
    /// Exact `Eq Bool (<validator_const> <arg_consts...>) Bool.true` with `levelParams == []`.
    ExactBoolAppEqTrue {
        name: String,
        validator_const: String,
        arg_consts: Vec<String>,
    },
    /// Exact top-level application `(<head_const> <arg_consts...>)` with `levelParams == []`
    /// (e.g. `memAbiRefinesFnv1a fnv1aHashU8Bytes fnv1aNobleProg fnv1aLinearFuel`).
    ExactConstApp {
        name: String,
        head_const: String,
        arg_consts: Vec<String>,
    },
    /// Structured theorem proposition checked directly against the exported `thm.type`:
    /// - `levelParams == []`
    /// - exact leading `forallE` binder sequence (`expected_leading_foralls`)
    /// - exact `letE` count & required constants in each `letE` value (`expected_let_consts`)
    /// - exact inner `forallE` count (`expected_inner_foralls`)
    /// - exact `Exists` nesting count (`expected_exists_count`)
    /// - exact `And` conjunct chain (`expected_conjuncts`; if empty, body head must match
    ///   `expected_body_head` if set)
    /// - every constant in `required_consts_anywhere` occurs in the theorem's `type` AST.
    StructuredProp {
        name: String,
        expected_leading_foralls: Vec<ExpectedBinderSpec>,
        expected_let_consts: Vec<Vec<String>>,
        expected_inner_foralls: usize,
        expected_exists_count: usize,
        expected_body_head: Option<String>,
        expected_conjuncts: Vec<ExpectedConjunctSpec>,
        required_consts_anywhere: Vec<String>,
    },
}

impl ExpectedTheoremSpec {
    pub(super) fn name(&self) -> &str {
        match self {
            Self::ExactListUInt8Eq {
                name,
                lhs_const: _,
                rhs_const: _,
            }
            | Self::ExactConstEq {
                name,
                ty_head_const: _,
                lhs_const: _,
                rhs_const: _,
            }
            | Self::ExactEqExpr {
                name,
                ty_head_const: _,
                lhs: _,
                rhs: _,
            }
            | Self::ExactBoolAppEqTrue {
                name,
                validator_const: _,
                arg_consts: _,
            }
            | Self::ExactConstApp {
                name,
                head_const: _,
                arg_consts: _,
            }
            | Self::StructuredProp {
                name,
                expected_leading_foralls: _,
                expected_let_consts: _,
                expected_inner_foralls: _,
                expected_exists_count: _,
                expected_body_head: _,
                expected_conjuncts: _,
                required_consts_anywhere: _,
            } => name.as_str(),
        }
    }
}

/// Consumer-derived expected byte-list `def` verified directly inside the `leanexport` NDJSON.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ExpectedByteDefSpec {
    pub(super) def_name: String,
    pub(super) is_chunked_list: bool,
    pub(super) expected_bytes: Vec<u8>,
}

/// Verified summary of an inspected `leanexport` NDJSON file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct VerifiedExportSummary {
    pub(super) format_version: String,
    pub(super) exported_bytes: usize,
    pub(super) export_blake3: [u8; 32],
    pub(super) axioms: Vec<String>,
    pub(super) verified_theorems: Vec<String>,
}

/// Request executed privately by `run_private_dual_kernel_check`.
pub(super) struct ReleaseRunRequest<'a> {
    pub(super) toolchain: &'a PinnedToolchain,
    pub(super) base_closure: &'a AdmittedBaseClosure,
    pub(super) work_root: &'a Path,
    pub(super) mod_name: &'a str,
    pub(super) lean_source: &'a str,
    pub(super) extra_staged_callees: &'a [(String, Vec<u8>)],
    pub(super) expected_theorems: &'a [ExpectedTheoremSpec],
    pub(super) expected_byte_defs: &'a [ExpectedByteDefSpec],
    pub(super) print_axioms_targets: &'a [String],
    pub(super) failure_family: LeanFailureFamily,
    pub(super) timeout_ms: u64,
    pub(super) paranoid_min_timeout_ms: u64,
}

// ============================================================================
// Bounded Scrubbed-Env Subprocess Execution (Fail-Closed on Truncation/Timeout)
// ============================================================================

#[derive(Debug)]
pub(super) struct SubprocessOutcome {
    pub(super) success: bool,
    pub(super) exit_code: Option<i32>,
    pub(super) elapsed_ms: u64,
    pub(super) stdout: String,
    pub(super) stderr: String,
}

fn spawn_bounded_reader<R: Read + Send + 'static>(
    reader: R,
    max_bytes: usize,
) -> thread::JoinHandle<Result<(Vec<u8>, bool), std::io::Error>> {
    thread::spawn(move || {
        let mut out = Vec::new();
        let mut limited = reader.take((max_bytes as u64).saturating_add(1));
        limited.read_to_end(&mut out)?;
        if out.len() > max_bytes {
            out.truncate(max_bytes);
            Ok((out, true))
        } else {
            Ok((out, false))
        }
    })
}

pub(super) fn run_pinned_cmd_bounded(
    mut cmd: Command,
    timeout_ms: u64,
    label: &str,
    max_stdout_bytes: usize,
    max_stderr_bytes: usize,
) -> Result<SubprocessOutcome, ReleaseDenial> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let started = Instant::now();
    let mut child = cmd.spawn().map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_IO",
            format!("failed spawning pinned `{label}`: {e}"),
        )
    })?;

    let stdout_pipe = child.stdout.take().ok_or_else(|| {
        ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_IO",
            format!("missing stdout pipe for `{label}`"),
        )
    })?;
    let stderr_pipe = child.stderr.take().ok_or_else(|| {
        ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_IO",
            format!("missing stderr pipe for `{label}`"),
        )
    })?;

    let stdout_handle = spawn_bounded_reader(stdout_pipe, max_stdout_bytes);
    let stderr_handle = spawn_bounded_reader(stderr_pipe, max_stderr_bytes);

    let deadline = Duration::from_millis(timeout_ms.max(1));
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) => {
                if started.elapsed() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    let _ = stdout_handle.join();
                    let _ = stderr_handle.join();
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_SUBPROCESS_TIMEOUT",
                        format!("pinned `{label}` exceeded timeout of {timeout_ms} ms"),
                    ));
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                let _ = stdout_handle.join();
                let _ = stderr_handle.join();
                return Err(ReleaseDenial::new(
                    "E_RELEASE_SUBPROCESS_IO",
                    format!("failed waiting on pinned `{label}`: {e}"),
                ));
            }
        }
    };

    let elapsed_ms = started.elapsed().as_millis() as u64;
    let (stdout_bytes, stdout_truncated) = stdout_handle
        .join()
        .map_err(|_| {
            ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                format!("stdout reader thread panicked for `{label}`"),
            )
        })?
        .map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                format!("failed reading stdout from `{label}`: {e}"),
            )
        })?;
    let (stderr_bytes, stderr_truncated) = stderr_handle
        .join()
        .map_err(|_| {
            ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                format!("stderr reader thread panicked for `{label}`"),
            )
        })?
        .map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                format!("failed reading stderr from `{label}`: {e}"),
            )
        })?;

    if stdout_truncated {
        return Err(ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED",
            format!(
                "pinned `{label}` stdout exceeded strict bound of {max_stdout_bytes} bytes (fail-closed)"
            ),
        ));
    }
    if stderr_truncated {
        return Err(ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_OUTPUT_TRUNCATED",
            format!(
                "pinned `{label}` stderr exceeded strict bound of {max_stderr_bytes} bytes (fail-closed)"
            ),
        ));
    }

    let stdout = String::from_utf8(stdout_bytes).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SUBPROCESS_IO",
            format!("pinned `{label}` emitted non-UTF-8 stdout: {e}"),
        )
    })?;
    let stderr = String::from_utf8_lossy(&stderr_bytes).into_owned();

    Ok(SubprocessOutcome {
        success: status.success(),
        exit_code: status.code(),
        elapsed_ms,
        stdout,
        stderr,
    })
}

fn create_empty_private_dir(dir: &Path) -> Result<(), ReleaseDenial> {
    if dir.exists() {
        if !dir.is_dir() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STAGING_NOT_EMPTY",
                format!("private dir `{}` exists and is not a directory", dir.display()),
            ));
        }
        #[cfg(unix)]
        fs::set_permissions(dir, fs::Permissions::from_mode(0o700)).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!("failed setting 0o700 on `{}`: {e}", dir.display()),
            )
        })?;
        let mut entries = fs::read_dir(dir).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!("failed reading dir `{}`: {e}", dir.display()),
            )
        })?;
        if entries.next().is_some() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_STAGING_NOT_EMPTY",
                format!("refusing non-empty private dir `{}`", dir.display()),
            ));
        }
        return Ok(());
    }
    let mut b = fs::DirBuilder::new();
    b.recursive(true);
    #[cfg(unix)]
    b.mode(0o700);
    b.create(dir).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed creating private dir `{}`: {e}", dir.display()),
        )
    })
}

#[cfg(unix)]
fn set_mode_release(path: &Path, mode: u32) -> Result<(), ReleaseDenial> {
    fs::set_permissions(path, fs::Permissions::from_mode(mode)).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed setting mode 0o{mode:o} on `{}`: {e}", path.display()),
        )
    })
}

#[cfg(not(unix))]
fn set_mode_release(_path: &Path, _mode: u32) -> Result<(), ReleaseDenial> {
    Ok(())
}

// ============================================================================
// Private Cold Compilation of Ordered Base Dependency Modules
// ============================================================================

/// Privately compile `ordered_modules` from an approved `SourceSnapshot` inside a fresh empty
/// writable build directory with pinned `LEAN_SYSROOT`, scrubbed env, `-R <snapshot_dir>`, and
/// ZERO ambient search paths.
pub(super) fn compile_ordered_base_modules(
    toolchain: &PinnedToolchain,
    snapshot: &SourceSnapshot,
    work_root: &Path,
    ordered_modules: &[&str],
    timeout_ms: u64,
) -> Result<Vec<(String, Vec<u8>)>, ReleaseDenial> {
    if ordered_modules.is_empty() {
        return Err(ReleaseDenial::new(
            "E_RELEASE_EMPTY_BASE_CLOSURE",
            "compile_ordered_base_modules requires at least one module",
        ));
    }

    let build_stage = work_root.join("build_stage");
    let cwd = work_root.join("cwd");
    let home = work_root.join("home");
    let tmp = work_root.join("tmp");
    for dir in [&build_stage, &cwd, &home, &tmp] {
        create_empty_private_dir(dir)?;
    }

    let mut compiled: Vec<(String, Vec<u8>)> = Vec::with_capacity(ordered_modules.len());
    let mut seen: BTreeSet<&str> = BTreeSet::new();

    for (idx, &mod_name) in ordered_modules.iter().enumerate() {
        if !seen.insert(mod_name) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_DUPLICATE_BASE_MODULE",
                format!("duplicate module `{mod_name}` in ordered_modules"),
            ));
        }
        let lean_filename = format!("{mod_name}.lean");
        if !snapshot.file_digests().contains_key(&lean_filename) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_SOURCE_MISSING",
                format!(
                    "module `{mod_name}` ({lean_filename}) is absent from approved SourceSnapshot"
                ),
            ));
        }
        let src_path = snapshot.snapshot_dir().join(&lean_filename);
        let tmp_olean = build_stage.join(format!(".{mod_name}.olean.tmp"));
        let final_olean = build_stage.join(format!("{mod_name}.olean"));

        let mut cmd = Command::new(toolchain.lean_bin());
        cmd.arg("-R")
            .arg(snapshot.snapshot_dir())
            .arg("-o")
            .arg(&tmp_olean)
            .arg(&src_path);

        // Strict isolation: EMPTY `LEAN_PATH` for the root module, and ONLY `[build_stage]`
        // (containing strictly the prior modules just compiled from `snapshot`) for dependent
        // modules. NEVER any ambient or external cache directory!
        let lean_paths: Vec<&Path> = if idx == 0 {
            Vec::new()
        } else {
            vec![build_stage.as_path()]
        };
        apply_scrubbed_lean_env_with_paths(
            &mut cmd,
            toolchain.lean_bin(),
            &cwd,
            &home,
            &tmp,
            &lean_paths,
        );

        let out = run_pinned_cmd_bounded(
            cmd,
            timeout_ms.max(180_000),
            &format!("lean -o {mod_name}.olean"),
            MAX_RELEASE_DIAG_OUTPUT_BYTES,
            MAX_RELEASE_DIAG_OUTPUT_BYTES,
        )?;
        if !out.success || out.exit_code != Some(0) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_BASE_COMPILE_FAILED",
                format!(
                    "pinned Lean 4.35 failed cold-compiling base module `{mod_name}` (exit {:?}): {}\n{}",
                    out.exit_code, out.stdout, out.stderr
                ),
            ));
        }

        fs::rename(&tmp_olean, &final_olean).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!(
                    "failed promoting freshly compiled `{}`: {e}",
                    final_olean.display()
                ),
            )
        })?;
        let bytes = fs::read(&final_olean).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!(
                    "failed reading freshly compiled `{}`: {e}",
                    final_olean.display()
                ),
            )
        })?;
        compiled.push((mod_name.to_string(), bytes));
    }

    Ok(compiled)
}

// ============================================================================
// `leanexport` NDJSON DAG Parser + Theorem-Type & Artifact-Bytes Verifier
// ============================================================================

#[derive(Clone, Debug)]
enum ExportExpr {
    BVar(u64),
    Sort,
    Const {
        name: u64,
    },
    App {
        fn_id: u64,
        arg_id: u64,
    },
    Lam {
        body: u64,
    },
    ForallE {
        ty: u64,
        body: u64,
    },
    LetE {
        val: u64,
        body: u64,
    },
    Proj {
        type_name: u64,
        idx: u64,
        struct_id: u64,
    },
    NatVal(String),
    StrVal(String),
    MData {
        expr: u64,
    },
    Other,
}

#[derive(Clone, Debug)]
struct ExportThm {
    level_params_empty: bool,
    type_expr: u64,
}

#[derive(Clone, Debug)]
struct ExportDef {
    level_params_empty: bool,
    value_expr: u64,
}

struct ExportDag {
    names: BTreeMap<u64, String>,
    exprs: BTreeMap<u64, ExportExpr>,
    theorems: BTreeMap<String, ExportThm>,
    defs: BTreeMap<String, ExportDef>,
    axioms: BTreeSet<String>,
    format_version: Option<String>,
}

impl ExportDag {
    fn parse(raw_bytes: &[u8]) -> Result<Self, ReleaseDenial> {
        if raw_bytes.is_empty() {
            return Err(ReleaseDenial::new(
                "E_RELEASE_EXPORT_INVALID",
                "leanexport produced an empty NDJSON output",
            ));
        }

        let mut names: BTreeMap<u64, String> = BTreeMap::from([(0u64, String::new())]);
        let mut exprs: BTreeMap<u64, ExportExpr> = BTreeMap::new();
        let mut theorems: BTreeMap<String, ExportThm> = BTreeMap::new();
        let mut defs: BTreeMap<String, ExportDef> = BTreeMap::new();
        let mut axioms: BTreeSet<String> = BTreeSet::new();
        let mut format_version: Option<String> = None;

        for (line_idx, line_res) in BufReader::new(raw_bytes).lines().enumerate() {
            let line = line_res.map_err(|e| {
                ReleaseDenial::new(
                    "E_RELEASE_EXPORT_INVALID",
                    format!("leanexport NDJSON read error at line {}: {e}", line_idx + 1),
                )
            })?;
            let trimmed = line.trim();
            if trimmed.is_empty() {
                continue;
            }
            let item: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
                ReleaseDenial::new(
                    "E_RELEASE_EXPORT_INVALID",
                    format!("malformed leanexport NDJSON at line {}: {e}", line_idx + 1),
                )
            })?;

            if let Some(ver) = item
                .get("meta")
                .and_then(|m| m.get("format"))
                .and_then(|f| f.get("version"))
                .and_then(|v| v.as_str())
            {
                format_version = Some(ver.to_string());
                continue;
            }

            if let Some(index) = item.get("in").and_then(|v| v.as_u64()) {
                if let Some(part) = item.get("str").or_else(|| item.get("num")) {
                    if let Some(pre_id) = part.get("pre").and_then(|v| v.as_u64()) {
                        if let Some(prefix) = names.get(&pre_id) {
                            if let Some(tail) = part
                                .get("str")
                                .and_then(|v| v.as_str())
                                .map(ToString::to_string)
                                .or_else(|| {
                                    part.get("i").and_then(|v| v.as_u64()).map(|n| n.to_string())
                                })
                            {
                                let full = if prefix.is_empty() {
                                    tail
                                } else {
                                    format!("{prefix}.{tail}")
                                };
                                names.insert(index, full);
                            }
                        }
                    }
                }
                continue;
            }

            if let Some(ie) = item.get("ie").and_then(|v| v.as_u64()) {
                let node = parse_export_expr(&item);
                exprs.insert(ie, node);
                continue;
            }

            if let Some(ax_obj) = item.get("axiom") {
                if let Some(id) = ax_obj.get("name").and_then(|v| v.as_u64()) {
                    if let Some(name) = names.get(&id) {
                        axioms.insert(name.clone());
                    } else {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_EXPORT_INVALID",
                            format!("axiom references unknown name id {id}"),
                        ));
                    }
                }
                continue;
            }

            if let Some(thm_obj) = item.get("thm") {
                let name_id = thm_obj
                    .get("name")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_RELEASE_EXPORT_INVALID", "thm missing integer name")
                    })?;
                let type_expr = thm_obj
                    .get("type")
                    .and_then(|v| v.as_u64())
                    .ok_or_else(|| {
                        ReleaseDenial::new("E_RELEASE_EXPORT_INVALID", "thm missing integer type")
                    })?;
                let level_params_empty = thm_obj
                    .get("levelParams")
                    .and_then(|v| v.as_array())
                    .is_some_and(|arr| arr.is_empty());
                let name = names.get(&name_id).cloned().ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_RELEASE_EXPORT_INVALID",
                        format!("thm references unknown name id {name_id}"),
                    )
                })?;
                if theorems
                    .insert(
                        name.clone(),
                        ExportThm {
                            level_params_empty,
                            type_expr,
                        },
                    )
                    .is_some()
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_EXPORT_INVALID",
                        format!("duplicate theorem declaration `{name}` in leanexport NDJSON"),
                    ));
                }
                continue;
            }

            if let Some(def_obj) = item.get("def") {
                if let (Some(name_id), Some(value_expr)) = (
                    def_obj.get("name").and_then(|v| v.as_u64()),
                    def_obj.get("value").and_then(|v| v.as_u64()),
                ) {
                    if let Some(name) = names.get(&name_id) {
                        let level_params_empty = def_obj
                            .get("levelParams")
                            .and_then(|v| v.as_array())
                            .is_some_and(|arr| arr.is_empty());
                        defs.insert(
                            name.clone(),
                            ExportDef {
                                level_params_empty,
                                value_expr,
                            },
                        );
                    }
                }
            }
        }

        Ok(Self {
            names,
            exprs,
            theorems,
            defs,
            axioms,
            format_version,
        })
    }

    fn strip_mdata(&self, mut id: u64) -> u64 {
        for _ in 0..64 {
            match self.exprs.get(&id) {
                Some(ExportExpr::MData { expr }) => id = *expr,
                _ => break,
            }
        }
        id
    }

    fn const_name(&self, id: u64) -> Option<&str> {
        let id = self.strip_mdata(id);
        match self.exprs.get(&id)? {
            ExportExpr::Const { name } => self.names.get(name).map(String::as_str),
            _ => None,
        }
    }

    fn unfold_app(&self, id: u64) -> (u64, Vec<u64>) {
        let mut cur = self.strip_mdata(id);
        let mut args = Vec::new();
        let mut steps = 0usize;
        while steps < MAX_EXPORT_EXPR_DEPTH {
            match self.exprs.get(&cur) {
                Some(ExportExpr::App { fn_id, arg_id }) => {
                    args.push(*arg_id);
                    cur = self.strip_mdata(*fn_id);
                    steps += 1;
                }
                _ => break,
            }
        }
        args.reverse();
        (cur, args)
    }

    fn peel_foralls(&self, mut id: u64) -> (Vec<u64>, u64) {
        let mut binders = Vec::new();
        for _ in 0..MAX_EXPORT_EXPR_DEPTH {
            id = self.strip_mdata(id);
            match self.exprs.get(&id) {
                Some(ExportExpr::ForallE { ty, body }) => {
                    binders.push(*ty);
                    id = *body;
                }
                _ => break,
            }
        }
        (binders, id)
    }

    fn peel_lets(&self, mut id: u64) -> (Vec<u64>, u64) {
        let mut vals = Vec::new();
        for _ in 0..MAX_EXPORT_EXPR_DEPTH {
            id = self.strip_mdata(id);
            match self.exprs.get(&id) {
                Some(ExportExpr::LetE { val, body }) => {
                    vals.push(*val);
                    id = *body;
                }
                _ => break,
            }
        }
        (vals, id)
    }

    fn peel_exists(&self, mut id: u64) -> (usize, u64) {
        let mut count = 0usize;
        for _ in 0..MAX_EXPORT_EXPR_DEPTH {
            let (head, args) = self.unfold_app(id);
            if self.const_name(head) == Some("Exists") && args.len() == 2 {
                let lam_id = self.strip_mdata(args[1]);
                if let Some(ExportExpr::Lam { body }) = self.exprs.get(&lam_id) {
                    count += 1;
                    id = *body;
                    continue;
                }
            }
            break;
        }
        (count, id)
    }

    fn peel_and_chain(&self, id: u64) -> Vec<u64> {
        let mut out = Vec::new();
        let mut stack = vec![id];
        let mut steps = 0usize;
        while let Some(cur) = stack.pop() {
            if steps >= MAX_EXPORT_EXPR_DEPTH {
                break;
            }
            steps += 1;
            let (head, args) = self.unfold_app(cur);
            if self.const_name(head) == Some("And") && args.len() == 2 {
                stack.push(args[1]);
                stack.push(args[0]);
            } else {
                out.push(cur);
            }
        }
        out
    }

    fn collect_consts(&self, root: u64) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut visited: BTreeSet<u64> = BTreeSet::new();
        let mut stack = vec![root];
        while let Some(id) = stack.pop() {
            if !visited.insert(id) || visited.len() > 200_000 {
                continue;
            }
            match self.exprs.get(&id) {
                Some(ExportExpr::Const { name }) => {
                    if let Some(nm) = self.names.get(name) {
                        out.insert(nm.clone());
                    }
                }
                Some(ExportExpr::App { fn_id, arg_id }) => {
                    stack.push(*fn_id);
                    stack.push(*arg_id);
                }
                Some(ExportExpr::Lam { body }) => {
                    stack.push(*body);
                }
                Some(ExportExpr::ForallE { ty, body }) => {
                    stack.push(*ty);
                    stack.push(*body);
                }
                Some(ExportExpr::LetE { val, body }) => {
                    stack.push(*val);
                    stack.push(*body);
                }
                Some(ExportExpr::Proj {
                    type_name,
                    idx: _,
                    struct_id,
                }) => {
                    if let Some(nm) = self.names.get(type_name) {
                        out.insert(nm.clone());
                    }
                    stack.push(*struct_id);
                }
                Some(ExportExpr::MData { expr }) => {
                    stack.push(*expr);
                }
                Some(ExportExpr::BVar(_))
                | Some(ExportExpr::Sort)
                | Some(ExportExpr::NatVal(_))
                | Some(ExportExpr::StrVal(_))
                | Some(ExportExpr::Other)
                | None => {}
            }
        }
        out
    }

    fn decode_nat_val(&self, id: u64) -> Option<u64> {
        let id = self.strip_mdata(id);
        match self.exprs.get(&id)? {
            ExportExpr::NatVal(s) => s.parse::<u64>().ok(),
            ExportExpr::Const { name } => {
                if self.names.get(name).map(String::as_str) == Some("Nat.zero") {
                    Some(0)
                } else {
                    None
                }
            }
            ExportExpr::App { .. } => {
                let (head, args) = self.unfold_app(id);
                match self.const_name(head) {
                    Some("OfNat.ofNat") if args.len() == 3 && self.const_name(args[0]) == Some("Nat") => {
                        self.decode_nat_val(args[1])
                    }
                    Some("Nat.succ") if args.len() == 1 => {
                        self.decode_nat_val(args[0])?.checked_add(1)
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn decode_uint8_val_in_env(&self, mut id: u64, env: &Rc<ByteEvalEnv>) -> Option<u8> {
        let mut cur_env = Rc::clone(env);
        for _ in 0..MAX_EXPORT_EXPR_DEPTH {
            id = self.strip_mdata(id);
            match self.exprs.get(&id)? {
                ExportExpr::BVar(idx) => {
                    let (val_id, val_env) = cur_env.lookup(*idx)?;
                    id = val_id;
                    cur_env = val_env;
                    continue;
                }
                ExportExpr::LetE { val, body } => {
                    let next_env = Rc::new(ByteEvalEnv::Cons {
                        val_id: *val,
                        val_env: Rc::clone(&cur_env),
                        parent: cur_env,
                    });
                    id = *body;
                    cur_env = next_env;
                    continue;
                }
                _ => break,
            }
        }
        let (head, args) = self.unfold_app(id);
        match self.const_name(head) {
            Some("OfNat.ofNat")
                if args.len() == 3 && self.const_name(args[0]) == Some("UInt8") =>
            {
                let v = self.decode_nat_val(args[1])?;
                u8::try_from(v).ok()
            }
            Some("UInt8.ofNat") if args.len() == 1 => {
                let v = self.decode_nat_val(args[0])?;
                u8::try_from(v).ok()
            }
            _ => None,
        }
    }

    /// Iteratively decode a `List UInt8` or `List (List UInt8)` expression (supporting `List.nil`,
    /// `List.cons`, `List.flatten`, `HAppend.hAppend`, `List.append`, Lean 4.35 `letE`+`BVar`
    /// balanced list-literal sharing trees, and monomorphic `def` aliases) into raw bytes.
    fn decode_bytes_expr(&self, root: u64, is_chunked_list: bool) -> Result<Vec<u8>, ReleaseDenial> {
        let nil_env = Rc::new(ByteEvalEnv::Nil);
        // Explicit stack of `(expr_id, expect_chunked, lexical_env)` processed left-to-right.
        let mut stack: Vec<(u64, bool, Rc<ByteEvalEnv>)> =
            vec![(root, is_chunked_list, Rc::clone(&nil_env))];
        let mut out: Vec<u8> = Vec::new();
        let mut steps = 0usize;
        let max_steps = MAX_DECODED_EXPORT_BYTES.saturating_mul(32);

        while let Some((cur_id, chunked, env)) = stack.pop() {
            steps += 1;
            if steps > max_steps {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_EXPORT_BYTES_MISMATCH",
                    "exported byte-list expression exceeded decode step bound",
                ));
            }
            let stripped = self.strip_mdata(cur_id);
            match self.exprs.get(&stripped) {
                Some(ExportExpr::LetE { val, body }) => {
                    let next_env = Rc::new(ByteEvalEnv::Cons {
                        val_id: *val,
                        val_env: Rc::clone(&env),
                        parent: env,
                    });
                    stack.push((*body, chunked, next_env));
                    continue;
                }
                Some(ExportExpr::BVar(idx)) => {
                    let (val_id, val_env) = env.lookup(*idx).ok_or_else(|| {
                        ReleaseDenial::new(
                            "E_RELEASE_EXPORT_BYTES_MISMATCH",
                            format!("unbound BVar({idx}) while decoding exported byte-list"),
                        )
                    })?;
                    stack.push((val_id, chunked, val_env));
                    continue;
                }
                _ => {}
            }

            let (head, args) = self.unfold_app(stripped);
            match self.const_name(head) {
                Some("List.nil") if args.len() == 1 => {}
                Some("List.cons") if args.len() == 3 => {
                    if chunked {
                        // Tail first so head chunk is popped and decoded first!
                        stack.push((args[2], true, Rc::clone(&env)));
                        stack.push((args[1], false, env));
                    } else {
                        let byte = self.decode_uint8_val_in_env(args[1], &env).ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_RELEASE_EXPORT_BYTES_MISMATCH",
                                "exported byte-list contains non-literal UInt8 element",
                            )
                        })?;
                        if out.len() >= MAX_DECODED_EXPORT_BYTES {
                            return Err(ReleaseDenial::new(
                                "E_RELEASE_EXPORT_BYTES_MISMATCH",
                                "exported byte-list exceeds maximum allowed size",
                            ));
                        }
                        out.push(byte);
                        stack.push((args[2], false, env));
                    }
                }
                Some("List.flatten") if !chunked && args.len() == 2 => {
                    stack.push((args[1], true, env));
                }
                Some("HAppend.hAppend") if args.len() == 6 => {
                    // Push RHS then LHS so LHS is decoded first!
                    stack.push((args[5], chunked, Rc::clone(&env)));
                    stack.push((args[4], chunked, env));
                }
                Some("List.append") if args.len() == 3 => {
                    stack.push((args[2], chunked, Rc::clone(&env)));
                    stack.push((args[1], chunked, env));
                }
                Some(def_name) if args.is_empty() => {
                    if let Some(def) = self.defs.get(def_name) {
                        if def.level_params_empty {
                            stack.push((def.value_expr, chunked, Rc::clone(&nil_env)));
                            continue;
                        }
                    }
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_EXPORT_BYTES_MISMATCH",
                        format!(
                            "unexpected constant `{def_name}` while decoding exported byte-list"
                        ),
                    ));
                }
                other => {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_EXPORT_BYTES_MISMATCH",
                        format!(
                            "unexpected expression head `{}` while decoding exported byte-list",
                            other.unwrap_or("<non-const>")
                        ),
                    ));
                }
            }
        }

        Ok(out)
    }

    fn verify_theorem_spec(&self, spec: &ExpectedTheoremSpec) -> Result<(), ReleaseDenial> {
        let thm_name = spec.name();
        let thm = self.theorems.get(thm_name).ok_or_else(|| {
            ReleaseDenial::new(
                "E_RELEASE_THEOREM_MISSING",
                format!("leanexport NDJSON omits required theorem `{thm_name}`"),
            )
        })?;
        if !thm.level_params_empty {
            return Err(ReleaseDenial::new(
                "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                format!("theorem `{thm_name}` has non-empty universe levelParams"),
            ));
        }

        match spec {
            ExpectedTheoremSpec::ExactListUInt8Eq {
                name,
                lhs_const,
                rhs_const,
            } => {
                let (head, args) = self.unfold_app(thm.type_expr);
                if self.const_name(head) != Some("Eq") || args.len() != 3 {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!("theorem `{name}` type is not an `Eq` equality"),
                    ));
                }
                let (ty_head, ty_args) = self.unfold_app(args[0]);
                if self.const_name(ty_head) != Some("List")
                    || ty_args.len() != 1
                    || self.const_name(ty_args[0]) != Some("UInt8")
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!("theorem `{name}` equality type is not `List UInt8`"),
                    ));
                }
                if self.const_name(args[1]) != Some(lhs_const.as_str())
                    || self.const_name(args[2]) != Some(rhs_const.as_str())
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{name}` expected `{lhs_const} = {rhs_const}`, got `{:?} = {:?}`",
                            self.const_name(args[1]),
                            self.const_name(args[2])
                        ),
                    ));
                }
                Ok(())
            }
            ExpectedTheoremSpec::ExactConstEq {
                name,
                ty_head_const,
                lhs_const,
                rhs_const,
            } => {
                let (head, args) = self.unfold_app(thm.type_expr);
                if self.const_name(head) != Some("Eq") || args.len() != 3 {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!("theorem `{name}` type is not an `Eq` equality"),
                    ));
                }
                let (ty_head, _ty_args) = self.unfold_app(args[0]);
                if self.const_name(ty_head) != Some(ty_head_const.as_str()) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{name}` equality type head `{:?}` disagrees with expected `{ty_head_const}`",
                            self.const_name(ty_head)
                        ),
                    ));
                }
                if self.const_name(args[1]) != Some(lhs_const.as_str())
                    || self.const_name(args[2]) != Some(rhs_const.as_str())
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{name}` expected `{lhs_const} = {rhs_const}`, got `{:?} = {:?}`",
                            self.const_name(args[1]),
                            self.const_name(args[2])
                        ),
                    ));
                }
                Ok(())
            }
            ExpectedTheoremSpec::ExactEqExpr {
                name,
                ty_head_const,
                lhs,
                rhs,
            } => {
                let (head, args) = self.unfold_app(thm.type_expr);
                if self.const_name(head) != Some("Eq") || args.len() != 3 {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!("theorem `{name}` type is not an `Eq` equality"),
                    ));
                }
                let (ty_head, _ty_args) = self.unfold_app(args[0]);
                if self.const_name(ty_head) != Some(ty_head_const.as_str()) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{name}` equality type head `{:?}` disagrees with expected `{ty_head_const}`",
                            self.const_name(ty_head)
                        ),
                    ));
                }
                self.verify_expr_spec(name, "ExactEqExpr LHS", args[1], lhs)?;
                self.verify_expr_spec(name, "ExactEqExpr RHS", args[2], rhs)?;
                Ok(())
            }
            ExpectedTheoremSpec::ExactBoolAppEqTrue {
                name,
                validator_const,
                arg_consts,
            } => {
                let (head, args) = self.unfold_app(thm.type_expr);
                if self.const_name(head) != Some("Eq") || args.len() != 3 {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!("theorem `{name}` type is not `Eq Bool (...) Bool.true`"),
                    ));
                }
                if self.const_name(args[0]) != Some("Bool")
                    || self.const_name(args[2]) != Some("Bool.true")
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!("theorem `{name}` is not a `... = Bool.true` Bool equality"),
                    ));
                }
                let (lhs_head, lhs_args) = self.unfold_app(args[1]);
                if self.const_name(lhs_head) != Some(validator_const.as_str())
                    || lhs_args.len() != arg_consts.len()
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{name}` LHS head `{:?}` (arity {}) disagrees with expected `{validator_const}` (arity {})",
                            self.const_name(lhs_head),
                            lhs_args.len(),
                            arg_consts.len()
                        ),
                    ));
                }
                for (idx, (actual_arg, expected_arg)) in
                    lhs_args.iter().zip(arg_consts.iter()).enumerate()
                {
                    if self.const_name(*actual_arg) != Some(expected_arg.as_str()) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{name}` arg {idx} `{:?}` disagrees with expected `{expected_arg}`",
                                self.const_name(*actual_arg)
                            ),
                        ));
                    }
                }
                Ok(())
            }
            ExpectedTheoremSpec::ExactConstApp {
                name,
                head_const,
                arg_consts,
            } => {
                let (head, args) = self.unfold_app(thm.type_expr);
                if self.const_name(head) != Some(head_const.as_str())
                    || args.len() != arg_consts.len()
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{name}` head `{:?}` (arity {}) disagrees with expected `{head_const}` (arity {})",
                            self.const_name(head),
                            args.len(),
                            arg_consts.len()
                        ),
                    ));
                }
                for (idx, (actual_arg, expected_arg)) in
                    args.iter().zip(arg_consts.iter()).enumerate()
                {
                    if self.const_name(*actual_arg) != Some(expected_arg.as_str()) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{name}` arg {idx} `{:?}` disagrees with expected `{expected_arg}`",
                                self.const_name(*actual_arg)
                            ),
                        ));
                    }
                }
                Ok(())
            }
            ExpectedTheoremSpec::StructuredProp {
                name,
                expected_leading_foralls,
                expected_let_consts,
                expected_inner_foralls,
                expected_exists_count,
                expected_body_head,
                expected_conjuncts,
                required_consts_anywhere,
            } => {
                let (binders, after_foralls) = self.peel_foralls(thm.type_expr);
                if binders.len() != expected_leading_foralls.len() {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{name}` has {} leading binders, expected {}",
                            binders.len(),
                            expected_leading_foralls.len()
                        ),
                    ));
                }
                for (idx, (actual_ty, expected_binder)) in binders
                    .iter()
                    .zip(expected_leading_foralls.iter())
                    .enumerate()
                {
                    self.verify_binder(name, idx, *actual_ty, expected_binder)?;
                }

                let (let_vals, after_lets) = self.peel_lets(after_foralls);
                if let_vals.len() != expected_let_consts.len() {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{name}` has {} let-bindings, expected {}",
                            let_vals.len(),
                            expected_let_consts.len()
                        ),
                    ));
                }
                for (idx, (actual_val, req_consts)) in let_vals
                    .iter()
                    .zip(expected_let_consts.iter())
                    .enumerate()
                {
                    let found = self.collect_consts(*actual_val);
                    for req in req_consts {
                        if !found.contains(req) {
                            return Err(ReleaseDenial::new(
                                "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                                format!(
                                    "theorem `{name}` let-binding {idx} omits required constant `{req}`"
                                ),
                            ));
                        }
                    }
                }

                let (inner_binders, after_inner_foralls) = self.peel_foralls(after_lets);
                if inner_binders.len() != *expected_inner_foralls {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{name}` has {} inner forall binders, expected {}",
                            inner_binders.len(),
                            expected_inner_foralls
                        ),
                    ));
                }

                let (exists_count, prop_body) = self.peel_exists(after_inner_foralls);
                if exists_count != *expected_exists_count {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{name}` has {exists_count} existential quantifiers, expected {expected_exists_count}"
                        ),
                    ));
                }

                if let Some(ref exp_head) = expected_body_head {
                    let (head, _args) = self.unfold_app(prop_body);
                    if self.const_name(head) != Some(exp_head.as_str()) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{name}` body head `{:?}` disagrees with expected `{exp_head}`",
                                self.const_name(head)
                            ),
                        ));
                    }
                }

                if !expected_conjuncts.is_empty() {
                    let actual_conjuncts = self.peel_and_chain(prop_body);
                    if actual_conjuncts.len() != expected_conjuncts.len() {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{name}` has {} conjuncts, expected {}",
                                actual_conjuncts.len(),
                                expected_conjuncts.len()
                            ),
                        ));
                    }
                    for (idx, (actual_conj, exp_conj)) in actual_conjuncts
                        .iter()
                        .zip(expected_conjuncts.iter())
                        .enumerate()
                    {
                        self.verify_conjunct(name, idx, *actual_conj, exp_conj)?;
                    }
                }

                let all_consts = self.collect_consts(thm.type_expr);
                for req in required_consts_anywhere {
                    if !all_consts.contains(req) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{name}` exported type omits required constant `{req}`"
                            ),
                        ));
                    }
                }

                Ok(())
            }
        }
    }

    fn verify_binder(
        &self,
        thm_name: &str,
        idx: usize,
        actual_ty: u64,
        spec: &ExpectedBinderSpec,
    ) -> Result<(), ReleaseDenial> {
        let ty_id = self.strip_mdata(actual_ty);
        match spec {
            ExpectedBinderSpec::Arrow { required_consts } => {
                if !matches!(self.exprs.get(&ty_id), Some(ExportExpr::ForallE { .. })) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!("theorem `{thm_name}` binder {idx} is not a function arrow"),
                    ));
                }
                let found = self.collect_consts(ty_id);
                for req in required_consts {
                    if !found.contains(req) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{thm_name}` binder {idx} omits required constant `{req}`"
                            ),
                        ));
                    }
                }
                Ok(())
            }
            ExpectedBinderSpec::AppHead {
                head_const,
                required_consts,
            } => {
                let (head, _args) = self.unfold_app(ty_id);
                if self.const_name(head) != Some(head_const.as_str()) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` binder {idx} head `{:?}` disagrees with expected `{head_const}`",
                            self.const_name(head)
                        ),
                    ));
                }
                let found = self.collect_consts(ty_id);
                for req in required_consts {
                    if !found.contains(req) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{thm_name}` binder {idx} omits required constant `{req}`"
                            ),
                        ));
                    }
                }
                Ok(())
            }
            ExpectedBinderSpec::NatLeLowerBound { expected_lhs_nat } => {
                let (head, args) = self.unfold_app(ty_id);
                if self.const_name(head) != Some("LE.le")
                    || args.len() != 4
                    || self.const_name(args[0]) != Some("Nat")
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!("theorem `{thm_name}` binder {idx} is not a `Nat` `≤` bound"),
                    ));
                }
                let actual_lhs = self.decode_nat_val(args[2]);
                if actual_lhs != Some(*expected_lhs_nat) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` binder {idx} lower bound `{actual_lhs:?}` disagrees with expected `{expected_lhs_nat}`"
                        ),
                    ));
                }
                Ok(())
            }
            ExpectedBinderSpec::ExactExpr(expr_spec) => {
                self.verify_expr_spec(thm_name, &format!("binder {idx}"), ty_id, expr_spec)
            }
        }
    }

    fn decode_bitvec_lit(&self, id: u64) -> Option<(u64, u64)> {
        let (head, args) = self.unfold_app(id);
        match self.const_name(head) {
            Some("BitVec.ofNat") if args.len() == 2 => {
                Some((self.decode_nat_val(args[0])?, self.decode_nat_val(args[1])?))
            }
            Some("OfNat.ofNat") if args.len() == 3 => {
                let (ty_head, ty_args) = self.unfold_app(args[0]);
                if self.const_name(ty_head) == Some("BitVec") && ty_args.len() == 1 {
                    Some((
                        self.decode_nat_val(ty_args[0])?,
                        self.decode_nat_val(args[1])?,
                    ))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn describe_expr_brief(&self, id: u64) -> String {
        let stripped = self.strip_mdata(id);
        match self.exprs.get(&stripped) {
            Some(ExportExpr::BVar(b)) => format!("BVar({b})"),
            Some(ExportExpr::Sort) => "Sort".to_string(),
            Some(ExportExpr::Const { name }) => format!(
                "Const({})",
                self.names.get(name).map(String::as_str).unwrap_or("?")
            ),
            Some(ExportExpr::App { .. }) => {
                let (head, args) = self.unfold_app(stripped);
                let h = match self.exprs.get(&head) {
                    Some(ExportExpr::Const { name }) => {
                        self.names.get(name).map(String::as_str).unwrap_or("?").to_string()
                    }
                    Some(ExportExpr::BVar(b)) => format!("BVar({b})"),
                    _ => "<expr>".to_string(),
                };
                format!("App({h}, arity={})", args.len())
            }
            Some(ExportExpr::Lam { .. }) => "Lam(...)".to_string(),
            Some(ExportExpr::ForallE { .. }) => "ForallE(...)".to_string(),
            Some(ExportExpr::LetE { .. }) => "LetE(...)".to_string(),
            Some(ExportExpr::Proj {
                type_name,
                idx,
                struct_id: _,
            }) => format!(
                "Proj({}#{idx})",
                self.names.get(type_name).map(String::as_str).unwrap_or("?")
            ),
            Some(ExportExpr::NatVal(s)) => format!("NatVal({s})"),
            Some(ExportExpr::StrVal(s)) => format!("StrVal({s:?})"),
            Some(ExportExpr::MData { .. }) => "MData".to_string(),
            Some(ExportExpr::Other) | None => "<other>".to_string(),
        }
    }

    fn verify_expr_spec(
        &self,
        thm_name: &str,
        context: &str,
        expr_id: u64,
        spec: &ExpectedExprSpec,
    ) -> Result<(), ReleaseDenial> {
        let id = self.strip_mdata(expr_id);
        match spec {
            ExpectedExprSpec::Const(expected) => {
                if self.const_name(id) != Some(expected.as_str()) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: expected Const(`{expected}`), got `{}`",
                            self.describe_expr_brief(id)
                        ),
                    ));
                }
                Ok(())
            }
            ExpectedExprSpec::BVar(expected_idx) => match self.exprs.get(&id) {
                Some(ExportExpr::BVar(actual)) if *actual == *expected_idx => Ok(()),
                _ => Err(ReleaseDenial::new(
                    "E_RELEASE_THEOREM_TYPE_MISMATCH",
                    format!(
                        "theorem `{thm_name}` {context}: expected BVar({expected_idx}), got `{}`",
                        self.describe_expr_brief(id)
                    ),
                )),
            },
            ExpectedExprSpec::NatLit(expected_nat) => {
                let actual = self.decode_nat_val(id);
                if actual != Some(*expected_nat) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: expected Nat literal `{expected_nat}`, got `{actual:?}` (`{}`)",
                            self.describe_expr_brief(id)
                        ),
                    ));
                }
                Ok(())
            }
            ExpectedExprSpec::AnyNatLit => {
                if self.decode_nat_val(id).is_none() {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: expected concrete Nat literal, got `{}`",
                            self.describe_expr_brief(id)
                        ),
                    ));
                }
                Ok(())
            }
            ExpectedExprSpec::StrLit(expected_str) => match self.exprs.get(&id) {
                Some(ExportExpr::StrVal(actual)) if actual == expected_str => Ok(()),
                _ => Err(ReleaseDenial::new(
                    "E_RELEASE_THEOREM_TYPE_MISMATCH",
                    format!(
                        "theorem `{thm_name}` {context}: expected StrVal({expected_str:?}), got `{}`",
                        self.describe_expr_brief(id)
                    ),
                )),
            },
            ExpectedExprSpec::ProofOrInstanceWildcard => Ok(()),
            ExpectedExprSpec::BitVecLit { width, val } => {
                let actual = self.decode_bitvec_lit(id);
                if actual != Some((*width, *val)) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: expected BitVec literal `{val}#{width}`, got `{actual:?}` (`{}`)",
                            self.describe_expr_brief(id)
                        ),
                    ));
                }
                Ok(())
            }
            ExpectedExprSpec::App {
                head_const,
                exact_arity,
                tail_args,
                required_consts,
            } => {
                let (head, args) = self.unfold_app(id);
                if self.const_name(head) != Some(head_const.as_str()) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: expected App head `{head_const}`, got `{}`",
                            self.describe_expr_brief(id)
                        ),
                    ));
                }
                if let Some(exp_arity) = exact_arity {
                    if args.len() != *exp_arity {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_TYPE_MISMATCH",
                            format!(
                                "theorem `{thm_name}` {context}: App `{head_const}` arity {} disagrees with expected {exp_arity}",
                                args.len()
                            ),
                        ));
                    }
                }
                if args.len() < tail_args.len() {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: App `{head_const}` has {} args, fewer than {} required tail args",
                            args.len(),
                            tail_args.len()
                        ),
                    ));
                }
                let start = args.len() - tail_args.len();
                for (offset, (actual_arg, exp_arg)) in
                    args[start..].iter().zip(tail_args.iter()).enumerate()
                {
                    self.verify_expr_spec(
                        thm_name,
                        &format!("{context}.{head_const}.arg[{}]", start + offset),
                        *actual_arg,
                        exp_arg,
                    )?;
                }
                if !required_consts.is_empty() {
                    let found = self.collect_consts(id);
                    for req in required_consts {
                        if !found.contains(req) {
                            return Err(ReleaseDenial::new(
                                "E_RELEASE_THEOREM_TYPE_MISMATCH",
                                format!(
                                    "theorem `{thm_name}` {context}: operand omits required constant `{req}`"
                                ),
                            ));
                        }
                    }
                }
                Ok(())
            }
            ExpectedExprSpec::BVarApp {
                fn_bvar,
                args: exp_args,
            } => {
                let (head, actual_args) = self.unfold_app(id);
                let head_stripped = self.strip_mdata(head);
                if !matches!(self.exprs.get(&head_stripped), Some(ExportExpr::BVar(b)) if *b == *fn_bvar)
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: expected BVar({fn_bvar}) application head, got `{}`",
                            self.describe_expr_brief(id)
                        ),
                    ));
                }
                if actual_args.len() != exp_args.len() {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: BVar({fn_bvar}) application arity {} disagrees with expected {}",
                            actual_args.len(),
                            exp_args.len()
                        ),
                    ));
                }
                for (i, (actual_arg, exp_arg)) in actual_args.iter().zip(exp_args.iter()).enumerate()
                {
                    self.verify_expr_spec(
                        thm_name,
                        &format!("{context}.bvar({fn_bvar}).arg[{i}]"),
                        *actual_arg,
                        exp_arg,
                    )?;
                }
                Ok(())
            }
        }
    }

    fn verify_conjunct(
        &self,
        thm_name: &str,
        idx: usize,
        actual_conj: u64,
        spec: &ExpectedConjunctSpec,
    ) -> Result<(), ReleaseDenial> {
        let conj_id = self.strip_mdata(actual_conj);
        match spec {
            ExpectedConjunctSpec::AppHead {
                head_const,
                required_consts,
            } => {
                let (head, _args) = self.unfold_app(conj_id);
                if self.const_name(head) != Some(head_const.as_str()) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` conjunct {idx} head `{:?}` disagrees with expected `{head_const}`",
                            self.const_name(head)
                        ),
                    ));
                }
                let found = self.collect_consts(conj_id);
                for req in required_consts {
                    if !found.contains(req) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{thm_name}` conjunct {idx} omits required constant `{req}`"
                            ),
                        ));
                    }
                }
                Ok(())
            }
            ExpectedConjunctSpec::ExactExpr(expr_spec) => {
                self.verify_expr_spec(thm_name, &format!("conjunct {idx}"), conj_id, expr_spec)
            }
            ExpectedConjunctSpec::EqOperands { lhs, rhs } => {
                let (head, args) = self.unfold_app(conj_id);
                if self.const_name(head) != Some("Eq") || args.len() != 3 {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` conjunct {idx} expected `Eq _ lhs rhs`, got `{}`",
                            self.describe_expr_brief(conj_id)
                        ),
                    ));
                }
                self.verify_expr_spec(thm_name, &format!("conjunct {idx} Eq LHS"), args[1], lhs)?;
                self.verify_expr_spec(thm_name, &format!("conjunct {idx} Eq RHS"), args[2], rhs)?;
                Ok(())
            }
            ExpectedConjunctSpec::ForallEqOperands {
                binder_count,
                required_consts,
                lhs,
                rhs,
            } => {
                let (binders, body) = self.peel_foralls(conj_id);
                if binders.len() != *binder_count {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` conjunct {idx} expected {binder_count} forall binder(s), got {}",
                            binders.len()
                        ),
                    ));
                }
                let found = self.collect_consts(conj_id);
                for req in required_consts {
                    if !found.contains(req) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_TYPE_MISMATCH",
                            format!(
                                "theorem `{thm_name}` conjunct {idx} omits required constant `{req}`"
                            ),
                        ));
                    }
                }
                let (head, args) = self.unfold_app(body);
                if self.const_name(head) != Some("Eq") || args.len() != 3 {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` conjunct {idx} forall body expected `Eq _ lhs rhs`, got `{}`",
                            self.describe_expr_brief(body)
                        ),
                    ));
                }
                self.verify_expr_spec(
                    thm_name,
                    &format!("conjunct {idx} forall Eq LHS"),
                    args[1],
                    lhs,
                )?;
                self.verify_expr_spec(
                    thm_name,
                    &format!("conjunct {idx} forall Eq RHS"),
                    args[2],
                    rhs,
                )?;
                Ok(())
            }
            ExpectedConjunctSpec::NatLeUpperBound {
                expected_lhs,
                expected_rhs_nat,
                required_consts,
            } => {
                let (head, args) = self.unfold_app(conj_id);
                if self.const_name(head) != Some("LE.le")
                    || args.len() != 4
                    || self.const_name(args[0]) != Some("Nat")
                {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!("theorem `{thm_name}` conjunct {idx} is not a `Nat` `≤` upper bound"),
                    ));
                }
                if let Some(lhs_spec) = expected_lhs {
                    self.verify_expr_spec(
                        thm_name,
                        &format!("conjunct {idx} NatLe LHS"),
                        args[2],
                        lhs_spec,
                    )?;
                }
                let actual_rhs = self.decode_nat_val(args[3]);
                if actual_rhs != Some(*expected_rhs_nat) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` conjunct {idx} upper bound `{actual_rhs:?}` disagrees with expected `{expected_rhs_nat}`"
                        ),
                    ));
                }
                let found = self.collect_consts(conj_id);
                for req in required_consts {
                    if !found.contains(req) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{thm_name}` conjunct {idx} omits required constant `{req}`"
                            ),
                        ));
                    }
                }
                Ok(())
            }
            ExpectedConjunctSpec::AppWithNatArg {
                head_const,
                nat_arg_index,
                expected_nat,
                required_consts,
            } => {
                let (head, args) = self.unfold_app(conj_id);
                if self.const_name(head) != Some(head_const.as_str()) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` conjunct {idx} head `{:?}` disagrees with expected `{head_const}`",
                            self.const_name(head)
                        ),
                    ));
                }
                let actual_nat = args.get(*nat_arg_index).and_then(|a| self.decode_nat_val(*a));
                if actual_nat != Some(*expected_nat) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` conjunct {idx} arg {nat_arg_index} `{actual_nat:?}` disagrees with expected `{expected_nat}`"
                        ),
                    ));
                }
                let found = self.collect_consts(conj_id);
                for req in required_consts {
                    if !found.contains(req) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{thm_name}` conjunct {idx} omits required constant `{req}`"
                            ),
                        ));
                    }
                }
                Ok(())
            }
            ExpectedConjunctSpec::Forall { required_consts } => {
                if !matches!(self.exprs.get(&conj_id), Some(ExportExpr::ForallE { .. })) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!("theorem `{thm_name}` conjunct {idx} is not a `forall` proposition"),
                    ));
                }
                let found = self.collect_consts(conj_id);
                for req in required_consts {
                    if !found.contains(req) {
                        return Err(ReleaseDenial::new(
                            "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                            format!(
                                "theorem `{thm_name}` conjunct {idx} omits required constant `{req}`"
                            ),
                        ));
                    }
                }
                Ok(())
            }
        }
    }

    fn verify_byte_def_spec(&self, spec: &ExpectedByteDefSpec) -> Result<(), ReleaseDenial> {
        let ExpectedByteDefSpec {
            ref def_name,
            is_chunked_list,
            ref expected_bytes,
        } = *spec;

        let def = self.defs.get(def_name).ok_or_else(|| {
            ReleaseDenial::new(
                "E_RELEASE_EXPORT_BYTES_MISMATCH",
                format!("leanexport NDJSON omits required artifact byte definition `{def_name}`"),
            )
        })?;
        if !def.level_params_empty {
            return Err(ReleaseDenial::new(
                "E_RELEASE_EXPORT_BYTES_MISMATCH",
                format!("artifact byte definition `{def_name}` has non-empty universe levelParams"),
            ));
        }
        let decoded = self.decode_bytes_expr(def.value_expr, is_chunked_list)?;
        if decoded != *expected_bytes {
            return Err(ReleaseDenial::new(
                "E_RELEASE_EXPORT_BYTES_MISMATCH",
                format!(
                    "exported artifact definition `{def_name}` decoded to {} bytes (blake3 `{}`), disagreeing with bound artifact {} bytes (blake3 `{}`)",
                    decoded.len(),
                    blake3::hash(&decoded).to_hex(),
                    expected_bytes.len(),
                    blake3::hash(expected_bytes).to_hex()
                ),
            ));
        }
        Ok(())
    }
}

enum ByteEvalEnv {
    Nil,
    Cons {
        val_id: u64,
        val_env: Rc<ByteEvalEnv>,
        parent: Rc<ByteEvalEnv>,
    },
}

impl ByteEvalEnv {
    fn lookup(&self, mut idx: u64) -> Option<(u64, Rc<ByteEvalEnv>)> {
        let mut cur = self;
        loop {
            match cur {
                Self::Nil => return None,
                Self::Cons {
                    val_id,
                    val_env,
                    parent,
                } => {
                    if idx == 0 {
                        return Some((*val_id, Rc::clone(val_env)));
                    }
                    idx -= 1;
                    cur = parent;
                }
            }
        }
    }
}

fn parse_export_expr(item: &serde_json::Value) -> ExportExpr {
    if let Some(v) = item.get("bvar").and_then(|v| v.as_u64()) {
        return ExportExpr::BVar(v);
    }
    if item.get("sort").and_then(|v| v.as_u64()).is_some() {
        return ExportExpr::Sort;
    }
    if let Some(c) = item.get("const") {
        if let Some(name) = c.get("name").and_then(|v| v.as_u64()) {
            return ExportExpr::Const { name };
        }
    }
    if let Some(a) = item.get("app") {
        if let (Some(fn_id), Some(arg_id)) = (
            a.get("fn").and_then(|v| v.as_u64()),
            a.get("arg").and_then(|v| v.as_u64()),
        ) {
            return ExportExpr::App { fn_id, arg_id };
        }
    }
    if let Some(l) = item.get("lam") {
        if let Some(body) = l.get("body").and_then(|v| v.as_u64()) {
            return ExportExpr::Lam { body };
        }
    }
    if let Some(f) = item.get("forallE") {
        if let (Some(ty), Some(body)) = (
            f.get("type").and_then(|v| v.as_u64()),
            f.get("body").and_then(|v| v.as_u64()),
        ) {
            return ExportExpr::ForallE { ty, body };
        }
    }
    if let Some(le) = item.get("letE") {
        if let (Some(val), Some(body)) = (
            le.get("value").and_then(|v| v.as_u64()),
            le.get("body").and_then(|v| v.as_u64()),
        ) {
            return ExportExpr::LetE { val, body };
        }
    }
    if let Some(pr) = item.get("proj") {
        if let (Some(type_name), Some(idx), Some(struct_id)) = (
            pr.get("typeName").and_then(|v| v.as_u64()),
            pr.get("idx").and_then(|v| v.as_u64()),
            pr.get("struct").and_then(|v| v.as_u64()),
        ) {
            return ExportExpr::Proj {
                type_name,
                idx,
                struct_id,
            };
        }
    }
    if let Some(s) = item.get("natVal").and_then(|v| v.as_str()) {
        return ExportExpr::NatVal(s.to_string());
    }
    if let Some(s) = item.get("strVal").and_then(|v| v.as_str()) {
        return ExportExpr::StrVal(s.to_string());
    }
    if let Some(md) = item.get("mdata") {
        if let Some(expr) = md.get("expr").and_then(|v| v.as_u64()) {
            return ExportExpr::MData { expr };
        }
    }
    ExportExpr::Other
}

/// Inspect the ACTUAL `leanexport` NDJSON bytes that `nanoda_bin` will consume and verify:
/// 1. `meta.format.version` is present
/// 2. EVERY `ExpectedTheoremSpec` matches the exported theorem's name AND type AST
/// 3. EVERY `ExpectedByteDefSpec` matches the exported `def` value byte-for-byte
/// 4. EVERY `axiom` in the export closure is in `RELEASE_PERMITTED_AXIOMS`
pub(super) fn inspect_and_verify_export_ndjson(
    raw_bytes: &[u8],
    expected_theorems: &[ExpectedTheoremSpec],
    expected_byte_defs: &[ExpectedByteDefSpec],
) -> Result<VerifiedExportSummary, ReleaseDenial> {
    if expected_theorems.is_empty() {
        return Err(ReleaseDenial::new(
            "E_RELEASE_THEOREM_MISSING",
            "expected_theorems must contain at least one release obligation",
        ));
    }
    let dag = ExportDag::parse(raw_bytes)?;
    let format_version = dag.format_version.clone().ok_or_else(|| {
        ReleaseDenial::new(
            "E_RELEASE_EXPORT_INVALID",
            "leanexport NDJSON missing meta.format.version",
        )
    })?;

    let mut verified_theorems = Vec::with_capacity(expected_theorems.len());
    for spec in expected_theorems {
        dag.verify_theorem_spec(spec)?;
        verified_theorems.push(spec.name().to_string());
    }

    for byte_spec in expected_byte_defs {
        dag.verify_byte_def_spec(byte_spec)?;
    }

    for ax in &dag.axioms {
        if !RELEASE_PERMITTED_AXIOMS.contains(&ax.as_str()) {
            return Err(ReleaseDenial::new(
                "E_RELEASE_FORBIDDEN_AXIOM",
                format!("leanexport closure declares forbidden axiom `{ax}`"),
            ));
        }
    }
    let ordered_axioms: Vec<String> = RELEASE_PERMITTED_AXIOMS
        .iter()
        .filter(|a| dag.axioms.contains(**a))
        .map(|a| (*a).to_string())
        .collect();

    Ok(VerifiedExportSummary {
        format_version,
        exported_bytes: raw_bytes.len(),
        export_blake3: *blake3::hash(raw_bytes).as_bytes(),
        axioms: ordered_axioms,
        verified_theorems,
    })
}

// ============================================================================
// Lean `#print axioms`, `nanoda_bin`, and `leanchecker-paranoid` Output Parsers
// ============================================================================

pub(super) fn parse_and_audit_print_axioms(
    stdout: &str,
    target_theorem: &str,
) -> Result<Vec<String>, ReleaseDenial> {
    let header_none = format!("'{target_theorem}' does not depend on any axioms");
    let header_deps = format!("'{target_theorem}' depends on axioms: [");
    let mut found = false;
    let mut axioms = BTreeSet::new();

    let lines: Vec<&str> = stdout.lines().collect();
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed == header_none {
            found = true;
            i += 1;
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix(&header_deps) {
            let mut combined = rest.to_string();
            while !combined.trim_end().ends_with(']') {
                i += 1;
                if i >= lines.len() {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_AXIOM_AUDIT_FAILED",
                        format!("malformed #print axioms line for `{target_theorem}`: `{trimmed}`"),
                    ));
                }
                let next_trimmed = lines[i].trim();
                if next_trimmed.is_empty() || next_trimmed.starts_with('\'') {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_AXIOM_AUDIT_FAILED",
                        format!("malformed #print axioms line for `{target_theorem}`: `{trimmed}`"),
                    ));
                }
                combined.push(' ');
                combined.push_str(next_trimmed);
            }
            let Some(inside) = combined.trim_end().strip_suffix(']') else {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_AXIOM_AUDIT_FAILED",
                    format!("malformed #print axioms line for `{target_theorem}`: `{trimmed}`"),
                ));
            };
            found = true;
            for part in inside.split(',') {
                let ax = part.trim();
                if ax.is_empty() {
                    continue;
                }
                if !RELEASE_PERMITTED_AXIOMS.contains(&ax) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_FORBIDDEN_AXIOM",
                        format!("theorem `{target_theorem}` depends on forbidden axiom `{ax}`"),
                    ));
                }
                axioms.insert(ax.to_string());
            }
        }
        i += 1;
    }

    if !found {
        return Err(ReleaseDenial::new(
            "E_RELEASE_AXIOM_AUDIT_FAILED",
            format!("missing `#print axioms` output for `{target_theorem}`"),
        ));
    }

    Ok(RELEASE_PERMITTED_AXIOMS
        .iter()
        .filter(|a| axioms.contains(**a))
        .map(|a| (*a).to_string())
        .collect())
}

fn parse_nanoda_checked_count(stdout: &str) -> Option<usize> {
    for line in stdout.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("Checked ") {
            if let Some(num_str) = rest.strip_suffix(" declarations with no errors") {
                if let Ok(n) = num_str.trim().parse::<usize>() {
                    if n > 0 {
                        return Some(n);
                    }
                }
            }
        }
    }
    None
}

/// Strict single-line verdict parser for `con-ron --verified --jobs=1`.
///
/// Requires:
/// - Empty `stderr` (rejects ANY diagnostic output fail-closed)
/// - Exact single `stdout` line matching `con-ron: accepted <N> declarations (--verified)`
///   where `<N>` is a strict positive ASCII decimal integer (`N > 0`, no leading zeros or signs)
/// - Rejects `0`, rejects `(--trusted)`, rejects duplicate verdict lines, rejects extra/malformed
///   lines (NEVER a loose keyword search!).
pub(super) fn parse_con_ron_verified_count(
    stdout: &str,
    stderr: &str,
) -> Result<usize, ReleaseDenial> {
    if !stderr.trim().is_empty() {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!(
                "con-ron --verified emitted unexpected stderr diagnostics: {}",
                stderr.trim()
            ),
        ));
    }
    let lines: Vec<&str> = stdout.lines().collect();
    if lines.len() != 1 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!(
                "con-ron --verified expected exact single verdict line, got {} line(s)",
                lines.len()
            ),
        ));
    }
    let line = lines[0];
    const PREFIX: &str = "con-ron: accepted ";
    const SUFFIX: &str = " declarations (--verified)";
    let Some(rest) = line.strip_prefix(PREFIX) else {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!("con-ron --verified malformed verdict line: `{line}`"),
        ));
    };
    let Some(num_str) = rest.strip_suffix(SUFFIX) else {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!("con-ron --verified verdict missing `(--verified)` suffix: `{line}`"),
        ));
    };
    if num_str.is_empty()
        || !num_str.bytes().all(|b| b.is_ascii_digit())
        || num_str.starts_with('0')
    {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!(
                "con-ron --verified verdict count `{num_str}` is not a strict positive decimal integer"
            ),
        ));
    }
    let count = num_str.parse::<usize>().map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!("con-ron --verified verdict count `{num_str}` failed integer parse: {e}"),
        )
    })?;
    if count == 0 {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            "con-ron --verified accepted 0 declarations (fail-closed)",
        ));
    }
    Ok(count)
}

/// Fail-closed exit-code + verdict classifier for `con-ron --verified --jobs=1`:
/// - exit `0` -> `parse_con_ron_verified_count(stdout, stderr)`
/// - exit `1` -> `E_RELEASE_CON_RON_REJECTED`
/// - exit `2` -> `E_RELEASE_CON_RON_DECLINED`
/// - exit `3` / other / signal -> `E_RELEASE_CON_RON_FAILED`
pub(super) fn classify_con_ron_outcome(
    out: &SubprocessOutcome,
    mod_name: &str,
) -> Result<usize, ReleaseDenial> {
    match (out.success, out.exit_code) {
        (true, Some(0)) => parse_con_ron_verified_count(&out.stdout, &out.stderr),
        (_, Some(1)) => Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_REJECTED",
            format!(
                "pinned con-ron --verified rejected `{mod_name}` (exit 1): {}\n{}",
                out.stdout, out.stderr
            ),
        )),
        (_, Some(2)) => Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_DECLINED",
            format!(
                "pinned con-ron --verified declined `{mod_name}` (exit 2): {}\n{}",
                out.stdout, out.stderr
            ),
        )),
        (_, other) => Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!(
                "pinned con-ron --verified failed for `{mod_name}` (exit {other:?}): {}\n{}",
                out.stdout, out.stderr
            ),
        )),
    }
}

fn validate_paranoid_output(mod_name: &str, stdout: &str, stderr: &str) -> Result<(), String> {
    let expected_sentinel = format!("replaying {mod_name} with --fresh");
    if !stdout.contains(&expected_sentinel) {
        return Err(format!(
            "missing expected leanchecker-paranoid sentinel `{expected_sentinel}`"
        ));
    }
    let combined_lower = format!("{stdout}\n{stderr}").to_ascii_lowercase();
    for forbidden in [
        "error:",
        "unknown module",
        "unknown constant",
        "unknown declaration",
        "panic",
    ] {
        if combined_lower.contains(forbidden) {
            return Err(format!(
                "leanchecker-paranoid output contained unexpected diagnostic `{forbidden}`"
            ));
        }
    }
    Ok(())
}

fn classify_lean_compile_failure(
    family: LeanFailureFamily,
    stdout: &str,
    stderr: &str,
) -> &'static str {
    let combined = format!("{stdout}\n{stderr}");
    let lower = combined.to_ascii_lowercase();
    match family {
        LeanFailureFamily::Leaf => {
            let is_non_mismatch_err = lower.contains("unknown module")
                || lower.contains("unknown constant")
                || lower.contains("unknown identifier")
                || lower.contains("object file")
                || lower.contains("corrupt")
                || lower.contains("maximum recursion depth")
                || lower.contains("deterministic timeout")
                || lower.contains("heartbeat");
            let has_mismatch_diag =
                lower.contains("type mismatch") || lower.contains("definitionally equal");
            if !is_non_mismatch_err && has_mismatch_diag {
                "E_PCC_LEAF_BYTES_MISMATCH"
            } else {
                "E_PCC_LEAN_CHECK_FAILED"
            }
        }
        LeanFailureFamily::Linked => {
            if combined.contains("checkProgSafe") && !combined.contains("validateLinkedBinary") {
                "E_PCC_PROG_SAFETY_FAILED"
            } else {
                "E_PCC_LINKED_VERIFICATION_FAILED"
            }
        }
        LeanFailureFamily::StoreWorld => {
            if combined.contains("checkStoreWorldSafe")
                && !combined.contains("validateStoreWorldLinked")
            {
                "E_PCC_STORE_WORLD_SAFETY_FAILED"
            } else if lower.contains("type mismatch") || lower.contains("definitionally equal") {
                "E_PCC_SW_BYTES_MISMATCH"
            } else {
                "E_PCC_STORE_WORLD_LEAN_FAILED"
            }
        }
        LeanFailureFamily::StoreWorldRegalloc => {
            if combined.contains("regalloc_elf_validates")
                || combined.contains("Type mismatch")
                || combined.contains("is definitionally equal to")
            {
                "E_PCC_REGALLOC_BYTES_MISMATCH"
            } else {
                "E_PCC_REGALLOC_LEAN_FAILED"
            }
        }
        LeanFailureFamily::StoreWorldRegallocLinked => {
            if combined.contains("checkStoreWorldSafe")
                && !combined.contains("validateRALinked")
                && !combined.contains("ra_linked_validates")
            {
                "E_PCC_STORE_WORLD_SAFETY_FAILED"
            } else if combined.contains("ra_linked_validates")
                || combined.contains("validateRALinked")
                || combined.contains("Type mismatch")
                || combined.contains("is definitionally equal to")
            {
                "E_PCC_REGALLOC_BYTES_MISMATCH"
            } else {
                "E_PCC_REGALLOC_LEAN_FAILED"
            }
        }
    }
}

// ============================================================================
// Private Full Dual-Kernel Pipeline Execution
// ============================================================================

/// Execute the full release verification pipeline privately inside `release::runner`:
/// 1. Stage consumer-derived Lean module (`0o400`) + optional authenticated callee `.olean`s (`0o500`/`0o400`)
/// 2. Compile with pinned Lean 4.35 (`LEAN_PATH = [out_olean, staged_base (, staged_callees)]`)
/// 3. Audit `#print axioms` on every target obligation
/// 4. Run pinned `leanexport` and verify EVERY `ExpectedTheoremSpec` (name + Lean `type` AST),
///    EVERY `ExpectedByteDefSpec` (byte-for-byte artifact match), and EVERY exported `axiom`
/// 5. Run pinned `nanoda_bin` with strict `8_388_608`-byte stack and hard axiom errors
/// 6. Run pinned `leanchecker-paranoid --fresh --verbose <mod_name>` on the exact same staged paths
/// 7. Read `<out_olean>/<mod_name>.olean` into `VerifiedOleanBytes` and return `(DualKernelObservation, VerifiedOleanBytes)`
pub(super) fn run_private_dual_kernel_check(
    req: ReleaseRunRequest<'_>,
) -> Result<(DualKernelObservation, VerifiedOleanBytes), ReleaseDenial> {
    let ReleaseRunRequest {
        toolchain,
        base_closure,
        work_root,
        mod_name,
        lean_source,
        extra_staged_callees,
        expected_theorems,
        expected_byte_defs,
        print_axioms_targets,
        failure_family,
        timeout_ms,
        paranoid_min_timeout_ms,
    } = req;

    let cwd = work_root.join("run_cwd");
    let home = work_root.join("run_home");
    let tmp = work_root.join("run_tmp");
    let src_dir = work_root.join("run_src");
    let out_olean_dir = work_root.join("run_out_olean");
    let staged_callees_dir = work_root.join("run_staged_callees");

    for dir in [
        &cwd,
        &home,
        &tmp,
        &src_dir,
        &out_olean_dir,
        &staged_callees_dir,
    ] {
        create_empty_private_dir(dir)?;
    }

    // Stage optional authenticated certified callee `.olean`s into private `0o500` dir (`0o400` files).
    for (callee_mod, callee_bytes) in extra_staged_callees {
        if callee_mod.is_empty()
            || callee_mod.contains('/')
            || callee_mod.contains('\\')
            || callee_mod.contains("..")
            || callee_mod.starts_with('.')
        {
            return Err(ReleaseDenial::new(
                "E_RELEASE_INVALID_MODULE_NAME",
                format!("unsafe callee module name `{callee_mod}`"),
            ));
        }
        let dst = staged_callees_dir.join(format!("{callee_mod}.olean"));
        fs::write(&dst, callee_bytes).map_err(|e| {
            ReleaseDenial::new(
                "E_RELEASE_SNAPSHOT_IO",
                format!("failed staging callee olean `{}`: {e}", dst.display()),
            )
        })?;
        set_mode_release(&dst, 0o400)?;
    }
    set_mode_release(&staged_callees_dir, 0o500)?;

    // Stage consumer-derived Lean module (`0o400`).
    let lean_file = src_dir.join(format!("{mod_name}.lean"));
    let mod_olean = out_olean_dir.join(format!("{mod_name}.olean"));
    fs::write(&lean_file, lean_source.as_bytes()).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed writing consumer Lean module `{}`: {e}", lean_file.display()),
        )
    })?;
    set_mode_release(&lean_file, 0o400)?;
    set_mode_release(&src_dir, 0o500)?;

    // Strict staged `LEAN_PATH`: fresh `out_olean_dir` STRICTLY FIRST, then `staged_base`,
    // then optional `staged_callees`. Raw external caches NEVER enter `LEAN_PATH`.
    let lean_path_bufs: Vec<PathBuf> = if extra_staged_callees.is_empty() {
        base_closure.lean_path_entries(&out_olean_dir)
    } else {
        base_closure.lean_path_entries_with_callees(&out_olean_dir, &staged_callees_dir)
    };
    let lean_paths: Vec<&Path> = lean_path_bufs.iter().map(PathBuf::as_path).collect();

    // 1. Pinned Lean 4.35 compile + typecheck.
    let mut lean_cmd = Command::new(toolchain.lean_bin());
    lean_cmd
        .arg("-R")
        .arg(&src_dir)
        .arg("-o")
        .arg(&mod_olean)
        .arg(&lean_file);
    apply_scrubbed_lean_env_with_paths(
        &mut lean_cmd,
        toolchain.lean_bin(),
        &cwd,
        &home,
        &tmp,
        &lean_paths,
    );
    let lean_out = run_pinned_cmd_bounded(
        lean_cmd,
        timeout_ms,
        &format!("lean ({mod_name})"),
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )?;
    if !lean_out.success || lean_out.exit_code != Some(0) {
        let code = classify_lean_compile_failure(failure_family, &lean_out.stdout, &lean_out.stderr);
        return Err(ReleaseDenial::new(
            code,
            format!(
                "pinned Lean 4.35 rejected `{mod_name}` (exit {:?}): {}\n{}",
                lean_out.exit_code, lean_out.stdout, lean_out.stderr
            ),
        ));
    }

    // 2. Audit `#print axioms` on every target obligation.
    let mut print_ax_set: BTreeSet<String> = BTreeSet::new();
    for target in print_axioms_targets {
        for ax in parse_and_audit_print_axioms(&lean_out.stdout, target)? {
            print_ax_set.insert(ax);
        }
    }

    // 3. Pinned `leanexport` on every expected theorem root.
    let export_path = work_root.join(format!("{mod_name}.export.ndjson"));
    let mut exp_cmd = Command::new(toolchain.leanexport_bin());
    exp_cmd.arg(mod_name).arg("--");
    for spec in expected_theorems {
        exp_cmd.arg(spec.name());
    }
    apply_scrubbed_lean_env_with_paths(
        &mut exp_cmd,
        toolchain.lean_bin(),
        &cwd,
        &home,
        &tmp,
        &lean_paths,
    );
    let exp_out = run_pinned_cmd_bounded(
        exp_cmd,
        timeout_ms,
        "leanexport",
        MAX_RELEASE_EXPORT_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )?;
    if !exp_out.success || exp_out.exit_code != Some(0) {
        return Err(ReleaseDenial::new(
            "E_RELEASE_EXPORT_FAILED",
            format!(
                "pinned leanexport failed for `{mod_name}` (exit {:?}): {}\n{}",
                exp_out.exit_code, exp_out.stdout, exp_out.stderr
            ),
        ));
    }

    // Inspect the EXACT exported bytes BEFORE handing them to `nanoda_bin`!
    let export_bytes = exp_out.stdout.as_bytes();
    let export_summary =
        inspect_and_verify_export_ndjson(export_bytes, expected_theorems, expected_byte_defs)?;
    fs::write(&export_path, export_bytes).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed writing leanexport file `{}`: {e}", export_path.display()),
        )
    })?;
    set_mode_release(&export_path, 0o400)?;

    // 4. Pinned `nanoda_bin` (strict 8_388_608-byte stack, unpermitted_axiom_hard_error: true).
    let cfg_path = work_root.join("nanoda_8mb.json");
    let cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": RELEASE_PERMITTED_AXIOMS,
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    let cfg_bytes = serde_json::to_vec_pretty(&cfg).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed serializing nanoda config: {e}"),
        )
    })?;
    fs::write(&cfg_path, &cfg_bytes).map_err(|e| {
        ReleaseDenial::new(
            "E_RELEASE_SNAPSHOT_IO",
            format!("failed writing nanoda config `{}`: {e}", cfg_path.display()),
        )
    })?;
    set_mode_release(&cfg_path, 0o400)?;

    let mut nan_cmd = Command::new(toolchain.nanoda_bin());
    nan_cmd.arg(&cfg_path);
    apply_scrubbed_lean_env_with_paths(
        &mut nan_cmd,
        toolchain.lean_bin(),
        &cwd,
        &home,
        &tmp,
        &[],
    );
    let nan_out = run_pinned_cmd_bounded(
        nan_cmd,
        timeout_ms,
        "nanoda_bin (8 MiB stack)",
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )?;
    if !nan_out.success || nan_out.exit_code != Some(0) {
        return Err(ReleaseDenial::new(
            "E_RELEASE_NANODA_FAILED",
            format!(
                "pinned nanoda_bin (8 MiB stack) rejected `{mod_name}` (exit {:?}): {}\n{}",
                nan_out.exit_code, nan_out.stdout, nan_out.stderr
            ),
        ));
    }
    let Some(nanoda_declarations_checked) = parse_nanoda_checked_count(&nan_out.stdout) else {
        return Err(ReleaseDenial::new(
            "E_RELEASE_NANODA_FAILED",
            "pinned nanoda_bin exited 0 without positive `Checked N declarations with no errors` sentinel",
        ));
    };

    // 5. Pinned `con-ron --verified --jobs=1 <export_path>` on the EXACT immutable `export_path`
    //    checked by `ExportDag` and `nanoda_bin` (8 MiB), in scrubbed env with fixed argv
    //    (NEVER `--trusted`, `--pins`, `--no-pins`).
    //    CRITICAL (Astra Audit): `con-ron` tolerates `sorryAx` without installing it; it is an
    //    ADDITIONAL Aeneas-verified kernel veto that NEVER replaces `ExportDag`, `#print axioms`,
    //    `nanoda_bin` 8 MiB hard axiom errors, or `leanchecker-paranoid --fresh`.
    let mut con_ron_cmd = Command::new(toolchain.con_ron_bin());
    con_ron_cmd
        .arg("--verified")
        .arg("--jobs=1")
        .arg(&export_path);
    apply_scrubbed_lean_env_with_paths(
        &mut con_ron_cmd,
        toolchain.lean_bin(),
        &cwd,
        &home,
        &tmp,
        &[],
    );
    let con_ron_out = run_pinned_cmd_bounded(
        con_ron_cmd,
        timeout_ms,
        "con-ron --verified --jobs=1",
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )?;
    let con_ron_declarations_checked = classify_con_ron_outcome(&con_ron_out, mod_name)?;

    // 6. Pinned `leanchecker-paranoid --fresh --verbose <mod_name>` on the EXACT same staged paths.
    let paranoid_timeout = timeout_ms.max(paranoid_min_timeout_ms);
    let mut par_cmd = Command::new(toolchain.leanchecker_paranoid_bin());
    par_cmd.args(["--fresh", "--verbose", mod_name]);
    apply_scrubbed_lean_env_with_paths(
        &mut par_cmd,
        toolchain.lean_bin(),
        &cwd,
        &home,
        &tmp,
        &lean_paths,
    );
    let par_out = run_pinned_cmd_bounded(
        par_cmd,
        paranoid_timeout,
        "leanchecker-paranoid --fresh",
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
        MAX_RELEASE_DIAG_OUTPUT_BYTES,
    )?;
    if !par_out.success || par_out.exit_code != Some(0) {
        return Err(ReleaseDenial::new(
            "E_RELEASE_PARANOID_FAILED",
            format!(
                "pinned leanchecker-paranoid --fresh rejected `{mod_name}` (exit {:?}): {}\n{}",
                par_out.exit_code, par_out.stdout, par_out.stderr
            ),
        ));
    }
    if let Err(reason) = validate_paranoid_output(mod_name, &par_out.stdout, &par_out.stderr) {
        return Err(ReleaseDenial::new(
            "E_RELEASE_PARANOID_FAILED",
            format!("leanchecker-paranoid --fresh sentinel check failed for `{mod_name}`: {reason}"),
        ));
    }

    // 7. Union verified pure-kernel axioms from both `#print axioms` and `leanexport`.
    for ax in &export_summary.axioms {
        print_ax_set.insert(ax.clone());
    }
    let combined_axioms: Vec<String> = RELEASE_PERMITTED_AXIOMS
        .iter()
        .filter(|a| print_ax_set.contains(**a))
        .map(|a| (*a).to_string())
        .collect();

    // 8. Read freshly compiled `<mod_name>.olean` directly from private `out_olean_dir` BEFORE cleanup!
    let compiled_olean = VerifiedOleanBytes::from_private_sandbox_build(&mod_olean)
        .map_err(|e| ReleaseDenial::new("E_RELEASE_SNAPSHOT_IO", e.to_string()))?;

    let obs = DualKernelObservation {
        lean_exit_ok: true,
        lean_ms: lean_out.elapsed_ms,
        nanoda_passed: true,
        nanoda_ms: nan_out.elapsed_ms,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        nanoda_declarations_checked,
        con_ron_passed: true,
        con_ron_ms: con_ron_out.elapsed_ms,
        con_ron_declarations_checked,
        leanchecker_paranoid_passed: true,
        leanchecker_paranoid_ms: par_out.elapsed_ms,
        leanexport_ms: exp_out.elapsed_ms,
        exported_bytes: export_summary.exported_bytes,
        export_format_version: export_summary.format_version,
        export_blake3: export_summary.export_blake3,
        axioms: combined_axioms,
        verified_theorems: export_summary.verified_theorems,
    };

    Ok((obs, compiled_olean))
}
