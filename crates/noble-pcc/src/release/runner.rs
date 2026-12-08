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
    ComposedNvmeAuthParametric,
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
    /// Exact `UInt8` literal decoded with canonical `UInt8.instOfNat` or `UInt8.ofNat`.
    UInt8Lit(u8),
    /// Exact `ForallE { ty, body }` quantifier or implication (`A → B`), auditing BOTH domain
    /// type `ty` and codomain/body `body` structurally.
    Forall {
        ty: Box<ExpectedExprSpec>,
        body: Box<ExpectedExprSpec>,
    },
    /// Exact `Lam { body }` abstraction (e.g., payload of `Exists T (Lam body)`), auditing `body`.
    Lam { body: Box<ExpectedExprSpec> },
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
    /// Application `def_name args...` whose monomorphic `def` in `ExportDag` is ALSO verified
    /// to peel `expected_lams` leading lambdas to `expected_body` (e.g., auditing the exact
    /// ordered `List.cons`/`List.nil` body of `raChildLinkedCallees_<tag>` and `raCallees`).
    DefApp {
        def_name: String,
        args: Vec<ExpectedExprSpec>,
        expected_lams: usize,
        expected_body: Box<ExpectedExprSpec>,
    },
}

/// Expected shape of a `letE` value expression inside `ExpectedTheoremSpec::StructuredProp`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum ExpectedLetSpec {
    /// Constant-occurrence check (verifies all listed constants occur in the `letE` value).
    RequiredConsts(Vec<String>),
    /// Exact structural AST match on the `letE` value expression (`verify_expr_spec`),
    /// failing closed with `E_RELEASE_THEOREM_SIGNATURE_MISMATCH` on any mismatch.
    ExactExpr(ExpectedExprSpec),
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
    /// - exact `letE` count & exact expression or required-const match on each `letE` value (`expected_lets`)
    /// - exact inner `forallE` count (`expected_inner_foralls`)
    /// - exact `Exists` nesting count (`expected_exists_count`)
    /// - exact `And` conjunct chain (`expected_conjuncts`; if empty, body head must match
    ///   `expected_body_head` if set)
    /// - every constant in `required_consts_anywhere` occurs in the theorem's `type` AST.
    StructuredProp {
        name: String,
        expected_leading_foralls: Vec<ExpectedBinderSpec>,
        expected_lets: Vec<ExpectedLetSpec>,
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
                expected_lets: _,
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

    fn peel_lams(&self, mut id: u64) -> (usize, u64) {
        let mut count = 0usize;
        for _ in 0..MAX_EXPORT_EXPR_DEPTH {
            id = self.strip_mdata(id);
            match self.exprs.get(&id) {
                Some(ExportExpr::Lam { body }) => {
                    count += 1;
                    id = *body;
                }
                _ => break,
            }
        }
        (count, id)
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

    fn is_uint8_type(&self, id: u64) -> bool {
        self.const_name(id) == Some("UInt8")
    }

    fn is_list_of_uint8_type(&self, id: u64) -> bool {
        let (head, args) = self.unfold_app(id);
        self.const_name(head) == Some("List") && args.len() == 1 && self.is_uint8_type(args[0])
    }

    fn is_expected_byte_elem_type(&self, id: u64, chunked: bool) -> bool {
        if chunked {
            self.is_list_of_uint8_type(id)
        } else {
            self.is_uint8_type(id)
        }
    }

    fn is_expected_byte_list_type(&self, id: u64, chunked: bool) -> bool {
        let (head, args) = self.unfold_app(id);
        self.const_name(head) == Some("List")
            && args.len() == 1
            && self.is_expected_byte_elem_type(args[0], chunked)
    }

    fn is_canonical_byte_list_happend_inst(&self, id: u64, chunked: bool) -> bool {
        let (inst_head, inst_args) = self.unfold_app(id);
        if self.const_name(inst_head) != Some("instHAppendOfAppend") || inst_args.len() != 2 {
            return false;
        }
        if !self.is_expected_byte_list_type(inst_args[0], chunked) {
            return false;
        }
        let (app_head, app_args) = self.unfold_app(inst_args[1]);
        self.const_name(app_head) == Some("List.instAppend")
            && app_args.len() == 1
            && self.is_expected_byte_elem_type(app_args[0], chunked)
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
            ExportExpr::App {
                fn_id: _,
                arg_id: _,
            } => {
                let (head, args) = self.unfold_app(id);
                match self.const_name(head) {
                    Some("OfNat.ofNat")
                        if args.len() == 3 && self.const_name(args[0]) == Some("Nat") =>
                    {
                        let val = self.decode_nat_val(args[1])?;
                        let (inst_head, inst_args) = self.unfold_app(args[2]);
                        if self.const_name(inst_head) == Some("instOfNatNat")
                            && inst_args.len() == 1
                            && self.decode_nat_val(inst_args[0]) == Some(val)
                        {
                            Some(val)
                        } else {
                            None
                        }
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
                let byte = u8::try_from(v).ok()?;
                let (inst_head, inst_args) = self.unfold_app(args[2]);
                if self.const_name(inst_head) == Some("UInt8.instOfNat")
                    && inst_args.len() == 1
                    && self.decode_nat_val(inst_args[0]) == Some(v)
                {
                    Some(byte)
                } else {
                    None
                }
            }
            Some("UInt8.ofNat") if args.len() == 1 => {
                let v = self.decode_nat_val(args[0])?;
                u8::try_from(v).ok()
            }
            _ => None,
        }
    }

    /// Iteratively decode a `List UInt8` or `List (List UInt8)` expression (supporting `List.nil`,
    /// `List.cons`, `List.flatten`, canonical `HAppend.hAppend`, `List.append`, Lean 4.35
    /// `letE`+`BVar` balanced list-literal sharing trees, and monomorphic `def` aliases) into raw
    /// bytes, verifying canonical Lean 4.35 list/typeclass instances fail-closed.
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
                Some("List.nil")
                    if args.len() == 1 && self.is_expected_byte_elem_type(args[0], chunked) => {}
                Some("List.cons")
                    if args.len() == 3 && self.is_expected_byte_elem_type(args[0], chunked) =>
                {
                    if chunked {
                        // Tail first so head chunk is popped and decoded first!
                        stack.push((args[2], true, Rc::clone(&env)));
                        stack.push((args[1], false, env));
                    } else {
                        let byte = self.decode_uint8_val_in_env(args[1], &env).ok_or_else(|| {
                            ReleaseDenial::new(
                                "E_RELEASE_EXPORT_BYTES_MISMATCH",
                                "exported byte-list contains non-literal or non-canonical UInt8 element",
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
                Some("List.flatten")
                    if !chunked && args.len() == 2 && self.is_uint8_type(args[0]) =>
                {
                    stack.push((args[1], true, env));
                }
                Some("HAppend.hAppend")
                    if args.len() == 6
                        && self.is_expected_byte_list_type(args[0], chunked)
                        && self.is_expected_byte_list_type(args[1], chunked)
                        && self.is_expected_byte_list_type(args[2], chunked)
                        && self.is_canonical_byte_list_happend_inst(args[3], chunked) =>
                {
                    // Push RHS then LHS so LHS is decoded first!
                    stack.push((args[5], chunked, Rc::clone(&env)));
                    stack.push((args[4], chunked, env));
                }
                Some("List.append")
                    if args.len() == 3 && self.is_expected_byte_elem_type(args[0], chunked) =>
                {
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
                            "unexpected expression head or non-canonical typeclass instance `{}` while decoding exported byte-list",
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
                expected_lets,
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
                if let_vals.len() != expected_lets.len() {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                        format!(
                            "theorem `{name}` has {} let-bindings, expected {}",
                            let_vals.len(),
                            expected_lets.len()
                        ),
                    ));
                }
                for (idx, (actual_val, let_spec)) in
                    let_vals.iter().zip(expected_lets.iter()).enumerate()
                {
                    match let_spec {
                        ExpectedLetSpec::RequiredConsts(req_consts) => {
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
                        ExpectedLetSpec::ExactExpr(expr_spec) => {
                            self.verify_expr_spec(
                                name,
                                &format!("let-binding {idx}"),
                                *actual_val,
                                expr_spec,
                            )
                            .map_err(|denial| {
                                ReleaseDenial::new(
                                    "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                                    denial.message,
                                )
                            })?;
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
                if !matches!(
                    self.exprs.get(&ty_id),
                    Some(ExportExpr::ForallE { ty: _, body: _ })
                ) {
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
            ExpectedBinderSpec::ExactExpr(expr_spec) => self
                .verify_expr_spec(thm_name, &format!("binder {idx}"), ty_id, expr_spec)
                .map_err(|denial| {
                    ReleaseDenial::new("E_RELEASE_THEOREM_SIGNATURE_MISMATCH", denial.message)
                }),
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
                    let width = self.decode_nat_val(ty_args[0])?;
                    let val = self.decode_nat_val(args[1])?;
                    let (inst_head, inst_args) = self.unfold_app(args[2]);
                    if self.const_name(inst_head) == Some("BitVec.instOfNat")
                        && inst_args.len() == 2
                        && self.decode_nat_val(inst_args[0]) == Some(width)
                        && self.decode_nat_val(inst_args[1]) == Some(val)
                    {
                        Some((width, val))
                    } else {
                        None
                    }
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
            Some(ExportExpr::App {
                fn_id: _,
                arg_id: _,
            }) => {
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
            Some(ExportExpr::Lam { body: _ }) => "Lam(...)".to_string(),
            Some(ExportExpr::ForallE { ty: _, body: _ }) => "ForallE(...)".to_string(),
            Some(ExportExpr::LetE { val: _, body: _ }) => "LetE(...)".to_string(),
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
            Some(ExportExpr::MData { expr: _ }) => "MData".to_string(),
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
            ExpectedExprSpec::UInt8Lit(expected_byte) => {
                let actual = self.decode_uint8_val_in_env(id, &Rc::new(ByteEvalEnv::Nil));
                if actual != Some(*expected_byte) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: expected UInt8 literal `{expected_byte}`, got `{actual:?}` (`{}`)",
                            self.describe_expr_brief(id)
                        ),
                    ));
                }
                Ok(())
            }
            ExpectedExprSpec::Forall {
                ty: expected_ty,
                body: expected_body,
            } => match self.exprs.get(&id) {
                Some(ExportExpr::ForallE { ty, body }) => {
                    self.verify_expr_spec(
                        thm_name,
                        &format!("{context}.forall.ty"),
                        *ty,
                        expected_ty,
                    )?;
                    self.verify_expr_spec(
                        thm_name,
                        &format!("{context}.forall.body"),
                        *body,
                        expected_body,
                    )
                }
                _ => Err(ReleaseDenial::new(
                    "E_RELEASE_THEOREM_TYPE_MISMATCH",
                    format!(
                        "theorem `{thm_name}` {context}: expected ForallE, got `{}`",
                        self.describe_expr_brief(id)
                    ),
                )),
            },
            ExpectedExprSpec::Lam {
                body: expected_body,
            } => match self.exprs.get(&id) {
                Some(ExportExpr::Lam { body }) => self.verify_expr_spec(
                    thm_name,
                    &format!("{context}.lam.body"),
                    *body,
                    expected_body,
                ),
                _ => Err(ReleaseDenial::new(
                    "E_RELEASE_THEOREM_TYPE_MISMATCH",
                    format!(
                        "theorem `{thm_name}` {context}: expected Lam, got `{}`",
                        self.describe_expr_brief(id)
                    ),
                )),
            },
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
            ExpectedExprSpec::DefApp {
                def_name,
                args: exp_args,
                expected_lams,
                expected_body,
            } => {
                let (head, actual_args) = self.unfold_app(id);
                if self.const_name(head) != Some(def_name.as_str()) {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: expected DefApp head `{def_name}`, got `{}`",
                            self.describe_expr_brief(id)
                        ),
                    ));
                }
                if actual_args.len() != exp_args.len() {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: DefApp `{def_name}` arity {} disagrees with expected {}",
                            actual_args.len(),
                            exp_args.len()
                        ),
                    ));
                }
                for (i, (actual_arg, exp_arg)) in actual_args.iter().zip(exp_args.iter()).enumerate()
                {
                    self.verify_expr_spec(
                        thm_name,
                        &format!("{context}.{def_name}.arg[{i}]"),
                        *actual_arg,
                        exp_arg,
                    )?;
                }
                let def = self.defs.get(def_name).ok_or_else(|| {
                    ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: leanexport NDJSON omits referenced def `{def_name}`"
                        ),
                    )
                })?;
                if !def.level_params_empty {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: referenced def `{def_name}` has non-empty universe levelParams"
                        ),
                    ));
                }
                let (actual_lams, body_id) = self.peel_lams(def.value_expr);
                if actual_lams != *expected_lams {
                    return Err(ReleaseDenial::new(
                        "E_RELEASE_THEOREM_TYPE_MISMATCH",
                        format!(
                            "theorem `{thm_name}` {context}: referenced def `{def_name}` has {actual_lams} leading lambdas, expected {expected_lams}"
                        ),
                    ));
                }
                self.verify_expr_spec(
                    thm_name,
                    &format!("{context}.def({def_name}).body"),
                    body_id,
                    expected_body,
                )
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
            ExpectedConjunctSpec::ExactExpr(expr_spec) => self
                .verify_expr_spec(thm_name, &format!("conjunct {idx}"), conj_id, expr_spec)
                .map_err(|denial| {
                    ReleaseDenial::new("E_RELEASE_THEOREM_SIGNATURE_MISMATCH", denial.message)
                }),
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
                if !matches!(
                    self.exprs.get(&conj_id),
                    Some(ExportExpr::ForallE { ty: _, body: _ })
                ) {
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
/// - Byte-empty `stderr` (`stderr.is_empty()` — rejects ANY byte, including whitespace-only stderr, fail-closed!)
/// - Exact single `stdout` line matching `con-ron: accepted <N> declarations (--verified)`
///   where `<N>` is a strict positive ASCII decimal integer (`N > 0`, no leading zeros or signs)
/// - Rejects `0`, rejects `(--trusted)`, rejects duplicate verdict lines, rejects extra/malformed
///   lines (NEVER a loose keyword search!).
pub(super) fn parse_con_ron_verified_count(
    stdout: &str,
    stderr: &str,
) -> Result<usize, ReleaseDenial> {
    if !stderr.is_empty() {
        return Err(ReleaseDenial::new(
            "E_RELEASE_CON_RON_FAILED",
            format!(
                "con-ron --verified emitted non-empty stderr bytes: {:?}",
                stderr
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
        LeanFailureFamily::ComposedNvmeAuthParametric => {
            // Check in exact prerequisite order so the first violated obligation determines the
            // diagnostic code even if Lean reports subsequent declarations in the same file:
            //   1. Child 3 bytes match Child 3 SSA (`validateStoreWorldLinked`)
            //   2. Child 3 memory safety (`checkStoreWorldSafe`)
            //   3. Root AST structure (`checkParametricRootStructure`)
            //   4. Root + linked ELF bytes (`validateRALinked`)
            //   5. Shipping layout gaps/offsets (`checkParametricShippingLayout`)
            //   6. Behavioral NVMe 1.4 contract (`checkNvmeV2QueueContract`)
            if combined.contains("validateStoreWorldLinked") {
                "E_PCC_SW_BYTES_MISMATCH"
            } else if combined.contains("checkStoreWorldSafe") {
                "E_PCC_STORE_WORLD_SAFETY_FAILED"
            } else if combined.contains("checkParametricRootStructure") {
                "E_PCC_PARAMETRIC_ROOT_STRUCTURE_FAILED"
            } else if combined.contains("validateRALinked") {
                "E_PCC_REGALLOC_BYTES_MISMATCH"
            } else if combined.contains("checkParametricShippingLayout") {
                "E_PCC_PARAMETRIC_LAYOUT_FAILED"
            } else if combined.contains("checkNvmeV2QueueContract") {
                "E_PCC_NVME_QUEUE_CONTRACT_FAILED"
            } else if combined.contains("Type mismatch")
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
// Parallel Triple-Kernel Execution (`nanoda_bin` || `con-ron` || `paranoid`)
// ============================================================================

/// Dedicated per-kernel empty private scratch directories (`cwd`, `home`, `tmp`)
/// guaranteeing ZERO shared mutable scratch state during concurrent triple-kernel replay.
struct TripleKernelScratchDirs {
    nanoda_cwd: PathBuf,
    nanoda_home: PathBuf,
    nanoda_tmp: PathBuf,
    con_ron_cwd: PathBuf,
    con_ron_home: PathBuf,
    con_ron_tmp: PathBuf,
    paranoid_cwd: PathBuf,
    paranoid_home: PathBuf,
    paranoid_tmp: PathBuf,
}

impl TripleKernelScratchDirs {
    fn create_under(work_root: &Path) -> Result<Self, ReleaseDenial> {
        let dirs = Self {
            nanoda_cwd: work_root.join("run_nanoda_cwd"),
            nanoda_home: work_root.join("run_nanoda_home"),
            nanoda_tmp: work_root.join("run_nanoda_tmp"),
            con_ron_cwd: work_root.join("run_con_ron_cwd"),
            con_ron_home: work_root.join("run_con_ron_home"),
            con_ron_tmp: work_root.join("run_con_ron_tmp"),
            paranoid_cwd: work_root.join("run_paranoid_cwd"),
            paranoid_home: work_root.join("run_paranoid_home"),
            paranoid_tmp: work_root.join("run_paranoid_tmp"),
        };
        for dir in [
            &dirs.nanoda_cwd,
            &dirs.nanoda_home,
            &dirs.nanoda_tmp,
            &dirs.con_ron_cwd,
            &dirs.con_ron_home,
            &dirs.con_ron_tmp,
            &dirs.paranoid_cwd,
            &dirs.paranoid_home,
            &dirs.paranoid_tmp,
        ] {
            create_empty_private_dir(dir)?;
        }
        Ok(dirs)
    }
}

/// Verified outcome of concurrent triple-kernel execution.
#[derive(Clone, Debug, PartialEq, Eq)]
struct TripleKernelOutcome {
    nanoda_ms: u64,
    nanoda_declarations_checked: usize,
    con_ron_ms: u64,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_ms: u64,
}

/// Execute `nanoda_bin`, `con-ron --verified --jobs=1`, and `leanchecker-paranoid --fresh`
/// concurrently via [`std::thread::scope`] over already-materialized immutable inputs
/// (`export.ndjson`, `nanoda_8mb.json`, and `<mod_name>.olean`).
///
/// Guarantees:
/// - All three scoped threads are joined before returning (zero orphaned subprocesses).
/// - Strict deterministic error precedence identical to sequential execution:
///   `nanoda_bin` -> `con-ron --verified --jobs=1` -> `leanchecker-paranoid --fresh`.
/// - All exit-code, stdout/stderr sentinel, and bounded-output invariants remain fail-closed.
fn run_triple_kernels_parallel(
    nan_cmd: Command,
    con_ron_cmd: Command,
    par_cmd: Command,
    mod_name: &str,
    timeout_ms: u64,
    paranoid_timeout_ms: u64,
) -> Result<TripleKernelOutcome, ReleaseDenial> {
    let (nan_res, con_ron_res, par_res) = thread::scope(|scope| {
        let nan_handle = scope.spawn(move || -> Result<(u64, usize), ReleaseDenial> {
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
            let Some(nanoda_declarations_checked) = parse_nanoda_checked_count(&nan_out.stdout)
            else {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_NANODA_FAILED",
                    "pinned nanoda_bin exited 0 without positive `Checked N declarations with no errors` sentinel",
                ));
            };
            Ok((nan_out.elapsed_ms, nanoda_declarations_checked))
        });

        let con_ron_handle = scope.spawn(move || -> Result<(u64, usize), ReleaseDenial> {
            let con_ron_out = run_pinned_cmd_bounded(
                con_ron_cmd,
                timeout_ms,
                "con-ron --verified --jobs=1",
                MAX_RELEASE_DIAG_OUTPUT_BYTES,
                MAX_RELEASE_DIAG_OUTPUT_BYTES,
            )?;
            let con_ron_declarations_checked = classify_con_ron_outcome(&con_ron_out, mod_name)?;
            Ok((con_ron_out.elapsed_ms, con_ron_declarations_checked))
        });

        let par_handle = scope.spawn(move || -> Result<u64, ReleaseDenial> {
            let par_out = run_pinned_cmd_bounded(
                par_cmd,
                paranoid_timeout_ms,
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
            if let Err(reason) = validate_paranoid_output(mod_name, &par_out.stdout, &par_out.stderr)
            {
                return Err(ReleaseDenial::new(
                    "E_RELEASE_PARANOID_FAILED",
                    format!(
                        "leanchecker-paranoid --fresh sentinel check failed for `{mod_name}`: {reason}"
                    ),
                ));
            }
            Ok(par_out.elapsed_ms)
        });

        let nan_joined = nan_handle.join().unwrap_or_else(|_| {
            Err(ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                "nanoda_bin worker thread panicked",
            ))
        });
        let con_ron_joined = con_ron_handle.join().unwrap_or_else(|_| {
            Err(ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                "con-ron worker thread panicked",
            ))
        });
        let par_joined = par_handle.join().unwrap_or_else(|_| {
            Err(ReleaseDenial::new(
                "E_RELEASE_SUBPROCESS_IO",
                "leanchecker-paranoid worker thread panicked",
            ))
        });

        (nan_joined, con_ron_joined, par_joined)
    });

    // Strict deterministic error precedence:
    //   1. nanoda_bin -> 2. con-ron --verified --jobs=1 -> 3. leanchecker-paranoid --fresh
    let (nanoda_ms, nanoda_declarations_checked) = nan_res?;
    let (con_ron_ms, con_ron_declarations_checked) = con_ron_res?;
    let leanchecker_paranoid_ms = par_res?;

    Ok(TripleKernelOutcome {
        nanoda_ms,
        nanoda_declarations_checked,
        con_ron_ms,
        con_ron_declarations_checked,
        leanchecker_paranoid_ms,
    })
}

// ============================================================================
// Private Full Triple-Kernel Pipeline Execution
// ============================================================================

/// Execute the full release verification pipeline privately inside `release::runner`:
/// 1. Stage consumer-derived Lean module (`0o400`) + optional authenticated callee `.olean`s (`0o500`/`0o400`)
/// 2. Compile with pinned Lean 4.35 (`LEAN_PATH = [out_olean, staged_base (, staged_callees)]`)
/// 3. Audit `#print axioms` on every target obligation
/// 4. Run pinned `leanexport` and verify EVERY `ExpectedTheoremSpec` (name + Lean `type` AST),
///    EVERY `ExpectedByteDefSpec` (byte-for-byte artifact match), and EVERY exported `axiom`
/// 5. Concurrently execute pinned `nanoda_bin` (strict `8_388_608`-byte stack, hard axiom errors),
///    pinned `con-ron --verified --jobs=1`, and pinned `leanchecker-paranoid --fresh --verbose <mod_name>`
///    via `std::thread::scope` with isolated per-kernel scratch dirs and deterministic error precedence
/// 6. Read `<out_olean>/<mod_name>.olean` into `VerifiedOleanBytes` and return `(DualKernelObservation, VerifiedOleanBytes)`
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

    // Inspect the EXACT exported bytes BEFORE handing them to the independent kernels!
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

    // Materialize immutable `nanoda_8mb.json` (`0o400`) and dedicated per-kernel scratch dirs.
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

    let scratch = TripleKernelScratchDirs::create_under(work_root)?;

    // 4. Prepare pinned `nanoda_bin` (strict 8_388_608-byte stack, hard axiom errors).
    let mut nan_cmd = Command::new(toolchain.nanoda_bin());
    nan_cmd.arg(&cfg_path);
    apply_scrubbed_lean_env_with_paths(
        &mut nan_cmd,
        toolchain.lean_bin(),
        &scratch.nanoda_cwd,
        &scratch.nanoda_home,
        &scratch.nanoda_tmp,
        &[],
    );

    // 5. Prepare pinned `con-ron --verified --jobs=1 <export_path>` on the EXACT immutable
    //    `export_path` checked by `ExportDag` and `nanoda_bin` (8 MiB), in scrubbed env with
    //    fixed argv (NEVER `--trusted`, `--pins`, `--no-pins`).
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
        &scratch.con_ron_cwd,
        &scratch.con_ron_home,
        &scratch.con_ron_tmp,
        &[],
    );

    // 6. Prepare pinned `leanchecker-paranoid --fresh --verbose <mod_name>` on the EXACT same staged paths.
    let paranoid_timeout = timeout_ms.max(paranoid_min_timeout_ms);
    let mut par_cmd = Command::new(toolchain.leanchecker_paranoid_bin());
    par_cmd.args(["--fresh", "--verbose", mod_name]);
    apply_scrubbed_lean_env_with_paths(
        &mut par_cmd,
        toolchain.lean_bin(),
        &scratch.paranoid_cwd,
        &scratch.paranoid_home,
        &scratch.paranoid_tmp,
        &lean_paths,
    );

    // Run all three independent kernels concurrently over immutable `export.ndjson` + `<mod_name>.olean`
    // with ZERO shared mutable scratch directories and deterministic error precedence!
    let triple = run_triple_kernels_parallel(
        nan_cmd,
        con_ron_cmd,
        par_cmd,
        mod_name,
        timeout_ms,
        paranoid_timeout,
    )?;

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
        nanoda_ms: triple.nanoda_ms,
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        nanoda_declarations_checked: triple.nanoda_declarations_checked,
        con_ron_passed: true,
        con_ron_ms: triple.con_ron_ms,
        con_ron_declarations_checked: triple.con_ron_declarations_checked,
        leanchecker_paranoid_passed: true,
        leanchecker_paranoid_ms: triple.leanchecker_paranoid_ms,
        leanexport_ms: exp_out.elapsed_ms,
        exported_bytes: export_summary.exported_bytes,
        export_format_version: export_summary.format_version,
        export_blake3: export_summary.export_blake3,
        axioms: combined_axioms,
        verified_theorems: export_summary.verified_theorems,
    };

    Ok((obs, compiled_olean))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Pure-Rust builder for synthetic `leanexport` NDJSON DAGs (zero Nix toolchain required).
    struct TestExportBuilder {
        lines: Vec<String>,
        name_ids: BTreeMap<String, u64>,
        next_name: u64,
        next_expr: u64,
    }

    impl TestExportBuilder {
        fn new() -> Self {
            Self {
                lines: vec![
                    serde_json::json!({"meta":{"format":{"version":"3.1.0"}}}).to_string(),
                ],
                name_ids: BTreeMap::new(),
                next_name: 1,
                next_expr: 1,
            }
        }

        fn name(&mut self, full: &str) -> u64 {
            if let Some(&id) = self.name_ids.get(full) {
                return id;
            }
            let mut pre = 0u64;
            let mut acc = String::new();
            for part in full.split('.') {
                if !acc.is_empty() {
                    acc.push('.');
                }
                acc.push_str(part);
                if let Some(&id) = self.name_ids.get(&acc) {
                    pre = id;
                } else {
                    let id = self.next_name;
                    self.next_name += 1;
                    self.lines.push(
                        serde_json::json!({"in": id, "str": {"pre": pre, "str": part}})
                            .to_string(),
                    );
                    self.name_ids.insert(acc.clone(), id);
                    pre = id;
                }
            }
            pre
        }

        fn push_expr(&mut self, val: serde_json::Value) -> u64 {
            let id = self.next_expr;
            self.next_expr += 1;
            let mut obj = val.as_object().expect("expr json object").clone();
            obj.insert("ie".to_string(), serde_json::json!(id));
            self.lines.push(serde_json::Value::Object(obj).to_string());
            id
        }

        fn c(&mut self, nm: &str) -> u64 {
            let nid = self.name(nm);
            self.push_expr(serde_json::json!({"const": {"name": nid, "us": []}}))
        }

        fn bvar(&mut self, idx: u64) -> u64 {
            self.push_expr(serde_json::json!({"bvar": idx}))
        }

        fn nat_raw(&mut self, n: u64) -> u64 {
            self.push_expr(serde_json::json!({"natVal": n.to_string()}))
        }

        fn app(&mut self, f: u64, a: u64) -> u64 {
            self.push_expr(serde_json::json!({"app": {"fn": f, "arg": a}}))
        }

        fn apps(&mut self, head: u64, args: &[u64]) -> u64 {
            let mut cur = head;
            for &a in args {
                cur = self.app(cur, a);
            }
            cur
        }

        fn forall_e(&mut self, ty: u64, body: u64) -> u64 {
            self.push_expr(serde_json::json!({"forallE": {"type": ty, "body": body}}))
        }

        fn lam(&mut self, body: u64) -> u64 {
            self.push_expr(serde_json::json!({"lam": {"body": body}}))
        }

        fn let_e(&mut self, val: u64, body: u64) -> u64 {
            self.push_expr(serde_json::json!({"letE": {"value": val, "body": body}}))
        }

        fn nat_of_nat(&mut self, n: u64, inst_const: &str, inst_arg: u64) -> u64 {
            let h = self.c("OfNat.ofNat");
            let nat_ty = self.c("Nat");
            let lit = self.nat_raw(n);
            let ih = self.c(inst_const);
            let ia = self.nat_raw(inst_arg);
            let inst = self.app(ih, ia);
            self.apps(h, &[nat_ty, lit, inst])
        }

        fn nat_canonical(&mut self, n: u64) -> u64 {
            self.nat_of_nat(n, "instOfNatNat", n)
        }

        fn uint8_of_nat(&mut self, b: u64, inst_const: &str, inst_arg: u64) -> u64 {
            let h = self.c("OfNat.ofNat");
            let u8_ty = self.c("UInt8");
            let lit = self.nat_raw(b);
            let ih = self.c(inst_const);
            let ia = self.nat_raw(inst_arg);
            let inst = self.app(ih, ia);
            self.apps(h, &[u8_ty, lit, inst])
        }

        fn uint8_canonical(&mut self, b: u8) -> u64 {
            self.uint8_of_nat(u64::from(b), "UInt8.instOfNat", u64::from(b))
        }

        fn list_ty(&mut self, elem_ty: u64) -> u64 {
            let l = self.c("List");
            self.app(l, elem_ty)
        }

        fn list_nil(&mut self, elem_ty: u64) -> u64 {
            let nil = self.c("List.nil");
            self.app(nil, elem_ty)
        }

        fn list_cons(&mut self, elem_ty: u64, head: u64, tail: u64) -> u64 {
            let cons = self.c("List.cons");
            self.apps(cons, &[elem_ty, head, tail])
        }

        fn byte_list_canonical(&mut self, bytes: &[u8]) -> u64 {
            let u8_ty = self.c("UInt8");
            let mut cur = self.list_nil(u8_ty);
            for &b in bytes.iter().rev() {
                let bv = self.uint8_canonical(b);
                cur = self.list_cons(u8_ty, bv, cur);
            }
            cur
        }

        fn def_decl(&mut self, name: &str, value_expr: u64) {
            let nid = self.name(name);
            self.lines.push(
                serde_json::json!({"def": {"name": nid, "levelParams": [], "value": value_expr}})
                    .to_string(),
            );
        }

        fn thm_decl(&mut self, name: &str, type_expr: u64) {
            let nid = self.name(name);
            self.lines.push(
                serde_json::json!({"thm": {"name": nid, "levelParams": [], "type": type_expr}})
                    .to_string(),
            );
        }

        fn finish(&self) -> Vec<u8> {
            format!("{}\n", self.lines.join("\n")).into_bytes()
        }
    }

    #[test]
    fn con_ron_rejects_whitespace_only_stderr_fail_closed() {
        let valid_stdout = "con-ron: accepted 17 declarations (--verified)\n";
        assert_eq!(
            parse_con_ron_verified_count(valid_stdout, "").expect("byte-empty stderr must pass"),
            17
        );
        for ws_stderr in [" ", "\n", " \n", "\t", "\r\n", "   \t\n"] {
            let err = parse_con_ron_verified_count(valid_stdout, ws_stderr)
                .expect_err("whitespace-only stderr MUST be rejected fail-closed");
            assert_eq!(
                err.code, "E_RELEASE_CON_RON_FAILED",
                "stderr={ws_stderr:?} returned unexpected code {}",
                err.code
            );
        }
    }

    #[test]
    fn export_dag_let_binding_exact_expr_rejects_mutated_child_swapped_child_and_wrong_stack_bound()
    {
        let build_case = |child_fn_name: &str,
                          child_off: u64,
                          swap_child_list: bool,
                          drop_child: bool,
                          mapper_name: &str,
                          stack_fn_name: &str,
                          stack_prog_name: &str|
         -> Vec<u8> {
            let mut b = TestExportBuilder::new();
            let linked_callee_ty = b.c("X86_64CallLinkSem.LinkedCallee");
            let link_entry_ty = b.c("X86_64CallLinkSem.LinkEntry");

            // Build `Mod.raChildLinkedCallees_0` as 3 leading lambdas over an ordered `List.cons`/`List.nil` list!
            let gc_a_fn = b.c("ModA.swCallee");
            let gc_a_off = b.nat_canonical(160);
            let bv2 = b.bvar(2);
            let bv1 = b.bvar(1);
            let bv0 = b.bvar(0);
            let gc_a_call = b.apps(gc_a_fn, &[gc_a_off, bv2, bv1, bv0]);
            let linked_proj = b.c("X86_64StoreWorldSem.StoreWorldCallee.linked");
            let elem_a = b.app(linked_proj, gc_a_call);

            let gc_b_fn = b.c("ModB.swCallee");
            let gc_b_off = b.nat_canonical(240);
            let gc_b_call = b.apps(gc_b_fn, &[gc_b_off, bv2, bv1, bv0]);
            let elem_b = b.app(linked_proj, gc_b_call);

            let nil = b.list_nil(linked_callee_ty);
            let list_body = if drop_child {
                b.list_cons(linked_callee_ty, elem_a, nil)
            } else if swap_child_list {
                let tail = b.list_cons(linked_callee_ty, elem_a, nil);
                b.list_cons(linked_callee_ty, elem_b, tail)
            } else {
                let tail = b.list_cons(linked_callee_ty, elem_b, nil);
                b.list_cons(linked_callee_ty, elem_a, tail)
            };
            let l1 = b.lam(list_body);
            let l2 = b.lam(l1);
            let l3 = b.lam(l2);
            b.def_decl("Mod.raChildLinkedCallees_0", l3);

            // 4 let-bindings inside `Mod.sw_ra_callee_binding_0`:
            // Let 0: swc := <child_fn_name> <child_off> BVar(2) BVar(1) BVar(0)
            let cf = b.c(child_fn_name);
            let co = b.nat_canonical(child_off);
            let let0 = b.apps(cf, &[co, bv2, bv1, bv0]);

            // Let 1: childCallees := Mod.raChildLinkedCallees_0 BVar(3) BVar(2) BVar(1)
            let bv3 = b.bvar(3);
            let cl_def = b.c("Mod.raChildLinkedCallees_0");
            let let1 = b.apps(cl_def, &[bv3, bv2, bv1]);

            // Let 2: childLinkTable := List.map LinkedCallee LinkEntry <mapper_name> BVar(0)
            let map_c = b.c("List.map");
            let mapper_c = b.c(mapper_name);
            let let2 = b.apps(map_c, &[linked_callee_ty, link_entry_ty, mapper_c, bv0]);

            // Let 3: childStackLim := <stack_fn_name> <stack_prog_name> BVar(0)
            let stack_fn_c = b.c(stack_fn_name);
            let stack_prog_c = b.c(stack_prog_name);
            let let3 = b.apps(stack_fn_c, &[stack_prog_c, bv0]);

            // Trivial Eq body referencing True (we are testing the 4 let-bindings directly)
            let true_c = b.c("True");
            let e3 = b.let_e(let3, true_c);
            let e2 = b.let_e(let2, e3);
            let e1 = b.let_e(let1, e2);
            let e0 = b.let_e(let0, e1);

            // 3 leading arrow binders: ymmInit, zmmHiInit, kInit
            let ymm_reg = b.c("X86_64Avx2Sem.YmmReg");
            let ymm = b.c("X86_64Avx2Sem.Ymm");
            let k_reg = b.c("X86_64Avx2Sem.KReg");
            let bv_c = b.c("BitVec");
            let n256 = b.nat_canonical(256);
            let n64 = b.nat_canonical(64);
            let bv256 = b.app(bv_c, n256);
            let bv64 = b.app(bv_c, n64);
            let arr0 = b.forall_e(ymm_reg, ymm);
            let arr1 = b.forall_e(ymm_reg, bv256);
            let arr2 = b.forall_e(k_reg, bv64);

            let f2 = b.forall_e(arr2, e0);
            let f1 = b.forall_e(arr1, f2);
            let f0 = b.forall_e(arr0, f1);
            b.thm_decl("Mod.sw_ra_callee_binding_0", f0);
            b.finish()
        };

        let elem_spec = |fn_name: &str, off: u64| ExpectedExprSpec::App {
            head_const: "X86_64StoreWorldSem.StoreWorldCallee.linked".to_string(),
            exact_arity: Some(1),
            tail_args: vec![ExpectedExprSpec::App {
                head_const: fn_name.to_string(),
                exact_arity: Some(4),
                tail_args: vec![
                    ExpectedExprSpec::NatLit(off),
                    ExpectedExprSpec::BVar(2),
                    ExpectedExprSpec::BVar(1),
                    ExpectedExprSpec::BVar(0),
                ],
                required_consts: Vec::new(),
            }],
            required_consts: Vec::new(),
        };
        let expected_list = ExpectedExprSpec::App {
            head_const: "List.cons".to_string(),
            exact_arity: Some(3),
            tail_args: vec![
                ExpectedExprSpec::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                elem_spec("ModA.swCallee", 160),
                ExpectedExprSpec::App {
                    head_const: "List.cons".to_string(),
                    exact_arity: Some(3),
                    tail_args: vec![
                        ExpectedExprSpec::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                        elem_spec("ModB.swCallee", 240),
                        ExpectedExprSpec::App {
                            head_const: "List.nil".to_string(),
                            exact_arity: Some(1),
                            tail_args: vec![ExpectedExprSpec::Const(
                                "X86_64CallLinkSem.LinkedCallee".to_string(),
                            )],
                            required_consts: Vec::new(),
                        },
                    ],
                    required_consts: Vec::new(),
                },
            ],
            required_consts: Vec::new(),
        };

        let spec = ExpectedTheoremSpec::StructuredProp {
            name: "Mod.sw_ra_callee_binding_0".to_string(),
            expected_leading_foralls: vec![
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![
                        "X86_64Avx2Sem.YmmReg".to_string(),
                        "X86_64Avx2Sem.Ymm".to_string(),
                    ],
                },
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![
                        "X86_64Avx2Sem.YmmReg".to_string(),
                        "BitVec".to_string(),
                    ],
                },
                ExpectedBinderSpec::Arrow {
                    required_consts: vec![
                        "X86_64Avx2Sem.KReg".to_string(),
                        "BitVec".to_string(),
                    ],
                },
            ],
            expected_lets: vec![
                ExpectedLetSpec::ExactExpr(ExpectedExprSpec::App {
                    head_const: "ChildMod.swCallee".to_string(),
                    exact_arity: Some(4),
                    tail_args: vec![
                        ExpectedExprSpec::NatLit(96),
                        ExpectedExprSpec::BVar(2),
                        ExpectedExprSpec::BVar(1),
                        ExpectedExprSpec::BVar(0),
                    ],
                    required_consts: Vec::new(),
                }),
                ExpectedLetSpec::ExactExpr(ExpectedExprSpec::DefApp {
                    def_name: "Mod.raChildLinkedCallees_0".to_string(),
                    args: vec![
                        ExpectedExprSpec::BVar(3),
                        ExpectedExprSpec::BVar(2),
                        ExpectedExprSpec::BVar(1),
                    ],
                    expected_lams: 3,
                    expected_body: Box::new(expected_list),
                }),
                ExpectedLetSpec::ExactExpr(ExpectedExprSpec::App {
                    head_const: "List.map".to_string(),
                    exact_arity: Some(4),
                    tail_args: vec![
                        ExpectedExprSpec::Const("X86_64CallLinkSem.LinkedCallee".to_string()),
                        ExpectedExprSpec::Const("X86_64CallLinkSem.LinkEntry".to_string()),
                        ExpectedExprSpec::Const(
                            "X86_64CallLinkSem.LinkedCallee.toLinkEntry".to_string(),
                        ),
                        ExpectedExprSpec::BVar(0),
                    ],
                    required_consts: Vec::new(),
                }),
                ExpectedLetSpec::ExactExpr(ExpectedExprSpec::App {
                    head_const: "X86_64StoreWorldSem.swStaticStackBound".to_string(),
                    exact_arity: Some(2),
                    tail_args: vec![
                        ExpectedExprSpec::Const("Mod.raChildProg_0".to_string()),
                        ExpectedExprSpec::BVar(0),
                    ],
                    required_consts: Vec::new(),
                }),
            ],
            expected_inner_foralls: 0,
            expected_exists_count: 0,
            expected_body_head: Some("True".to_string()),
            expected_conjuncts: Vec::new(),
            required_consts_anywhere: Vec::new(),
        };

        // Positive control MUST PASS!
        let good = build_case(
            "ChildMod.swCallee",
            96,
            false,
            false,
            "X86_64CallLinkSem.LinkedCallee.toLinkEntry",
            "X86_64StoreWorldSem.swStaticStackBound",
            "Mod.raChildProg_0",
        );
        inspect_and_verify_export_ndjson(&good, std::slice::from_ref(&spec), &[])
            .expect("exact 4-let positive control must pass");

        // Negative controls: EVERY mutation inside any of the 4 letE bindings MUST fail with E_RELEASE_THEOREM_SIGNATURE_MISMATCH!
        let bad_cases = [
            (
                "swapped child constructor in let 0",
                build_case(
                    "EvilMod.swCallee",
                    96,
                    false,
                    false,
                    "X86_64CallLinkSem.LinkedCallee.toLinkEntry",
                    "X86_64StoreWorldSem.swStaticStackBound",
                    "Mod.raChildProg_0",
                ),
            ),
            (
                "wrong target offset in let 0",
                build_case(
                    "ChildMod.swCallee",
                    128,
                    false,
                    false,
                    "X86_64CallLinkSem.LinkedCallee.toLinkEntry",
                    "X86_64StoreWorldSem.swStaticStackBound",
                    "Mod.raChildProg_0",
                ),
            ),
            (
                "swapped child order in let 1 DefApp List.cons",
                build_case(
                    "ChildMod.swCallee",
                    96,
                    true,
                    false,
                    "X86_64CallLinkSem.LinkedCallee.toLinkEntry",
                    "X86_64StoreWorldSem.swStaticStackBound",
                    "Mod.raChildProg_0",
                ),
            ),
            (
                "dropped child in let 1 DefApp List.cons",
                build_case(
                    "ChildMod.swCallee",
                    96,
                    false,
                    true,
                    "X86_64CallLinkSem.LinkedCallee.toLinkEntry",
                    "X86_64StoreWorldSem.swStaticStackBound",
                    "Mod.raChildProg_0",
                ),
            ),
            (
                "wrong mapper fn in let 2",
                build_case(
                    "ChildMod.swCallee",
                    96,
                    false,
                    false,
                    "Evil.toLinkEntry",
                    "X86_64StoreWorldSem.swStaticStackBound",
                    "Mod.raChildProg_0",
                ),
            ),
            (
                "wrong stack bound fn in let 3",
                build_case(
                    "ChildMod.swCallee",
                    96,
                    false,
                    false,
                    "X86_64CallLinkSem.LinkedCallee.toLinkEntry",
                    "Evil.fakeStackBound",
                    "Mod.raChildProg_0",
                ),
            ),
            (
                "wrong child prog in let 3",
                build_case(
                    "ChildMod.swCallee",
                    96,
                    false,
                    false,
                    "X86_64CallLinkSem.LinkedCallee.toLinkEntry",
                    "X86_64StoreWorldSem.swStaticStackBound",
                    "Mod.raChildProg_1",
                ),
            ),
        ];

        for (label, bytes) in bad_cases {
            let err = inspect_and_verify_export_ndjson(&bytes, std::slice::from_ref(&spec), &[])
                .expect_err(&format!("case `{label}` MUST fail closed"));
            assert_eq!(
                err.code, "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                "case `{label}` returned unexpected code {}: {}",
                err.code, err.message
            );
        }
    }

    #[test]
    fn export_dag_rejects_forged_ofnat_and_happend_typeclass_instances() {
        // 1. Canonical `OfNat.ofNat` (Nat, UInt8, BitVec) + canonical `HAppend.hAppend` positive control!
        {
            let mut b = TestExportBuilder::new();
            let lhs = b.byte_list_canonical(&[0x48, 0x89]);
            let rhs = b.byte_list_canonical(&[0xc3]);
            let u8_ty = b.c("UInt8");
            let list_u8 = b.list_ty(u8_ty);
            let list_inst_c = b.c("List.instAppend");
            let list_inst = b.app(list_inst_c, u8_ty);
            let happ_inst_c = b.c("instHAppendOfAppend");
            let happ_inst = b.apps(happ_inst_c, &[list_u8, list_inst]);
            let happ_c = b.c("HAppend.hAppend");
            let joined = b.apps(happ_c, &[list_u8, list_u8, list_u8, happ_inst, lhs, rhs]);
            b.def_decl("Mod.goodBytes", joined);

            // Theorem with canonical Nat & BitVec OfNat literals
            let eq = b.c("Eq");
            let nat_ty = b.c("Nat");
            let n42 = b.nat_canonical(42);
            let bv_c = b.c("BitVec");
            let w64 = b.nat_canonical(64);
            let bv64_ty = b.app(bv_c, w64);
            let bv_inst_c = b.c("BitVec.instOfNat");
            let w64_i = b.nat_canonical(64);
            let v7_i = b.nat_raw(7);
            let bv_inst = b.apps(bv_inst_c, &[w64_i, v7_i]);
            let of_nat_c = b.c("OfNat.ofNat");
            let v7 = b.nat_raw(7);
            let bv7 = b.apps(of_nat_c, &[bv64_ty, v7, bv_inst]);
            let thm_nat = b.apps(eq, &[nat_ty, n42, n42]);
            let thm_bv = b.apps(eq, &[bv64_ty, bv7, bv7]);
            b.thm_decl("Mod.goodNat", thm_nat);
            b.thm_decl("Mod.goodBv", thm_bv);

            let ndjson = b.finish();
            inspect_and_verify_export_ndjson(
                &ndjson,
                &[
                    ExpectedTheoremSpec::ExactEqExpr {
                        name: "Mod.goodNat".to_string(),
                        ty_head_const: "Nat".to_string(),
                        lhs: ExpectedExprSpec::NatLit(42),
                        rhs: ExpectedExprSpec::NatLit(42),
                    },
                    ExpectedTheoremSpec::ExactEqExpr {
                        name: "Mod.goodBv".to_string(),
                        ty_head_const: "BitVec".to_string(),
                        lhs: ExpectedExprSpec::BitVecLit { width: 64, val: 7 },
                        rhs: ExpectedExprSpec::BitVecLit { width: 64, val: 7 },
                    },
                ],
                &[ExpectedByteDefSpec {
                    def_name: "Mod.goodBytes".to_string(),
                    is_chunked_list: false,
                    expected_bytes: vec![0x48, 0x89, 0xc3],
                }],
            )
            .expect("canonical OfNat and HAppend instances must pass");
        }

        // 2. Forged `OfNat.ofNat Nat` instance (`Evil.instOfNatNat` or mismatched value arg)!
        for (label, inst_const, inst_arg) in [
            ("forged Nat OfNat instance", "Evil.instOfNatNat", 42),
            ("mismatched instOfNatNat arg", "instOfNatNat", 0),
        ] {
            let mut b = TestExportBuilder::new();
            let eq = b.c("Eq");
            let nat_ty = b.c("Nat");
            let forged_n = b.nat_of_nat(42, inst_const, inst_arg);
            let good_n = b.nat_canonical(42);
            let thm_ty = b.apps(eq, &[nat_ty, forged_n, good_n]);
            b.thm_decl("Mod.badNat", thm_ty);
            let err = inspect_and_verify_export_ndjson(
                &b.finish(),
                &[ExpectedTheoremSpec::ExactEqExpr {
                    name: "Mod.badNat".to_string(),
                    ty_head_const: "Nat".to_string(),
                    lhs: ExpectedExprSpec::NatLit(42),
                    rhs: ExpectedExprSpec::NatLit(42),
                }],
                &[],
            )
            .expect_err(&format!("case `{label}` MUST fail closed"));
            assert_eq!(err.code, "E_RELEASE_THEOREM_TYPE_MISMATCH");
        }

        // 3. Forged `OfNat.ofNat UInt8` instance (`Evil.instOfNatUInt8` or mismatched value arg)!
        for (label, inst_const, inst_arg) in [
            ("forged UInt8 OfNat instance", "Evil.instOfNatUInt8", 0x90),
            ("mismatched UInt8.instOfNat arg", "UInt8.instOfNat", 0x00),
        ] {
            let mut b = TestExportBuilder::new();
            let u8_ty = b.c("UInt8");
            let nil = b.list_nil(u8_ty);
            let forged_byte = b.uint8_of_nat(0x90, inst_const, inst_arg);
            let list = b.list_cons(u8_ty, forged_byte, nil);
            b.def_decl("Mod.badBytes", list);
            let true_c = b.c("True");
            b.thm_decl("Mod.okThm", true_c);
            let err = inspect_and_verify_export_ndjson(
                &b.finish(),
                &[ExpectedTheoremSpec::ExactConstApp {
                    name: "Mod.okThm".to_string(),
                    head_const: "True".to_string(),
                    arg_consts: Vec::new(),
                }],
                &[ExpectedByteDefSpec {
                    def_name: "Mod.badBytes".to_string(),
                    is_chunked_list: false,
                    expected_bytes: vec![0x90],
                }],
            )
            .expect_err(&format!("case `{label}` MUST fail closed"));
            assert_eq!(err.code, "E_RELEASE_EXPORT_BYTES_MISMATCH");
        }

        // 4. Forged `OfNat.ofNat (BitVec 64)` instance!
        {
            let mut b = TestExportBuilder::new();
            let eq = b.c("Eq");
            let bv_c = b.c("BitVec");
            let w64 = b.nat_canonical(64);
            let bv64_ty = b.app(bv_c, w64);
            let evil_inst_c = b.c("Evil.instOfNatBitVec");
            let w64_i = b.nat_canonical(64);
            let v7_i = b.nat_raw(7);
            let evil_inst = b.apps(evil_inst_c, &[w64_i, v7_i]);
            let of_nat_c = b.c("OfNat.ofNat");
            let v7 = b.nat_raw(7);
            let forged_bv = b.apps(of_nat_c, &[bv64_ty, v7, evil_inst]);
            let thm_ty = b.apps(eq, &[bv64_ty, forged_bv, forged_bv]);
            b.thm_decl("Mod.badBv", thm_ty);
            let err = inspect_and_verify_export_ndjson(
                &b.finish(),
                &[ExpectedTheoremSpec::ExactEqExpr {
                    name: "Mod.badBv".to_string(),
                    ty_head_const: "BitVec".to_string(),
                    lhs: ExpectedExprSpec::BitVecLit { width: 64, val: 7 },
                    rhs: ExpectedExprSpec::BitVecLit { width: 64, val: 7 },
                }],
                &[],
            )
            .expect_err("forged BitVec OfNat instance MUST fail closed");
            assert_eq!(err.code, "E_RELEASE_THEOREM_TYPE_MISMATCH");
        }

        // 5. Forged `HAppend.hAppend` outer or inner `Append` typeclass instance!
        for (label, outer_inst, inner_inst) in [
            (
                "forged outer HAppend instance",
                "Evil.instHAppend",
                "List.instAppend",
            ),
            (
                "forged inner List.instAppend instance",
                "instHAppendOfAppend",
                "Evil.instAppend",
            ),
        ] {
            let mut b = TestExportBuilder::new();
            let lhs = b.byte_list_canonical(&[0x48, 0x89]);
            let rhs = b.byte_list_canonical(&[0xc3]);
            let u8_ty = b.c("UInt8");
            let list_u8 = b.list_ty(u8_ty);
            let inner_c = b.c(inner_inst);
            let inner = b.app(inner_c, u8_ty);
            let outer_c = b.c(outer_inst);
            let outer = b.apps(outer_c, &[list_u8, inner]);
            let happ_c = b.c("HAppend.hAppend");
            let forged_append = b.apps(happ_c, &[list_u8, list_u8, list_u8, outer, lhs, rhs]);
            b.def_decl("Mod.badAppend", forged_append);
            let true_c = b.c("True");
            b.thm_decl("Mod.okThm", true_c);
            let err = inspect_and_verify_export_ndjson(
                &b.finish(),
                &[ExpectedTheoremSpec::ExactConstApp {
                    name: "Mod.okThm".to_string(),
                    head_const: "True".to_string(),
                    arg_consts: Vec::new(),
                }],
                &[ExpectedByteDefSpec {
                    def_name: "Mod.badAppend".to_string(),
                    is_chunked_list: false,
                    expected_bytes: vec![0x48, 0x89, 0xc3],
                }],
            )
            .expect_err(&format!("case `{label}` MUST fail closed"));
            assert_eq!(err.code, "E_RELEASE_EXPORT_BYTES_MISMATCH");
        }
    }

    /// Blocker #7 negative + positive controls: verify that the EXACT structural `ExportDag` AST
    /// checker for `NobleComposedNvmeAuthE2E.composed_nvme_auth_e2e_closed_certified` passes the
    /// genuine 11-binder / 10-let / 15-conjunct AST and rejects EVERY targeted mutation (event id
    /// `3 -> 4`, mailbox offsets `24 -> 32` / `8 -> 16`, stack bound `1112 -> 1104`, swapped
    /// connectives `And`/`Or`/`Ne`/`Not`, mutated conclusions `-30 -> 0` / `childProg_3 ->
    /// childProg_1` / `io+120 -> io+96` / `callCount 2 -> 1`) with
    /// `E_RELEASE_THEOREM_SIGNATURE_MISMATCH`!
    #[test]
    fn composed_nvme_auth_e2e_exact_export_dag_ast_positive_and_negative_controls() {
        fn emit_spec_expr(b: &mut TestExportBuilder, spec: &ExpectedExprSpec) -> u64 {
            match spec {
                ExpectedExprSpec::Const(name) => b.c(name),
                ExpectedExprSpec::BVar(idx) => b.bvar(*idx),
                ExpectedExprSpec::NatLit(n) => b.nat_canonical(*n),
                ExpectedExprSpec::AnyNatLit => b.nat_canonical(0),
                ExpectedExprSpec::StrLit(s) => {
                    b.push_expr(serde_json::json!({"strVal": s}))
                }
                ExpectedExprSpec::BitVecLit { width, val } => {
                    let h = b.c("BitVec.ofNat");
                    let w = b.nat_canonical(*width);
                    let v = b.nat_canonical(*val);
                    b.apps(h, &[w, v])
                }
                ExpectedExprSpec::UInt8Lit(byte) => b.uint8_canonical(*byte),
                ExpectedExprSpec::Forall { ty, body } => {
                    let ty_id = emit_spec_expr(b, ty);
                    let body_id = emit_spec_expr(b, body);
                    b.forall_e(ty_id, body_id)
                }
                ExpectedExprSpec::Lam { body } => {
                    let body_id = emit_spec_expr(b, body);
                    b.lam(body_id)
                }
                ExpectedExprSpec::ProofOrInstanceWildcard => b.c("True"),
                ExpectedExprSpec::App {
                    head_const,
                    exact_arity: _,
                    tail_args,
                    required_consts: _,
                } => {
                    let head = b.c(head_const);
                    let arg_ids: Vec<u64> =
                        tail_args.iter().map(|a| emit_spec_expr(b, a)).collect();
                    b.apps(head, &arg_ids)
                }
                ExpectedExprSpec::BVarApp { fn_bvar, args } => {
                    let head = b.bvar(*fn_bvar);
                    let arg_ids: Vec<u64> = args.iter().map(|a| emit_spec_expr(b, a)).collect();
                    b.apps(head, &arg_ids)
                }
                ExpectedExprSpec::DefApp {
                    def_name,
                    args,
                    expected_lams: _,
                    expected_body: _,
                } => {
                    let head = b.c(def_name);
                    let arg_ids: Vec<u64> = args.iter().map(|a| emit_spec_expr(b, a)).collect();
                    b.apps(head, &arg_ids)
                }
            }
        }

        fn emit_structured_prop(spec: &ExpectedTheoremSpec) -> Vec<u8> {
            let ExpectedTheoremSpec::StructuredProp {
                name,
                expected_leading_foralls,
                expected_lets,
                expected_inner_foralls: _,
                expected_exists_count: _,
                expected_body_head: _,
                expected_conjuncts,
                required_consts_anywhere: _,
            } = spec
            else {
                panic!("expected StructuredProp");
            };
            let mut b = TestExportBuilder::new();
            let mut conj_ids: Vec<u64> = expected_conjuncts
                .iter()
                .map(|c_spec| match c_spec {
                    ExpectedConjunctSpec::ExactExpr(expr) => emit_spec_expr(&mut b, expr),
                    _ => panic!("expected ExactExpr conjunct"),
                })
                .collect();
            let mut body = conj_ids.pop().expect("non-empty conjuncts");
            while let Some(prev) = conj_ids.pop() {
                let and_c = b.c("And");
                body = b.apps(and_c, &[prev, body]);
            }
            for let_spec in expected_lets.iter().rev() {
                let val_id = match let_spec {
                    ExpectedLetSpec::ExactExpr(expr) => emit_spec_expr(&mut b, expr),
                    _ => panic!("expected ExactExpr let"),
                };
                body = b.let_e(val_id, body);
            }
            for binder_spec in expected_leading_foralls.iter().rev() {
                let ty_id = match binder_spec {
                    ExpectedBinderSpec::ExactExpr(expr) => emit_spec_expr(&mut b, expr),
                    _ => panic!("expected ExactExpr binder"),
                };
                body = b.forall_e(ty_id, body);
            }
            b.thm_decl(name, body);
            b.finish()
        }

        fn replace_first_bv64(expr: &mut ExpectedExprSpec, from: u64, to: u64) -> bool {
            match expr {
                ExpectedExprSpec::BitVecLit { width: 64, val } if *val == from => {
                    *val = to;
                    true
                }
                ExpectedExprSpec::Forall { ty, body } => {
                    replace_first_bv64(ty, from, to) || replace_first_bv64(body, from, to)
                }
                ExpectedExprSpec::Lam { body } => replace_first_bv64(body, from, to),
                ExpectedExprSpec::App {
                    head_const: _,
                    exact_arity: _,
                    tail_args,
                    required_consts: _,
                } => tail_args.iter_mut().any(|a| replace_first_bv64(a, from, to)),
                _ => false,
            }
        }

        fn replace_first_nat(expr: &mut ExpectedExprSpec, from: u64, to: u64) -> bool {
            match expr {
                ExpectedExprSpec::NatLit(v) if *v == from => {
                    *v = to;
                    true
                }
                ExpectedExprSpec::Forall { ty, body } => {
                    replace_first_nat(ty, from, to) || replace_first_nat(body, from, to)
                }
                ExpectedExprSpec::Lam { body } => replace_first_nat(body, from, to),
                ExpectedExprSpec::App {
                    head_const: _,
                    exact_arity: _,
                    tail_args,
                    required_consts: _,
                } => tail_args.iter_mut().any(|a| replace_first_nat(a, from, to)),
                _ => false,
            }
        }

        fn replace_first_const_or_head(
            expr: &mut ExpectedExprSpec,
            from: &str,
            to: &str,
        ) -> bool {
            match expr {
                ExpectedExprSpec::Const(s) if s == from => {
                    *s = to.to_string();
                    true
                }
                ExpectedExprSpec::Forall { ty, body } => {
                    replace_first_const_or_head(ty, from, to)
                        || replace_first_const_or_head(body, from, to)
                }
                ExpectedExprSpec::Lam { body } => replace_first_const_or_head(body, from, to),
                ExpectedExprSpec::App {
                    head_const,
                    exact_arity: _,
                    tail_args,
                    required_consts: _,
                } => {
                    if head_const == from {
                        *head_const = to.to_string();
                        true
                    } else {
                        tail_args
                            .iter_mut()
                            .any(|a| replace_first_const_or_head(a, from, to))
                    }
                }
                _ => false,
            }
        }

        let canonical_spec =
            crate::release::check::build_composed_nvme_auth_e2e_theorem_spec(1112);

        // Positive control: canonical 11-binder / 10-let / 15-conjunct AST MUST PASS!
        let good_ndjson = emit_structured_prop(&canonical_spec);
        let ok = inspect_and_verify_export_ndjson(
            &good_ndjson,
            std::slice::from_ref(&canonical_spec),
            &[],
        )
        .expect("canonical closed composed_nvme_auth_e2e_closed_certified AST MUST pass");
        assert_eq!(
            ok.verified_theorems,
            vec![crate::release::check::COMPOSED_NVME_AUTH_E2E_THEOREM.to_string()]
        );

        type SpecMutator = (&'static str, Box<dyn Fn(&mut ExpectedTheoremSpec)>);
        let mutations: Vec<SpecMutator> = vec![
            (
                "mutate event id 3 -> 4 in hevent binder",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts: _,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedBinderSpec::ExactExpr(ref mut e) =
                            expected_leading_foralls[5]
                        {
                            assert!(replace_first_bv64(e, 3, 4));
                        }
                    }
                }),
            ),
            (
                "swap subOp mailbox offset 24 -> 32 in Let[1]",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts: _,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedLetSpec::ExactExpr(ref mut e) = expected_lets[1] {
                            assert!(replace_first_bv64(e, 24, 32));
                        }
                    }
                }),
            ),
            (
                "mutate capGen mailbox offset 8 -> 16 in Let[4]",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts: _,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedLetSpec::ExactExpr(ref mut e) = expected_lets[4] {
                            assert!(replace_first_bv64(e, 8, 16));
                        }
                    }
                }),
            ),
            (
                "mutate stack bound 1112 -> 1104 in hstack binder",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts: _,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedBinderSpec::ExactExpr(ref mut e) =
                            expected_leading_foralls[7]
                        {
                            assert!(replace_first_nat(e, 1112, 1104));
                        }
                    }
                }),
            ),
            (
                "swap And -> Or in Conj[10] all-executions trace authorization",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[10] {
                            assert!(replace_first_const_or_head(e, "And", "Or"));
                        }
                    }
                }),
            ),
            (
                "swap Ne -> Eq on booted check in Conj[13] denied branch",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[13] {
                            assert!(replace_first_const_or_head(e, "Ne", "Eq"));
                        }
                    }
                }),
            ),
            (
                "swap Or -> And on subOp ∈ {1,2} in Conj[13] denied branch",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[13] {
                            assert!(replace_first_const_or_head(e, "Or", "And"));
                        }
                    }
                }),
            ),
            (
                "drop Not on Event3CapAuthorized in Conj[13] denied branch",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[13] {
                            assert!(replace_first_const_or_head(e, "Not", "id"));
                        }
                    }
                }),
            ),
            (
                "mutate unbooted error code -30 -> 0 in Conj[12]",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[12] {
                            assert!(replace_first_bv64(e, 18_446_744_073_709_551_586, 0));
                        }
                    }
                }),
            ),
            (
                "swap childProg_3 -> childProg_1 in Conj[14] authorized conclusion",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[14] {
                            assert!(replace_first_const_or_head(
                                e,
                                "NobleComposedNvmeAuthE2E.childProg_3",
                                "NobleComposedNvmeAuthE2E.childProg_1"
                            ));
                        }
                    }
                }),
            ),
            (
                "mutate io+120 -> io+96 status output offset in Conj[14]",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[14] {
                            assert!(replace_first_bv64(e, 120, 96));
                        }
                    }
                }),
            ),
            (
                "mutate authorized callCount 2 -> 1 in Conj[14]",
                Box::new(|spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[14] {
                            assert!(replace_first_nat(e, 2, 1));
                        }
                    }
                }),
            ),
        ];

        for (label, mutate) in mutations {
            let mut mutated_spec = canonical_spec.clone();
            mutate(&mut mutated_spec);
            let bad_ndjson = emit_structured_prop(&mutated_spec);
            let err = inspect_and_verify_export_ndjson(
                &bad_ndjson,
                std::slice::from_ref(&canonical_spec),
                &[],
            )
            .expect_err(&format!("mutation `{label}` MUST be rejected fail-closed"));
            assert_eq!(
                err.code, "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                "mutation `{label}` returned unexpected code {}: {}",
                err.code, err.message
            );
        }
    }

    /// Fable 5.2 P2 hardening: targeted positive + negative `ExportDag` AST mutation tests for
    /// `build_composed_nvme_auth_parametric_theorem_spec` covering:
    /// 1. Mutated stack bound (`root_peak_stack` / `1536`),
    /// 2. Swapped child (`childProg_1` -> `childProg_0`),
    /// 3. Weakened conclusion (`callCount 2 -> 1`, weakened `EventTraceAuthorized`),
    /// 4. Re-injected `cq_phase` antecedent in `Conj[17]` (`P1-2` regression guard!).
    #[test]
    fn composed_nvme_auth_parametric_export_dag_negative_mutations() {
        use std::collections::BTreeSet;

        fn emit_spec_expr_with_defs(
            b: &mut TestExportBuilder,
            emitted_defs: &mut BTreeSet<String>,
            spec: &ExpectedExprSpec,
        ) -> u64 {
            match spec {
                ExpectedExprSpec::Const(name) => b.c(name),
                ExpectedExprSpec::BVar(idx) => b.bvar(*idx),
                ExpectedExprSpec::NatLit(n) => b.nat_canonical(*n),
                ExpectedExprSpec::AnyNatLit => b.nat_canonical(0),
                ExpectedExprSpec::StrLit(s) => b.push_expr(serde_json::json!({"strVal": s})),
                ExpectedExprSpec::BitVecLit { width, val } => {
                    let h = b.c("BitVec.ofNat");
                    let w = b.nat_canonical(*width);
                    let v = b.nat_canonical(*val);
                    b.apps(h, &[w, v])
                }
                ExpectedExprSpec::UInt8Lit(byte) => b.uint8_canonical(*byte),
                ExpectedExprSpec::Forall { ty, body } => {
                    let ty_id = emit_spec_expr_with_defs(b, emitted_defs, ty);
                    let body_id = emit_spec_expr_with_defs(b, emitted_defs, body);
                    b.forall_e(ty_id, body_id)
                }
                ExpectedExprSpec::Lam { body } => {
                    let body_id = emit_spec_expr_with_defs(b, emitted_defs, body);
                    b.lam(body_id)
                }
                ExpectedExprSpec::ProofOrInstanceWildcard => b.c("True"),
                ExpectedExprSpec::App {
                    head_const,
                    exact_arity: _,
                    tail_args,
                    required_consts: _,
                } => {
                    let head = b.c(head_const);
                    let arg_ids: Vec<u64> = tail_args
                        .iter()
                        .map(|a| emit_spec_expr_with_defs(b, emitted_defs, a))
                        .collect();
                    b.apps(head, &arg_ids)
                }
                ExpectedExprSpec::BVarApp { fn_bvar, args } => {
                    let head = b.bvar(*fn_bvar);
                    let arg_ids: Vec<u64> = args
                        .iter()
                        .map(|a| emit_spec_expr_with_defs(b, emitted_defs, a))
                        .collect();
                    b.apps(head, &arg_ids)
                }
                ExpectedExprSpec::DefApp {
                    def_name,
                    args,
                    expected_lams,
                    expected_body,
                } => {
                    if emitted_defs.insert(def_name.clone()) {
                        let mut val_id = emit_spec_expr_with_defs(b, emitted_defs, expected_body);
                        for _ in 0..*expected_lams {
                            val_id = b.lam(val_id);
                        }
                        b.def_decl(def_name, val_id);
                    }
                    let head = b.c(def_name);
                    let arg_ids: Vec<u64> = args
                        .iter()
                        .map(|a| emit_spec_expr_with_defs(b, emitted_defs, a))
                        .collect();
                    b.apps(head, &arg_ids)
                }
            }
        }

        fn emit_parametric_prop(spec: &ExpectedTheoremSpec) -> Vec<u8> {
            let ExpectedTheoremSpec::StructuredProp {
                name,
                expected_leading_foralls,
                expected_lets,
                expected_inner_foralls: _,
                expected_exists_count: _,
                expected_body_head: _,
                expected_conjuncts,
                required_consts_anywhere: _,
            } = spec
            else {
                panic!("expected StructuredProp");
            };
            let mut b = TestExportBuilder::new();
            let mut emitted_defs = BTreeSet::new();
            let mut conj_ids: Vec<u64> = expected_conjuncts
                .iter()
                .map(|c_spec| match c_spec {
                    ExpectedConjunctSpec::ExactExpr(e) => {
                        emit_spec_expr_with_defs(&mut b, &mut emitted_defs, e)
                    }
                    other => panic!("unexpected conjunct spec {other:?}"),
                })
                .collect();
            let mut body_id = conj_ids.pop().expect("non-empty conjuncts");
            while let Some(prev) = conj_ids.pop() {
                let and_c = b.c("And");
                body_id = b.apps(and_c, &[prev, body_id]);
            }
            for let_spec in expected_lets.iter().rev() {
                let val_id = match let_spec {
                    ExpectedLetSpec::ExactExpr(e) => {
                        emit_spec_expr_with_defs(&mut b, &mut emitted_defs, e)
                    }
                    other => panic!("unexpected let spec {other:?}"),
                };
                body_id = b.let_e(val_id, body_id);
            }
            for binder in expected_leading_foralls.iter().rev() {
                let ty_id = match binder {
                    ExpectedBinderSpec::ExactExpr(e) => {
                        emit_spec_expr_with_defs(&mut b, &mut emitted_defs, e)
                    }
                    other => panic!("unexpected binder spec {other:?}"),
                };
                body_id = b.forall_e(ty_id, body_id);
            }
            b.thm_decl(name, body_id);
            b.finish()
        }

        fn replace_first_const(e: &mut ExpectedExprSpec, from: &str, to: &str) -> bool {
            match e {
                ExpectedExprSpec::Const(n) => {
                    if n == from {
                        *n = to.to_string();
                        return true;
                    }
                    false
                }
                ExpectedExprSpec::App {
                    head_const,
                    exact_arity: _,
                    tail_args,
                    required_consts: _,
                } => {
                    if head_const == from {
                        *head_const = to.to_string();
                        return true;
                    }
                    for a in tail_args {
                        if replace_first_const(a, from, to) {
                            return true;
                        }
                    }
                    false
                }
                ExpectedExprSpec::Forall { ty, body } => {
                    replace_first_const(ty, from, to) || replace_first_const(body, from, to)
                }
                ExpectedExprSpec::Lam { body } => replace_first_const(body, from, to),
                ExpectedExprSpec::BVarApp { fn_bvar: _, args } => {
                    args.iter_mut().any(|a| replace_first_const(a, from, to))
                }
                ExpectedExprSpec::DefApp {
                    def_name: _,
                    args,
                    expected_lams: _,
                    expected_body,
                } => {
                    args.iter_mut().any(|a| replace_first_const(a, from, to))
                        || replace_first_const(expected_body, from, to)
                }
                ExpectedExprSpec::BVar(_)
                | ExpectedExprSpec::NatLit(_)
                | ExpectedExprSpec::AnyNatLit
                | ExpectedExprSpec::StrLit(_)
                | ExpectedExprSpec::BitVecLit { .. }
                | ExpectedExprSpec::UInt8Lit(_)
                | ExpectedExprSpec::ProofOrInstanceWildcard => false,
            }
        }

        fn replace_first_nat_lit(e: &mut ExpectedExprSpec, from: u64, to: u64) -> bool {
            match e {
                ExpectedExprSpec::NatLit(v) => {
                    if *v == from {
                        *v = to;
                        return true;
                    }
                    false
                }
                ExpectedExprSpec::App {
                    head_const: _,
                    exact_arity: _,
                    tail_args,
                    required_consts: _,
                } => tail_args
                    .iter_mut()
                    .any(|a| replace_first_nat_lit(a, from, to)),
                ExpectedExprSpec::Forall { ty, body } => {
                    replace_first_nat_lit(ty, from, to) || replace_first_nat_lit(body, from, to)
                }
                ExpectedExprSpec::Lam { body } => replace_first_nat_lit(body, from, to),
                ExpectedExprSpec::BVarApp { fn_bvar: _, args } => {
                    args.iter_mut().any(|a| replace_first_nat_lit(a, from, to))
                }
                ExpectedExprSpec::DefApp {
                    def_name: _,
                    args,
                    expected_lams: _,
                    expected_body,
                } => {
                    args.iter_mut().any(|a| replace_first_nat_lit(a, from, to))
                        || replace_first_nat_lit(expected_body, from, to)
                }
                ExpectedExprSpec::Const(_)
                | ExpectedExprSpec::BVar(_)
                | ExpectedExprSpec::AnyNatLit
                | ExpectedExprSpec::StrLit(_)
                | ExpectedExprSpec::BitVecLit { .. }
                | ExpectedExprSpec::UInt8Lit(_)
                | ExpectedExprSpec::ProofOrInstanceWildcard => false,
            }
        }

        let builtins = noble_ssa::nssa_call_ir::CalleeRegistry::with_builtin_proved_kernels();
        let minimal_ssa = "fn minimal_cand(buf.u8 %a, buf.u8 %b, %c: i64, %d: i64) -> i64 {\n  ret %c\n}\n";
        let cand_prog = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(minimal_ssa, &builtins)
            .expect("parse minimal candidate");
        let root_prog = noble_ssa::nssa_store_world_ir::parse_store_world_ssa(minimal_ssa, &builtins)
            .expect("parse minimal root");

        let canonical_spec = crate::release::check::build_composed_nvme_auth_parametric_theorem_spec(
            "0000000000000000000000000000000000000000000000000000000000000001",
            &cand_prog,
            &root_prog,
            856,
            1080,
        );

        // Positive control: canonical parametric theorem MUST pass ExportDag verification.
        let good_ndjson = emit_parametric_prop(&canonical_spec);
        inspect_and_verify_export_ndjson(
            &good_ndjson,
            std::slice::from_ref(&canonical_spec),
            &[],
        )
        .expect("canonical parametric theorem spec MUST pass ExportDag verification");

        type ParametricSpecMutation = (&'static str, fn(&mut ExpectedTheoremSpec));
        let mutations: Vec<ParametricSpecMutation> = vec![
            (
                "mutated root stack bound 1080 -> 1088",
                |spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[10] {
                            assert!(replace_first_nat_lit(e, 1080, 1088));
                        }
                    }
                },
            ),
            (
                "swapped childProg_1 -> childProg_0 in Conj[16]",
                |spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[16] {
                            assert!(replace_first_const(
                                e,
                                "NobleComposedNvmeAuthE2E.childProg_1",
                                "NobleComposedNvmeAuthE2E.childProg_0",
                            ));
                        }
                    }
                },
            ),
            (
                "weakened conclusion: authorized callCount 2 -> 1 in Conj[17]",
                |spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ref mut e) = expected_conjuncts[17] {
                            assert!(replace_first_nat_lit(e, 2, 1));
                        }
                    }
                },
            ),
            (
                "re-injected cq_phase antecedent in Conj[17] (P1-2 regression)",
                |spec| {
                    if let ExpectedTheoremSpec::StructuredProp {
                        name: _,
                        expected_leading_foralls: _,
                        expected_lets: _,
                        expected_inner_foralls: _,
                        expected_exists_count: _,
                        expected_body_head: _,
                        expected_conjuncts,
                        required_consts_anywhere: _,
                    } = spec
                    {
                        if let ExpectedConjunctSpec::ExactExpr(ExpectedExprSpec::Forall {
                            ty: _,
                            body: b1,
                        }) = &mut expected_conjuncts[17]
                        {
                            if let ExpectedExprSpec::Forall { ty: _, body: b2 } = b1.as_mut() {
                                if let ExpectedExprSpec::Forall { ty: _, body: b3 } = b2.as_mut() {
                                    let inner = b3.as_ref().clone();
                                    **b3 = ExpectedExprSpec::Forall {
                                        ty: Box::new(ExpectedExprSpec::Const("True".to_string())),
                                        body: Box::new(inner),
                                    };
                                }
                            }
                        }
                    }
                },
            ),
        ];

        for (label, mutate) in mutations {
            let mut mutated_spec = canonical_spec.clone();
            mutate(&mut mutated_spec);
            let bad_ndjson = emit_parametric_prop(&mutated_spec);
            let err = inspect_and_verify_export_ndjson(
                &bad_ndjson,
                std::slice::from_ref(&canonical_spec),
                &[],
            )
            .expect_err(&format!("parametric mutation `{label}` MUST fail closed"));
            assert_eq!(
                err.code, "E_RELEASE_THEOREM_SIGNATURE_MISMATCH",
                "parametric mutation `{label}` returned unexpected code {}: {}",
                err.code, err.message
            );
        }
    }

    fn sh_cmd(script: &str) -> Command {
        let mut cmd = Command::new("/bin/sh");
        cmd.arg("-c").arg(script);
        cmd
    }

    fn mock_nanoda_ok(sleep_sec: &str, count: usize) -> Command {
        sh_cmd(&format!(
            "sleep {sleep_sec}; printf 'Checked {count} declarations with no errors\\n'"
        ))
    }

    fn mock_con_ron_ok(sleep_sec: &str, count: usize) -> Command {
        sh_cmd(&format!(
            "sleep {sleep_sec}; printf 'con-ron: accepted {count} declarations (--verified)\\n'"
        ))
    }

    fn mock_paranoid_ok(sleep_sec: &str, mod_name: &str) -> Command {
        sh_cmd(&format!(
            "sleep {sleep_sec}; printf 'replaying {mod_name} with --fresh\\n'"
        ))
    }

    #[test]
    fn parallel_triple_kernel_reduces_wall_clock_latency_and_preserves_counts() {
        let wall_start = Instant::now();
        let outcome = run_triple_kernels_parallel(
            mock_nanoda_ok("0.15", 137),
            mock_con_ron_ok("0.15", 137),
            mock_paranoid_ok("0.15", "ParallelMod"),
            "ParallelMod",
            5_000,
            5_000,
        )
        .expect("all three concurrent kernels MUST pass");
        let wall_ms = wall_start.elapsed().as_millis() as u64;

        assert_eq!(outcome.nanoda_declarations_checked, 137);
        assert_eq!(outcome.con_ron_declarations_checked, 137);
        let serial_sum_ms = outcome
            .nanoda_ms
            .saturating_add(outcome.con_ron_ms)
            .saturating_add(outcome.leanchecker_paranoid_ms);
        assert!(
            wall_ms < serial_sum_ms,
            "parallel triple-kernel wall clock ({wall_ms} ms) MUST be strictly less than serial sum ({serial_sum_ms} ms = {} + {} + {})",
            outcome.nanoda_ms,
            outcome.con_ron_ms,
            outcome.leanchecker_paranoid_ms
        );
    }

    #[test]
    fn parallel_triple_kernel_fail_closed_when_each_individual_kernel_fails() {
        // 1a. nanoda_bin nonzero exit -> E_RELEASE_NANODA_FAILED
        let err = run_triple_kernels_parallel(
            sh_cmd("echo 'forbidden axiom' >&2; exit 1"),
            mock_con_ron_ok("0", 42),
            mock_paranoid_ok("0", "ModA"),
            "ModA",
            5_000,
            5_000,
        )
        .expect_err("nanoda nonzero exit MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_NANODA_FAILED");

        // 1b. nanoda_bin exits 0 without required sentinel -> E_RELEASE_NANODA_FAILED
        let err = run_triple_kernels_parallel(
            sh_cmd("printf 'Checked 0 declarations with no errors\\n'"),
            mock_con_ron_ok("0", 42),
            mock_paranoid_ok("0", "ModA"),
            "ModA",
            5_000,
            5_000,
        )
        .expect_err("nanoda missing positive sentinel MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_NANODA_FAILED");

        // 2a. con-ron exit 1 -> E_RELEASE_CON_RON_REJECTED
        let err = run_triple_kernels_parallel(
            mock_nanoda_ok("0", 42),
            sh_cmd("echo 'type error' >&2; exit 1"),
            mock_paranoid_ok("0", "ModB"),
            "ModB",
            5_000,
            5_000,
        )
        .expect_err("con-ron exit 1 MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_CON_RON_REJECTED");

        // 2b. con-ron exit 2 -> E_RELEASE_CON_RON_DECLINED
        let err = run_triple_kernels_parallel(
            mock_nanoda_ok("0", 42),
            sh_cmd("exit 2"),
            mock_paranoid_ok("0", "ModB"),
            "ModB",
            5_000,
            5_000,
        )
        .expect_err("con-ron exit 2 MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_CON_RON_DECLINED");

        // 2c. con-ron exit 3 -> E_RELEASE_CON_RON_FAILED
        let err = run_triple_kernels_parallel(
            mock_nanoda_ok("0", 42),
            sh_cmd("exit 3"),
            mock_paranoid_ok("0", "ModB"),
            "ModB",
            5_000,
            5_000,
        )
        .expect_err("con-ron exit 3 MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_CON_RON_FAILED");

        // 2d. con-ron exit 0 with non-empty stderr -> E_RELEASE_CON_RON_FAILED
        let err = run_triple_kernels_parallel(
            mock_nanoda_ok("0", 42),
            sh_cmd("printf 'con-ron: accepted 42 declarations (--verified)\\n'; printf ' ' >&2"),
            mock_paranoid_ok("0", "ModB"),
            "ModB",
            5_000,
            5_000,
        )
        .expect_err("con-ron non-empty stderr MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_CON_RON_FAILED");

        // 3a. leanchecker-paranoid exit 1 -> E_RELEASE_PARANOID_FAILED
        let err = run_triple_kernels_parallel(
            mock_nanoda_ok("0", 42),
            mock_con_ron_ok("0", 42),
            sh_cmd("echo 'kernel error' >&2; exit 1"),
            "ModC",
            5_000,
            5_000,
        )
        .expect_err("paranoid exit 1 MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_PARANOID_FAILED");

        // 3b. leanchecker-paranoid missing sentinel -> E_RELEASE_PARANOID_FAILED
        let err = run_triple_kernels_parallel(
            mock_nanoda_ok("0", 42),
            mock_con_ron_ok("0", 42),
            sh_cmd("printf 'replaying WrongMod with --fresh\\n'"),
            "ModC",
            5_000,
            5_000,
        )
        .expect_err("paranoid wrong module sentinel MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_PARANOID_FAILED");

        // 3c. leanchecker-paranoid emits forbidden diagnostic -> E_RELEASE_PARANOID_FAILED
        let err = run_triple_kernels_parallel(
            mock_nanoda_ok("0", 42),
            mock_con_ron_ok("0", 42),
            sh_cmd("printf 'replaying ModC with --fresh\\nerror: corrupted olean\\n'"),
            "ModC",
            5_000,
            5_000,
        )
        .expect_err("paranoid error diagnostic MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_PARANOID_FAILED");
    }

    #[test]
    fn parallel_triple_kernel_preserves_deterministic_error_precedence() {
        // Even when paranoid fails IMMEDIATELY (0s), con-ron fails second (0.04s), and
        // nanoda fails LAST (0.10s), precedence MUST stay nanoda > con-ron > paranoid!
        let err = run_triple_kernels_parallel(
            sh_cmd("sleep 0.10; exit 1"),
            sh_cmd("sleep 0.04; exit 1"),
            sh_cmd("exit 1"),
            "PrecMod",
            5_000,
            5_000,
        )
        .expect_err("all-fail case MUST fail closed");
        assert_eq!(err.code, "E_RELEASE_NANODA_FAILED");

        // When nanoda succeeds SLOWLY (0.10s), paranoid fails IMMEDIATELY (0s), and
        // con-ron fails at 0.04s (exit 1), precedence MUST return con-ron's error!
        let err = run_triple_kernels_parallel(
            mock_nanoda_ok("0.10", 19),
            sh_cmd("sleep 0.04; exit 1"),
            sh_cmd("exit 1"),
            "PrecMod",
            5_000,
            5_000,
        )
        .expect_err("con-ron + paranoid fail MUST return con-ron error");
        assert_eq!(err.code, "E_RELEASE_CON_RON_REJECTED");
    }

    #[test]
    fn triple_kernel_scratch_dirs_are_pairwise_disjoint() {
        let unique = format!(
            "noble-pcc-triple-scratch-test-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
        );
        let root = std::env::temp_dir().join(unique);
        fs::create_dir_all(&root).expect("create temp test root");
        let scratch = TripleKernelScratchDirs::create_under(&root)
            .expect("create isolated triple-kernel scratch dirs");
        let all_dirs = [
            &scratch.nanoda_cwd,
            &scratch.nanoda_home,
            &scratch.nanoda_tmp,
            &scratch.con_ron_cwd,
            &scratch.con_ron_home,
            &scratch.con_ron_tmp,
            &scratch.paranoid_cwd,
            &scratch.paranoid_home,
            &scratch.paranoid_tmp,
        ];
        let mut unique_paths = BTreeSet::new();
        for d in all_dirs {
            assert!(d.is_dir(), "scratch dir `{}` must exist", d.display());
            assert!(
                unique_paths.insert(d.clone()),
                "duplicate scratch dir `{}`",
                d.display()
            );
        }
        assert_eq!(unique_paths.len(), 9);
        let _ = fs::remove_dir_all(&root);
    }
}
