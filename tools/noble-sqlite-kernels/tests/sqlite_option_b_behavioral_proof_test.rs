#![forbid(unsafe_code)]
//! Rust-to-Lean Exact Byte-Binding & Live `#![no_std]` `NoStdLeanKernel` `NLD1` Replay Test
//! for `verification/gpu-lower/proofs/NobleSqliteBehavioralRefineProof.lean`.
//!
//! Closes the behavioral refinement proof gap end-to-end:
//! 1. Parses the verbatim x86-64 machine-code byte arrays directly out of
//!    `NobleSqliteBehavioralRefineProof.lean` and asserts 100% byte-for-byte + BLAKE3 equality
//!    against live `noble_sqlite_kernels::{emit_sql_btree_bsearch_x86, emit_sql_wal_checksum_x86,
//!    emit_sql_varint_batch_x86}` emitted machine bytes.
//! 2. Verifies zero forbidden Lean axioms/tactics (`sorry`, `admit`, `native_decide`, `bv_decide`,
//!    `axiom`, `unsafe`, `partial`) in `NobleSqliteBehavioralRefineProof.lean`.
//! 3. Compiles `NobleSqliteBehavioralRefineProof.lean` with `lean -DwarningAsError=true` into a
//!    private auto-cleaned scratch directory (leaving ZERO `.olean` files in the repository),
//!    exports a shared `BaseEnvCheckpoint` + per-theorem `leanexport --format=ndjson` closures,
//!    encodes real `NLD1` binary Merkle-delta proofs via `encode_delta_from_text_export`, and
//!    replays ALL 9 behavioral refinement & refutation theorems live through `#![no_std]`
//!    `NoStdLeanKernel::verify_binary_delta_export` (plus fail-closed tamper controls).

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_sqlite_kernels::{
    emit_sql_btree_bsearch_x86, emit_sql_varint_batch_x86, emit_sql_wal_checksum_x86,
    ref_btree_bsearch_i64, ref_varint_decode_batch, ref_wal_checksum_words,
};
use noble_verify_core::{
    checkpoint_base_env,
    BaseCheckpointRoots,
    DeltaVerifyPolicy,
    KernelCheckLimits,
    NoStdLeanKernel,
    E_DELTA_BASE_CLOSURE_MISMATCH,
    E_DELTA_PAYLOAD_HASH_MISMATCH,
    MAX_DELTA_WIRE_BYTES,
    NLD1_HEADER_BYTES,
    NLD1_MAGIC,
};
use noble_verify_ext::{encode_delta_from_text_export, seal_nld1_payload_digest};

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);

const BEHAVIORAL_LEAN_REL_PATH: &str =
    "verification/gpu-lower/proofs/NobleSqliteBehavioralRefineProof.lean";

const BEHAVIORAL_LEAN_MODULE: &str = "NobleSqliteBehavioralRefineProof";

const MAX_BEHAVIORAL_BASE_NDJSON_BYTES: usize = 32 * 1024 * 1024;

const PERMITTED_LEAN_AXIOMS: &[&str] = &["propext", "Classical.choice", "Quot.sound"];

/// Shared base declarations exported into the `BaseEnvCheckpoint` so every behavioral theorem's
/// `NLD1` binary delta carries strictly its incremental proof closure on top of the concrete
/// x86-64 machine semantics, verbatim machine bytes, and SQLite mathematical specifications.
const BEHAVIORAL_BASE_DECLS: &[&str] = &[
    "Nat.add",
    "Nat.sub",
    "Nat.mul",
    "Nat.div",
    "Nat.mod",
    "Nat.pow",
    "Nat.beq",
    "Nat.ble",
    "NobleSqliteBehavioralRefineProof.X86SqlState",
    "NobleSqliteBehavioralRefineProof.stepX86Sql",
    "NobleSqliteBehavioralRefineProof.execX86Sql",
    "NobleSqliteBehavioralRefineProof.sysvCalleeSavedEq",
    "NobleSqliteBehavioralRefineProof.readMemU32",
    "NobleSqliteBehavioralRefineProof.writeMemU32",
    "NobleSqliteBehavioralRefineProof.readMemU64",
    "NobleSqliteBehavioralRefineProof.writeMemU64",
    "NobleSqliteBehavioralRefineProof.toSigned64",
    "NobleSqliteBehavioralRefineProof.ofSigned64",
    "NobleSqliteBehavioralRefineProof.sqlBtreeBsearchX86Bytes",
    "NobleSqliteBehavioralRefineProof.sqlBtreeLowerBoundSpec",
    "NobleSqliteBehavioralRefineProof.sqlWalChecksumX86Bytes",
    "NobleSqliteBehavioralRefineProof.sqlWalChecksumSpec",
    "NobleSqliteBehavioralRefineProof.sqlVarintBatchX86Bytes",
    "NobleSqliteBehavioralRefineProof.sqlVarintDecode",
    "NobleSqliteBehavioralRefineProof.sqlVarintBatchSpec",
    "NobleSqliteBehavioralRefineProof.mutateByteAt",
    "NobleSqliteBehavioralRefineProof.negWitnessRegs",
    "NobleSqliteBehavioralRefineProof.negInitFlags",
];

/// All 9 exported behavioral refinement, non-interference, arbitrary-`stackMem0`, and concrete
/// 1-byte mutated behavioral refutation theorems proved in `NobleSqliteBehavioralRefineProof.lean`.
const BEHAVIORAL_EXPORTED_THEOREMS: &[&str] = &[
    "NobleSqliteBehavioralRefineProof.sqlBtreeBsearchX86_refines_spec",
    "NobleSqliteBehavioralRefineProof.sqlWalChecksumX86_refines_spec",
    "NobleSqliteBehavioralRefineProof.sqlVarintBatchSpec_congr",
    "NobleSqliteBehavioralRefineProof.sqlVarintBatchX86_refines_spec",
    "NobleSqliteBehavioralRefineProof.sqlVarintBatchX86_truncated_stops_cleanly_no_oob",
    "NobleSqliteBehavioralRefineProof.neg_btree_mutated_byte_violates_spec",
    "NobleSqliteBehavioralRefineProof.neg_wal_mutated_byte_violates_spec",
    "NobleSqliteBehavioralRefineProof.neg_varint_mutated_byte_violates_spec",
    "NobleSqliteBehavioralRefineProof.sqlWalChecksumX86_preserves_arbitrary_stackMem0",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("tools/noble-sqlite-kernels is nested two levels under repo root")
        .to_path_buf()
}

/// Probe `lean` and `leanexport` dynamically via `NOBLE_LEAN_BIN_DIR` or `PATH`
/// (ZERO hardcoded Nix store paths — Gate 13).
fn probe_lean_toolchain() -> (PathBuf, PathBuf, Option<PathBuf>) {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let trimmed = dir.trim();
        if !trimmed.is_empty() {
            let base = PathBuf::from(trimmed);
            let lean = base.join("lean");
            let leanexport = base.join("leanexport");
            assert!(
                lean.is_file() && leanexport.is_file(),
                "NOBLE_LEAN_BIN_DIR=`{}` is missing `lean` or `leanexport`",
                base.display()
            );
            return (lean, leanexport, Some(base));
        }
    }
    let lean_ok = Command::new("lean")
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    let export_ok = Command::new("leanexport")
        .arg("--help")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false);
    assert!(
        lean_ok && export_ok,
        "Lean 4.35 toolchain not found; set NOBLE_LEAN_BIN_DIR or put `lean` & `leanexport` on PATH"
    );
    (PathBuf::from("lean"), PathBuf::from("leanexport"), None)
}

struct TempLeanScratchDir {
    path: PathBuf,
}

impl TempLeanScratchDir {
    fn new(tag: &str) -> Self {
        let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path =
            std::env::temp_dir().join(format!("noble_sqlite_behav_proof_{tag}_{pid}_{seq}"));
        std::fs::create_dir_all(&path)
            .unwrap_or_else(|e| panic!("failed to create scratch dir `{}`: {e}", path.display()));
        Self { path }
    }
}

impl Drop for TempLeanScratchDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn strip_lean_comments(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth += 1;
            i += 2;
            continue;
        }
        if block_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            block_depth -= 1;
            i += 2;
            continue;
        }
        if block_depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if block_depth == 0 {
            out.push(bytes[i] as char);
        }
        i += 1;
    }
    out
}

fn parse_lean_byte_segments(lean_src: &str, prefix: &str) -> Vec<u8> {
    let mut out = Vec::new();
    let mut seg_idx = 0usize;
    loop {
        let needle = format!("def {prefix}_seg{seg_idx} : List UInt8 := [");
        let Some(pos) = lean_src.find(&needle) else {
            break;
        };
        let rest = &lean_src[pos + needle.len()..];
        let end = rest
            .find(']')
            .unwrap_or_else(|| panic!("unterminated byte list for `{prefix}_seg{seg_idx}`"));
        let body = &rest[..end];
        let mut seg_len = 0usize;
        for tok in body.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            let b = if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
                u8::from_str_radix(hex, 16)
                    .unwrap_or_else(|e| panic!("invalid hex byte `{tok}`: {e}"))
            } else {
                tok.parse::<u8>()
                    .unwrap_or_else(|e| panic!("invalid decimal byte `{tok}`: {e}"))
            };
            out.push(b);
            seg_len += 1;
        }
        assert!(
            seg_len <= 64,
            "`{prefix}_seg{seg_idx}` has {seg_len} bytes (> 64 B nanoda 8 MiB stack segment cap)"
        );
        seg_idx += 1;
    }
    assert!(
        seg_idx > 0,
        "found zero segments for `{prefix}_seg0` in {BEHAVIORAL_LEAN_REL_PATH}"
    );
    out
}

fn behavioral_kernel_limits() -> KernelCheckLimits {
    KernelCheckLimits {
        max_steps: 512_000_000,
        max_depth: 512,
        max_expr_nodes: 16_000_000,
        max_decls: 50_000,
    }
}

#[test]
fn behavioral_proof_has_zero_forbidden_tokens_and_matches_live_emitted_bytes_verbatim() {
    let root = repo_root();
    let lean_path = root.join(BEHAVIORAL_LEAN_REL_PATH);
    let lean_src = std::fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read `{}`: {e}", lean_path.display()));

    // 1. Strict zero-escape-hatch lexical audit over code-only Lean source.
    let code_only = strip_lean_comments(&lean_src);
    for forbidden in [
        "sorry",
        "admit",
        "native_decide",
        "bv_decide",
        "\naxiom ",
        "\nunsafe ",
        "\npartial ",
    ] {
        assert!(
            !code_only.contains(forbidden),
            "{BEHAVIORAL_LEAN_REL_PATH} code MUST NOT contain `{forbidden}`"
        );
    }

    // 2. Exact byte-for-byte & BLAKE3 equality between Lean proved arrays and live codegen.
    let live_bsearch = emit_sql_btree_bsearch_x86().expect("emit sql_btree_bsearch_x86");
    let live_wal = emit_sql_wal_checksum_x86().expect("emit sql_wal_checksum_x86");
    let live_varint = emit_sql_varint_batch_x86().expect("emit sql_varint_batch_x86");

    let lean_bsearch = parse_lean_byte_segments(&lean_src, "sqlBtreeBsearchX86Bytes");
    let lean_wal = parse_lean_byte_segments(&lean_src, "sqlWalChecksumX86Bytes");
    let lean_varint = parse_lean_byte_segments(&lean_src, "sqlVarintBatchX86Bytes");

    assert_eq!(lean_bsearch.len(), 86, "sql_btree_bsearch_x86 expected 86 B");
    assert_eq!(lean_wal.len(), 150, "sql_wal_checksum_x86 expected 150 B");
    assert_eq!(lean_varint.len(), 163, "sql_varint_batch_x86 expected 163 B");

    assert_eq!(
        lean_bsearch, live_bsearch.text_bytes,
        "sql_btree_bsearch_x86 verbatim bytes diverged from NobleSqliteBehavioralRefineProof.lean"
    );
    assert_eq!(
        lean_wal, live_wal.text_bytes,
        "sql_wal_checksum_x86 verbatim bytes diverged from NobleSqliteBehavioralRefineProof.lean"
    );
    assert_eq!(
        lean_varint, live_varint.text_bytes,
        "sql_varint_batch_x86 verbatim bytes diverged from NobleSqliteBehavioralRefineProof.lean"
    );

    assert_eq!(
        blake3::hash(&lean_bsearch).to_hex().as_str(),
        live_bsearch.text_blake3,
        "sql_btree_bsearch_x86 BLAKE3 mismatch"
    );
    assert_eq!(
        blake3::hash(&lean_wal).to_hex().as_str(),
        live_wal.text_blake3,
        "sql_wal_checksum_x86 BLAKE3 mismatch"
    );
    assert_eq!(
        blake3::hash(&lean_varint).to_hex().as_str(),
        live_varint.text_blake3,
        "sql_varint_batch_x86 BLAKE3 mismatch"
    );

    // 3. Cross-check concrete witness specs used in the 3 Lean behavioral refutations.
    assert_eq!(ref_btree_bsearch_i64(&[10, 20], 20), 1);
    assert_eq!(ref_wal_checksum_words(&[1, 2], 0, 0), (1, 3));
    assert_eq!(ref_varint_decode_batch(&[0x81, 0x00], 1), vec![128]);

    eprintln!(
        "BEHAVIORAL_BYTE_BINDING_PASS bsearch={}B({}) wal={}B({}) varint={}B({})",
        lean_bsearch.len(),
        &live_bsearch.text_blake3[..16],
        lean_wal.len(),
        &live_wal.text_blake3[..16],
        lean_varint.len(),
        &live_varint.text_blake3[..16],
    );
}

#[test]
fn live_nostd_lean_kernel_nld1_replay_of_all_behavioral_refinement_theorems() {
    // Run inside an explicit thread stack (unoptimized debug frames for recursive CIC checking
    // exceed Rust's default 2 MiB `#[test]` thread stack; release `nanoda_bin` passes under
    // strict `ulimit -s 8192` / 8,388,608 B).
    let handle = std::thread::Builder::new()
        .name("nostd_behavioral_nld1_replay".to_string())
        .stack_size(32 * 1024 * 1024)
        .spawn(run_live_nostd_lean_kernel_nld1_replay)
        .expect("spawn replay thread");
    handle
        .join()
        .expect("live NoStdLeanKernel NLD1 replay thread panicked");
}

fn run_live_nostd_lean_kernel_nld1_replay() {
    let t_total = Instant::now();
    let root = repo_root();
    let proof_dir = root
        .join("verification/gpu-lower/proofs")
        .canonicalize()
        .expect("canonicalize verification/gpu-lower/proofs");
    let lean_file = proof_dir.join("NobleSqliteBehavioralRefineProof.lean");
    assert!(
        lean_file.is_file(),
        "missing `{}`",
        lean_file.display()
    );

    let (lean_bin, leanexport_bin, bin_dir_opt) = probe_lean_toolchain();
    let scratch = TempLeanScratchDir::new("nld1_replay");
    let olean_out = scratch.path.join("NobleSqliteBehavioralRefineProof.olean");

    let mut path_env = std::env::var("PATH").unwrap_or_default();
    if let Some(ref bdir) = bin_dir_opt {
        path_env = format!("{}:{path_env}", bdir.display());
    }

    // 1. Compile NobleSqliteBehavioralRefineProof.lean into private scratch dir (-DwarningAsError).
    let comp = Command::new(&lean_bin)
        .env("PATH", &path_env)
        .args(["-DwarningAsError=true", "-R"])
        .arg(&proof_dir)
        .arg("-o")
        .arg(&olean_out)
        .arg(&lean_file)
        .output()
        .expect("spawn lean");
    assert!(
        comp.status.success(),
        "lean -DwarningAsError=true failed on {}:\nstdout:\n{}\nstderr:\n{}",
        lean_file.display(),
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );
    assert!(olean_out.is_file(), "expected compiled scratch .olean");

    // 2. Export shared base checkpoint NDJSON & verify via `#![no_std]` `checkpoint_base_env`.
    let mut base_cmd = Command::new(&leanexport_bin);
    base_cmd
        .env("PATH", &path_env)
        .env("LEAN_PATH", &scratch.path)
        .args(["--format=ndjson", BEHAVIORAL_LEAN_MODULE, "--"]);
    for &decl in BEHAVIORAL_BASE_DECLS {
        base_cmd.arg(decl);
    }
    let base_out = base_cmd.output().expect("spawn leanexport (base)");
    assert!(
        base_out.status.success() && !base_out.stdout.is_empty(),
        "leanexport (base) failed:\nstderr:\n{}",
        String::from_utf8_lossy(&base_out.stderr)
    );

    let limits = behavioral_kernel_limits();
    let base_checkpoint = checkpoint_base_env(
        &base_out.stdout,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_BEHAVIORAL_BASE_NDJSON_BYTES,
        &limits,
    )
    .expect("checkpoint_base_env must succeed on NobleSqliteBehavioralRefineProof base");

    assert!(
        base_checkpoint.base_decl_count() > 0,
        "base checkpoint must contain verified declarations"
    );

    // 3. Export each behavioral refinement & refutation theorem -> encode `NLD1` -> live replay
    //    through `#![no_std]` `NoStdLeanKernel::verify_binary_delta_export`!
    let kernel = NoStdLeanKernel::new();
    let mut first_nld1: Option<(&str, Vec<u8>)> = None;
    let mut total_delta_bytes = 0usize;
    let mut total_delta_decls = 0usize;
    let mut total_delta_theorems = 0usize;
    let mut total_steps = 0u64;

    for &thm in BEHAVIORAL_EXPORTED_THEOREMS {
        let exp = Command::new(&leanexport_bin)
            .env("PATH", &path_env)
            .env("LEAN_PATH", &scratch.path)
            .args(["--format=ndjson", BEHAVIORAL_LEAN_MODULE, "--", thm])
            .output()
            .unwrap_or_else(|e| panic!("spawn leanexport ({thm}): {e}"));
        assert!(
            exp.status.success() && !exp.stdout.is_empty(),
            "leanexport ({thm}) failed:\nstderr:\n{}",
            String::from_utf8_lossy(&exp.stderr)
        );
        let full_text = String::from_utf8(exp.stdout)
            .unwrap_or_else(|e| panic!("leanexport ({thm}) invalid UTF-8: {e}"));

        let nld1_bytes = encode_delta_from_text_export(
            &full_text,
            base_checkpoint.base_decl_names(),
            base_checkpoint.closure_blake3(),
        )
        .unwrap_or_else(|e| panic!("encode_delta_from_text_export({thm}) failed: {e}"));

        assert!(
            nld1_bytes.len() >= NLD1_HEADER_BYTES && nld1_bytes[0..4] == NLD1_MAGIC,
            "`{thm}` did not produce a valid NLD1 wire payload"
        );

        let policy = DeltaVerifyPolicy {
            target_root: Some(thm.to_string()),
            expected_statement: None,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let report = kernel
            .verify_binary_delta_export(&base_checkpoint, &nld1_bytes, &policy)
            .unwrap_or_else(|e| {
                panic!(
                    "NoStdLeanKernel NLD1 replay failed for `{thm}` (nld1_bytes={}): {e}",
                    nld1_bytes.len()
                )
            });

        assert_eq!(report.target_root(), Some(thm));
        assert_eq!(
            report.base_closure_blake3(),
            base_checkpoint.closure_blake3()
        );
        assert!(
            report.delta_checked_theorems() >= 1,
            "`{thm}` delta must verify at least 1 theorem"
        );
        for ax in report.axioms_used() {
            assert!(
                PERMITTED_LEAN_AXIOMS.contains(&ax.as_str()),
                "`{thm}` used unpermitted axiom `{ax}`"
            );
        }

        total_delta_bytes += nld1_bytes.len();
        total_delta_decls += report.delta_checked_decls();
        total_delta_theorems += report.delta_checked_theorems();
        total_steps += report.steps_used();

        eprintln!(
            "  NLD1_REPLAY_OK thm={thm} nld1_bytes={} delta_decls={} delta_thms={} steps={} axioms={:?}",
            nld1_bytes.len(),
            report.delta_checked_decls(),
            report.delta_checked_theorems(),
            report.steps_used(),
            report.axioms_used(),
        );

        if first_nld1.is_none() {
            first_nld1 = Some((thm, nld1_bytes));
        }
    }

    // 4. Fail-closed negative controls on live `NoStdLeanKernel` `NLD1` replay.
    let (sample_thm, sample_nld1) = first_nld1.expect("at least one NLD1 delta encoded");

    // Negative control A: 1-bit flip in NLD1 payload fails closed with E_DELTA_PAYLOAD_HASH_MISMATCH.
    let mut tampered_payload = sample_nld1.clone();
    let flip_idx = NLD1_HEADER_BYTES + (tampered_payload.len() - NLD1_HEADER_BYTES) / 2;
    tampered_payload[flip_idx] ^= 0x01;
    let tamper_policy = DeltaVerifyPolicy {
        target_root: Some(sample_thm.to_string()),
        expected_statement: None,
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits,
    };
    let err_payload = kernel
        .verify_binary_delta_export(&base_checkpoint, &tampered_payload, &tamper_policy)
        .expect_err("1-bit NLD1 payload flip MUST fail closed");
    assert_eq!(
        err_payload.code, E_DELTA_PAYLOAD_HASH_MISMATCH,
        "unexpected error code on NLD1 payload tamper: {err_payload}"
    );

    // Negative control B: 1-bit flip in NLD1 base_closure_blake3 header (even with a re-sealed
    // payload BLAKE3 digest) fails closed with E_DELTA_BASE_CLOSURE_MISMATCH.
    let mut tampered_base = sample_nld1.clone();
    tampered_base[8] ^= 0x80;
    let _ = seal_nld1_payload_digest(&mut tampered_base)
        .expect("re-sealing mutated NLD1 header digest");
    let err_base = kernel
        .verify_binary_delta_export(&base_checkpoint, &tampered_base, &tamper_policy)
        .expect_err("1-bit NLD1 base_closure_blake3 flip MUST fail closed");
    assert_eq!(
        err_base.code, E_DELTA_BASE_CLOSURE_MISMATCH,
        "unexpected error code on NLD1 base-closure tamper: {err_base}"
    );

    // Negative control C: wrong target_root in DeltaVerifyPolicy MUST fail closed.
    let wrong_root_policy = DeltaVerifyPolicy {
        target_root: Some("NobleSqliteBehavioralRefineProof.nonexistent_theorem".to_string()),
        expected_statement: None,
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits,
    };
    assert!(
        kernel
            .verify_binary_delta_export(&base_checkpoint, &sample_nld1, &wrong_root_policy)
            .is_err(),
        "wrong target_root MUST fail closed"
    );

    // Verify zero `.olean` files were left in `verification/gpu-lower/proofs/`.
    assert!(
        !proof_dir
            .join("NobleSqliteBehavioralRefineProof.olean")
            .exists(),
        "stray .olean must NEVER be written into verification/gpu-lower/proofs/"
    );

    eprintln!(
        "NOSTD_LEAN_KERNEL_BEHAVIORAL_NLD1_PASS theorems={} base_decls={} total_delta_bytes={} total_delta_decls={} total_delta_thms={} total_steps={} neg_controls=3/3 elapsed_ms={}",
        BEHAVIORAL_EXPORTED_THEOREMS.len(),
        base_checkpoint.base_decl_count(),
        total_delta_bytes,
        total_delta_decls,
        total_delta_theorems,
        total_steps,
        t_total.elapsed().as_millis(),
    );
}
