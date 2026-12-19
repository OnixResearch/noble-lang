#![forbid(unsafe_code)]
//! Rust-to-Lean Exact Byte-Binding Suite for 100% Pure `.nssa` SQLite Engine Proofs
//! (`verification/gpu-lower/proofs/NoblePureSqliteNssaByteProof.lean`).
//!
//! ZERO Rust SQL/WAL/B-tree logic lives here: this test parses the Lean 4.35 proof source
//! directly and asserts exact byte-for-byte equality against live `compile_store_world_ssa_fast`
//! output for:
//! - ALL `1,939` bytes of `kernels/sqlite/sql_wal_engine.nssa` (`frame_bytes = 688`)
//! - Exact SysV prologue, epilogue, epilogue offset, frame size, and total compiled length of:
//!   * `kernels/sqlite/sql_pager_btree.nssa` (`16,297 B`, `frame_bytes = 3,808`)
//!   * `kernels/sqlite/sql_parser_vdbe.nssa` (`16,455 B`, `frame_bytes = 2,880`)

use std::path::{Path, PathBuf};

use noble_lower::nssa_fast_codegen::compile_store_world_ssa_fast;
use noble_ssa::nssa_call_ir::CalleeRegistry;

const LEAN_PROOF_REL: &str = "verification/gpu-lower/proofs/NoblePureSqliteNssaByteProof.lean";
const WAL_NSSA_REL: &str = "kernels/sqlite/sql_wal_engine.nssa";
const PAGER_NSSA_REL: &str = "kernels/sqlite/sql_pager_btree.nssa";
const PARSER_NSSA_REL: &str = "kernels/sqlite/sql_parser_vdbe.nssa";

const EXPECTED_CALLEE_SAVED: [&str; 6] = ["rbx", "rbp", "r12", "r13", "r14", "r15"];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("canonical repo root")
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

fn parse_byte_list_body(body: &str, label: &str) -> Vec<u8> {
    let mut out = Vec::new();
    for tok in body.split(',').map(str::trim).filter(|s| !s.is_empty()) {
        let b = if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
            u8::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid hex byte `{tok}` in `{label}`: {e}"))
        } else {
            tok.parse::<u8>()
                .unwrap_or_else(|e| panic!("invalid decimal byte `{tok}` in `{label}`: {e}"))
        };
        out.push(b);
    }
    out
}

fn parse_lean_byte_list(lean_src: &str, name: &str) -> Vec<u8> {
    let needle = format!("def {name} : List UInt8 := [");
    let pos = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in `{LEAN_PROOF_REL}`"));
    let rest = &lean_src[pos + needle.len()..];
    let end = rest
        .find(']')
        .unwrap_or_else(|| panic!("unterminated byte list for `{name}`"));
    parse_byte_list_body(&rest[..end], name)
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
        let seg_bytes = parse_byte_list_body(&rest[..end], &format!("{prefix}_seg{seg_idx}"));
        assert!(
            !seg_bytes.is_empty() && seg_bytes.len() <= 64,
            "segment `{prefix}_seg{seg_idx}` must be 1..=64 bytes for 8 MiB nanoda_bin stack, got {}",
            seg_bytes.len()
        );
        out.extend_from_slice(&seg_bytes);
        seg_idx += 1;
    }
    assert!(
        seg_idx > 0,
        "found zero segments for `{prefix}_seg0` in `{LEAN_PROOF_REL}`"
    );
    out
}

fn parse_lean_nat_def(lean_src: &str, name: &str) -> usize {
    let needle = format!("def {name} : Nat := ");
    let pos = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing `{needle}` in `{LEAN_PROOF_REL}`"));
    let rest = &lean_src[pos + needle.len()..];
    let line_end = rest.find('\n').unwrap_or(rest.len());
    let token = rest[..line_end].split("--").next().unwrap_or("").trim();
    token
        .parse::<usize>()
        .unwrap_or_else(|e| panic!("invalid Nat literal `{token}` for `{name}`: {e}"))
}

#[test]
fn pure_nssa_sqlite_lean_proof_has_zero_forbidden_axioms_or_escape_hatches() {
    let root = repo_root();
    let lean_path = root.join(LEAN_PROOF_REL);
    let lean_src = std::fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", lean_path.display()));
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
            "`{LEAN_PROOF_REL}` code MUST NOT contain `{forbidden}`"
        );
    }
}

#[test]
fn sql_wal_engine_all_1939_bytes_match_lean_proof_verbatim() {
    let root = repo_root();
    let lean_src = std::fs::read_to_string(root.join(LEAN_PROOF_REL)).expect("read lean proof");
    let wal_src = std::fs::read_to_string(root.join(WAL_NSSA_REL)).expect("read sql_wal_engine");
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let compiled_a = compile_store_world_ssa_fast(&wal_src, &reg)
        .expect("compile_store_world_ssa_fast(sql_wal_engine.nssa)");
    let compiled_b = compile_store_world_ssa_fast(&wal_src, &reg)
        .expect("deterministic re-compile of sql_wal_engine.nssa");

    assert_eq!(
        compiled_a.text_bytes, compiled_b.text_bytes,
        "sql_wal_engine.nssa compilation must be deterministic"
    );
    assert_eq!(compiled_a.text_len, compiled_a.text_bytes.len());
    assert_eq!(compiled_a.text_len, 1939, "expected 1,939 B for sql_wal_engine.nssa");
    assert_eq!(compiled_a.frame_bytes, 688, "expected 688 B frame for sql_wal_engine.nssa");
    let saved: Vec<&str> = compiled_a.saved_callee_regs.iter().map(String::as_str).collect();
    assert_eq!(saved.as_slice(), &EXPECTED_CALLEE_SAVED);

    let lean_wal_bytes = parse_lean_byte_segments(&lean_src, "sqlWalEngineBytes");
    assert_eq!(
        lean_wal_bytes.len(),
        1939,
        "Lean proof must embed all 1,939 bytes of sql_wal_engine.nssa"
    );
    assert_eq!(
        lean_wal_bytes, compiled_a.text_bytes,
        "sql_wal_engine.nssa compiled x86-64 bytes diverged from NoblePureSqliteNssaByteProof.lean"
    );
}

#[test]
fn sibling_pure_nssa_engines_prologue_epilogue_frame_and_lengths_match_lean_proof() {
    let root = repo_root();
    let lean_src = std::fs::read_to_string(root.join(LEAN_PROOF_REL)).expect("read lean proof");
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    struct SiblingSpec {
        rel_path: &'static str,
        lean_prefix: &'static str,
        expected_total_bytes: usize,
        expected_frame_bytes: usize,
    }

    let siblings = [
        SiblingSpec {
            rel_path: PAGER_NSSA_REL,
            lean_prefix: "sqlPagerBtree",
            expected_total_bytes: 16_297,
            expected_frame_bytes: 3_808,
        },
        SiblingSpec {
            rel_path: PARSER_NSSA_REL,
            lean_prefix: "sqlParserVdbe",
            expected_total_bytes: 16_455,
            expected_frame_bytes: 2_880,
        },
    ];

    for spec in siblings {
        let src = std::fs::read_to_string(root.join(spec.rel_path))
            .unwrap_or_else(|e| panic!("failed to read `{}`: {e}", spec.rel_path));
        let art_a = compile_store_world_ssa_fast(&src, &reg)
            .unwrap_or_else(|e| panic!("compile `{}` failed: {e}", spec.rel_path));
        let art_b = compile_store_world_ssa_fast(&src, &reg)
            .unwrap_or_else(|e| panic!("re-compile `{}` failed: {e}", spec.rel_path));

        assert_eq!(
            art_a.text_bytes, art_b.text_bytes,
            "`{}` compilation must be deterministic",
            spec.rel_path
        );
        assert_eq!(art_a.text_len, art_a.text_bytes.len());
        assert_eq!(art_a.text_len, spec.expected_total_bytes);
        assert_eq!(art_a.frame_bytes, spec.expected_frame_bytes);
        let saved: Vec<&str> = art_a.saved_callee_regs.iter().map(String::as_str).collect();
        assert_eq!(saved.as_slice(), &EXPECTED_CALLEE_SAVED);

        let lean_total = parse_lean_nat_def(&lean_src, &format!("{}TotalBytes", spec.lean_prefix));
        let lean_frame = parse_lean_nat_def(&lean_src, &format!("{}FrameBytes", spec.lean_prefix));
        let lean_epi_off =
            parse_lean_nat_def(&lean_src, &format!("{}EpilogueOffset", spec.lean_prefix));
        let lean_pro =
            parse_lean_byte_list(&lean_src, &format!("{}PrologueBytes", spec.lean_prefix));
        let lean_epi =
            parse_lean_byte_list(&lean_src, &format!("{}EpilogueBytes", spec.lean_prefix));

        assert_eq!(lean_total, art_a.text_len, "`{}` total length mismatch vs Lean", spec.rel_path);
        assert_eq!(lean_frame, art_a.frame_bytes, "`{}` frame size mismatch vs Lean", spec.rel_path);
        assert_eq!(lean_pro.len(), 17, "`{}` prologue must be 17 bytes", spec.rel_path);
        assert_eq!(lean_epi.len(), 18, "`{}` epilogue must be 18 bytes", spec.rel_path);
        assert!(
            lean_epi_off + lean_epi.len() <= art_a.text_bytes.len(),
            "`{}` epilogue offset {} + {} exceeds total length {}",
            spec.rel_path,
            lean_epi_off,
            lean_epi.len(),
            art_a.text_bytes.len()
        );

        assert_eq!(
            &art_a.text_bytes[..lean_pro.len()],
            lean_pro.as_slice(),
            "`{}` prologue bytes mismatch vs Lean",
            spec.rel_path
        );
        assert_eq!(
            &art_a.text_bytes[lean_epi_off..lean_epi_off + lean_epi.len()],
            lean_epi.as_slice(),
            "`{}` epilogue bytes at offset {} mismatch vs Lean",
            spec.rel_path,
            lean_epi_off
        );
    }
}
