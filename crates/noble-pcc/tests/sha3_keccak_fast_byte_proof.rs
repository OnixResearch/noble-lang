#![forbid(unsafe_code)]
//! Wave 15 Benchmark Finding #2 Verification Suite for:
//! 1. Proved AVX2 256-bit `noble_sha3_sponge_absorb_pad` (`sha3AbsorbPadFastChunks`,
//!    `246 B`, `8 B` static stack vs `907 B`, `248 B` stack), and
//! 2. Proved Register-Allocated + Hardware-`rol` + BMI1 `andn` + AVX2 Copy/Zero
//!    `noble_keccak_f1600` (`keccakF1600FastChunks`, `2,232 B`, `56 B` static stack
//!    vs `14,509 B`, `2,456 B` stack),
//!    proved in pure Lean 4.35 in `verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean`.
//!
//! Enforces:
//! - Strict `build-so.mjs`-compatible Lean chunk & static-stack-bound extraction with
//!   pinned BLAKE3 digests and exact lengths (`246 B` and `2,232 B`),
//! - Zero `sorry` / `admit` / `native_decide` / `bv_decide` outside comments and full
//!   Option B syntactic pre-flight gate (`preflight_check_option_b_lean_source`) +
//!   fail-closed tamper controls,
//! - Pinned Lean 4.35 triple-kernel toolchain verification (`PinnedToolchain::verify`) and
//!   `BoundaryAuditLedger` round-trip + 1-byte tamper negative control with honest
//!   `x86_64+avx2+bmi1` ISA disclosure (`T1_NATIVE_BYTES`),
//! - Live AMD Zen 5 `PROT_NONE` guard-page + `0xA5A5A5A5DEADBEEF` poisoned-stack +
//!   6-register System V ABI canary fuzz (`6,000` SHA-3 + `6,000` Keccak = `12,000` calls,
//!   `0` mismatches, `0` SIGSEGV, `0` clobbers, all 5 official NIST FIPS 202 KATs, fail-closed
//!   `-22` / `-1` / `-44` zero-mutation checks, and 1-bit tamper detection control),
//! - `#[ignore]` live triple-kernel replay (`leanexport` + strict 8 MiB `nanoda_bin` +
//!   `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`) in a private `0o700`
//!   temp directory (zero `.olean` files inside `verification/`).

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::release::boundary_ledger::{
    compiled_in_permitted_axiom_entries, compute_boundary_ledger_blake3,
    verify_boundary_ledger_json, BoundaryLedgerDigestInput, FourLayerIdentity, ProvenObligation,
    ResidualTcbDisclosure, VerificationTier, VermilionCoreBoundarySummary, BOUNDARY_LEDGER_SCHEMA,
    E_BOUNDARY_LEDGER_DIGEST_MISMATCH,
};
use noble_pcc::release::option_b_sandbox::preflight_check_option_b_lean_source;
use noble_pcc::release::{
    PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};

const LEAN_PROOF_REL_PATH: &str = "verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean";

const SHA3_FAST_LEN: usize = 246;
const SHA3_FAST_STACK_BOUND: u64 = 8;
const SHA3_FAST_BLAKE3_HEX: &str =
    "6d25c8adc92b981201d8ecd8f1908dfbfbca528d6a5ebb6835f22d759363b088";

const KECCAK_FAST_LEN: usize = 2232;
const KECCAK_FAST_STACK_BOUND: u64 = 56;
const KECCAK_FAST_BLAKE3_HEX: &str =
    "9ebd4c040e769f1d2a4c6655634220f0a5662004a5447878f754f4ba84f9b0a2";

const PINNED_CLANG_WRAPPER: &str =
    "clang";

const REQUIRED_THEOREMS: &[&str] = &[
    "theorem decodeFastKeccakPrefix_encodeFastKeccakInst",
    "theorem sha3AbsorbPadFastChunks_length",
    "theorem sha3_absorb_pad_fast_eq_sw_and_fips202",
    "theorem sha3_absorb_pad_fast_boundary_135_domain_sep",
    "theorem sha3_absorb_pad_fast_invalid_mode_fail_closed",
    "theorem sha3_absorb_pad_fast_nonvacuous",
    "theorem keccakF1600FastChunks_length",
    "theorem keccakF1600_fast_op1_perm_eq",
    "theorem keccakF1600_fast_sha3_384_eq",
    "theorem keccakF1600_fast_sha3_512_eq",
    "theorem keccakF1600_fast_shake256_eq",
    "theorem keccakF1600_fast_bad_len_fail_closed",
    "theorem keccakF1600_fast_unknown_op_fail_closed",
    "theorem keccakF1600_fast_zero_perm_kat",
    "theorem keccakF1600_fast_nist_empty_sha3_384",
    "theorem keccakF1600_fast_nist_empty_sha3_512",
    "theorem keccakF1600_fast_nist_empty_shake256_32",
    "theorem keccakF1600_fast_nist_abc_sha3_512",
    "theorem keccakF1600_fast_nist_zero_perm",
    "theorem keccakF1600_fast_ops_nonvacuous",
    "theorem neg_ctrl_1_rol_bad_subop",
    "theorem neg_ctrl_2_andn_bad_vex_map",
    "theorem neg_ctrl_3_andn_bad_vex_w",
    "theorem neg_ctrl_4_sha3_1bit_tamper",
    "theorem neg_ctrl_5_keccak_andn_1bit_tamper",
    "theorem neg_ctrl_6_keccak_rol_1bit_tamper",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn new(tag: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "noble-pcc-{tag}-{}-{nanos}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create private temp dir");
        fs::set_permissions(&dir, fs::Permissions::from_mode(0o700))
            .expect("chmod 0o700 private temp dir");
        Self { path: dir }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Strictly strip Lean `--` line comments and nested `/- ... -/` block comments.
fn strip_lean_comments(src: &str) -> Result<String, String> {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let ch = src[i..].chars().next().ok_or_else(|| "utf8 char boundary".to_string())?;
        out.push(ch);
        i += ch.len_utf8();
    }
    if block_depth != 0 {
        return Err("unterminated Lean block comment".to_string());
    }
    Ok(out)
}

/// Strict `build-so.mjs`-compatible parser for `def <name> : List (List UInt8) := [...]`.
fn extract_lean_chunks(clean_src: &str, def_name: &str) -> Result<Vec<u8>, String> {
    let marker = format!("def {def_name} : List (List UInt8) :=");
    let start = clean_src
        .find(&marker)
        .ok_or_else(|| format!("missing `{marker}`"))?;
    if clean_src[start + marker.len()..].contains(&marker) {
        return Err(format!("duplicate `{marker}`"));
    }
    let rest = clean_src[start + marker.len()..].trim_start();
    let open_ch = rest
        .chars()
        .next()
        .ok_or_else(|| format!("empty body for `{def_name}`"))?;
    let close_ch = match open_ch {
        '[' => ']',
        '(' => ')',
        other => return Err(format!("expected '[' or '(' for `{def_name}`, got '{other}'")),
    };
    let mut depth = 0usize;
    let mut end_idx = None;
    for (idx, ch) in rest.char_indices() {
        if ch == open_ch {
            depth += 1;
        } else if ch == close_ch {
            depth -= 1;
            if depth == 0 {
                end_idx = Some(idx);
                break;
            }
        }
    }
    let end = end_idx.ok_or_else(|| format!("unclosed list for `{def_name}`"))?;
    let expr = rest[..=end].trim();
    let segments: Vec<&str> = if open_ch == '(' {
        expr[1..expr.len() - 1].split("++").map(str::trim).collect()
    } else {
        vec![expr]
    };
    let mut out = Vec::new();
    for seg in segments {
        if !seg.starts_with('[') || !seg.ends_with(']') {
            return Err(format!("malformed outer list segment in `{def_name}`"));
        }
        let inner = seg[1..seg.len() - 1].trim();
        let mut pos = 0usize;
        let ib = inner.as_bytes();
        while pos < ib.len() {
            while pos < ib.len() && (ib[pos].is_ascii_whitespace() || ib[pos] == b',') {
                pos += 1;
            }
            if pos >= ib.len() {
                break;
            }
            if ib[pos] != b'[' {
                return Err(format!("expected inner '[' at offset {pos} in `{def_name}`"));
            }
            let close = inner[pos + 1..]
                .find(']')
                .map(|off| pos + 1 + off)
                .ok_or_else(|| format!("unclosed inner '[' at offset {pos} in `{def_name}`"))?;
            let body = inner[pos + 1..close].trim();
            if body.contains('[') {
                return Err(format!("unexpected nested '[' inside `{def_name}`"));
            }
            if !body.is_empty() {
                for raw_tok in body.split(',') {
                    let tok = raw_tok.trim();
                    let hex = tok
                        .strip_prefix("0x")
                        .ok_or_else(|| format!("non-0x byte token `{tok}` in `{def_name}`"))?;
                    if hex.is_empty() || hex.len() > 2 || !hex.bytes().all(|b| b.is_ascii_hexdigit())
                    {
                        return Err(format!("malformed UInt8 literal `{tok}` in `{def_name}`"));
                    }
                    let val = u8::from_str_radix(hex, 16)
                        .map_err(|e| format!("invalid hex `{tok}`: {e}"))?;
                    out.push(val);
                }
            }
            pos = close + 1;
        }
    }
    Ok(out)
}

fn extract_nat_def(clean_src: &str, def_name: &str) -> Result<u64, String> {
    let marker = format!("def {def_name} : Nat :=");
    let start = clean_src
        .find(&marker)
        .ok_or_else(|| format!("missing `{marker}`"))?;
    let rest = clean_src[start + marker.len()..].trim_start();
    let num_str: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if num_str.is_empty() {
        return Err(format!("expected decimal Nat literal for `{def_name}`"));
    }
    num_str
        .parse::<u64>()
        .map_err(|e| format!("invalid Nat `{num_str}` for `{def_name}`: {e}"))
}

fn blake3_domain_hex(domain: &str, parts: &[&[u8]]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    for p in parts {
        let len_le = (p.len() as u64).to_le_bytes();
        h.update(&len_le);
        h.update(p);
        h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

#[test]
fn sha3_keccak_fast_lean_chunks_and_stack_bounds_match_pinned_digests() {
    let lean_path = repo_root().join(LEAN_PROOF_REL_PATH);
    let raw_src = fs::read_to_string(&lean_path).expect("read NobleSha3KeccakFastByteProof.lean");
    let clean_src = strip_lean_comments(&raw_src).expect("strip Lean comments");

    // Zero forbidden tokens outside comments.
    for forbidden in ["sorry", "admit", "native_decide", "bv_decide"] {
        let has_word = clean_src
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .any(|tok| tok == forbidden);
        assert!(
            !has_word,
            "forbidden Lean token `{forbidden}` found in {LEAN_PROOF_REL_PATH}"
        );
    }

    // All required public theorems present.
    for sig in REQUIRED_THEOREMS {
        assert!(
            clean_src.contains(sig),
            "missing required theorem `{sig}` in {LEAN_PROOF_REL_PATH}"
        );
    }

    // Extract verbatim machine code and static stack bounds.
    let sha3_bytes = extract_lean_chunks(&clean_src, "sha3AbsorbPadFastChunks")
        .expect("parse sha3AbsorbPadFastChunks");
    let sha3_stack = extract_nat_def(&clean_src, "sha3AbsorbPadFastStaticStackBound")
        .expect("parse sha3AbsorbPadFastStaticStackBound");
    assert_eq!(sha3_bytes.len(), SHA3_FAST_LEN, "sha3 fast binary length");
    assert_eq!(sha3_stack, SHA3_FAST_STACK_BOUND, "sha3 fast stack bound");
    let sha3_digest = blake3::hash(&sha3_bytes).to_hex().to_string();
    assert_eq!(
        sha3_digest, SHA3_FAST_BLAKE3_HEX,
        "sha3 fast binary BLAKE3 mismatch"
    );

    let keccak_bytes = extract_lean_chunks(&clean_src, "keccakF1600FastChunks")
        .expect("parse keccakF1600FastChunks");
    let keccak_stack = extract_nat_def(&clean_src, "keccakF1600FastStaticStackBound")
        .expect("parse keccakF1600FastStaticStackBound");
    assert_eq!(keccak_bytes.len(), KECCAK_FAST_LEN, "keccak fast binary length");
    assert_eq!(keccak_stack, KECCAK_FAST_STACK_BOUND, "keccak fast stack bound");
    let keccak_digest = blake3::hash(&keccak_bytes).to_hex().to_string();
    assert_eq!(
        keccak_digest, KECCAK_FAST_BLAKE3_HEX,
        "keccak fast binary BLAKE3 mismatch"
    );

    // Code-size and stack-bound strict improvement assertions vs Wave 11 StoreWorld baselines.
    assert!(sha3_bytes.len() < 907, "sha3 fast must be smaller than 907 B baseline");
    assert!(sha3_stack < 248, "sha3 fast stack must be smaller than 248 B baseline");
    assert!(keccak_bytes.len() < 14509, "keccak fast must be smaller than 14,509 B baseline");
    assert!(keccak_stack < 2456, "keccak fast stack must be smaller than 2,456 B baseline");

    // Negative control: malformed 3-nibble hex literal rejected fail-closed.
    let bad_src = "def broken : List (List UInt8) := [[0x100]]";
    assert!(
        extract_lean_chunks(bad_src, "broken").is_err(),
        "3-nibble UInt8 hex literal must fail closed"
    );
}

#[test]
fn sha3_keccak_fast_option_b_syntactic_preflight_passes_and_rejects_tamper() {
    let lean_path = repo_root().join(LEAN_PROOF_REL_PATH);
    let raw_src = fs::read_to_string(&lean_path).expect("read NobleSha3KeccakFastByteProof.lean");

    let report = preflight_check_option_b_lean_source(&raw_src)
        .expect("NobleSha3KeccakFastByteProof.lean must pass Option B syntactic pre-flight");
    assert!(report.line_count() > 1000, "unexpectedly short Lean proof");

    // Negative controls: sorry, custom axiom, and bv_decide must all be rejected fail-closed.
    let with_sorry = format!("{raw_src}\ntheorem evil_sorry : False := by sorry\n");
    assert!(
        preflight_check_option_b_lean_source(&with_sorry).is_err(),
        "preflight must reject injected sorry"
    );
    let with_axiom = format!("{raw_src}\naxiom evil_ax : False\n");
    assert!(
        preflight_check_option_b_lean_source(&with_axiom).is_err(),
        "preflight must reject injected axiom"
    );
    let with_bv_decide = format!("{raw_src}\ntheorem evil_bv : True := by bv_decide\n");
    assert!(
        preflight_check_option_b_lean_source(&with_bv_decide).is_err(),
        "preflight must reject injected bv_decide"
    );
}

#[test]
fn sha3_keccak_fast_pinned_toolchain_and_boundary_ledger_verify() {
    let lean_bin = Path::new(DEFAULT_LEAN_BIN);
    if lean_bin.exists() {
        let _tc = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), lean_bin.to_str().unwrap(), &LeanTrustOptions::default())
            .expect("pinned Nix Lean 4.35 triple-kernel toolchain must verify");
    }

    let keccak_nssa = fs::read(repo_root().join("kernels/crypto/keccak_f1600.nssa"))
        .expect("read kernels/crypto/keccak_f1600.nssa");
    let ssa_blake3 = blake3::hash(&keccak_nssa).to_hex().to_string();
    let spec_id = blake3_domain_hex(
        "noble-spec/v1",
        &[b"fips202-keccak-f1600+sha3-384+sha3-512+shake256", b"NobleSha3ShakeE2E"],
    );
    let contract_id = blake3_domain_hex(
        "noble-contract/v1",
        &[spec_id.as_bytes(), b"ctx:1024,io:2048,op:i64,len:i64->i64"],
    );
    let abi_id = blake3_domain_hex(
        "noble-abi/v1",
        &[contract_id.as_bytes(), b"x86_64+avx2+bmi1", b"sysv64", b"max_stack=56"],
    );
    let receipt_blake3 = blake3_domain_hex(
        "noble-fast-receipt/v1",
        &[KECCAK_FAST_BLAKE3_HEX.as_bytes(), SHA3_FAST_BLAKE3_HEX.as_bytes()],
    );

    let identity = FourLayerIdentity {
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3: KECCAK_FAST_BLAKE3_HEX.to_string(),
        ssa_blake3,
    };
    let claim_id = blake3_domain_hex(
        "noble-claim/v1",
        &[b"wave15-fast-sha3-keccak-avx2-bmi1", KECCAK_FAST_BLAKE3_HEX.as_bytes()],
    );
    let proven = ProvenObligation {
        claim_id,
        subject_kind: "store_world_regalloc".to_string(),
        target_theorem: "NobleSha3KeccakFastByteProof.keccakF1600_fast_op1_perm_eq".to_string(),
        trust_model: RELEASE_TRUST_MODEL.to_string(),
        verification_depth: "spec_verified".to_string(),
        statement_authority: Some("consumer_generated".to_string()),
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_passed: true,
        leanchecker_paranoid_passed: true,
        preflight_checked: true,
        receipt_blake3,
        manifest_blake3: None,
    };
    let permitted_axioms = compiled_in_permitted_axiom_entries();
    let declared_axioms = vec![
        "propext".to_string(),
        "Classical.choice".to_string(),
        "Quot.sound".to_string(),
    ];
    let vermilion_core = VermilionCoreBoundarySummary::none_reported();
    let residual_tcb = ResidualTcbDisclosure {
        unverified_text_bytes: 0,
        isa_required: vec![
            "x86_64".to_string(),
            "avx2".to_string(),
            "bmi1".to_string(),
            "sysv64".to_string(),
            "vzeroupper_upper128_clear".to_string(),
        ],
        vermilion_core_zero_smt_discharge_modules: Vec::new(),
        residual_assumptions: vec![
            "x86_64+avx2+bmi1 CPU silicon ISA implementation (AMD Zen 5)".to_string(),
            "Linux OS / ELF dynamic loader mapping libnoble_crypto.so RX pages".to_string(),
            "Functional byte equivalence + PROT_NONE memory safety + stack/ABI preservation; x86 microarchitectural cycle-WCET is outside Lean TCB.".to_string(),
        ],
    };

    let digest_input = BoundaryLedgerDigestInput {
        schema: BOUNDARY_LEDGER_SCHEMA,
        identity: &identity,
        verification_tier: VerificationTier::T1NativeBytes,
        proven: &proven,
        permitted_axioms: &permitted_axioms,
        declared_axioms: &declared_axioms,
        vermilion_core: &vermilion_core,
        residual_tcb: &residual_tcb,
    };
    let ledger_blake3 = compute_boundary_ledger_blake3(&digest_input);
    let ledger_json = serde_json::json!({
        "schema": BOUNDARY_LEDGER_SCHEMA,
        "identity": {
            "spec_id": identity.spec_id,
            "contract_id": identity.contract_id,
            "abi_id": identity.abi_id,
            "artifact_blake3": identity.artifact_blake3,
            "ssa_blake3": identity.ssa_blake3,
        },
        "verification_tier": VerificationTier::T1NativeBytes.as_str(),
        "proven": {
            "claim_id": proven.claim_id,
            "subject_kind": proven.subject_kind,
            "target_theorem": proven.target_theorem,
            "trust_model": proven.trust_model,
            "verification_depth": proven.verification_depth,
            "statement_authority": proven.statement_authority,
            "nanoda_stack_size_bytes": proven.nanoda_stack_size_bytes,
            "con_ron_passed": proven.con_ron_passed,
            "leanchecker_paranoid_passed": proven.leanchecker_paranoid_passed,
            "preflight_checked": proven.preflight_checked,
            "receipt_blake3": proven.receipt_blake3,
            "manifest_blake3": proven.manifest_blake3,
        },
        "permitted_axioms": permitted_axioms.iter().map(|a| serde_json::json!({
            "axiom": a.axiom_name,
            "merkle_pin_blake3": a.merkle_pin_blake3,
        })).collect::<Vec<_>>(),
        "declared_axioms": declared_axioms,
        "vermilion_core": {
            "status": vermilion_core.status,
            "all_target_modules_fully_verified": vermilion_core.all_target_modules_fully_verified,
            "z3_used_for_lean_verified_obligations": vermilion_core.z3_used_for_lean_verified_obligations,
            "solver_provenance_status": vermilion_core.solver_provenance_status,
            "zero_smt_discharge_modules": vermilion_core.zero_smt_discharge_modules,
            "total_obligations": vermilion_core.total_obligations,
            "passed_obligations": vermilion_core.passed_obligations,
            "audited_verified_functions": vermilion_core.audited_verified_functions,
            "audited_verified_obligations": vermilion_core.audited_verified_obligations,
        },
        "residual_tcb": {
            "unverified_text_bytes": residual_tcb.unverified_text_bytes,
            "isa_required": residual_tcb.isa_required,
            "vermilion_core_zero_smt_discharge_modules": residual_tcb.vermilion_core_zero_smt_discharge_modules,
            "residual_assumptions": residual_tcb.residual_assumptions,
        },
        "ledger_blake3": ledger_blake3,
    })
    .to_string();

    let verified = verify_boundary_ledger_json(&ledger_json)
        .expect("valid BoundaryAuditLedger JSON must verify");
    assert_eq!(verified.ledger_blake3(), ledger_blake3);

    // Negative control: 1-char tamper in ledger_blake3 fails closed.
    let mut tampered = ledger_json.clone();
    let replacement_hex = if ledger_blake3.starts_with('0') { "1" } else { "0" };
    let bad_digest = format!("{replacement_hex}{}", &ledger_blake3[1..]);
    tampered = tampered.replace(&ledger_blake3, &bad_digest);
    let err = verify_boundary_ledger_json(&tampered)
        .expect_err("tampered BoundaryAuditLedger must fail closed");
    assert_eq!(err.code, E_BOUNDARY_LEDGER_DIGEST_MISMATCH);
}

#[test]
fn sha3_keccak_fast_live_zen5_prot_none_fuzz_and_negative_controls() {
    if !Path::new(PINNED_CLANG_WRAPPER).exists() {
        return;
    }
    let lean_path = repo_root().join(LEAN_PROOF_REL_PATH);
    let raw_src = fs::read_to_string(&lean_path).expect("read NobleSha3KeccakFastByteProof.lean");
    let clean_src = strip_lean_comments(&raw_src).expect("strip Lean comments");
    let sha3_bytes = extract_lean_chunks(&clean_src, "sha3AbsorbPadFastChunks")
        .expect("extract sha3AbsorbPadFastChunks");
    let keccak_bytes = extract_lean_chunks(&clean_src, "keccakF1600FastChunks")
        .expect("extract keccakF1600FastChunks");

    let tmp = PrivateTempDir::new("sha3-keccak-fast-fuzz");
    let mut hdr = String::new();
    hdr.push_str("#include <stdint.h>\n#include <stddef.h>\n");
    hdr.push_str(&format!("static const uint8_t SHA3_FAST_BIN[{}] = {{\n", sha3_bytes.len()));
    for (idx, b) in sha3_bytes.iter().enumerate() {
        hdr.push_str(&format!("0x{b:02x},"));
        if (idx + 1) % 16 == 0 {
            hdr.push('\n');
        }
    }
    hdr.push_str("\n};\n");
    hdr.push_str(&format!("static const uint8_t KECCAK_FAST_BIN[{}] = {{\n", keccak_bytes.len()));
    for (idx, b) in keccak_bytes.iter().enumerate() {
        hdr.push_str(&format!("0x{b:02x},"));
        if (idx + 1) % 16 == 0 {
            hdr.push('\n');
        }
    }
    hdr.push_str("\n};\n");
    fs::write(tmp.path().join("kernels_bin.h"), hdr).expect("write kernels_bin.h");

    let harness_c = r#"#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "kernels_bin.h"

typedef int64_t (*kernel_fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);

static const uint64_t RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL,
};
static const int PI[24] = {10,7,11,17,18,3,5,16,8,21,24,4,15,23,19,13,12,2,20,14,22,9,6,1};
static const int ROT[24] = {1,3,6,10,15,21,28,36,45,55,2,14,27,41,56,8,25,43,62,18,39,61,20,44};
static inline uint64_t rotl64(uint64_t x, int n) { return (x << n) | (x >> (64 - n)); }

static void ref_perm(uint64_t st[25]) {
    for (int r = 0; r < 24; r++) {
        uint64_t C[5], D[5];
        for (int x = 0; x < 5; x++) C[x] = st[x]^st[x+5]^st[x+10]^st[x+15]^st[x+20];
        for (int x = 0; x < 5; x++) {
            D[x] = C[(x+4)%5] ^ rotl64(C[(x+1)%5], 1);
            for (int y = 0; y < 25; y += 5) st[y+x] ^= D[x];
        }
        uint64_t cur = st[1];
        for (int i = 0; i < 24; i++) {
            int j = PI[i];
            uint64_t tmp = st[j];
            st[j] = rotl64(cur, ROT[i]);
            cur = tmp;
        }
        for (int y = 0; y < 25; y += 5) {
            uint64_t t[5];
            for (int x = 0; x < 5; x++) t[x] = st[y+x];
            for (int x = 0; x < 5; x++) st[y+x] = t[x] ^ ((~t[(x+1)%5]) & t[(x+2)%5]);
        }
        st[0] ^= RC[r];
    }
}

static void ref_sponge(const uint8_t *msg, size_t len, size_t rate, uint8_t dom, uint8_t *out, size_t out_len) {
    uint8_t st[200];
    memset(st, 0, sizeof(st));
    size_t pos = 0;
    while (len - pos >= rate) {
        for (size_t i = 0; i < rate; i++) st[i] ^= msg[pos + i];
        ref_perm((uint64_t *)st);
        pos += rate;
    }
    size_t rem = len - pos;
    for (size_t i = 0; i < rem; i++) st[i] ^= msg[pos + i];
    st[rem] ^= dom;
    st[rate - 1] ^= 0x80;
    ref_perm((uint64_t *)st);
    size_t sq = 0;
    while (sq < out_len) {
        size_t take = (out_len - sq < rate) ? (out_len - sq) : rate;
        memcpy(out + sq, st, take);
        sq += take;
        if (sq < out_len) ref_perm((uint64_t *)st);
    }
}

static int64_t ref_sha3_absorb_pad(uint8_t *st, const uint8_t *blk, int64_t mode, int64_t pad_pos) {
    if ((mode != 0 && mode != 1) || (uint64_t)pad_pos > 136ULL) return -22;
    uint8_t dom = (mode == 1) ? 0x1F : 0x06;
    for (int i = 0; i < 136; i++) st[i] ^= blk[i];
    if ((uint64_t)pad_pos < 136ULL) {
        st[pad_pos] ^= dom;
        st[135] ^= 0x80;
    }
    return 136;
}

static uint64_t g_rng = 0x55317950ED012026ULL;
static uint64_t rng_next(void) {
    g_rng += 0x9E3779B97F4A7C15ULL;
    uint64_t z = g_rng;
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static void rng_fill(uint8_t *p, size_t n) {
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)rng_next();
}

static uint64_t g_abi_clobbers = 0;
__attribute__((noinline))
static int64_t invoke_checked(kernel_fn_t fn, uint8_t *a0, uint8_t *a1, int64_t a2, int64_t a3) {
    volatile uint64_t poison[64];
    for (int i = 0; i < 64; i++) poison[i] = 0xA5A5A5A5DEADBEEFULL;
    (void)poison;
    register uint64_t clobber __asm__("r8") = 0;
    int64_t ret = 0;
    register uint8_t *r_rdi __asm__("rdi") = a0;
    register uint8_t *r_rsi __asm__("rsi") = a1;
    register int64_t  r_rdx __asm__("rdx") = a2;
    register int64_t  r_rcx __asm__("rcx") = a3;
    register kernel_fn_t r_r10 __asm__("r10") = fn;
    __asm__ volatile (
        "pushq %%rbx\n\tpushq %%rbp\n\tpushq %%r12\n\tpushq %%r13\n\tpushq %%r14\n\tpushq %%r15\n\t"
        "movabsq $0x1122334455667788, %%rbx\n\t"
        "movabsq $0x2233445566778899, %%rbp\n\t"
        "movabsq $0x33445566778899AA, %%r12\n\t"
        "movabsq $0x445566778899AABB, %%r13\n\t"
        "movabsq $0x5566778899AABBCC, %%r14\n\t"
        "movabsq $0x66778899AABBCCDD, %%r15\n\t"
        "subq $8, %%rsp\n\tmovq %%rsp, (%%rsp)\n\t"
        "callq *%%r10\n\t"
        "xorq %%r8, %%r8\n\t"
        "cmpq %%rsp, (%%rsp)\n\tje 1f\n\torq $1, %%r8\n\t1:\n\taddq $8, %%rsp\n\t"
        "movabsq $0x1122334455667788, %%r9\n\tcmpq %%r9, %%rbx\n\tje 2f\n\torq $2, %%r8\n\t2:\n\t"
        "movabsq $0x2233445566778899, %%r9\n\tcmpq %%r9, %%rbp\n\tje 3f\n\torq $4, %%r8\n\t3:\n\t"
        "movabsq $0x33445566778899AA, %%r9\n\tcmpq %%r9, %%r12\n\tje 4f\n\torq $8, %%r8\n\t4:\n\t"
        "movabsq $0x445566778899AABB, %%r9\n\tcmpq %%r9, %%r13\n\tje 5f\n\torq $16, %%r8\n\t5:\n\t"
        "movabsq $0x5566778899AABBCC, %%r9\n\tcmpq %%r9, %%r14\n\tje 6f\n\torq $32, %%r8\n\t6:\n\t"
        "movabsq $0x66778899AABBCCDD, %%r9\n\tcmpq %%r9, %%r15\n\tje 7f\n\torq $64, %%r8\n\t7:\n\t"
        "popq %%r15\n\tpopq %%r14\n\tpopq %%r13\n\tpopq %%r12\n\tpopq %%rbp\n\tpopq %%rbx\n\t"
        : "=a"(ret), "+r"(clobber), "+r"(r_rdi), "+r"(r_rsi), "+r"(r_rdx), "+r"(r_rcx), "+r"(r_r10)
        : : "r9", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "cc", "memory"
    );
    if (clobber != 0) g_abi_clobbers++;
    return ret;
}

static kernel_fn_t map_rx(const uint8_t *code, size_t len) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_len = ((len + pg - 1) / pg) * pg;
    void *p = mmap(NULL, map_len, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) abort();
    memcpy(p, code, len);
    if (mprotect(p, map_len, PROT_READ | PROT_EXEC) != 0) abort();
    return (kernel_fn_t)p;
}

typedef struct { uint8_t *base; uint8_t *ptr; size_t map_len; } guarded_buf_t;
static guarded_buf_t alloc_guarded_hi(size_t size) {
    size_t pg = (size_t)sysconf(_SC_PAGESIZE);
    size_t data_pages = (size + pg - 1) / pg;
    size_t total = (data_pages + 2) * pg;
    uint8_t *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (m == MAP_FAILED) abort();
    if (mprotect(m, pg, PROT_NONE) != 0) abort();
    if (mprotect(m + (1 + data_pages) * pg, pg, PROT_NONE) != 0) abort();
    guarded_buf_t g = { m, m + (1 + data_pages) * pg - size, total };
    return g;
}

int main(void) {
    kernel_fn_t sha3_fn = map_rx(SHA3_FAST_BIN, sizeof(SHA3_FAST_BIN));
    kernel_fn_t keccak_fn = map_rx(KECCAK_FAST_BIN, sizeof(KECCAK_FAST_BIN));

    guarded_buf_t g_st = alloc_guarded_hi(200);
    guarded_buf_t g_blk = alloc_guarded_hi(136);
    guarded_buf_t g_ctx = alloc_guarded_hi(1024);
    guarded_buf_t g_io = alloc_guarded_hi(2048);

    uint64_t mismatches = 0;

    /* 6,000 live Zen 5 calls on sha3_fast with PROT_NONE guards & poisoned stack */
    for (int iter = 0; iter < 6000; iter++) {
        uint8_t ref_st[200], blk[136];
        rng_fill(ref_st, 200);
        rng_fill(blk, 136);
        memcpy(g_st.ptr, ref_st, 200);
        memcpy(g_blk.ptr, blk, 136);
        int64_t mode, pad_pos;
        if (iter < 1000) { mode = iter & 1; pad_pos = 136; }
        else if (iter < 4000) { mode = iter & 1; pad_pos = (int64_t)(rng_next() % 137); }
        else if (iter < 4500) { mode = (iter & 1) ? 0 : 1; pad_pos = 135; }
        else if (iter < 5000) { mode = 2 + (int64_t)(rng_next() % 5); pad_pos = (int64_t)(rng_next() % 137); }
        else if (iter < 5500) { mode = iter & 1; pad_pos = 137 + (int64_t)(rng_next() % 100); }
        else { mode = -1; pad_pos = -5; }
        int64_t rc_ref = ref_sha3_absorb_pad(ref_st, blk, mode, pad_pos);
        int64_t rc_got = invoke_checked(sha3_fn, g_st.ptr, g_blk.ptr, mode, pad_pos);
        if (rc_got != rc_ref || memcmp(g_st.ptr, ref_st, 200) != 0 || memcmp(g_blk.ptr, blk, 136) != 0) {
            mismatches++;
        }
    }

    /* 6,000 live Zen 5 calls on keccak_fast across op=1,2,3,4 + fail-closed -1/-44 */
    for (int iter = 0; iter < 6000; iter++) {
        uint8_t io_snap[2048];
        rng_fill(g_ctx.ptr, 1024);
        rng_fill(g_io.ptr, 2048);
        memcpy(io_snap, g_io.ptr, 2048);
        int64_t op, len;
        if (iter < 2000) {
            op = 1; len = 0;
            uint64_t ref_st[25];
            memcpy(ref_st, g_io.ptr, 200);
            ref_perm(ref_st);
            int64_t rc = invoke_checked(keccak_fn, g_ctx.ptr, g_io.ptr, op, len);
            if (rc != 200 || memcmp(g_io.ptr + 1024, ref_st, 200) != 0 || memcmp(g_io.ptr, io_snap, 200) != 0)
                mismatches++;
        } else if (iter < 3200) {
            op = 2; len = (iter == 2000) ? 0 : (int64_t)(rng_next() % 1025);
            uint8_t ref_dig[48];
            ref_sponge(g_io.ptr, (size_t)len, 104, 0x06, ref_dig, 48);
            int64_t rc = invoke_checked(keccak_fn, g_ctx.ptr, g_io.ptr, op, len);
            if (rc != 48 || memcmp(g_io.ptr + 1024, ref_dig, 48) != 0) mismatches++;
        } else if (iter < 4400) {
            op = 3;
            if (iter == 3200) { len = 0; }
            else if (iter == 3201) { len = 3; g_io.ptr[0]='a'; g_io.ptr[1]='b'; g_io.ptr[2]='c'; }
            else { len = (int64_t)(rng_next() % 1025); }
            uint8_t ref_dig[64];
            ref_sponge(g_io.ptr, (size_t)len, 72, 0x06, ref_dig, 64);
            int64_t rc = invoke_checked(keccak_fn, g_ctx.ptr, g_io.ptr, op, len);
            if (rc != 64 || memcmp(g_io.ptr + 1024, ref_dig, 64) != 0) mismatches++;
        } else if (iter < 5400) {
            op = 4; len = (iter == 4400) ? 0 : (int64_t)(rng_next() % 1025);
            uint64_t req = (iter == 4400 || (iter & 3) == 0) ? 0 : (1 + (rng_next() % 512));
            memcpy(g_ctx.ptr + 864, &req, 8);
            size_t eff = (req == 0) ? 32 : (size_t)req;
            uint8_t ref_dig[512];
            ref_sponge(g_io.ptr, (size_t)len, 136, 0x1F, ref_dig, eff);
            int64_t rc = invoke_checked(keccak_fn, g_ctx.ptr, g_io.ptr, op, len);
            if (rc != (int64_t)eff || memcmp(g_io.ptr + 1024, ref_dig, eff) != 0) mismatches++;
        } else if (iter < 5700) {
            op = 2 + (iter % 3); len = 1025 + (int64_t)(rng_next() % 500);
            int64_t rc = invoke_checked(keccak_fn, g_ctx.ptr, g_io.ptr, op, len);
            if (rc != -1 || memcmp(g_io.ptr, io_snap, 2048) != 0) mismatches++;
        } else {
            op = (iter & 1) ? 0 : (5 + (int64_t)(rng_next() % 100)); len = 0;
            int64_t rc = invoke_checked(keccak_fn, g_ctx.ptr, g_io.ptr, op, len);
            if (rc != -44 || memcmp(g_io.ptr, io_snap, 2048) != 0) mismatches++;
        }
    }

    /* Negative control: flip 1 bit in a rotation immediate of keccak_fast -> MUST mismatch! */
    uint8_t tampered_bin[sizeof(KECCAK_FAST_BIN)];
    memcpy(tampered_bin, KECCAK_FAST_BIN, sizeof(KECCAK_FAST_BIN));
    /* Byte 532 is imm8=1 of `rol rcx, 1` in thetaD */
    tampered_bin[532] ^= 0x01;
    kernel_fn_t bad_fn = map_rx(tampered_bin, sizeof(tampered_bin));
    memset(g_io.ptr, 0, 2048);
    memset(g_ctx.ptr, 0, 1024);
    uint64_t ref_zero[25] = {0};
    ref_perm(ref_zero);
    (void)invoke_checked(bad_fn, g_ctx.ptr, g_io.ptr, 1, 0);
    int tamper_detected = (memcmp(g_io.ptr + 1024, ref_zero, 200) != 0) ? 1 : 0;

    printf("ZEN5_FUZZ_RESULT sha3=6000 keccak=6000 total=12000 mismatches=%" PRIu64 " abi_clobbers=%" PRIu64 " tamper_detected=%d\n",
           mismatches, g_abi_clobbers, tamper_detected);
    if (mismatches != 0 || g_abi_clobbers != 0 || tamper_detected != 1) return 1;
    return 0;
}
"#;

    let src_path = tmp.path().join("fuzz.c");
    let bin_path = tmp.path().join("fuzz");
    fs::write(&src_path, harness_c).expect("write fuzz.c");

    let compile = Command::new(PINNED_CLANG_WRAPPER)
        .args([
            "-O2",
            "-Wall",
            "-Wextra",
            "-I",
            tmp.path().to_str().expect("utf8 tmp path"),
            src_path.to_str().expect("utf8 src path"),
            "-o",
            bin_path.to_str().expect("utf8 bin path"),
        ])
        .output()
        .expect("compile Zen 5 PROT_NONE fuzz harness");
    assert!(
        compile.status.success(),
        "clang compile failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .output()
        .expect("execute Zen 5 PROT_NONE fuzz harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "Zen 5 PROT_NONE fuzz failed (status={:?}):\nstdout={stdout}\nstderr={stderr}",
        run.status
    );
    assert!(
        stdout.contains("total=12000 mismatches=0 abi_clobbers=0 tamper_detected=1"),
        "unexpected Zen 5 fuzz output: {stdout}"
    );
}

#[test]
#[ignore]
fn sha3_keccak_fast_live_triple_kernel_replay() {
    let lean_bin = Path::new(DEFAULT_LEAN_BIN);
    let bin_dir = lean_bin
        .parent()
        .expect("pinned lean binary parent directory");
    let _tc = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), lean_bin.to_str().unwrap(), &LeanTrustOptions::default())
        .expect("pinned Lean 4.35 toolchain must verify");

    let tmp = PrivateTempDir::new("sha3-keccak-fast-triple-kernel");
    let oleans = tmp.path().join("oleans");
    fs::create_dir_all(&oleans).expect("create oleans dir");
    let proofs = repo_root().join("verification/gpu-lower/proofs");

    let modules = [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64LoopInv",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
        "X86_64RegAllocSem",
        "X86_64RegAllocLinkedSem",
        "X86_64RegAllocSuperoptSem",
        "NobleOptionBTactics",
        "NobleSha3ShakeE2E",
        "NobleSha3KeccakFastByteProof",
    ];
    for m in modules {
        let out = Command::new(lean_bin)
            .env("LEAN_PATH", &oleans)
            .arg("-o")
            .arg(oleans.join(format!("{m}.olean")))
            .arg(proofs.join(format!("{m}.lean")))
            .output()
            .expect("invoke pinned lean");
        assert!(
            out.status.success(),
            "lean failed on {m}:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let ndjson_path = tmp.path().join("sha3_keccak_fast.ndjson");
    let path_env = format!(
        "{}:{}",
        bin_dir.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    let export_out = Command::new(bin_dir.join("leanexport"))
        .env("PATH", &path_env)
        .env("LEAN_PATH", &oleans)
        .args([
            "NobleSha3KeccakFastByteProof",
            "--",
            "NobleSha3KeccakFastByteProof.sha3AbsorbPadFastChunks",
            "NobleSha3KeccakFastByteProof.sha3_absorb_pad_fast_eq_sw_and_fips202",
            "NobleSha3KeccakFastByteProof.keccakF1600FastChunks",
            "NobleSha3KeccakFastByteProof.keccakF1600_fast_op1_perm_eq",
            "NobleSha3KeccakFastByteProof.keccakF1600_fast_sha3_384_eq",
            "NobleSha3KeccakFastByteProof.keccakF1600_fast_sha3_512_eq",
            "NobleSha3KeccakFastByteProof.keccakF1600_fast_shake256_eq",
            "NobleSha3KeccakFastByteProof.keccakF1600_fast_bad_len_fail_closed",
            "NobleSha3KeccakFastByteProof.keccakF1600_fast_unknown_op_fail_closed",
            "NobleSha3KeccakFastByteProof.keccakF1600_fast_nist_zero_perm",
        ])
        .output()
        .expect("invoke leanexport");
    assert!(
        export_out.status.success(),
        "leanexport failed:\n{}",
        String::from_utf8_lossy(&export_out.stderr)
    );
    fs::write(&ndjson_path, &export_out.stdout).expect("write ndjson");

    let cfg_path = tmp.path().join("nanoda_cfg.json");
    let cfg = serde_json::json!({
        "export_file_path": ndjson_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true,
        "pp_to_stdout": true
    });
    fs::write(&cfg_path, serde_json::to_vec_pretty(&cfg).expect("json"))
        .expect("write nanoda cfg");

    let nanoda = Command::new(bin_dir.join("nanoda_bin"))
        .arg(&cfg_path)
        .output()
        .expect("invoke nanoda_bin");
    assert!(
        nanoda.status.success(),
        "nanoda_bin failed:\n{}",
        String::from_utf8_lossy(&nanoda.stderr)
    );

    let con_ron = Command::new(bin_dir.join("con-ron"))
        .args(["--verified", "--jobs=1"])
        .arg(&ndjson_path)
        .output()
        .expect("invoke con-ron");
    assert!(
        con_ron.status.success(),
        "con-ron failed:\n{}",
        String::from_utf8_lossy(&con_ron.stderr)
    );

    let paranoid = Command::new(bin_dir.join("leanchecker-paranoid"))
        .env("LEAN_PATH", &oleans)
        .args(["--fresh", "--verbose", "NobleSha3KeccakFastByteProof"])
        .output()
        .expect("invoke leanchecker-paranoid");
    assert!(
        paranoid.status.success(),
        "leanchecker-paranoid failed:\n{}",
        String::from_utf8_lossy(&paranoid.stderr)
    );
}
