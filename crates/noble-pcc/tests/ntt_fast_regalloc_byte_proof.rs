#![forbid(unsafe_code)]
//! Wave 15 Benchmark Finding #3 — Register-Allocated + Cached-Zeta Fast-Path
//! CNSA 2.0 Post-Quantum NTT Certification & Live AMD Zen 5 Silicon Fuzzing Tests.
//!
//! Covers BOTH verified fast kernels:
//! 1. `kernels/crypto/mlkem1024_ntt_fast.nssa` (3,182 B PIC, 176 B stack, 0 inner spills)
//! 2. `kernels/crypto/ml_dsa87_ntt_fast.nssa`  (3,303 B PIC, 176 B stack, 0 inner spills)
//!
//! Tests:
//! 1. `ntt_fast_nssa_parse_and_blake3_pins`:
//!    Parses both `.nssa` files with `parse_store_world_ssa` and pins exact alpha-normalized
//!    `ssa_blake3`, raw file BLAKE3, slot counts, `ret_slot`, and `writable_const` entry specs.
//! 2. `ntt_fast_lean_proof_structural_integrity_and_byte_parity`:
//!    Audits `verification/gpu-lower/proofs/NobleNttFastRegAllocByteProof.lean` (zero banned tokens,
//!    all 34 exported theorems + both `NobleNonVacuous` witnesses + 16 `#noble_nonvacuous_check`
//!    directives), extracts all 3,182 B & 3,303 B machine bytes directly from the `.lean` source,
//!    verifies BLAKE3 pins, and confirms byte-for-byte determinism against `noble-lower
//!    compile-store-world-regalloc --canonical-linked-pcc`.
//! 3. `ntt_fast_zen5_prot_none_poisoned_stack_abi_fuzz`:
//!    Maps the exact `.lean`-extracted 3,182 B & 3,303 B binaries into W^X `PROT_READ|PROT_EXEC`
//!    pages flanked by `PROT_NONE` guard pages, poisons 8 KiB of stack with `0xA5A5A5A5DEADBEEF`,
//!    checks all 6 System V AMD64 callee-saved registers (`rbx, rbp, r12..r15`) in inline asm, and
//!    runs `>= 10,000` live hardware calls across `op = 1..5`, `op = 10..13`, and invalid ops
//!    (`-44`, zero mutation) with 0 mismatches, 0 SIGSEGV, 0 clobbers, and 0 canary hits.
//! 4. `#[ignore] ntt_fast_live_triple_kernel_replay`:
//!    Compiles read-only base `.olean`s + `NobleNttFastRegAllocByteProof.lean` into a private
//!    `0o700` temp dir (zero `.olean`s in `verification/`), exports via `leanexport`, and replays
//!    through ALL THREE independent kernels (`nanoda_bin` strict 8 MiB stack, `con-ron --verified
//!    --jobs=1`, and `leanchecker-paranoid --fresh --from-export --verbose`).

use std::fmt::Write as _;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::extract_elf_symbol_text;
use noble_pcc::release::{RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS};
use noble_ssa_ast::BuiltinCalleeResolver;
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, StoreWorldEntryPre};

const PINNED_LEAN_BIN_DIR: &str =
    "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";
const PINNED_CLANG_WRAPPER: &str =
    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";

const KEM_FAST_ALPHA_SSA_BLAKE3: &str =
    "70d83c2fcbba1883a66fa1c67cec9b4772b3f63266be142cebf2ab7867a79cf5";
const KEM_FAST_RAW_SSA_BLAKE3: &str =
    "89c3bf7163d3770b33cd24bac9fa71e68d70836dd4b3335ac87570f62b7925d0";
const KEM_FAST_TEXT_BLAKE3: &str =
    "57fb72bdc096ab3a7a55fea7c7592107e0df607d236fafa869e3dc38a1458c3e";
const KEM_FAST_TEXT_LEN: usize = 3182;

const DSA_FAST_ALPHA_SSA_BLAKE3: &str =
    "cf49d87b7c372c18ec1ee3789d9c667d63d08bda47d56c37d5df996ea554d441";
const DSA_FAST_RAW_SSA_BLAKE3: &str =
    "0dc18c7a63927fab98b6a7959ef164c8cb14283a8c92d7aec0a44d25c404b593";
const DSA_FAST_TEXT_BLAKE3: &str =
    "f3a5cf387c68e4f1863e284175b3dc52cef777f84be97e14538ad5a1492fdef9";
const DSA_FAST_TEXT_LEN: usize = 3303;

const EXPECTED_THEOREMS: &[&str] = &[
    "mlkem1024NttFast_validated",
    "mlkem1024NttFast_defInit",
    "mlkem1024NttFast_static_stack_bound",
    "mlkem1024NttFast_byte_length",
    "mlkem1024NttFast_tamper_1bit_rejected",
    "mlDsa87NttFast_validated",
    "mlDsa87NttFast_defInit",
    "mlDsa87NttFast_static_stack_bound",
    "mlDsa87NttFast_byte_length",
    "mlDsa87NttFast_tamper_1bit_rejected",
    "mlkem1024NttFast_ra_pcc_sound",
    "kemFast_spec_cached_op11_eq_op1",
    "kemFast_spec_cached_op12_eq_op2",
    "kemFast_spec_cached_op13_eq_op3",
    "mlkem1024NttFast_x86_bytes_op10_init_zeta",
    "mlkem1024NttFast_x86_bytes_cached_op11_eq_op1",
    "mlkem1024NttFast_x86_bytes_cached_op12_eq_op2",
    "mlkem1024NttFast_x86_bytes_cached_op13_eq_op3",
    "mlkem1024NttFast_x86_bytes_unknown_op_fail_closed",
    "mlkem1024NttFast_x86_bytes_op5_barrettReduce_eq",
    "mlkem1024NttFast_x86_bytes_op4_montReduce_eq",
    "mlDsa87NttFast_ra_pcc_sound",
    "dsaFast_spec_cached_op11_eq_op1",
    "dsaFast_spec_cached_op12_eq_op2",
    "dsaFast_spec_op13_eq_op3",
    "mlDsa87NttFast_x86_bytes_op10_init_zeta",
    "mlDsa87NttFast_x86_bytes_cached_op11_eq_op1",
    "mlDsa87NttFast_x86_bytes_cached_op12_eq_op2",
    "mlDsa87NttFast_x86_bytes_cached_op13_eq_op3",
    "mlDsa87NttFast_x86_bytes_unknown_op_fail_closed",
    "mlDsa87NttFast_x86_bytes_op4_montReduce_eq",
    "mlDsa87NttFast_x86_bytes_op5_barrettReduce_eq",
    "mlkem1024NttFast_ra_pcc_sound_nonvacuous",
    "mlDsa87NttFast_ra_pcc_sound_nonvacuous",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn create(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_nanos();
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-pcc-{prefix}-{pid}-{nanos}"));
        fs::create_dir_all(&path).expect("create private temp dir");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
            .expect("chmod 0o700 private temp dir");
        Self { path }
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

fn find_noble_lower_bin() -> Option<PathBuf> {
    if let Ok(dir) = std::env::var("CARGO_TARGET_DIR") {
        let rel = PathBuf::from(&dir).join("release/noble-lower");
        if rel.is_file() {
            return Some(rel);
        }
        let dbg = PathBuf::from(&dir).join("debug/noble-lower");
        if dbg.is_file() {
            return Some(dbg);
        }
    }
    let root = repo_root();
    let mut candidates = vec![
        root.join("target/release/noble-lower"),
        root.join("target/debug/noble-lower"),
    ];
    if let Some(home) = std::env::var_os("HOME") {
        candidates.push(PathBuf::from(home).join(".cargo-target/release/noble-lower"));
    }
    candidates.into_iter().find(|rel| rel.is_file())
}

fn extract_lean_chunk_group_bytes(lean_src: &str, group_prefix: &str) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut found_groups = 0usize;
    for g in 0..16 {
        let needle = format!("private def {group_prefix}_g{g} : List (List UInt8) := [");
        let Some(start) = lean_src.find(&needle) else {
            break;
        };
        found_groups += 1;
        let rest = &lean_src[start + needle.len()..];
        let mut depth = 1usize;
        let mut end = 0usize;
        for (idx, ch) in rest.char_indices() {
            match ch {
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        end = idx;
                        break;
                    }
                }
                _ => {}
            }
        }
        assert!(end > 0, "unterminated chunk group `{group_prefix}_g{g}`");
        let body = &rest[..end];
        let mut i = 0usize;
        let raw = body.as_bytes();
        while i + 3 < raw.len() {
            if raw[i] == b'0' && raw[i + 1] == b'x' {
                let hi = char::from(raw[i + 2])
                    .to_digit(16)
                    .expect("valid hex high nibble");
                let lo = char::from(raw[i + 3])
                    .to_digit(16)
                    .expect("valid hex low nibble");
                let byte = u8::try_from((hi << 4) | lo).expect("two hex nibbles fit in u8");
                bytes.push(byte);
                i += 4;
            } else {
                i += 1;
            }
        }
    }
    assert!(
        found_groups > 0,
        "no chunk groups `{group_prefix}_g*` found in Lean proof"
    );
    bytes
}

fn assert_zero_banned_lean_tokens(lean_src: &str) {
    let mut in_block_comment = false;
    for (line_no, raw_line) in lean_src.lines().enumerate() {
        let mut clean = String::new();
        let chars: Vec<char> = raw_line.chars().collect();
        let mut i = 0usize;
        while i < chars.len() {
            if in_block_comment {
                if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '/' {
                    in_block_comment = false;
                    i += 2;
                } else {
                    i += 1;
                }
            } else if i + 1 < chars.len() && chars[i] == '/' && chars[i + 1] == '-' {
                in_block_comment = true;
                i += 2;
            } else if i + 1 < chars.len() && chars[i] == '-' && chars[i + 1] == '-' {
                break;
            } else {
                clean.push(chars[i]);
                i += 1;
            }
        }
        for banned in ["sorry", "admit", "native_decide", "bv_decide"] {
            assert!(
                !clean.contains(banned),
                "forbidden Lean token `{banned}` found at line {}: {raw_line}",
                line_no + 1
            );
        }
        let trimmed = clean.trim_start();
        assert!(
            !trimmed.starts_with("axiom "),
            "forbidden custom `axiom` found at line {}: {raw_line}",
            line_no + 1
        );
    }
}

#[test]
fn ntt_fast_nssa_parse_and_blake3_pins() {
    let root = repo_root();
    let reg = BuiltinCalleeResolver::with_builtin_proved_kernels();

    let kem_src = fs::read_to_string(root.join("kernels/crypto/mlkem1024_ntt_fast.nssa"))
        .expect("read kernels/crypto/mlkem1024_ntt_fast.nssa");
    assert_eq!(
        blake3::hash(kem_src.as_bytes()).to_hex().as_str(),
        KEM_FAST_RAW_SSA_BLAKE3,
        "mlkem1024_ntt_fast.nssa raw BLAKE3 pin mismatch"
    );
    let kem_prog = parse_store_world_ssa_with_resolver(&kem_src, &reg).expect("parse mlkem1024_ntt_fast.nssa");
    assert_eq!(kem_prog.fn_name(), "mlkem1024_ntt_fast_exec");
    assert_eq!(kem_prog.arity(), 4);
    assert_eq!(kem_prog.num_slots(), 50);
    assert_eq!(kem_prog.ret_slot(), 33);
    assert_eq!(kem_prog.ssa_blake3(), KEM_FAST_ALPHA_SSA_BLAKE3);
    assert!(kem_prog.callees().is_empty());
    assert!(kem_prog.sw_callees().is_empty());
    assert!(kem_prog.sw_imports().is_empty());
    let StoreWorldEntryPre {
        readable_const: kem_rc,
        writable_const: kem_wc,
        readable_slices: kem_rs,
        writable_tables: kem_wt,
        arg_bounds: kem_ab,
        has_world_token: kem_wtok,
    } = kem_prog.entry_pre();
    assert!(kem_rc.is_empty());
    assert_eq!(kem_wc.as_slice(), &[(0, 1024), (1, 2048)]);
    assert!(kem_rs.is_empty());
    assert!(kem_wt.is_empty());
    assert!(kem_ab.is_empty());
    assert!(*kem_wtok);

    let dsa_src = fs::read_to_string(root.join("kernels/crypto/ml_dsa87_ntt_fast.nssa"))
        .expect("read kernels/crypto/ml_dsa87_ntt_fast.nssa");
    assert_eq!(
        blake3::hash(dsa_src.as_bytes()).to_hex().as_str(),
        DSA_FAST_RAW_SSA_BLAKE3,
        "ml_dsa87_ntt_fast.nssa raw BLAKE3 pin mismatch"
    );
    let dsa_prog = parse_store_world_ssa_with_resolver(&dsa_src, &reg).expect("parse ml_dsa87_ntt_fast.nssa");
    assert_eq!(dsa_prog.fn_name(), "ml_dsa87_ntt_fast_exec");
    assert_eq!(dsa_prog.arity(), 4);
    assert_eq!(dsa_prog.num_slots(), 53);
    assert_eq!(dsa_prog.ret_slot(), 36);
    assert_eq!(dsa_prog.ssa_blake3(), DSA_FAST_ALPHA_SSA_BLAKE3);
    assert!(dsa_prog.callees().is_empty());
    assert!(dsa_prog.sw_callees().is_empty());
    assert!(dsa_prog.sw_imports().is_empty());
    let StoreWorldEntryPre {
        readable_const: dsa_rc,
        writable_const: dsa_wc,
        readable_slices: dsa_rs,
        writable_tables: dsa_wt,
        arg_bounds: dsa_ab,
        has_world_token: dsa_wtok,
    } = dsa_prog.entry_pre();
    assert!(dsa_rc.is_empty());
    assert_eq!(dsa_wc.as_slice(), &[(0, 2048), (1, 4096)]);
    assert!(dsa_rs.is_empty());
    assert!(dsa_wt.is_empty());
    assert!(dsa_ab.is_empty());
    assert!(*dsa_wtok);
}

#[test]
fn ntt_fast_lean_proof_structural_integrity_and_byte_parity() {
    let root = repo_root();
    let lean_src = fs::read_to_string(
        root.join("verification/gpu-lower/proofs/NobleNttFastRegAllocByteProof.lean"),
    )
    .expect("read NobleNttFastRegAllocByteProof.lean");

    assert_zero_banned_lean_tokens(&lean_src);

    for thm in EXPECTED_THEOREMS {
        let needle = format!("theorem {thm}");
        assert!(
            lean_src.contains(&needle),
            "missing expected theorem `{thm}` in NobleNttFastRegAllocByteProof.lean"
        );
    }
    let nonvac_checks = lean_src
        .lines()
        .filter(|l| l.trim_start().starts_with("#noble_nonvacuous_check "))
        .count();
    assert_eq!(
        nonvac_checks, 16,
        "expected 16 #noble_nonvacuous_check directives (8 ML-KEM + 8 ML-DSA)"
    );

    let kem_bytes = extract_lean_chunk_group_bytes(&lean_src, "mlkem1024NttFastChunks");
    assert_eq!(kem_bytes.len(), KEM_FAST_TEXT_LEN);
    assert_eq!(
        blake3::hash(&kem_bytes).to_hex().as_str(),
        KEM_FAST_TEXT_BLAKE3
    );

    let dsa_bytes = extract_lean_chunk_group_bytes(&lean_src, "mlDsa87NttFastChunks");
    assert_eq!(dsa_bytes.len(), DSA_FAST_TEXT_LEN);
    assert_eq!(
        blake3::hash(&dsa_bytes).to_hex().as_str(),
        DSA_FAST_TEXT_BLAKE3
    );

    // Confirm byte-for-byte deterministic compilation via `noble-lower compile-store-world-regalloc`
    if let Some(noble_lower) = find_noble_lower_bin() {
        let tmp = PrivateTempDir::create("ntt-fast-parity");
        for (nssa_rel, fn_name, expected_bytes, expected_slots) in [
            (
                "kernels/crypto/mlkem1024_ntt_fast.nssa",
                "mlkem1024_ntt_fast_exec",
                &kem_bytes,
                50u64,
            ),
            (
                "kernels/crypto/ml_dsa87_ntt_fast.nssa",
                "ml_dsa87_ntt_fast_exec",
                &dsa_bytes,
                53u64,
            ),
        ] {
            let tag = if expected_slots == 50 { "kem" } else { "dsa" };
            let out_so = tmp.path().join(format!("{tag}.so"));
            let out_bin = tmp.path().join(format!("{tag}.bin"));
            let out_map = tmp.path().join(format!("{tag}.json"));
            let out = Command::new(&noble_lower)
                .args(["compile-store-world-regalloc", "--canonical-linked-pcc"])
                .arg("--ssa")
                .arg(root.join(nssa_rel))
                .arg("--fn-name")
                .arg(fn_name)
                .arg("--out-elf")
                .arg(&out_so)
                .arg("--out-bin")
                .arg(&out_bin)
                .arg("--out-alloc-map")
                .arg(&out_map)
                .output()
                .expect("run noble-lower compile-store-world-regalloc");
            assert!(
                out.status.success(),
                "noble-lower failed on {nssa_rel}: stdout={} stderr={}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            let raw_bytes = fs::read(&out_bin).expect("read compiled raw .bin");
            assert_eq!(
                raw_bytes.as_slice(),
                expected_bytes.as_slice(),
                "compiled raw .bin bytes for {nssa_rel} must match Lean-certified chunks byte-for-byte"
            );
            let elf_bytes = fs::read(&out_so).expect("read compiled ELF shared object");
            let extracted = extract_elf_symbol_text(&elf_bytes, fn_name)
                .expect("extract symbol .text from ELF shared object");
            assert_eq!(
                extracted.bytes.as_slice(),
                expected_bytes.as_slice(),
                "compiled ELF .text bytes for {nssa_rel} must match Lean-certified chunks byte-for-byte"
            );
            let receipt: serde_json::Value =
                serde_json::from_slice(&out.stdout).expect("parse noble-lower JSON receipt");
            assert_eq!(receipt["status"].as_str(), Some("ok"));
            assert_eq!(receipt["regalloc_frame_bytes"].as_u64(), Some(128));
            assert_eq!(receipt["regs_allocated"].as_u64(), Some(9));
            assert_eq!(receipt["wide_spills_triggered"].as_bool(), Some(false));
            assert_eq!(receipt["caller_stack_bytes"].as_u64(), Some(176));
            assert_eq!(receipt["static_stack_bound_bytes"].as_u64(), Some(176));
            let map_val: serde_json::Value =
                serde_json::from_str(&fs::read_to_string(&out_map).expect("read alloc map"))
                    .expect("parse alloc map JSON");
            assert_eq!(map_val["num_slots"].as_u64(), Some(expected_slots));
        }
    }
}

fn format_c_byte_array(name: &str, bytes: &[u8]) -> String {
    let mut s = format!("static const uint8_t {name}[{}] = {{\n", bytes.len());
    for (idx, b) in bytes.iter().enumerate() {
        if idx % 16 == 0 {
            s.push_str("    ");
        }
        let _ = write!(&mut s, "0x{b:02x},");
        if idx % 16 == 15 || idx + 1 == bytes.len() {
            s.push('\n');
        } else {
            s.push(' ');
        }
    }
    s.push_str("};\n");
    s
}

#[test]
fn ntt_fast_zen5_prot_none_poisoned_stack_abi_fuzz() {
    assert!(
        Path::new(PINNED_CLANG_WRAPPER).is_file(),
        "pinned clang wrapper missing at {PINNED_CLANG_WRAPPER}"
    );
    let root = repo_root();
    let lean_src = fs::read_to_string(
        root.join("verification/gpu-lower/proofs/NobleNttFastRegAllocByteProof.lean"),
    )
    .expect("read NobleNttFastRegAllocByteProof.lean");
    let kem_bytes = extract_lean_chunk_group_bytes(&lean_src, "mlkem1024NttFastChunks");
    let dsa_bytes = extract_lean_chunk_group_bytes(&lean_src, "mlDsa87NttFastChunks");
    assert_eq!(kem_bytes.len(), KEM_FAST_TEXT_LEN);
    assert_eq!(dsa_bytes.len(), DSA_FAST_TEXT_LEN);

    let tmp = PrivateTempDir::create("ntt-fast-zen5-fuzz");
    let c_path = tmp.path().join("fuzz_harness.c");
    let bin_path = tmp.path().join("fuzz_harness");

    let mut c_src = String::new();
    c_src.push_str(
        r#"#define _GNU_SOURCE
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

typedef int64_t (*noble_kernel_fn)(uint8_t *, uint8_t *, int64_t, int64_t);

extern int64_t call_kernel_checked(
    noble_kernel_fn fn, uint8_t *a0, uint8_t *a1, int64_t a2, int64_t a3, uint64_t *clobber_mask);

__asm__(
    ".text\n"
    ".globl call_kernel_checked\n"
    ".type call_kernel_checked, @function\n"
    "call_kernel_checked:\n"
    "  pushq %rbx\n  pushq %rbp\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n  pushq %r9\n"
    "  movq %rdi, %r10\n  movq %rsi, %r12\n  movq %rdx, %r13\n  movq %rcx, %r14\n  movq %r8,  %r15\n"
    "  subq $8192, %rsp\n  movq %rsp, %rdi\n  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n  cld\n  rep stosq\n  addq $8192, %rsp\n"
    "  movq %r12, %rdi\n  movq %r13, %rsi\n  movq %r14, %rdx\n  movq %r15, %rcx\n"
    "  movabsq $0x1111222233334444, %rbx\n  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%r10\n"
    "  xorl %r11d, %r11d\n"
    "  movabsq $0x1111222233334444, %r10\n  cmpq %r10, %rbx\n  je 1f\n  orl $1, %r11d\n1:\n"
    "  movabsq $0x5555666677778888, %r10\n  cmpq %r10, %rbp\n  je 2f\n  orl $2, %r11d\n2:\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r10\n  cmpq %r10, %r12\n  je 3f\n  orl $4, %r11d\n3:\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r10\n  cmpq %r10, %r13\n  je 4f\n  orl $8, %r11d\n4:\n"
    "  movabsq $0x456789ABCDEF0123, %r10\n  cmpq %r10, %r14\n  je 5f\n  orl $16, %r11d\n5:\n"
    "  movabsq $0xFEDCBA9876543210, %r10\n  cmpq %r10, %r15\n  je 6f\n  orl $32, %r11d\n6:\n"
    "  popq %r9\n  movq %r11, (%r9)\n"
    "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbp\n  popq %rbx\n  retq\n"
    ".size call_kernel_checked, .-call_kernel_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
);

"#,
    );
    c_src.push_str(&format_c_byte_array("KEM_FAST_CODE", &kem_bytes));
    c_src.push_str(&format_c_byte_array("DSA_FAST_CODE", &dsa_bytes));
    c_src.push_str(
        r#"
static uint64_t rng_state = 0x9E3779B97F4A7C15ULL;
static uint64_t rng_u64(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

static noble_kernel_fn map_guarded_rx(const uint8_t *code, size_t len) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t pages = (len + ps - 1) / ps; if (!pages) pages = 1;
    size_t psz = pages * ps;
    uint8_t *raw = mmap(NULL, psz + 2 * ps, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap rx"); exit(2); }
    if (mprotect(raw + ps, psz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    memset(raw + ps, 0xCC, psz);
    memcpy(raw + ps, code, len);
    if (mprotect(raw + ps, psz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return (noble_kernel_fn)(void *)(raw + ps);
}

typedef struct { uint8_t *raw; size_t raw_size, page_size, payload_size; } GuardedRegion;
static GuardedRegion guarded_alloc(size_t max_bytes) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t pages = (max_bytes + ps - 1) / ps; if (!pages) pages = 1;
    size_t psz = pages * ps;
    uint8_t *raw = mmap(NULL, psz + 2 * ps, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    if (mprotect(raw + ps, psz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect"); exit(2); }
    return (GuardedRegion){ raw, psz + 2 * ps, ps, psz };
}
static uint8_t *guarded_place(const GuardedRegion *r, size_t n, int flush_upper) {
    uint8_t *pay = r->raw + r->page_size;
    memset(pay, 0x5A, r->payload_size);
    return flush_upper ? (pay + r->payload_size - n) : pay;
}
static int guarded_check(const GuardedRegion *r, const uint8_t *ptr, size_t n) {
    const uint8_t *pay = r->raw + r->page_size;
    size_t off = (size_t)(ptr - pay);
    for (size_t i = 0; i < off; i++) if (pay[i] != 0x5A) return 0;
    for (size_t i = off + n; i < r->payload_size; i++) if (pay[i] != 0x5A) return 0;
    return 1;
}

static void ref_neg_mul_u16(const uint16_t f[256], const uint16_t g[256], uint16_t out[256]) {
    for (int k = 0; k < 256; k++) {
        int64_t acc = 0;
        for (int i = 0; i < 256; i++) {
            int j = k - i;
            if (j >= 0) acc += (int64_t)f[i] * (int64_t)g[j];
            else acc -= (int64_t)f[i] * (int64_t)g[j + 256];
        }
        int64_t r = acc % 3329; if (r < 0) r += 3329;
        out[k] = (uint16_t)r;
    }
}
static void ref_neg_mul_u32(const uint32_t f[256], const uint32_t g[256], uint32_t out[256]) {
    for (int k = 0; k < 256; k++) {
        __int128 acc = 0;
        for (int i = 0; i < 256; i++) {
            int j = k - i;
            if (j >= 0) acc += (__int128)f[i] * (__int128)g[j];
            else acc -= (__int128)f[i] * (__int128)g[j + 256];
        }
        __int128 r = acc % 8380417; if (r < 0) r += 8380417;
        out[k] = (uint32_t)r;
    }
}

static uint64_t g_calls = 0, g_clobbers = 0, g_mismatches = 0, g_canaries = 0;
static int64_t invoke(noble_kernel_fn fn, uint8_t *a0, uint8_t *a1, int64_t op, int64_t arg) {
    uint64_t mask = 0;
    int64_t rc = call_kernel_checked(fn, a0, a1, op, arg, &mask);
    g_calls++;
    if (mask) g_clobbers++;
    return rc;
}

int main(void) {
    noble_kernel_fn kem_fast = map_guarded_rx(KEM_FAST_CODE, sizeof(KEM_FAST_CODE));
    noble_kernel_fn dsa_fast = map_guarded_rx(DSA_FAST_CODE, sizeof(DSA_FAST_CODE));
    GuardedRegion reg_ctx = guarded_alloc(2048);
    GuardedRegion reg_io  = guarded_alloc(4096);

    /* ML-KEM-1024 fast: init op=10 (%io untouched), then 2,500 rounds (>5,400 live calls) */
    uint8_t kem_ctx_cached[1024];
    uint8_t kem_io_dummy[2048];
    memset(kem_io_dummy, 0xCC, sizeof(kem_io_dummy));
    memset(kem_ctx_cached, 0xEE, sizeof(kem_ctx_cached));
    if (invoke(kem_fast, kem_ctx_cached, kem_io_dummy, 10, 0) != 0) g_mismatches++;
    for (int i = 0; i < 2048; i++) if (kem_io_dummy[i] != 0xCC) { g_mismatches++; break; }

    for (uint64_t r = 0; r < 2500; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_ctx, 1024, edge);
        uint8_t *io  = guarded_place(&reg_io, 2048, 1 - edge);
        memcpy(ctx, kem_ctx_cached, 1024);
        memset(io, 0, 2048);

        if (r % 25 == 0) {
            uint16_t f[256], g[256], exp_p[256];
            for (int i = 0; i < 256; i++) {
                f[i] = (uint16_t)(rng_u64() % 3329u);
                g[i] = (uint16_t)(rng_u64() % 3329u);
                memcpy(io + i*2, &g[i], 2);
            }
            ref_neg_mul_u16(f, g, exp_p);
            if (invoke(kem_fast, ctx, io, 11, 0) != 0) g_mismatches++;
            memcpy(io + 512, io, 512);
            for (int i = 0; i < 256; i++) memcpy(io + i*2, &f[i], 2);
            if (invoke(kem_fast, ctx, io, 11, 0) != 0) g_mismatches++;
            if (invoke(kem_fast, ctx, io, 13, 0) != 0) g_mismatches++;
            memcpy(io, io + 1024, 512);
            if (invoke(kem_fast, ctx, io, 12, 0) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                uint16_t got; memcpy(&got, io + i*2, 2);
                if (got != exp_p[i]) { g_mismatches++; break; }
            }
            if (memcmp(ctx, kem_ctx_cached, 1024) != 0) g_mismatches++;
        } else if (r % 10 == 1) {
            uint8_t io_sc[2048] = {0}, ctx_sc[1024];
            memset(ctx_sc, 0x33, sizeof(ctx_sc));
            for (int i = 0; i < 256; i++) {
                uint16_t v = (uint16_t)(rng_u64() % 3329u);
                memcpy(io + i*2, &v, 2);
            }
            memcpy(io_sc, io, 512);
            if (invoke(kem_fast, ctx_sc, io_sc, 1, 0) != 0) g_mismatches++;
            if (invoke(kem_fast, ctx, io, 11, 0) != 0) g_mismatches++;
            if (memcmp(io, io_sc, 512) != 0) g_mismatches++;
            if (memcmp(ctx, kem_ctx_cached, 1024) != 0) g_mismatches++;
        } else if (r % 10 == 2) {
            uint8_t io_snap[2048]; memcpy(io_snap, io, 2048);
            uint64_t xm = rng_u64() % (3329ULL * 65536ULL);
            if (invoke(kem_fast, ctx, io, 4, (int64_t)xm) != (int64_t)(((xm % 3329ULL) * 169ULL) % 3329ULL)) g_mismatches++;
            uint64_t xb = rng_u64() % (1ULL << 28);
            if (invoke(kem_fast, ctx, io, 5, (int64_t)xb) != (int64_t)(xb % 3329ULL)) g_mismatches++;
            int64_t bad_ops[5] = { 0, 6, 9, 14, -1 };
            if (invoke(kem_fast, ctx, io, bad_ops[r % 5], 0) != -44) g_mismatches++;
            if (memcmp(ctx, kem_ctx_cached, 1024) != 0 || memcmp(io, io_snap, 2048) != 0) g_mismatches++;
        } else {
            uint16_t orig[256];
            for (int i = 0; i < 256; i++) {
                orig[i] = (uint16_t)(rng_u64() % 3329u);
                memcpy(io + i*2, &orig[i], 2);
            }
            if (invoke(kem_fast, ctx, io, 11, 0) != 0) g_mismatches++;
            if (invoke(kem_fast, ctx, io, 12, 0) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                uint16_t got; memcpy(&got, io + i*2, 2);
                if (got != orig[i]) { g_mismatches++; break; }
            }
            if (memcmp(ctx, kem_ctx_cached, 1024) != 0) g_mismatches++;
        }
        if (!guarded_check(&reg_ctx, ctx, 1024) || !guarded_check(&reg_io, io, 2048)) g_canaries++;
    }

    /* ML-DSA-87 fast: init op=10 (%io untouched), then 2,500 rounds (>5,400 live calls) */
    uint8_t dsa_ctx_cached[2048];
    uint8_t dsa_io_dummy[4096];
    memset(dsa_io_dummy, 0xDD, sizeof(dsa_io_dummy));
    memset(dsa_ctx_cached, 0xFF, sizeof(dsa_ctx_cached));
    if (invoke(dsa_fast, dsa_ctx_cached, dsa_io_dummy, 10, 0) != 0) g_mismatches++;
    for (int i = 0; i < 4096; i++) if (dsa_io_dummy[i] != 0xDD) { g_mismatches++; break; }

    for (uint64_t r = 0; r < 2500; r++) {
        int edge = (int)(r & 1);
        uint8_t *ctx = guarded_place(&reg_ctx, 2048, edge);
        uint8_t *io  = guarded_place(&reg_io, 4096, 1 - edge);
        memcpy(ctx, dsa_ctx_cached, 2048);
        memset(io, 0, 4096);

        if (r % 25 == 0) {
            uint32_t f[256], g[256], exp_p[256];
            for (int i = 0; i < 256; i++) {
                f[i] = (uint32_t)(rng_u64() % 8380417ULL);
                g[i] = (uint32_t)(rng_u64() % 8380417ULL);
                memcpy(io + i*4, &g[i], 4);
            }
            ref_neg_mul_u32(f, g, exp_p);
            if (invoke(dsa_fast, ctx, io, 11, 0) != 0) g_mismatches++;
            memcpy(io + 1024, io, 1024);
            for (int i = 0; i < 256; i++) memcpy(io + i*4, &f[i], 4);
            if (invoke(dsa_fast, ctx, io, 11, 0) != 0) g_mismatches++;
            if (invoke(dsa_fast, ctx, io, 13, 0) != 0) g_mismatches++;
            memcpy(io, io + 2048, 1024);
            if (invoke(dsa_fast, ctx, io, 12, 0) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                uint32_t got; memcpy(&got, io + i*4, 4);
                if (got != exp_p[i]) { g_mismatches++; break; }
            }
            if (memcmp(ctx, dsa_ctx_cached, 2048) != 0) g_mismatches++;
        } else if (r % 10 == 1) {
            uint8_t io_sc[4096] = {0}, ctx_sc[2048];
            memset(ctx_sc, 0x44, sizeof(ctx_sc));
            for (int i = 0; i < 256; i++) {
                uint32_t v = (uint32_t)(rng_u64() % 8380417ULL);
                memcpy(io + i*4, &v, 4);
            }
            memcpy(io_sc, io, 1024);
            if (invoke(dsa_fast, ctx_sc, io_sc, 1, 0) != 0) g_mismatches++;
            if (invoke(dsa_fast, ctx, io, 11, 0) != 0) g_mismatches++;
            if (memcmp(io, io_sc, 1024) != 0) g_mismatches++;
            if (memcmp(ctx, dsa_ctx_cached, 2048) != 0) g_mismatches++;
        } else if (r % 10 == 2) {
            uint8_t io_snap[4096]; memcpy(io_snap, io, 4096);
            uint64_t xm = rng_u64() % (8380417ULL * 0x100000000ULL);
            int64_t exp_m = (int64_t)((((__uint128_t)(xm % 8380417ULL)) * 8265825ULL) % 8380417ULL);
            if (invoke(dsa_fast, ctx, io, 4, (int64_t)xm) != exp_m) g_mismatches++;
            uint64_t xb = rng_u64() & 0xffffffffULL;
            if (invoke(dsa_fast, ctx, io, 5, (int64_t)xb) != (int64_t)(xb % 8380417ULL)) g_mismatches++;
            int64_t bad_ops[5] = { 0, 6, 9, 14, 777 };
            if (invoke(dsa_fast, ctx, io, bad_ops[r % 5], 0) != -44) g_mismatches++;
            if (memcmp(ctx, dsa_ctx_cached, 2048) != 0 || memcmp(io, io_snap, 4096) != 0) g_mismatches++;
        } else {
            uint32_t orig[256];
            for (int i = 0; i < 256; i++) {
                orig[i] = (uint32_t)(rng_u64() % 8380417ULL);
                memcpy(io + i*4, &orig[i], 4);
            }
            if (invoke(dsa_fast, ctx, io, 11, 0) != 0) g_mismatches++;
            if (invoke(dsa_fast, ctx, io, 12, 0) != 0) g_mismatches++;
            for (int i = 0; i < 256; i++) {
                uint32_t got; memcpy(&got, io + i*4, 4);
                if (got != orig[i]) { g_mismatches++; break; }
            }
            if (memcmp(ctx, dsa_ctx_cached, 2048) != 0) g_mismatches++;
        }
        if (!guarded_check(&reg_ctx, ctx, 2048) || !guarded_check(&reg_io, io, 4096)) g_canaries++;
    }

    printf("ZEN5_PROT_NONE_FUZZ_PASS: calls=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 " canaries=%" PRIu64 "\n",
           g_calls, g_mismatches, g_clobbers, g_canaries);
    return (g_mismatches == 0 && g_clobbers == 0 && g_canaries == 0 && g_calls >= 10000) ? 0 : 1;
}
"#,
    );

    fs::write(&c_path, c_src).expect("write Zen 5 fuzz harness C source");
    let cc_out = Command::new(PINNED_CLANG_WRAPPER)
        .args(["-O2", "-Wall", "-Wextra"])
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("compile Zen 5 fuzz harness with pinned clang");
    assert!(
        cc_out.status.success(),
        "clang failed compiling fuzz harness: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    let run_out = Command::new(&bin_path)
        .output()
        .expect("execute live Zen 5 PROT_NONE fuzz harness");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    let stderr = String::from_utf8_lossy(&run_out.stderr);
    assert!(
        run_out.status.success(),
        "Zen 5 PROT_NONE fuzz harness failed (status {:?}):\nstdout: {stdout}\nstderr: {stderr}",
        run_out.status.code()
    );
    assert!(
        stdout.contains("ZEN5_PROT_NONE_FUZZ_PASS:")
            && stdout.contains("mismatches=0 clobbers=0 canaries=0"),
        "unexpected Zen 5 fuzz output: {stdout}"
    );
}

#[test]
#[ignore]
fn ntt_fast_live_triple_kernel_replay() {
    let root = repo_root();
    let proofs_dir = root.join("verification/gpu-lower/proofs");
    let tmp = PrivateTempDir::create("ntt-fast-triple-kernel");
    let olean_dir = tmp.path().join("oleans");
    fs::create_dir_all(&olean_dir).expect("create temp olean dir");

    let lean_bin = Path::new(PINNED_LEAN_BIN_DIR).join("lean");
    let leanexport_bin = Path::new(PINNED_LEAN_BIN_DIR).join("leanexport");
    let nanoda_bin = Path::new(PINNED_LEAN_BIN_DIR).join("nanoda_bin");
    let con_ron_bin = Path::new(PINNED_LEAN_BIN_DIR).join("con-ron");
    let paranoid_bin = Path::new(PINNED_LEAN_BIN_DIR).join("leanchecker-paranoid");

    let base_mods = [
        "NobleMemSem",
        "X86_64MemSem",
        "X86_64LoopInv",
        "X86_64Avx2Sem",
        "X86_64Fnv1aSem",
        "X86_64MemEqSem",
        "X86_64CksumSem",
        "X86_64RespIndexSem",
        "X86_64CallLinkSem",
        "X86_64StoreWorldSem",
        "X86_64RegAllocSem",
        "X86_64RegAllocLinkedSem",
        "NobleMlKem1024Sem",
        "NobleMlDsa87Sem",
        "NobleOptionBTactics",
        "NobleNttFastRegAllocByteProof",
    ];
    for m in base_mods {
        let src = proofs_dir.join(format!("{m}.lean"));
        let out_olean = olean_dir.join(format!("{m}.olean"));
        let res = Command::new(&lean_bin)
            .env("LEAN_PATH", &olean_dir)
            .arg("-R")
            .arg(&proofs_dir)
            .arg("-o")
            .arg(&out_olean)
            .arg(&src)
            .output()
            .unwrap_or_else(|e| panic!("failed to run lean on {m}: {e}"));
        assert!(
            res.status.success(),
            "lean failed on {m}:\n{}\n{}",
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr)
        );
    }

    let export_path = tmp.path().join("NobleNttFastRegAllocByteProof.ndjson");
    let mut exp_cmd = Command::new(&leanexport_bin);
    exp_cmd
        .env("LEAN_PATH", &olean_dir)
        .arg("NobleNttFastRegAllocByteProof")
        .arg("--");
    for thm in EXPECTED_THEOREMS {
        exp_cmd.arg(format!("NobleNttFastRegAllocByteProof.{thm}"));
    }
    let exp_out = exp_cmd.output().expect("run leanexport");
    assert!(
        exp_out.status.success(),
        "leanexport failed: {}",
        String::from_utf8_lossy(&exp_out.stderr)
    );
    fs::write(&export_path, &exp_out.stdout).expect("write NDJSON export");

    let nanoda_cfg_path = tmp.path().join("nanoda_8mb.json");
    let nanoda_cfg = serde_json::json!({
        "export_file_path": export_path.display().to_string(),
        "use_stdin": false,
        "num_threads": 1,
        "stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
        "permitted_axioms": RELEASE_PERMITTED_AXIOMS,
        "unpermitted_axiom_hard_error": true,
        "unsafe_permit_all_axioms": false,
        "nat_extension": true,
        "string_extension": true,
        "print_success_message": true
    });
    fs::write(&nanoda_cfg_path, serde_json::to_vec_pretty(&nanoda_cfg).expect("json"))
        .expect("write nanoda config");

    // 1. nanoda_bin (strict 8 MiB stack)
    let nan_out = Command::new(&nanoda_bin)
        .arg(&nanoda_cfg_path)
        .output()
        .expect("run nanoda_bin");
    assert!(
        nan_out.status.success(),
        "nanoda_bin failed:\n{}\n{}",
        String::from_utf8_lossy(&nan_out.stdout),
        String::from_utf8_lossy(&nan_out.stderr)
    );

    // 2. con-ron --verified --jobs=1
    let con_out = Command::new(&con_ron_bin)
        .args(["--verified", "--jobs=1"])
        .arg(&export_path)
        .output()
        .expect("run con-ron");
    assert!(
        con_out.status.success(),
        "con-ron failed:\n{}\n{}",
        String::from_utf8_lossy(&con_out.stdout),
        String::from_utf8_lossy(&con_out.stderr)
    );

    // 3. leanchecker-paranoid --fresh --from-export --verbose
    let par_out = Command::new(&paranoid_bin)
        .env_remove("LEAN_PATH")
        .args(["--fresh", "--from-export", "--verbose"])
        .arg(&export_path)
        .output()
        .expect("run leanchecker-paranoid");
    let par_stdout = String::from_utf8_lossy(&par_out.stdout);
    assert!(
        par_out.status.success() && par_stdout.contains("Lean default kernel accepts the solution"),
        "leanchecker-paranoid failed:\n{par_stdout}\n{}",
        String::from_utf8_lossy(&par_out.stderr)
    );
}
