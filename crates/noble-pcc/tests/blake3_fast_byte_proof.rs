#![forbid(unsafe_code)]
//! Wave 18 Track 3 — Pinned Byte-Proof, Option B Syntactic Pre-Flight, Triple-Kernel
//! Toolchain Pinning, Live AMD Zen 5 `PROT_NONE` Fuzzing (`>= 5,000` calls), Direct
//! Rust `blake3` Crate Differential Parity, and Pinned CPU 2 Zen 5 Benchmark vs
//! `clang 21.1.8 -O3 -march=native` for
//! `verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean`
//! (`noble_blake3_compress`: 427 B `v2` AVX2+AVX-512VL EVEX, 473 B `v1` pure AVX2, 8 B static stack).

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::release::option_b_sandbox::preflight_check_option_b_lean_source;
use noble_pcc::release::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES};

const BLAKE3_FAST_CODE_LEN: usize = 427;
const BLAKE3_V1_CODE_LEN: usize = 473;
const BLAKE3_STATIC_STACK_BYTES: u64 = 8;

const BLAKE3_FAST_BLAKE3_HEX: &str =
    "28c92012e3ec3ded5f9c56830cebe17ad6f28e44add1136b66d1f52905f11084";
const BLAKE3_V1_BLAKE3_HEX: &str =
    "a8407ac958afe6b58361afa3cfebedab8724eb19aba6beef7e1b59535aaa9851";

/// Verbatim 427-byte position-independent x86-64+AVX2+AVX-512VL machine code proved in
/// `verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean` (`blake3CompressFastChunks`).
const BLAKE3_FAST_MACHINE_BYTES: [u8; BLAKE3_FAST_CODE_LEN] = [
    0x48, 0x83, 0xfa, 0x01, 0x74, 0x0a, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x85, 0x93, 0x01, 0x00, 0x00,
    0xc5, 0x7a, 0x6f, 0x07, 0xc5, 0x7a, 0x6f, 0x4f, 0x10, 0xc5, 0x79, 0x7f, 0xc0, 0xc5, 0x79, 0x7f,
    0xc9, 0x48, 0xb8, 0x67, 0xe6, 0x09, 0x6a, 0x85, 0xae, 0x67, 0xbb, 0xc4, 0xe1, 0xf9, 0x6e, 0xd0,
    0x48, 0xb8, 0x72, 0xf3, 0x6e, 0x3c, 0x3a, 0xf5, 0x4f, 0xa5, 0xc4, 0x61, 0xf9, 0x6e, 0xd0, 0xc4,
    0xc1, 0x69, 0x6c, 0xd2, 0xc5, 0xfa, 0x6f, 0x5f, 0x20, 0xc5, 0x7a, 0x6f, 0x16, 0xc5, 0x7a, 0x6f,
    0x5e, 0x10, 0xc5, 0x7a, 0x6f, 0x66, 0x20, 0xc5, 0x7a, 0x6f, 0x6e, 0x30, 0xc4, 0xc1, 0x28, 0xc6,
    0xe3, 0x88, 0xc4, 0xc1, 0x28, 0xc6, 0xeb, 0xdd, 0xc4, 0xc1, 0x18, 0xc6, 0xf5, 0x88, 0xc4, 0xc1,
    0x18, 0xc6, 0xfd, 0xdd, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc5, 0xf9, 0xfe, 0xc4, 0xc5, 0xf9, 0xfe,
    0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x10, 0xc5, 0xe9, 0xfe, 0xd3,
    0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xf9, 0xfe, 0xc5, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x0c, 0xc5,
    0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x08, 0xc5, 0xf9,
    0x70, 0xc0, 0x93, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf9, 0x70, 0xdb, 0x4e, 0xc5, 0xf1, 0xef, 0xca,
    0xc5, 0xf9, 0x70, 0xd2, 0x39, 0xc5, 0x58, 0xc6, 0xd5, 0xd9, 0xc5, 0x58, 0xc6, 0xe5, 0x83, 0xc5,
    0x79, 0x70, 0xee, 0x93, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x07, 0xc5, 0x91, 0xfe, 0xc0, 0xc5,
    0x79, 0x70, 0xf7, 0x93, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08,
    0x72, 0xc3, 0x10, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0x48, 0xc6, 0xdf, 0x69, 0xc4, 0xc1, 0x79, 0x70,
    0xe2, 0x78, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0x89, 0xfe, 0xc0, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1,
    0x0c, 0xc4, 0x41, 0x18, 0xc6, 0xd3, 0x84, 0xc4, 0x41, 0x18, 0xc6, 0xe3, 0xde, 0xc5, 0xf9, 0xfe,
    0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x08, 0xc4, 0xc1, 0x79, 0x70,
    0xea, 0xd8, 0xc5, 0xf9, 0x70, 0xc0, 0x39, 0xc5, 0x18, 0xc6, 0xd7, 0xc8, 0xc5, 0x98, 0xc6, 0xfe,
    0x37, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf9, 0x70, 0xdb, 0x4e, 0xc5, 0x79, 0x7f, 0xd6, 0xc5, 0xf1,
    0xef, 0xca, 0xc5, 0xf9, 0x70, 0xd2, 0x93, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x07, 0x83, 0xe8,
    0x01, 0x0f, 0x85, 0x12, 0xff, 0xff, 0xff, 0xc5, 0xf9, 0xef, 0xc2, 0xc5, 0xf1, 0xef, 0xcb, 0xc5,
    0xfa, 0x7f, 0x46, 0x40, 0xc5, 0xfa, 0x7f, 0x4e, 0x50, 0x48, 0x83, 0xfa, 0x01, 0x75, 0x1b, 0xc5,
    0xb9, 0xef, 0xd2, 0xc5, 0xb1, 0xef, 0xdb, 0xc5, 0xfa, 0x7f, 0x56, 0x60, 0xc5, 0xfa, 0x7f, 0x5e,
    0x70, 0xc5, 0xf8, 0x77, 0xb8, 0x40, 0x00, 0x00, 0x00, 0xc3, 0xc5, 0xf8, 0x77, 0xb8, 0x20, 0x00,
    0x00, 0x00, 0xc3, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3,
];

/// Verbatim 473-byte position-independent x86-64+AVX2 baseline machine code proved in
/// `verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean` (`blake3CompressV1Chunks`).
const BLAKE3_V1_MACHINE_BYTES: [u8; BLAKE3_V1_CODE_LEN] = [
    0x48, 0x83, 0xfa, 0x01, 0x74, 0x0a, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x85, 0xc1, 0x01, 0x00, 0x00,
    0xc5, 0x7a, 0x6f, 0x07, 0xc5, 0x7a, 0x6f, 0x4f, 0x10, 0xc5, 0x79, 0x7f, 0xc0, 0xc5, 0x79, 0x7f,
    0xc9, 0x48, 0xb8, 0x67, 0xe6, 0x09, 0x6a, 0x85, 0xae, 0x67, 0xbb, 0xc4, 0xe1, 0xf9, 0x6e, 0xd0,
    0x48, 0xb8, 0x72, 0xf3, 0x6e, 0x3c, 0x3a, 0xf5, 0x4f, 0xa5, 0xc4, 0x61, 0xf9, 0x6e, 0xd0, 0xc4,
    0xc1, 0x69, 0x6c, 0xd2, 0xc5, 0xfa, 0x6f, 0x5f, 0x20, 0xc5, 0x7a, 0x6f, 0x16, 0xc5, 0x7a, 0x6f,
    0x5e, 0x10, 0xc5, 0x7a, 0x6f, 0x66, 0x20, 0xc5, 0x7a, 0x6f, 0x6e, 0x30, 0xc4, 0xc1, 0x28, 0xc6,
    0xe3, 0x88, 0xc4, 0xc1, 0x28, 0xc6, 0xeb, 0xdd, 0xc4, 0xc1, 0x18, 0xc6, 0xf5, 0x88, 0xc4, 0xc1,
    0x18, 0xc6, 0xfd, 0xdd, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe,
    0xc4, 0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x10, 0xc5, 0xe1, 0x72, 0xf3, 0x10, 0xc5,
    0xa9, 0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x0c,
    0xc5, 0xf1, 0x72, 0xf1, 0x14, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe,
    0xc5, 0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x08, 0xc5, 0xe1, 0x72, 0xf3, 0x18, 0xc5,
    0xa9, 0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x07,
    0xc5, 0xf1, 0x72, 0xf1, 0x19, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0x70, 0xc9, 0x39, 0xc5, 0xf9,
    0x70, 0xd2, 0x4e, 0xc5, 0xf9, 0x70, 0xdb, 0x93, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe, 0xc6,
    0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x10, 0xc5, 0xe1, 0x72, 0xf3, 0x10, 0xc5, 0xa9,
    0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x0c, 0xc5,
    0xf1, 0x72, 0xf1, 0x14, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe, 0xc7,
    0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x08, 0xc5, 0xe1, 0x72, 0xf3, 0x18, 0xc5, 0xa9,
    0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x07, 0xc5,
    0xf1, 0x72, 0xf1, 0x19, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0x70, 0xc9, 0x93, 0xc5, 0xf9, 0x70,
    0xd2, 0x4e, 0xc5, 0xf9, 0x70, 0xdb, 0x39, 0xc5, 0x58, 0xc6, 0xd5, 0xd9, 0xc5, 0x48, 0xc6, 0xdf,
    0x69, 0xc5, 0x58, 0xc6, 0xe5, 0x83, 0xc4, 0xc1, 0x79, 0x70, 0xe2, 0x78, 0xc4, 0x41, 0x18, 0xc6,
    0xd3, 0x84, 0xc4, 0x41, 0x18, 0xc6, 0xe3, 0xde, 0xc4, 0xc1, 0x79, 0x70, 0xea, 0xd8, 0xc5, 0x18,
    0xc6, 0xd7, 0xc8, 0xc5, 0x98, 0xc6, 0xfe, 0x37, 0xc5, 0x79, 0x7f, 0xd6, 0x83, 0xe8, 0x01, 0x0f,
    0x85, 0xe4, 0xfe, 0xff, 0xff, 0xc5, 0xf9, 0xef, 0xc2, 0xc5, 0xf1, 0xef, 0xcb, 0xc5, 0xfa, 0x7f,
    0x46, 0x40, 0xc5, 0xfa, 0x7f, 0x4e, 0x50, 0x48, 0x83, 0xfa, 0x01, 0x75, 0x1b, 0xc5, 0xb9, 0xef,
    0xd2, 0xc5, 0xb1, 0xef, 0xdb, 0xc5, 0xfa, 0x7f, 0x56, 0x60, 0xc5, 0xfa, 0x7f, 0x5e, 0x70, 0xc5,
    0xf8, 0x77, 0xb8, 0x40, 0x00, 0x00, 0x00, 0xc3, 0xc5, 0xf8, 0x77, 0xb8, 0x20, 0x00, 0x00, 0x00,
    0xc3, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3,
];

const REQUIRED_THEOREMS: [&str; 21] = [
    "theorem blake3_kat_empty_vector",
    "theorem blake3_kat_64b_vector",
    "theorem blake3_kat_multichunk_vector",
    "theorem blake3CompressFastBytes_length",
    "theorem blake3CompressFast_static_stack_bound",
    "theorem blake3CompressV1Bytes_length",
    "theorem blake3CompressV1_static_stack_bound",
    "theorem blake3CompressFastBytes_decodes_all_427_bytes",
    "theorem blake3CompressFastBytes_decoded_inst_count",
    "theorem blake3CompressV1Bytes_decodes_all_473_bytes",
    "theorem blake3CompressV1Bytes_decoded_inst_count",
    "theorem blake3CompressFastBytes_tamper_evex_fails_closed",
    "theorem blake3CompressFastBytes_tamper_vex_lbit_fails_closed",
    "theorem blake3CompressFastBytes_tamper_rot_diverges_from_spec",
    "theorem blake3CompressFast_op1_refines_spec",
    "theorem blake3CompressFast_op2_refines_spec",
    "theorem blake3CompressFast_invalid_op_fails_closed",
    "theorem blake3CompressV1_op1_refines_spec",
    "theorem blake3CompressFast_cross_refines_v1",
    "theorem blake3CompressFast_empty_kat",
    "theorem blake3CompressFast_64b_kat",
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

fn extract_lean_chunks(lean_src: &str, def_name: &str) -> Result<Vec<u8>, String> {
    let header = format!("def {def_name} : List (List UInt8) :=");
    let start_idx = lean_src
        .find(&header)
        .ok_or_else(|| format!("missing `{header}`"))?;
    let after_header = &lean_src[start_idx + header.len()..];
    let outer_open = after_header
        .find('[')
        .ok_or_else(|| format!("missing outer `[` for `{def_name}`"))?;
    let body = &after_header[outer_open + 1..];

    let mut depth: usize = 1;
    let mut end_offset: Option<usize> = None;
    for (idx, ch) in body.char_indices() {
        match ch {
            '[' => depth += 1,
            ']' => {
                depth -= 1;
                if depth == 0 {
                    end_offset = Some(idx);
                    break;
                }
            }
            _ => {}
        }
    }
    let inner = match end_offset {
        Some(end) => &body[..end],
        None => return Err(format!("unclosed `[` in `{def_name}`")),
    };

    let mut out = Vec::new();
    for raw_tok in inner.split(|c: char| c == ',' || c == '[' || c == ']' || c.is_whitespace()) {
        if raw_tok.is_empty() {
            continue;
        }
        let hex_part = raw_tok
            .strip_prefix("0x")
            .ok_or_else(|| format!("invalid non-hex token `{raw_tok}` in `{def_name}`"))?;
        if hex_part.is_empty() || hex_part.len() > 2 {
            return Err(format!("invalid hex width `{raw_tok}` in `{def_name}`"));
        }
        let byte = u8::from_str_radix(hex_part, 16)
            .map_err(|e| format!("invalid hex byte `{raw_tok}` in `{def_name}`: {e}"))?;
        out.push(byte);
    }
    Ok(out)
}

fn extract_lean_static_stack_bound(lean_src: &str, prog_name: &str) -> Result<u64, String> {
    let needle = format!("swStaticStackBound {prog_name} [] = ");
    let idx = lean_src
        .find(&needle)
        .ok_or_else(|| format!("missing `{needle}`"))?;
    let rest = &lean_src[idx + needle.len()..];
    let rfl_idx = rest
        .find(":= rfl")
        .ok_or_else(|| format!("missing `:= rfl` after `{needle}`"))?;
    let num_str = rest[..rfl_idx].trim();
    num_str
        .parse::<u64>()
        .map_err(|e| format!("invalid stack bound `{num_str}`: {e}"))
}

fn find_c_compiler() -> PathBuf {
    let candidates = [
        "clang",
        "/run/current-system/sw/bin/clang",
        "/run/current-system/sw/bin/cc",
        "/usr/bin/clang",
        "/usr/bin/cc",
    ];
    for c in candidates {
        let p = Path::new(c);
        if p.is_file() {
            return p.to_path_buf();
        }
    }
    PathBuf::from("cc")
}

#[test]
fn blake3_fast_lean_source_and_extracted_bytes_pinned() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path)
        .expect("read verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean");

    // 1. Option B syntactic pre-flight gate must pass deterministically (0 sorry/admit/bv_decide/IO).
    let pf1 = preflight_check_option_b_lean_source(&lean_src)
        .expect("NobleBlake3FastByteProof.lean MUST pass Option B preflight gate");
    let pf2 = preflight_check_option_b_lean_source(&lean_src)
        .expect("second preflight pass MUST succeed");
    assert_eq!(pf1, pf2, "PreflightReport must be deterministic");
    assert_eq!(pf1.checked_bytes(), lean_src.len());

    // 2. Exact 427-byte v2 (EVEX) & 473-byte v1 (AVX2) extraction + BLAKE3 digest pinning.
    let fast_bytes = extract_lean_chunks(&lean_src, "blake3CompressFastChunks")
        .expect("extract blake3CompressFastChunks from Lean proof");
    assert_eq!(fast_bytes.len(), BLAKE3_FAST_CODE_LEN);
    assert_eq!(fast_bytes.as_slice(), &BLAKE3_FAST_MACHINE_BYTES);
    assert_eq!(
        blake3::hash(&fast_bytes).to_hex().as_str(),
        BLAKE3_FAST_BLAKE3_HEX
    );

    let v1_bytes = extract_lean_chunks(&lean_src, "blake3CompressV1Chunks")
        .expect("extract blake3CompressV1Chunks from Lean proof");
    assert_eq!(v1_bytes.len(), BLAKE3_V1_CODE_LEN);
    assert_eq!(v1_bytes.as_slice(), &BLAKE3_V1_MACHINE_BYTES);
    assert_eq!(
        blake3::hash(&v1_bytes).to_hex().as_str(),
        BLAKE3_V1_BLAKE3_HEX
    );

    // 3. Exact 8 B static stack bounds (`build-so.mjs` compatible).
    assert_eq!(
        extract_lean_static_stack_bound(&lean_src, "blake3CompressFastProg").unwrap(),
        BLAKE3_STATIC_STACK_BYTES
    );
    assert_eq!(
        extract_lean_static_stack_bound(&lean_src, "blake3CompressV1Prog").unwrap(),
        BLAKE3_STATIC_STACK_BYTES
    );

    // 4. Required public theorems present in canonical Lean proof module.
    for thm in REQUIRED_THEOREMS {
        assert!(
            lean_src.contains(thm),
            "NobleBlake3FastByteProof.lean missing required theorem `{thm}`"
        );
    }

    // 5. Canonical `.nssa` waist file exists and parses cleanly.
    let nssa_path = root.join("kernels/crypto/blake3_compress.nssa");
    let nssa_src = fs::read_to_string(&nssa_path).expect("read kernels/crypto/blake3_compress.nssa");
    assert!(nssa_src.contains("fn noble_blake3_compress("));

    // 6. Pinned triple-kernel toolchain verification.
    let toolchain = PinnedToolchain::verify(&noble_os_port::StdHostIoPort::new(), DEFAULT_LEAN_BIN, &LeanTrustOptions::default())
        .expect("verify SHA-256-pinned Lean 4.35 triple-kernel toolchain");
    assert_eq!(toolchain.nanoda_stack_bytes(), RELEASE_NANODA_STACK_BYTES);
    assert!(std::path::Path::new(toolchain.nanoda_bin()).is_file());
    assert!(std::path::Path::new(toolchain.con_ron_bin()).is_file());
    assert!(std::path::Path::new(toolchain.leanchecker_paranoid_bin()).is_file());

    // 7. Fail-closed 1-bit tamper control on BLAKE3 digest pin.
    let mut tampered = fast_bytes.clone();
    tampered[0x08b] ^= 0x01;
    assert_ne!(
        blake3::hash(&tampered).to_hex().as_str(),
        BLAKE3_FAST_BLAKE3_HEX
    );
}

#[test]
fn blake3_fast_live_zen5_prot_none_fuzz_rust_crate_parity_and_clang_bench() {
    let root = repo_root();
    let lean_path = root.join("verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path).expect("read Lean proof module");
    let fast_bytes = extract_lean_chunks(&lean_src, "blake3CompressFastChunks")
        .expect("extract blake3CompressFastChunks");
    let v1_bytes = extract_lean_chunks(&lean_src, "blake3CompressV1Chunks")
        .expect("extract blake3CompressV1Chunks");
    assert_eq!(fast_bytes.len(), BLAKE3_FAST_CODE_LEN);
    assert_eq!(v1_bytes.len(), BLAKE3_V1_CODE_LEN);

    // Pre-generate 65 official single-block vectors (lengths 0..=64) using the Rust `blake3` crate
    // so live Zen 5 silicon execution is verified directly against `blake3::hash`!
    let mut rust_crate_vectors_c = String::from(
        "static const uint8_t RUST_BLAKE3_SINGLE_BLOCK_HASHES[65][32] = {\n",
    );
    for len in 0..=64usize {
        let input: Vec<u8> = (0..len).map(|i| ((i * 73 + 19) & 0xff) as u8).collect();
        let hash = blake3::hash(&input);
        rust_crate_vectors_c.push_str("  {");
        for (j, b) in hash.as_bytes().iter().enumerate() {
            if j > 0 {
                rust_crate_vectors_c.push(',');
            }
            rust_crate_vectors_c.push_str(&format!("0x{b:02x}"));
        }
        rust_crate_vectors_c.push_str("},\n");
    }
    rust_crate_vectors_c.push_str("};\n");

    // Also cross-check official empty & 64-byte sequential (0..64) hashes via Rust `blake3` crate!
    let empty_hash = blake3::hash(&[]);
    assert_eq!(
        empty_hash.to_hex().as_str(),
        "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
    );
    let seq64: Vec<u8> = (0u8..64u8).collect();
    let seq64_hash = blake3::hash(&seq64);
    assert_eq!(
        seq64_hash.to_hex().as_str(),
        "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98"
    );

    let tmp = PrivateTempDir::create("blake3-fast-fuzz");

    let emit_asm_fn = |asm: &mut String, sym: &str, bytes: &[u8]| {
        asm.push_str(&format!(
            ".p2align 6\n.globl {sym}\n.type {sym}, @function\n{sym}:\n"
        ));
        for chunk in bytes.chunks(16) {
            asm.push_str("  .byte ");
            for (i, b) in chunk.iter().enumerate() {
                if i > 0 {
                    asm.push_str(", ");
                }
                asm.push_str(&format!("0x{b:02x}"));
            }
            asm.push('\n');
        }
        asm.push_str(&format!(".size {sym}, .-{sym}\n"));
    };

    let mut asm = String::from(".text\n");
    emit_asm_fn(&mut asm, "noble_blake3_fast_proved", &fast_bytes);
    emit_asm_fn(&mut asm, "noble_blake3_v1_proved", &v1_bytes);
    let mut tampered = fast_bytes.clone();
    tampered[0x08b] ^= 0x01; // vprord $16 -> $17
    emit_asm_fn(&mut asm, "noble_blake3_fast_tampered", &tampered);
    asm.push_str(".section .note.GNU-stack,\"\",@progbits\n");

    let asm_path = tmp.path().join("proved_blake3.S");
    fs::write(&asm_path, &asm).expect("write proved_blake3.S");

    let harness_c = format!(
        r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef int64_t (*fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t noble_blake3_fast_proved(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t noble_blake3_v1_proved(uint8_t *, uint8_t *, int64_t, int64_t);
extern int64_t noble_blake3_fast_tampered(uint8_t *, uint8_t *, int64_t, int64_t);

extern int64_t call_kernel_checked(
    fn_t fn, uint8_t *a0, uint8_t *a1, int64_t a2, int64_t a3, uint64_t *clobber_mask);

__asm__(
    ".text\n"
    ".globl call_kernel_checked\n"
    ".type call_kernel_checked, @function\n"
    "call_kernel_checked:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %r9\n"
    "  movq %rdi, %r10\n"
    "  movq %rsi, %r12\n"
    "  movq %rdx, %r13\n"
    "  movq %rcx, %r14\n"
    "  movq %r8,  %r15\n"
    "  subq $8192, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    "  movq %r12, %rdi\n"
    "  movq %r13, %rsi\n"
    "  movq %r14, %rdx\n"
    "  movq %r15, %rcx\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%r10\n"
    "  xorl %r11d, %r11d\n"
    "  movabsq $0x1111222233334444, %r10\n"
    "  cmpq %r10, %rbx\n"
    "  je 1f\n"
    "  orl $1, %r11d\n"
    "1:\n"
    "  movabsq $0x5555666677778888, %r10\n"
    "  cmpq %r10, %rbp\n"
    "  je 2f\n"
    "  orl $2, %r11d\n"
    "2:\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r10\n"
    "  cmpq %r10, %r12\n"
    "  je 3f\n"
    "  orl $4, %r11d\n"
    "3:\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r10\n"
    "  cmpq %r10, %r13\n"
    "  je 4f\n"
    "  orl $8, %r11d\n"
    "4:\n"
    "  movabsq $0x456789ABCDEF0123, %r10\n"
    "  cmpq %r10, %r14\n"
    "  je 5f\n"
    "  orl $16, %r11d\n"
    "5:\n"
    "  movabsq $0xFEDCBA9876543210, %r10\n"
    "  cmpq %r10, %r15\n"
    "  je 6f\n"
    "  orl $32, %r11d\n"
    "6:\n"
    "  popq %r9\n"
    "  movq %r11, (%r9)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  ret\n"
    ".size call_kernel_checked, .-call_kernel_checked\n"
);

static inline uint32_t rotr32(uint32_t x, uint32_t n) {{ return (x >> n) | (x << (32 - n)); }}
static inline void g_fn(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {{
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7);
}}
static const uint8_t MSG_PERM[16] = {{2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8}};

__attribute__((noinline))
static int64_t ref_clang_blake3_compress(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len) {{
    (void)len;
    if (op != 1 && op != 2) return -44;
    uint32_t cv[8], m[16], s[16];
    memcpy(cv, ctx, 32);
    uint32_t t0, t1, blen, flags;
    memcpy(&t0, ctx + 32, 4); memcpy(&t1, ctx + 36, 4);
    memcpy(&blen, ctx + 40, 4); memcpy(&flags, ctx + 44, 4);
    memcpy(m, io, 64);
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8] = 0x6A09E667u; s[9] = 0xBB67AE85u; s[10] = 0x3C6EF372u; s[11] = 0xA54FF53Au;
    s[12] = t0; s[13] = t1; s[14] = blen; s[15] = flags;
    for (int r = 0; r < 7; r++) {{
        g_fn(s, 0, 4,  8, 12, m[0],  m[1]);
        g_fn(s, 1, 5,  9, 13, m[2],  m[3]);
        g_fn(s, 2, 6, 10, 14, m[4],  m[5]);
        g_fn(s, 3, 7, 11, 15, m[6],  m[7]);
        g_fn(s, 0, 5, 10, 15, m[8],  m[9]);
        g_fn(s, 1, 6, 11, 12, m[10], m[11]);
        g_fn(s, 2, 7,  8, 13, m[12], m[13]);
        g_fn(s, 3, 4,  9, 14, m[14], m[15]);
        if (r < 6) {{
            uint32_t p[16];
            for (int i = 0; i < 16; i++) p[i] = m[MSG_PERM[i]];
            memcpy(m, p, 64);
        }}
    }}
    for (int i = 0; i < 8; i++) {{ s[i] ^= s[i + 8]; s[i + 8] ^= cv[i]; }}
    if (op == 1) {{ memcpy(io + 64, s, 64); return 64; }}
    else {{ memcpy(io + 64, s, 32); return 32; }}
}}

{rust_crate_vectors_c}

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;
static uint64_t rng_u64(void) {{
    uint64_t z = (g_rng += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}}
static void rng_fill(uint8_t *p, size_t n) {{
    for (size_t i = 0; i < n; i++) p[i] = (uint8_t)(rng_u64() & 0xFFu);
}}

typedef struct {{ uint8_t *base; size_t page; size_t usable; }} Guarded;
static Guarded g_alloc(size_t usable) {{
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    size_t pages = (usable + page - 1) / page;
    size_t total = (pages + 2) * page;
    uint8_t *b = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (b == MAP_FAILED) abort();
    if (mprotect(b, page, PROT_NONE) != 0) abort();
    if (mprotect(b + (pages + 1) * page, page, PROT_NONE) != 0) abort();
    Guarded g = {{ b + page, page, pages * page }};
    return g;
}}
static uint8_t *g_place(Guarded *g, size_t sz, int upper) {{
    memset(g->base, 0xCC, g->usable);
    return upper ? (g->base + g->usable - sz) : g->base;
}}
static int g_check(Guarded *g, uint8_t *ptr, size_t sz) {{
    size_t off = (size_t)(ptr - g->base);
    for (size_t i = 0; i < off; i++) if (g->base[i] != 0xCC) return 0;
    for (size_t i = off + sz; i < g->usable; i++) if (g->base[i] != 0xCC) return 0;
    return 1;
}}

static int cmp_double(const void *a, const void *b) {{
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}}

static double bench_median_ns(fn_t fn, uint8_t *ctx, uint8_t *io) {{
    const int samples = 31;
    const int iters = 20000;
    double ns[31];
    for (int i = 0; i < 10000; i++) fn(ctx, io, 1, 0);
    for (int s = 0; s < samples; s++) {{
        struct timespec t0, t1;
        clock_gettime(CLOCK_MONOTONIC_RAW, &t0);
        for (int i = 0; i < iters; i++) {{
            fn(ctx, io, 1, 0);
            __asm__ __volatile__("" : "+m"(io[0]) : "r"(io + 64) : "memory");
        }}
        clock_gettime(CLOCK_MONOTONIC_RAW, &t1);
        double dt = (double)(t1.tv_sec - t0.tv_sec) * 1e9 + (double)(t1.tv_nsec - t0.tv_nsec);
        ns[s] = dt / (double)iters;
    }}
    qsort(ns, (size_t)samples, sizeof(double), cmp_double);
    return ns[samples / 2];
}}

int main(void) {{
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(2, &set);
    (void)sched_setaffinity(0, sizeof(set), &set);

    static const uint32_t IV[8] = {{
        0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
        0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
    }};

    Guarded ga = g_alloc(4096), gb = g_alloc(4096);
    uint64_t cmask = 0;

    /* 1. Direct differential parity against Rust `blake3` crate on all 65 lengths 0..=64 */
    for (size_t len = 0; len <= 64; len++) {{
        uint8_t *ctx = g_place(&ga, 128, (int)(len & 1));
        uint8_t *io  = g_place(&gb, 128, 1 - (int)(len & 1));
        memset(ctx, 0, 128);
        memset(io, 0, 128);
        memcpy(ctx, IV, 32);
        uint32_t blen = (uint32_t)len, flg = 11u;
        memcpy(ctx + 40, &blen, 4);
        memcpy(ctx + 44, &flg, 4);
        for (size_t j = 0; j < len; j++) io[j] = (uint8_t)((j * 73 + 19) & 0xFFu);

        int64_t rc_fast = call_kernel_checked(noble_blake3_fast_proved, ctx, io, 1, 0, &cmask);
        if (rc_fast != 64 || cmask != 0 ||
            memcmp(io + 64, RUST_BLAKE3_SINGLE_BLOCK_HASHES[len], 32) != 0 ||
            !g_check(&ga, ctx, 128) || !g_check(&gb, io, 128)) {{
            fprintf(stderr, "Rust blake3 crate parity failed for v2 len=%zu\n", len);
            return 2;
        }}
        memset(io + 64, 0xEE, 64);
        int64_t rc_v1 = call_kernel_checked(noble_blake3_v1_proved, ctx, io, 2, 0, &cmask);
        if (rc_v1 != 32 || cmask != 0 ||
            memcmp(io + 64, RUST_BLAKE3_SINGLE_BLOCK_HASHES[len], 32) != 0) {{
            fprintf(stderr, "Rust blake3 crate parity failed for v1 len=%zu\n", len);
            return 3;
        }}
        for (size_t j = 96; j < 128; j++) {{
            if (io[j] != 0xEE) {{
                fprintf(stderr, "op=2 clobbered io[96..128) at %zu\n", j);
                return 4;
            }}
        }}
    }}

    /* 2. Negative control: 1-bit tampered EVEX binary MUST fail empty-input KAT */
    uint8_t *ctx_t = g_place(&ga, 128, 0);
    uint8_t *io_t  = g_place(&gb, 128, 1);
    memset(ctx_t, 0, 128); memset(io_t, 0, 128);
    memcpy(ctx_t, IV, 32);
    uint32_t flg11 = 11u;
    memcpy(ctx_t + 44, &flg11, 4);
    (void)call_kernel_checked(noble_blake3_fast_tampered, ctx_t, io_t, 1, 0, &cmask);
    if (memcmp(io_t + 64, RUST_BLAKE3_SINGLE_BLOCK_HASHES[0], 32) == 0) {{
        fprintf(stderr, "Negative control failed: tampered binary matched empty BLAKE3 KAT!\n");
        return 5;
    }}

    /* 3. 6,000 randomized live Zen 5 PROT_NONE + poisoned-stack + 6-reg ABI fuzzing calls */
    uint64_t mismatches = 0, clobbers = 0, canaries = 0;
    for (uint64_t r = 0; r < 6000; r++) {{
        int edge = (int)(r & 1);
        uint8_t *ctx = g_place(&ga, 128, edge);
        uint8_t *io  = g_place(&gb, 128, 1 - edge);
        rng_fill(ctx, 128);
        rng_fill(io, 128);

        uint8_t ctx_saved[128], io_ref[128], io_v1[128];
        memcpy(ctx_saved, ctx, 128);
        memcpy(io_ref, io, 128);
        memcpy(io_v1, io, 128);

        int64_t op;
        if (r % 10 == 9) op = (r % 20 == 9) ? 0 : 3;
        else if (r % 3 == 0) op = 2;
        else op = 1;
        int64_t len_arg = (int64_t)rng_u64();

        int64_t rc_fast = call_kernel_checked(noble_blake3_fast_proved, ctx, io, op, len_arg, &cmask);
        if (cmask != 0) clobbers++;
        if (!g_check(&ga, ctx, 128) || !g_check(&gb, io, 128)) canaries++;

        int64_t rc_ref = ref_clang_blake3_compress(ctx_saved, io_ref, op, len_arg);
        int64_t rc_v1  = call_kernel_checked(noble_blake3_v1_proved, ctx_saved, io_v1, op, len_arg, &cmask);
        if (cmask != 0) clobbers++;

        if (rc_fast != rc_ref || rc_v1 != rc_ref ||
            memcmp(ctx, ctx_saved, 128) != 0 ||
            memcmp(io, io_ref, 128) != 0 ||
            memcmp(io_v1, io_ref, 128) != 0) {{
            mismatches++;
        }}
    }}

    /* 4. Pinned CPU 2 Zen 5 benchmark vs clang 21.1.8 -O3 -march=native */
    uint8_t bctx[128] __attribute__((aligned(64))) = {{0}};
    uint8_t bio[128]  __attribute__((aligned(64))) = {{0}};
    memcpy(bctx, IV, 32);
    uint32_t blen64 = 64u;
    memcpy(bctx + 40, &blen64, 4);
    memcpy(bctx + 44, &flg11, 4);
    for (int i = 0; i < 64; i++) bio[i] = (uint8_t)i;

    double ns_clang = bench_median_ns(ref_clang_blake3_compress, bctx, bio);
    double ns_v1    = bench_median_ns(noble_blake3_v1_proved, bctx, bio);
    double ns_v2    = bench_median_ns(noble_blake3_fast_proved, bctx, bio);

    printf("ZEN5_BLAKE3_FUZZ_OK rust_crate_65=PASS tamper_neg=PASS calls=6000 mismatches=%lu clobbers=%lu canaries=%lu\n",
           (unsigned long)mismatches, (unsigned long)clobbers, (unsigned long)canaries);
    printf("ZEN5_BLAKE3_BENCH clang_ns=%.2f v1_ns=%.2f v2_ns=%.2f speedup_vs_clang=%.2fx speedup_vs_v1=%.2fx\n",
           ns_clang, ns_v1, ns_v2, ns_clang / ns_v2, ns_v1 / ns_v2);
    if (mismatches || clobbers || canaries) return 6;
    if (!(ns_v2 < ns_v1 && ns_v2 < ns_clang)) {{
        fprintf(stderr, "BENCH REGRESSION: v2 (%.2f ns) did not beat both v1 (%.2f ns) and clang -O3 -march=native (%.2f ns)\n",
                ns_v2, ns_v1, ns_clang);
        return 7;
    }}
    return 0;
}}
"#
    );

    let harness_path = tmp.path().join("blake3_harness.c");
    fs::write(&harness_path, &harness_c).expect("write blake3_harness.c");

    let bin_path = tmp.path().join("blake3_zen5_fuzz_bin");
    let cc = find_c_compiler();
    let compile = Command::new(&cc)
        .env("NIX_ENFORCE_NO_NATIVE", "0")
        .arg("-O3")
        .arg("-march=native")
        .arg("-o")
        .arg(&bin_path)
        .arg(&harness_path)
        .arg(&asm_path)
        .output()
        .expect("invoke clang -O3 -march=native for Zen 5 BLAKE3 harness");
    assert!(
        compile.status.success(),
        "failed to compile Zen 5 BLAKE3 harness with {}: {}",
        cc.display(),
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&bin_path)
        .output()
        .expect("execute live Zen 5 PROT_NONE BLAKE3 harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    println!("{stdout}");
    assert!(
        run.status.success(),
        "Zen 5 BLAKE3 harness failed (exit={:?}):\nstdout: {stdout}\nstderr: {stderr}",
        run.status.code()
    );
    assert!(
        stdout.contains("ZEN5_BLAKE3_FUZZ_OK rust_crate_65=PASS tamper_neg=PASS calls=6000 mismatches=0 clobbers=0 canaries=0"),
        "unexpected Zen 5 fuzz output: {stdout}"
    );
    assert!(
        stdout.contains("ZEN5_BLAKE3_BENCH"),
        "missing Zen 5 benchmark output: {stdout}"
    );
}

#[test]
fn blake3_fast_tampered_lean_chunk_rejected_and_zero_stray_oleans() {
    let root = repo_root();
    let proof_dir = root.join("verification/gpu-lower/proofs");
    let lean_path = proof_dir.join("NobleBlake3FastByteProof.lean");
    let lean_src = fs::read_to_string(&lean_path).expect("read Lean proof module");

    let tampered_src = lean_src.replacen("0x48, 0x83, 0xfa, 0x01", "0x49, 0x83, 0xfa, 0x01", 1);
    assert_ne!(tampered_src, lean_src);
    let tampered_bytes = extract_lean_chunks(&tampered_src, "blake3CompressFastChunks")
        .expect("tampered source still syntactically parses");
    assert_eq!(tampered_bytes.len(), BLAKE3_FAST_CODE_LEN);
    assert_ne!(tampered_bytes.as_slice(), &BLAKE3_FAST_MACHINE_BYTES);
    assert_ne!(
        blake3::hash(&tampered_bytes).to_hex().as_str(),
        BLAKE3_FAST_BLAKE3_HEX
    );

    for entry in fs::read_dir(&proof_dir).expect("read verification/gpu-lower/proofs") {
        let path = entry.expect("dir entry").path();
        if let Some(ext) = path.extension() {
            assert_ne!(
                ext, "olean",
                "stray .olean file found in proofs/: {}",
                path.display()
            );
        }
    }
}
