#![forbid(unsafe_code)]
//! Real Production Code-Bound ISA-Refinement Foundry Proof Kit for ALL 11/11 Canonical Standards.
//!
//! Bridges all 11 shipped RFC / FIPS / SP-800 / ITU-T standards directly from their triple-kernel
//! verified Lean 4.35 `.npkg` v3 contract modules into [`crate::foundry_daemon::run_live_autonomous_foundry_cycle`]:
//!
//! Dual-implementation live `NoStdLeanKernel` hot-swap (`rounds = 1`):
//!   1. `blake3`                    (`NobleBlake3NpkgV3Contract`: 473 B AVX2 -> 427 B AVX-512 EVEX)
//!
//! Single-implementation live `NoStdLeanKernel` admission + 7 fail-closed attacks (`rounds = 0`;
//! note `NobleRfc8439NpkgV3Contract`, `NobleFips202NpkgV3Contract`, `NobleFips203NpkgV3Contract`,
//! and `NobleFips204NpkgV3Contract` also carry full dual-impl Lean 4.35 triple-kernel theorems):
//!   2. `rfc8439_chacha20_poly1305` (`NobleRfc8439NpkgV3Contract`: 436 B CT AEAD tag-verify + zero-wipe)
//!   3. `fips202_sha3_shake256`     (`NobleFips202NpkgV3Contract`: 907 B StoreWorld SHA3/SHAKE256 Absorb+Pad)
//!   4. `fips203_mlkem1024`         (`NobleFips203NpkgV3Contract`: 1,846 B AVX2 ML-KEM-1024 NTT)
//!   5. `fips204_mldsa87`           (`NobleFips204NpkgV3Contract`: 2,021 B AVX2 ML-DSA-87 NTT)
//!   6. `sp800_208_lms_hss`         (`NobleLmsNpkgV3Contract`: 700 B CT 256-bit LMS root gate)
//!   7. `rfc3629_utf8`              (`NobleUtf8NpkgV3Contract`: 506 B AVX2 RFC 3629 UTF-8 validator)
//!   8. `rfc9112_http1`             (`NobleParserGatesNpkgV3Contract`: 89 B CT HTTP/1.1 anti-smuggling gate)
//!   9. `rfc1035_dns`               (`NobleParserGatesNpkgV3Contract`: 85 B CT DNS pointer-loop gate)
//!  10. `rfc8949_cbor`              (`NobleParserGatesNpkgV3Contract`: 134 B CT RFC 8949 CBOR gate)
//!  11. `x690_asn1_der`             (`NobleParserGatesNpkgV3Contract`: 148 B CT X.690 ASN.1 DER gate)
//!
//! Security & TCB Invariants:
//! - Consumer `meaning_closure_blake3` pins are derived strictly from neutral placeholder defs
//!   (`def ... := []`), NEVER from candidate proofs.
//! - Candidate machine-code bytes are decoded directly from the verified Lean `leanexport` DAG
//!   via `OptionBExportDag::decode_bytes_def_with_base` and cross-checked against exact expected
//!   byte lengths (single source of truth, zero byte drift).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::option_b_dag::{ByteListLayout, ExportDag, OptionBNoStdExprAst};
use noble_verify_ext::encode_delta_from_text_export;

use crate::foundry_daemon::{
    FoundryCandidateProof, FoundryDaemonError, FoundryDaemonErrorKind, FoundryProofKit,
};

const MAX_STANDARD_EXPORT_BYTES: usize = 192 * 1024 * 1024;

/// Static specification of one proved x86-64 candidate inside a standard's Lean contract module.
#[derive(Clone, Copy, Debug)]
pub struct StandardCandidateSpec {
    pub label: &'static str,
    pub root_thm: &'static str,
    pub code_def: &'static str,
    pub code_namespace: &'static str,
    pub code_short_name: &'static str,
    pub layout: ByteListLayout,
    pub expected_code_len: usize,
    pub isa_profile: NpkgCoreIsaProfile,
}

/// Static specification of a canonical RFC/FIPS/SP-800 standard's Lean 4.35 `.npkg` v3 contract.
#[derive(Clone, Copy, Debug)]
pub struct StandardContractDescriptor {
    pub standard_id: &'static str,
    pub contract_module: &'static str,
    pub base_spec_pred: &'static str,
    /// Shared, strictly candidate-independent semantics & soundness theorems checkpointed once
    /// into the consumer's `BaseEnvCheckpoint` (NEVER includes any candidate `code_def` or
    /// candidate theorem) so each candidate's `NLD1` delta carries only candidate bytes + proof.
    pub base_extra_roots: &'static [&'static str],
    pub candidates: &'static [StandardCandidateSpec],
}

const BLAKE3_CANDIDATES: &[StandardCandidateSpec] = &[
    StandardCandidateSpec {
        label: "blake3_v1_avx2_473b",
        root_thm: "NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std",
        code_def: "NobleBlake3FastByteProof.blake3CompressV1Chunks",
        code_namespace: "NobleBlake3FastByteProof",
        code_short_name: "blake3CompressV1Chunks",
        layout: ByteListLayout::ChunkedListU8,
        expected_code_len: 473,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
    },
    StandardCandidateSpec {
        label: "blake3_fast_evex_427b",
        root_thm: "NobleBlake3NpkgV3Contract.blake3_fast_evex_op1_refines_std",
        code_def: "NobleBlake3FastByteProof.blake3CompressFastChunks",
        code_namespace: "NobleBlake3FastByteProof",
        code_short_name: "blake3CompressFastChunks",
        layout: ByteListLayout::ChunkedListU8,
        expected_code_len: 427,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx512Vl,
    },
];

const RFC8439_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "rfc8439_aead_ct_verify_436b",
    root_thm: "NobleRfc8439NpkgV3Contract.rfc8439_ct_verify_refines_std",
    code_def: "NobleChaCha20Poly1305E2E.aeadCtVerifyChunks",
    code_namespace: "NobleChaCha20Poly1305E2E",
    code_short_name: "aeadCtVerifyChunks",
    layout: ByteListLayout::ChunkedListU8,
    expected_code_len: 436,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const FIPS202_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "fips202_sw_absorb_pad_907b",
    root_thm: "NobleFips202NpkgV3Contract.fips202_sw_absorb_refines_std",
    code_def: "NobleSha3ShakeE2E.sha3AbsorbPadChunks",
    code_namespace: "NobleSha3ShakeE2E",
    code_short_name: "sha3AbsorbPadChunks",
    layout: ByteListLayout::ChunkedListU8,
    expected_code_len: 907,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const FIPS203_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "fips203_mlkem1024_ntt_avx2_1846b",
    root_thm: "NobleFips203NpkgV3Contract.fips203_ntt_avx2_refines_std",
    code_def: "NobleNttAvx2SimdByteProof.mlkem1024NttAvx2Chunks",
    code_namespace: "NobleNttAvx2SimdByteProof",
    code_short_name: "mlkem1024NttAvx2Chunks",
    layout: ByteListLayout::ChunkedListU8,
    expected_code_len: 1846,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const FIPS204_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "fips204_mldsa87_ntt_avx2_2021b",
    root_thm: "NobleFips204NpkgV3Contract.fips204_mldsa87_ntt_avx2_refines_std",
    code_def: "NobleNttAvx2SimdByteProof.mlDsa87NttAvx2Chunks",
    code_namespace: "NobleNttAvx2SimdByteProof",
    code_short_name: "mlDsa87NttAvx2Chunks",
    layout: ByteListLayout::ChunkedListU8,
    expected_code_len: 2021,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const LMS_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "sp800_208_lms_ct_root_700b",
    root_thm: "NobleLmsNpkgV3Contract.sp800_208_lms_ct_root_refines_std",
    code_def: "NoblePqcLmsSem.lmsCtRootEqChunks",
    code_namespace: "NoblePqcLmsSem",
    code_short_name: "lmsCtRootEqChunks",
    layout: ByteListLayout::ChunkedListU8,
    expected_code_len: 700,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const UTF8_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "rfc3629_utf8_avx2_506b",
    root_thm: "NobleUtf8NpkgV3Contract.utf8_fast_avx2_refines_std",
    code_def: "NobleUtf8NpkgV3Contract.utf8ValidateFastChunksU8",
    code_namespace: "NobleUtf8NpkgV3Contract",
    code_short_name: "utf8ValidateFastChunksU8",
    layout: ByteListLayout::ChunkedListU8,
    expected_code_len: 506,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const HTTP1_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "rfc9112_http1_ct_gate_89b",
    root_thm: "NobleParserGatesNpkgV3Contract.rfc9112_http1_gate_refines_std",
    code_def: "NobleReflectiveParseByteProof.http1SmugglingGateCodeBytes",
    code_namespace: "NobleReflectiveParseByteProof",
    code_short_name: "http1SmugglingGateCodeBytes",
    layout: ByteListLayout::FlatU8,
    expected_code_len: 89,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const DNS_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "rfc1035_dns_ct_gate_85b",
    root_thm: "NobleParserGatesNpkgV3Contract.rfc1035_dns_gate_refines_std",
    code_def: "NobleReflectiveParseByteProof.dnsPtrLoopGateCodeBytes",
    code_namespace: "NobleReflectiveParseByteProof",
    code_short_name: "dnsPtrLoopGateCodeBytes",
    layout: ByteListLayout::FlatU8,
    expected_code_len: 85,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const CBOR_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "rfc8949_cbor_ct_gate_134b",
    root_thm: "NobleParserGatesNpkgV3Contract.rfc8949_cbor_gate_refines_std",
    code_def: "NobleCborCanonByteProof.cborCanonGateCodeBytes",
    code_namespace: "NobleCborCanonByteProof",
    code_short_name: "cborCanonGateCodeBytes",
    layout: ByteListLayout::FlatU8,
    expected_code_len: 134,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const ASN1_DER_CANDIDATES: &[StandardCandidateSpec] = &[StandardCandidateSpec {
    label: "x690_asn1_der_ct_gate_148b",
    root_thm: "NobleParserGatesNpkgV3Contract.x690_asn1_der_gate_refines_std",
    code_def: "NobleAsn1DerByteProof.asn1DerGateCodeBytes",
    code_namespace: "NobleAsn1DerByteProof",
    code_short_name: "asn1DerGateCodeBytes",
    layout: ByteListLayout::FlatU8,
    expected_code_len: 148,
    isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
}];

const STOREWORLD_SHARED_BASE_ROOTS: &[&str] = &[
    "X86_64StoreWorldSem.validateStoreWorldLinked_sound",
    "X86_64StoreWorldSem.checkStoreWorldSafe_sound",
];

const REFLECTIVE_GATE_SHARED_BASE_ROOTS: &[&str] = &[
    "NobleReflectiveExecCertSem.checkExecCert_sound",
];

/// Closed registry of ALL 11/11 canonical RFC/FIPS/SP-800 standards with real Lean 4.35
/// code-bound ISA-refinement `.npkg` v3 contracts.
pub const ALL_STANDARD_CONTRACTS: &[StandardContractDescriptor] = &[
    StandardContractDescriptor {
        standard_id: "blake3",
        contract_module: "NobleBlake3NpkgV3Contract",
        base_spec_pred: "NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd",
        base_extra_roots: &[],
        candidates: BLAKE3_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "rfc8439_chacha20_poly1305",
        contract_module: "NobleRfc8439NpkgV3Contract",
        base_spec_pred: "NobleRfc8439NpkgV3Contract.Rfc8439AeadCtVerifyRefinesStd",
        base_extra_roots: STOREWORLD_SHARED_BASE_ROOTS,
        candidates: RFC8439_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "fips202_sha3_shake256",
        contract_module: "NobleFips202NpkgV3Contract",
        base_spec_pred: "NobleFips202NpkgV3Contract.Fips202SwAbsorbPadRefinesStd",
        base_extra_roots: STOREWORLD_SHARED_BASE_ROOTS,
        candidates: FIPS202_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "fips203_mlkem1024",
        contract_module: "NobleFips203NpkgV3Contract",
        base_spec_pred: "NobleFips203NpkgV3Contract.Fips203NttAvx2RefinesStd",
        base_extra_roots: &[],
        candidates: FIPS203_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "fips204_mldsa87",
        contract_module: "NobleFips204NpkgV3Contract",
        base_spec_pred: "NobleFips204NpkgV3Contract.Fips204NttAvx2RefinesStd",
        base_extra_roots: &[],
        candidates: FIPS204_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "sp800_208_lms_hss",
        contract_module: "NobleLmsNpkgV3Contract",
        base_spec_pred: "NobleLmsNpkgV3Contract.Sp800208LmsCtRootRefinesStd",
        base_extra_roots: STOREWORLD_SHARED_BASE_ROOTS,
        candidates: LMS_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "rfc3629_utf8",
        contract_module: "NobleUtf8NpkgV3Contract",
        base_spec_pred: "NobleUtf8NpkgV3Contract.Rfc3629Utf8RefinesStd",
        base_extra_roots: &[
            "NobleParseFastByteProof.execProg_preserves_frame",
            "UInt8.instOfNat",
            "Lean.Syntax",
        ],
        candidates: UTF8_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "rfc9112_http1",
        contract_module: "NobleParserGatesNpkgV3Contract",
        base_spec_pred: "NobleParserGatesNpkgV3Contract.Rfc9112Http1GateRefinesStd",
        base_extra_roots: REFLECTIVE_GATE_SHARED_BASE_ROOTS,
        candidates: HTTP1_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "rfc1035_dns",
        contract_module: "NobleParserGatesNpkgV3Contract",
        base_spec_pred: "NobleParserGatesNpkgV3Contract.Rfc1035DnsGateRefinesStd",
        base_extra_roots: REFLECTIVE_GATE_SHARED_BASE_ROOTS,
        candidates: DNS_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "rfc8949_cbor",
        contract_module: "NobleParserGatesNpkgV3Contract",
        base_spec_pred: "NobleParserGatesNpkgV3Contract.Rfc8949CborGateRefinesStd",
        base_extra_roots: REFLECTIVE_GATE_SHARED_BASE_ROOTS,
        candidates: CBOR_CANDIDATES,
    },
    StandardContractDescriptor {
        standard_id: "x690_asn1_der",
        contract_module: "NobleParserGatesNpkgV3Contract",
        base_spec_pred: "NobleParserGatesNpkgV3Contract.X690Asn1DerGateRefinesStd",
        base_extra_roots: REFLECTIVE_GATE_SHARED_BASE_ROOTS,
        candidates: ASN1_DER_CANDIDATES,
    },
];

pub fn lookup_standard_contract(standard_id: &str) -> Option<&'static StandardContractDescriptor> {
    ALL_STANDARD_CONTRACTS
        .iter()
        .find(|d| d.standard_id == standard_id)
}

fn lean_bin(tool: &str) -> PathBuf {
    for var in ["NOBLE_TOOLCHAIN_DIR", "NOBLE_LEAN_BIN_DIR"] {
        if let Ok(dir) = std::env::var(var) {
            let p = PathBuf::from(dir.trim()).join(tool);
            if p.is_file() {
                return p;
            }
        }
    }
    PathBuf::from(tool)
}

fn err_spec(msg: impl Into<String>) -> FoundryDaemonError {
    FoundryDaemonError::new(FoundryDaemonErrorKind::SpecInvalid, msg)
}

fn collect_local_imports(
    proofs_dir: &Path,
    module: &str,
    visited: &mut BTreeSet<String>,
    order: &mut Vec<String>,
    deps_map: &mut BTreeMap<String, Vec<String>>,
) -> Result<(), FoundryDaemonError> {
    if visited.contains(module) {
        return Ok(());
    }
    visited.insert(module.to_string());
    let src = proofs_dir.join(format!("{module}.lean"));
    let text = fs::read_to_string(&src)
        .map_err(|e| err_spec(format!("read Lean module `{}`: {e}", src.display())))?;
    let mut local_deps = Vec::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("import ") {
            let dep = rest.trim();
            if !dep.is_empty()
                && !dep.contains(' ')
                && proofs_dir.join(format!("{dep}.lean")).is_file()
            {
                local_deps.push(dep.to_string());
                collect_local_imports(proofs_dir, dep, visited, order, deps_map)?;
            }
        }
    }
    deps_map.insert(module.to_string(), local_deps);
    order.push(module.to_string());
    Ok(())
}

/// Content-addressed `.olean` cache shared across all 11 standard contract modules so common
/// base modules (`NobleMemSem`, `X86_64StoreWorldSem`, etc.) compile at most once per source hash.
fn ensure_contract_oleans_cached(
    proofs_dir: &Path,
    contract_module: &str,
) -> Result<PathBuf, FoundryDaemonError> {
    let mut visited = BTreeSet::new();
    let mut order = Vec::new();
    let mut deps_map = BTreeMap::new();
    collect_local_imports(
        proofs_dir,
        contract_module,
        &mut visited,
        &mut order,
        &mut deps_map,
    )?;

    let cache_dir = std::env::temp_dir().join("noble-standards-foundry-oleans-v1");
    fs::create_dir_all(&cache_dir)
        .map_err(|e| err_spec(format!("mkdir `{}`: {e}", cache_dir.display())))?;

    let mut closure_hashes: BTreeMap<String, String> = BTreeMap::new();
    let lean = lean_bin("lean");

    for m in &order {
        let src = proofs_dir.join(format!("{m}.lean"));
        let raw = fs::read(&src).map_err(|e| err_spec(format!("read `{}`: {e}", src.display())))?;
        let mut h = blake3::Hasher::new();
        h.update(b"noble-std-olean-v1\0");
        h.update(m.as_bytes());
        h.update(&[0u8]);
        h.update(&raw);
        if let Some(ds) = deps_map.get(m) {
            for d in ds {
                if let Some(dh) = closure_hashes.get(d) {
                    h.update(d.as_bytes());
                    h.update(b"=");
                    h.update(dh.as_bytes());
                    h.update(&[0u8]);
                }
            }
        }
        let digest_hex = h.finalize().to_hex().to_string();
        closure_hashes.insert(m.clone(), digest_hex.clone());

        let olean = cache_dir.join(format!("{m}.olean"));
        let stamp = cache_dir.join(format!("{m}.blake3"));
        let up_to_date = olean.is_file()
            && fs::read_to_string(&stamp)
                .map(|s| s.trim() == digest_hex)
                .unwrap_or(false);
        if up_to_date {
            continue;
        }
        let tmp_olean = cache_dir.join(format!("{m}.olean.tmp.{}", std::process::id()));
        let out = Command::new(&lean)
            .env("LEAN_PATH", &cache_dir)
            .arg("-R")
            .arg(proofs_dir)
            .arg("-o")
            .arg(&tmp_olean)
            .arg(&src)
            .output()
            .map_err(|e| err_spec(format!("spawn lean for `{m}`: {e}")))?;
        if !out.status.success() {
            let _ = fs::remove_file(&tmp_olean);
            return Err(err_spec(format!(
                "Lean 4.35 compile failed for `{m}`: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            )));
        }
        fs::rename(&tmp_olean, &olean)
            .map_err(|e| err_spec(format!("install `{}`: {e}", olean.display())))?;
        fs::write(&stamp, &digest_hex)
            .map_err(|e| err_spec(format!("write `{}`: {e}", stamp.display())))?;
    }
    Ok(cache_dir)
}

fn run_leanexport(
    lean_path: &Path,
    module: &str,
    roots: &[&str],
) -> Result<Vec<u8>, FoundryDaemonError> {
    let mut cmd = Command::new(lean_bin("leanexport"));
    cmd.env("LEAN_PATH", lean_path).arg(module).arg("--");
    for r in roots {
        cmd.arg(r);
    }
    let out = cmd
        .output()
        .map_err(|e| err_spec(format!("spawn leanexport `{module}`: {e}")))?;
    if !out.status.success() {
        return Err(err_spec(format!(
            "leanexport `{module}` failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }
    Ok(out.stdout)
}

fn derive_placeholder_meaning_pin(
    checkpoint: &BaseEnvCheckpoint,
    cache_dir: &Path,
    spec: &StandardCandidateSpec,
    stmt: &OptionBNoStdExprAst,
    limits: KernelCheckLimits,
) -> Result<[u8; 32], FoundryDaemonError> {
    let ty_str = match spec.layout {
        ByteListLayout::FlatU8 => "List UInt8",
        ByteListLayout::ChunkedListU8 => "List (List UInt8)",
        ByteListLayout::Blake3ByteArrayRef => "NobleByteArrayReflect.ByteArrayRef",
    };
    let tag = format!(
        "NobleStdPin_{}_{}",
        spec.code_namespace, spec.code_short_name
    );
    let ph_src = format!(
        "namespace {}\ndef {} : {} := []\nend {}\n",
        spec.code_namespace, spec.code_short_name, ty_str, spec.code_namespace
    );
    let ph_lean = cache_dir.join(format!("{tag}.lean"));
    let ph_olean = cache_dir.join(format!("{tag}.olean"));
    fs::write(&ph_lean, ph_src)
        .map_err(|e| err_spec(format!("write placeholder `{}`: {e}", ph_lean.display())))?;
    let out = Command::new(lean_bin("lean"))
        .env("LEAN_PATH", cache_dir)
        .arg("-R")
        .arg(cache_dir)
        .arg("-o")
        .arg(&ph_olean)
        .arg(&ph_lean)
        .output()
        .map_err(|e| err_spec(format!("spawn lean for placeholder `{tag}`: {e}")))?;
    if !out.status.success() {
        return Err(err_spec(format!(
            "placeholder Lean compile failed for `{tag}`: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }
    let ph_ndjson = run_leanexport(cache_dir, &tag, &[spec.code_def])?;
    let ph_text = String::from_utf8(ph_ndjson)
        .map_err(|e| err_spec(format!("placeholder `{tag}` non-UTF8: {e}")))?;
    let ph_nld1 = encode_delta_from_text_export(
        &ph_text,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .map_err(|e| err_spec(format!("encode placeholder NLD1 `{tag}`: {e}")))?;
    derive_delta_meaning_closure_blake3(
        checkpoint,
        &ph_nld1,
        stmt,
        spec.code_def,
        spec.layout,
        limits,
    )
    .map_err(|e| err_spec(format!("derive meaning closure `{}`: {e}", spec.code_def)))
}

/// Owned compiled & code-bound candidate artifact inside [`RealStandardFoundryKit`].
pub struct BuiltStandardCandidate {
    pub spec: StandardCandidateSpec,
    pub stmt: OptionBNoStdExprAst,
    pub binding: DeltaCodeBinding,
    pub code_bytes: Vec<u8>,
    pub nld1: Vec<u8>,
}

/// Owned real Lean 4.35 ISA-refinement Foundry proof kit for ANY of the 11/11 canonical standards.
pub struct RealStandardFoundryKit {
    pub descriptor: &'static StandardContractDescriptor,
    pub checkpoint: BaseEnvCheckpoint,
    pub limits: KernelCheckLimits,
    pub candidates: Vec<BuiltStandardCandidate>,
}

impl RealStandardFoundryKit {
    /// Build or load cached Lean 4.35 exports for `standard_id` (any of the 11/11 canonical
    /// standards), derive consumer-owned `meaning_closure_blake3` pins from neutral placeholder
    /// defs, and decode exact machine-code bytes directly from the verified Lean export DAG.
    pub fn build(repo_root: &Path, standard_id: &str) -> Result<Self, FoundryDaemonError> {
        let descriptor = lookup_standard_contract(standard_id).ok_or_else(|| {
            err_spec(format!(
                "unknown canonical standard `{standard_id}` in ALL_STANDARD_CONTRACTS"
            ))
        })?;
        if descriptor.candidates.is_empty() {
            return Err(err_spec(format!(
                "standard `{standard_id}` has zero proved candidates"
            )));
        }
        let proofs_dir = repo_root.join("verification/gpu-lower/proofs");
        let cache_dir = ensure_contract_oleans_cached(&proofs_dir, descriptor.contract_module)?;
        let mut base_roots: Vec<&str> =
            Vec::with_capacity(1 + descriptor.base_extra_roots.len());
        base_roots.push(descriptor.base_spec_pred);
        base_roots.extend_from_slice(descriptor.base_extra_roots);
        let base_ndjson = run_leanexport(
            &cache_dir,
            descriptor.contract_module,
            &base_roots,
        )?;

        let limits = KernelCheckLimits {
            max_steps: 2_000_000_000,
            max_depth: 65_536,
            max_expr_nodes: 128_000_000,
            max_decls: 250_000,
        };

        let checkpoint = checkpoint_base_env(
            &base_ndjson,
            BaseCheckpointRoots::AllDeclsInDag,
            MAX_STANDARD_EXPORT_BYTES,
            &limits,
        )
        .map_err(|e| {
            err_spec(format!(
                "checkpoint `{}` base env for `{standard_id}`: {e}",
                descriptor.base_spec_pred
            ))
        })?;

        let mut built = Vec::with_capacity(descriptor.candidates.len());
        for cand_spec in descriptor.candidates {
            let cand_ndjson = run_leanexport(
                &cache_dir,
                descriptor.contract_module,
                &[cand_spec.root_thm, cand_spec.code_def],
            )?;
            let dag = ExportDag::parse_ndjson(&cand_ndjson, MAX_STANDARD_EXPORT_BYTES).map_err(
                |e| {
                    err_spec(format!(
                        "parse export DAG for `{}`: {e}",
                        cand_spec.root_thm
                    ))
                },
            )?;
            let authorized_base: BTreeSet<u32> = checkpoint
                .base_decl_names()
                .iter()
                .filter_map(|nm| dag.names().lookup_dotted(nm))
                .collect();
            let code_bytes = dag
                .decode_bytes_def_with_base(cand_spec.code_def, cand_spec.layout, &authorized_base)
                .map_err(|e| {
                    err_spec(format!(
                        "decode `{}` bytes from Lean export: {e}",
                        cand_spec.code_def
                    ))
                })?;
            if code_bytes.len() != cand_spec.expected_code_len {
                return Err(err_spec(format!(
                    "decoded `{}` length {} != expected {}",
                    cand_spec.code_def,
                    code_bytes.len(),
                    cand_spec.expected_code_len
                )));
            }

            let cand_text = String::from_utf8(cand_ndjson)
                .map_err(|e| err_spec(format!("candidate `{}` UTF-8: {e}", cand_spec.label)))?;
            let nld1 = encode_delta_from_text_export(
                &cand_text,
                checkpoint.base_decl_names(),
                checkpoint.closure_blake3(),
            )
            .map_err(|e| err_spec(format!("encode NLD1 `{}`: {e}", cand_spec.label)))?;

            let stmt = OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::Const(descriptor.base_spec_pred.to_string()),
                OptionBNoStdExprAst::Const(cand_spec.code_def.to_string()),
            );
            let pin =
                derive_placeholder_meaning_pin(&checkpoint, &cache_dir, cand_spec, &stmt, limits)?;

            built.push(BuiltStandardCandidate {
                spec: *cand_spec,
                stmt,
                binding: DeltaCodeBinding {
                    code_def: cand_spec.code_def.to_string(),
                    code_layout: cand_spec.layout,
                    meaning_closure_blake3: pin,
                },
                code_bytes,
                nld1,
            });
        }

        Ok(Self {
            descriptor,
            checkpoint,
            limits,
            candidates: built,
        })
    }

    /// Number of genuine Pareto hot-swap rounds supported by this standard (`candidates.len() - 1`:
    /// `1` for dual-implementation standards, `0` for single-implementation standards).
    pub fn default_rounds(&self) -> usize {
        self.candidates.len().saturating_sub(1)
    }

    /// Borrow as a [`FoundryProofKit`] for [`crate::foundry_daemon::run_live_autonomous_foundry_cycle`].
    pub fn as_foundry_proof_kit(&self) -> FoundryProofKit<'_> {
        let first = &self.candidates[0];
        let extra_isa_policies = self
            .candidates
            .iter()
            .skip(1)
            .map(|c| (c.spec.isa_profile, c.stmt.clone(), c.binding.clone()))
            .collect();
        let candidates = self
            .candidates
            .iter()
            .map(|c| FoundryCandidateProof {
                code: c.code_bytes.as_slice(),
                nld1: c.nld1.as_slice(),
                isa_profile_override: Some(c.spec.isa_profile),
                target_root_override: Some(c.spec.root_thm),
            })
            .collect();
        FoundryProofKit {
            checkpoint: &self.checkpoint,
            limits: self.limits,
            target_root: first.spec.root_thm,
            statement: first.stmt.clone(),
            binding: first.binding.clone(),
            extra_isa_policies,
            candidates,
        }
    }
}
