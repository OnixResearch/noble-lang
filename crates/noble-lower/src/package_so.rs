//! Phase 2 Boundary Binary Packager (`noble-package`):
//! Packages a compiled StoreWorld `.nssa` kernel into a standalone, drop-in ELF64 PIC `.so`
//! with a canonical BLAKE3 + domain-separated integrity-binding `boundary-package/v1` manifest
//! envelope and C header.
//!
//! `noble-lower` is strictly **untrusted**: every emitted manifest is explicitly tagged
//! `"admission_status": "unverified-build-artifact"` until independently certified by `noble-pcc`.
//! Note: `keyed_mac_blake3` is derived from public 4-layer identity fields (domain-separated
//! structural integrity binding, NOT a secret-key authentication MAC against bundle writers).

use crate::store_world_regalloc::{
    compile_store_world_ssa_regalloc, RegallocStoreWorldArtifact,
};
use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only;
use noble_verify_core::pqc_lms::{
    verify_lms_signature, LmsPublicKey, LmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};
use noble_pcc::release::custody::{
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC,
};
use noble_pcc::release::{
    ReleasePolicy, Subject, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use noble_ssa::nssa_call_ir::{parse_strict_json_object, CalleeRegistry, StrictJsonError};
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_ssa::pcc_ssa::hash_pcc_text_bytes;
use noble_ssa::sw_merkle_bridge::hash_store_world_as_merkle_v2;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

/// Schema identifier for the Phase 2 boundary package manifest envelope.
pub const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";

/// Honest pre-certification status emitted by untrusted `noble-lower`.
pub const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";

/// Strict admitted status emitted ONLY after digest-verified `noble-pcc` triple-kernel
/// `ReleaseReceipt` validation AND caller-pinned SP 800-208 LMS `"noble-lms-boundary-package/v1"`
/// signature authentication.
pub const TRIPLE_KERNEL_ADMITTED_STATUS: &str = "triple-kernel-admitted";

/// Canonical domain separator for `impl_cert_blake3` outer export-alias binding.
pub const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";

/// Canonical domain separator for LMS-authenticated boundary package envelopes.
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN: &str = "noble-lms-boundary-package/v1";

/// Schema identifier for LMS-authenticated boundary package envelopes.
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA: &str = "noble-lms-boundary-package-envelope/v1";

/// Domain separation context for keyed BLAKE3 MAC derivation.
const MANIFEST_MAC_KEY_CONTEXT: &str = "noble/boundary-package/v1/manifest-mac";

/// Maximum allowed `.text` size for packaged boundary `.so` symbols.
pub const MAX_BOUNDARY_TEXT_BYTES: usize = 262_144;

/// Maximum bounded alignment padding (`0xCC`/`0x90` ONLY) permitted after a certified symbol in `PF_X`.
const MAX_BOUNDARY_EXEC_PADDING_BYTES: usize = 63;

const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;
const PT_LOAD: u32 = 1;
const PT_DYNAMIC: u32 = 2;
const PF_X: u32 = 0x1;
const PF_W: u32 = 0x2;

const DT_NULL: i64 = 0;
const DT_NEEDED: i64 = 1;
const DT_RELA: i64 = 7;
const DT_INIT: i64 = 12;
const DT_FINI: i64 = 13;
const DT_REL: i64 = 17;
const DT_TEXTREL: i64 = 22;
const DT_INIT_ARRAY: i64 = 25;
const DT_FINI_ARRAY: i64 = 26;

/// Structured error for `noble-package` build & manifest verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageError {
    pub code: &'static str,
    pub message: String,
}

impl PackageError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for PackageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for PackageError {}

/// Extracted 4-layer behavioral identity from a frozen spec dossier JSON.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DossierIdentity {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub entry_symbol: Option<String>,
    pub max_stack_bytes: Option<usize>,
    pub max_text_bytes: Option<usize>,
    pub req_buffer_bytes: usize,
    pub policy_buffer_bytes: usize,
}

/// Loader-view ELF64 `.so` security audit summary.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ElfSecuritySummary {
    pub elf_type: String,
    pub wx_clean: bool,
    pub pt_load_count: usize,
    pub dt_needed_count: usize,
    pub dt_init_present: bool,
    pub dt_fini_present: bool,
    pub dt_textrel_present: bool,
    pub dt_reloc_present: bool,
}

/// All 11 fields cryptographically bound by `"noble-lms-boundary-package/v1"`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryPackageSigningInputs {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub dossier_blake3: [u8; 32],
    pub so_blake3: [u8; 32],
    pub impl_cert_blake3: [u8; 32],
    pub merkle_v2_blake3: [u8; 32],
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: [u8; 32],
    pub symbol_text_blake3: [u8; 32],
    pub claim_id: [u8; 32],
}

/// Compute the canonical `"noble-lms-boundary-package/v1"` signing message (368 bytes,
/// bit-for-bit identical to `noble-embed::canonical_boundary_package_signing_message`)
/// binding all 11 identity and proof fields with ZERO `..` wildcards.
pub fn canonical_boundary_package_signing_message(inputs: &BoundaryPackageSigningInputs) -> Vec<u8> {
    let BoundaryPackageSigningInputs {
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3,
        so_blake3,
        impl_cert_blake3,
        merkle_v2_blake3,
        static_stack_bound_bytes,
        receipt_blake3,
        symbol_text_blake3,
        claim_id,
    } = *inputs;

    let mut msg = Vec::with_capacity(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN.len() + 1 + 10 * 33 + 8);
    msg.extend_from_slice(BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN.as_bytes());
    msg.push(0u8);
    msg.extend_from_slice(&spec_id);
    msg.push(0u8);
    msg.extend_from_slice(&contract_id);
    msg.push(0u8);
    msg.extend_from_slice(&abi_id);
    msg.push(0u8);
    msg.extend_from_slice(&dossier_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&so_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&impl_cert_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&merkle_v2_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&static_stack_bound_bytes.to_le_bytes());
    msg.push(0u8);
    msg.extend_from_slice(&receipt_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&symbol_text_blake3);
    msg.push(0u8);
    msg.extend_from_slice(&claim_id);
    msg
}

/// Untrusted JSON wire representation of a `"noble-lms-boundary-package/v1"` LMS envelope.
///
/// Strictly `#[serde(deny_unknown_fields)]`, ZERO `#[serde(default)]`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedBoundaryPackageLmsEnvelope {
    pub schema: String,
    pub signature_kind: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub so_blake3: String,
    pub impl_cert_blake3: String,
    pub merkle_v2_blake3: String,
    pub static_stack_bound_bytes: u64,
    pub receipt_blake3: String,
    pub symbol_text_blake3: String,
    pub claim_id: String,
    pub lms_signature_hex: String,
}

/// Serialized triple-kernel PCC + LMS admission metadata stored in `boundary-manifest.json`.
///
/// Strictly `#[serde(deny_unknown_fields)]`, ZERO `#[serde(default)]`. Always treated as
/// untrusted on load: `verify_boundary_manifest` requires a caller-pinned `&LmsPublicKey`
/// and re-validates every digest, toolchain SHA-256, `con_ron_passed == true`, stack limit
/// (`8_388_608`), `RELEASE_TRUST_MODEL`, `Subject::claim_id`, and the 11-field
/// `"noble-lms-boundary-package/v1"` LMS signature fail-closed against the actual `.so` bytes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BoundaryPccAdmissionWire {
    pub receipt_schema: String,
    pub subject_kind: String,
    pub trust_model: String,
    pub nanoda_stack_size_bytes: u64,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    pub pcc_receipt_filename: String,
    pub pcc_receipt_blake3: String,
    pub release_receipt_blake3: String,
    pub release_receipt: serde_json::Value,
    pub lms_envelope_filename: String,
    pub lms_envelope_blake3: String,
    pub lms_pubkey_hex: String,
    pub lms_leaf_index_q: u32,
    pub lms_envelope: UntrustedBoundaryPackageLmsEnvelope,
}

/// Private-constructor, `Serialize`-only (`ZERO Deserialize`) proof-binding witness minted
/// SOLELY by [`verify_pcc_receipt_for_package`] after recomputing and checking every PCC
/// triple-kernel receipt digest, `RELEASE_TRUST_MODEL`, `nanoda_stack_size_bytes == 8_388_608`,
/// `con_ron_passed == true`, `Subject::claim_id`, `.so` / symbol / SSA bindings, AND a valid
/// caller-pinned `"noble-lms-boundary-package/v1"` LMS signature envelope.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedPccAdmission {
    wire: BoundaryPccAdmissionWire,
    impl_cert_blake3: String,
    claim_id_hex: String,
}

impl VerifiedPccAdmission {
    pub fn impl_cert_blake3(&self) -> &str {
        &self.impl_cert_blake3
    }

    pub fn release_receipt_blake3(&self) -> &str {
        &self.wire.release_receipt_blake3
    }

    pub fn claim_id_hex(&self) -> &str {
        &self.claim_id_hex
    }

    pub fn wire(&self) -> &BoundaryPccAdmissionWire {
        &self.wire
    }
}

/// Certification inputs for `noble-package build --pcc-receipt`.
///
/// `lms_envelope_path` and `lms_pubkey_hex` are REQUIRED: `"triple-kernel-admitted"` can NEVER
/// be minted without a caller-pinned LMS public key and verified 11-field LMS signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryAdmissionInputs<'a> {
    pub pcc_receipt_path: &'a Path,
    pub lms_envelope_path: &'a Path,
    pub lms_pubkey_hex: &'a str,
    pub prebuilt_so_path: Option<&'a Path>,
}

/// Canonical manifest payload covered by `payload_blake3` and `keyed_mac_blake3`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryManifestPayload {
    pub schema: String,
    pub admission_status: String,
    pub trust_role: String,
    pub fn_name: String,
    pub so_filename: String,
    pub header_filename: String,
    pub alloc_map_filename: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub ssa_blake3: String,
    pub merkle_v2_blake3: String,
    pub so_blake3: String,
    pub so_size_bytes: usize,
    pub symbol_vaddr: u64,
    pub symbol_text_len: usize,
    pub symbol_text_blake3: String,
    pub alloc_map_blake3: String,
    pub header_blake3: String,
    pub static_stack_bound_bytes: usize,
    pub frame_bytes: usize,
    pub saved_callee_regs: Vec<String>,
    pub elf_security: ElfSecuritySummary,
    pub impl_cert_blake3: Option<String>,
    pub pcc_admission: Option<BoundaryPccAdmissionWire>,
}

/// Outer manifest envelope written to `boundary-manifest.json`.
///
/// Foreign C symbol names live strictly in the outer `export_aliases` table mapping
/// C symbol name → `impl_cert_blake3` (when admitted) or `merkle_v2_blake3` (unverified).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryManifestEnvelope {
    #[serde(flatten)]
    pub payload: BoundaryManifestPayload,
    pub payload_blake3: String,
    pub keyed_mac_blake3: String,
    pub export_aliases: BTreeMap<String, String>,
}

/// Flat wire deserialization struct so `#[serde(deny_unknown_fields)]` works strictly
/// without `#[serde(flatten)]` and ZERO `#[serde(default)]`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct RawBoundaryManifestEnvelope {
    schema: String,
    admission_status: String,
    trust_role: String,
    fn_name: String,
    so_filename: String,
    header_filename: String,
    alloc_map_filename: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    dossier_blake3: String,
    ssa_blake3: String,
    merkle_v2_blake3: String,
    so_blake3: String,
    so_size_bytes: usize,
    symbol_vaddr: u64,
    symbol_text_len: usize,
    symbol_text_blake3: String,
    alloc_map_blake3: String,
    header_blake3: String,
    static_stack_bound_bytes: usize,
    frame_bytes: usize,
    saved_callee_regs: Vec<String>,
    elf_security: ElfSecuritySummary,
    impl_cert_blake3: Option<String>,
    pcc_admission: Option<BoundaryPccAdmissionWire>,
    payload_blake3: String,
    keyed_mac_blake3: String,
    export_aliases: BTreeMap<String, String>,
}

impl RawBoundaryManifestEnvelope {
    fn into_envelope(self) -> BoundaryManifestEnvelope {
        let Self {
            schema,
            admission_status,
            trust_role,
            fn_name,
            so_filename,
            header_filename,
            alloc_map_filename,
            spec_id,
            contract_id,
            abi_id,
            dossier_blake3,
            ssa_blake3,
            merkle_v2_blake3,
            so_blake3,
            so_size_bytes,
            symbol_vaddr,
            symbol_text_len,
            symbol_text_blake3,
            alloc_map_blake3,
            header_blake3,
            static_stack_bound_bytes,
            frame_bytes,
            saved_callee_regs,
            elf_security,
            impl_cert_blake3,
            pcc_admission,
            payload_blake3,
            keyed_mac_blake3,
            export_aliases,
        } = self;
        BoundaryManifestEnvelope {
            payload: BoundaryManifestPayload {
                schema,
                admission_status,
                trust_role,
                fn_name,
                so_filename,
                header_filename,
                alloc_map_filename,
                spec_id,
                contract_id,
                abi_id,
                dossier_blake3,
                ssa_blake3,
                merkle_v2_blake3,
                so_blake3,
                so_size_bytes,
                symbol_vaddr,
                symbol_text_len,
                symbol_text_blake3,
                alloc_map_blake3,
                header_blake3,
                static_stack_bound_bytes,
                frame_bytes,
                saved_callee_regs,
                elf_security,
                impl_cert_blake3,
                pcc_admission,
            },
            payload_blake3,
            keyed_mac_blake3,
            export_aliases,
        }
    }
}

fn parse_strict_json_str(
    raw: &str,
    parse_err_code: &'static str,
    label: &str,
) -> Result<serde_json::Value, PackageError> {
    parse_strict_json_object(raw).map_err(|err| match err {
        StrictJsonError::DuplicateKey(k) => PackageError::new(
            "E_PKG_DUPLICATE_JSON_KEY",
            format!("duplicate JSON object key `{k}` in {label}"),
        ),
        StrictJsonError::NonObjectRoot => PackageError::new(
            parse_err_code,
            format!("{label} root JSON value must be an object"),
        ),
        StrictJsonError::Syntax(msg) => {
            PackageError::new(parse_err_code, format!("invalid JSON in {label}: {msg}"))
        }
    })
}

fn parse_strict_json_bytes(
    raw: &[u8],
    parse_err_code: &'static str,
    label: &str,
) -> Result<serde_json::Value, PackageError> {
    let text = std::str::from_utf8(raw).map_err(|e| {
        PackageError::new(parse_err_code, format!("non-UTF-8 JSON in {label}: {e}"))
    })?;
    parse_strict_json_str(text, parse_err_code, label)
}

fn parse_boundary_manifest_envelope(raw: &str) -> Result<BoundaryManifestEnvelope, PackageError> {
    let strict_val = parse_strict_json_str(raw, "E_PKG_MANIFEST_PARSE", "boundary-manifest.json")?;
    let raw_env: RawBoundaryManifestEnvelope =
        serde_json::from_value(strict_val).map_err(|e| {
            PackageError::new(
                "E_PKG_MANIFEST_PARSE",
                format!("invalid boundary-manifest.json schema: {e}"),
            )
        })?;
    Ok(raw_env.into_envelope())
}

/// Result of `noble-package build`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryPackageBuildReport {
    pub status: String,
    pub admission_status: String,
    pub fn_name: String,
    pub out_dir: String,
    pub so_path: String,
    pub header_path: String,
    pub alloc_map_path: String,
    pub manifest_path: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub dossier_blake3: String,
    pub ssa_blake3: String,
    pub merkle_v2_blake3: String,
    pub so_blake3: String,
    pub symbol_text_len: usize,
    pub symbol_text_blake3: String,
    pub static_stack_bound_bytes: usize,
    pub payload_blake3: String,
    pub keyed_mac_blake3: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub impl_cert_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
    pub export_aliases: BTreeMap<String, String>,
}

/// Result of `noble-package verify-manifest`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryManifestVerifyReport {
    pub status: String,
    pub admission_status: String,
    pub fn_name: String,
    pub so_blake3: String,
    pub symbol_vaddr: u64,
    pub symbol_text_len: usize,
    pub symbol_text_blake3: String,
    pub payload_blake3: String,
    pub keyed_mac_blake3: String,
    pub elf_security: ElfSecuritySummary,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub impl_cert_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
    pub export_aliases: BTreeMap<String, String>,
}

fn validate_hex_64(raw: &str, field: &str) -> Result<String, PackageError> {
    let trimmed = raw.trim();
    if trimmed.len() != 64 || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(PackageError::new(
            "E_PKG_INVALID_DIGEST",
            format!("field `{field}` must be 64 hex chars, got `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_ascii_lowercase())
}

fn validate_safe_filename(name: &str, field: &str) -> Result<(), PackageError> {
    if name.is_empty()
        || name.contains('/')
        || name.contains('\\')
        || name.contains("..")
        || name.contains('\0')
    {
        return Err(PackageError::new(
            "E_PKG_INVALID_FILENAME",
            format!("manifest field `{field}` contains unsafe filename `{name}`"),
        ));
    }
    Ok(())
}

/// Parse 4-layer behavioral identity from a frozen spec dossier JSON artifact.
pub fn parse_dossier_identity(dossier_path: &Path) -> Result<DossierIdentity, PackageError> {
    let raw = fs::read_to_string(dossier_path).map_err(|e| {
        PackageError::new(
            "E_PKG_DOSSIER_IO",
            format!("failed reading dossier `{}`: {e}", dossier_path.display()),
        )
    })?;
    let val = parse_strict_json_str(&raw, "E_PKG_DOSSIER_PARSE", &dossier_path.display().to_string())?;

    let root = val.get("dossier").unwrap_or(&val);
    let spec_id = root
        .pointer("/identity/spec_id")
        .or_else(|| root.pointer("/spec_layer/spec_id"))
        .or_else(|| root.get("spec_id"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| PackageError::new("E_PKG_DOSSIER_FIELD", "missing spec_id in dossier"))?;
    let contract_id = root
        .pointer("/identity/contract_id")
        .or_else(|| root.pointer("/contract_layer/contract_id"))
        .or_else(|| root.get("contract_id"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            PackageError::new("E_PKG_DOSSIER_FIELD", "missing contract_id in dossier")
        })?;
    let abi_id = root
        .pointer("/identity/abi_ids/0/abi_id")
        .or_else(|| root.pointer("/abi_layers/0/abi_id"))
        .or_else(|| root.get("abi_id"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| PackageError::new("E_PKG_DOSSIER_FIELD", "missing abi_id in dossier"))?;
    let dossier_blake3 = root
        .get("dossier_blake3")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            PackageError::new("E_PKG_DOSSIER_FIELD", "missing dossier_blake3 in dossier")
        })?;

    let entry_symbol = root
        .pointer("/spec_layer/pure_spec_ast/entry_symbol")
        .and_then(serde_json::Value::as_str)
        .map(ToString::to_string)
        .or_else(|| {
            val.get("spec_canonical_json")
                .and_then(serde_json::Value::as_str)
                .and_then(|s| serde_json::from_str::<serde_json::Value>(s).ok())
                .and_then(|v| {
                    v.pointer("/pure_spec_ast/entry_symbol")
                        .and_then(serde_json::Value::as_str)
                        .map(ToString::to_string)
                })
        });
    let max_stack_bytes = root
        .pointer("/identity/abi_ids/0/max_stack_bytes")
        .or_else(|| root.pointer("/abi_layers/0/max_stack_bytes"))
        .and_then(serde_json::Value::as_u64)
        .and_then(|v| usize::try_from(v).ok());
    let max_text_bytes = root
        .pointer("/identity/abi_ids/0/max_text_bytes")
        .or_else(|| root.pointer("/abi_layers/0/max_text_bytes"))
        .and_then(serde_json::Value::as_u64)
        .and_then(|v| usize::try_from(v).ok());
    let spec_ast = val
        .get("spec_canonical_json")
        .and_then(serde_json::Value::as_str)
        .and_then(|s| serde_json::from_str::<serde_json::Value>(s).ok());
    let req_buffer_bytes = root
        .pointer("/spec_layer/pure_spec_ast/req_buffer_bytes")
        .or_else(|| {
            spec_ast
                .as_ref()
                .and_then(|v| v.pointer("/pure_spec_ast/req_buffer_bytes"))
        })
        .and_then(serde_json::Value::as_u64)
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(4096);
    let policy_buffer_bytes = root
        .pointer("/spec_layer/pure_spec_ast/policy_buffer_bytes")
        .or_else(|| {
            spec_ast
                .as_ref()
                .and_then(|v| v.pointer("/pure_spec_ast/policy_buffer_bytes"))
        })
        .and_then(serde_json::Value::as_u64)
        .and_then(|v| usize::try_from(v).ok())
        .unwrap_or(128);

    Ok(DossierIdentity {
        spec_id: validate_hex_64(spec_id, "spec_id")?,
        contract_id: validate_hex_64(contract_id, "contract_id")?,
        abi_id: validate_hex_64(abi_id, "abi_id")?,
        dossier_blake3: validate_hex_64(dossier_blake3, "dossier_blake3")?,
        entry_symbol,
        max_stack_bytes,
        max_text_bytes,
        req_buffer_bytes,
        policy_buffer_bytes,
    })
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, PackageError> {
    let slice = bytes
        .get(off..off + 2)
        .ok_or_else(|| PackageError::new("E_PKG_ELF_TRUNCATED", "ELF truncated reading u16"))?;
    let mut arr = [0u8; 2];
    arr.copy_from_slice(slice);
    Ok(u16::from_le_bytes(arr))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, PackageError> {
    let slice = bytes
        .get(off..off + 4)
        .ok_or_else(|| PackageError::new("E_PKG_ELF_TRUNCATED", "ELF truncated reading u32"))?;
    let mut arr = [0u8; 4];
    arr.copy_from_slice(slice);
    Ok(u32::from_le_bytes(arr))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, PackageError> {
    let slice = bytes
        .get(off..off + 8)
        .ok_or_else(|| PackageError::new("E_PKG_ELF_TRUNCATED", "ELF truncated reading u64"))?;
    let mut arr = [0u8; 8];
    arr.copy_from_slice(slice);
    Ok(u64::from_le_bytes(arr))
}

fn read_i64_le(bytes: &[u8], off: usize) -> Result<i64, PackageError> {
    Ok(i64::from_le_bytes(read_u64_le(bytes, off)?.to_le_bytes()))
}

/// Strict loader-view ELF64 PIC `.so` inspection:
/// - Verifies `ET_DYN` + `EM_X86_64`
/// - Verifies `LoaderImage<DynamicCarrier>::from_bytes` (`PT_LOAD` W^X, non-overlap)
/// - Verifies `PT_DYNAMIC` has zero `DT_NEEDED`, `DT_INIT`, `DT_FINI`, `DT_INIT_ARRAY`,
///   `DT_FINI_ARRAY`, `DT_TEXTREL`, `DT_RELA`, `DT_REL`
/// - Extracts exact loader-view symbol bytes via `noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only`
pub fn inspect_elf64_so_security(
    so_bytes: &[u8],
    fn_name: &str,
) -> Result<(ElfSecuritySummary, u64, Vec<u8>), PackageError> {
    if so_bytes.len() < 64 || so_bytes[0..4] != ELF_MAGIC {
        return Err(PackageError::new(
            "E_PKG_ELF_MAGIC",
            "input is not a valid ELF64 binary",
        ));
    }
    if so_bytes[4] != 2 || so_bytes[5] != 1 {
        return Err(PackageError::new(
            "E_PKG_ELF_CLASS",
            "expected ELF64 little-endian shared object",
        ));
    }
    let e_type = read_u16_le(so_bytes, 16)?;
    if e_type != ET_DYN {
        return Err(PackageError::new(
            "E_PKG_ELF_TYPE",
            format!("expected ET_DYN ({ET_DYN}), got e_type={e_type}"),
        ));
    }
    let e_machine = read_u16_le(so_bytes, 18)?;
    if e_machine != EM_X86_64 {
        return Err(PackageError::new(
            "E_PKG_ELF_ARCH",
            format!("expected EM_X86_64 ({EM_X86_64}), got e_machine={e_machine}"),
        ));
    }

    // 1. Cross-check via trusted noble-pcc LoaderImage<DynamicCarrier>
    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(so_bytes.to_vec(), 0).map_err(|e| {
        PackageError::new(
            "E_PKG_LOADER_IMAGE",
            format!("LoaderImage<DynamicCarrier> rejected .so: {e}"),
        )
    })?;

    // 2. Strict loader-view dynamic symbol extraction via trusted noble-pcc extractor
    let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
        so_bytes,
        fn_name,
        MAX_BOUNDARY_TEXT_BYTES,
    )
    .map_err(|e| {
        PackageError::new(
            "E_PKG_SYMBOL_EXTRACT",
            format!("loader-view dynamic symbol extraction failed for `{fn_name}`: {e}"),
        )
    })?;

    // 2b. Enforce `unverified_text_bytes == 0` across ALL `PF_X` `PT_LOAD` segments:
    //     exact certified symbol body + bounded (`<= 63` B) trailing `0xCC`/`0x90` alignment
    //     padding ONLY; zero extra executable segments, zero prefix bytes, zero non-file-backed RX.
    let exec_segs: Vec<_> = loader_img
        .pt_loads()
        .iter()
        .filter(|seg| (seg.p_flags & PF_X) != 0)
        .collect();
    if exec_segs.len() != 1 {
        return Err(PackageError::new(
            "E_PKG_UNVERIFIED_EXEC_BYTES",
            format!(
                "expected exactly 1 PF_X PT_LOAD segment for unverified_text_bytes == 0, found {}",
                exec_segs.len()
            ),
        ));
    }
    let exec_seg = exec_segs[0];
    if exec_seg.p_memsz != exec_seg.p_filesz {
        return Err(PackageError::new(
            "E_PKG_UNVERIFIED_EXEC_BYTES",
            format!(
                "PF_X PT_LOAD has non-file-backed executable bytes (p_filesz={}, p_memsz={})",
                exec_seg.p_filesz, exec_seg.p_memsz
            ),
        ));
    }
    if exec_seg.p_vaddr != extracted.vaddr {
        return Err(PackageError::new(
            "E_PKG_UNVERIFIED_EXEC_BYTES",
            format!(
                "PF_X PT_LOAD vaddr 0x{:x} != certified symbol vaddr 0x{:x} (unverified prefix bytes)",
                exec_seg.p_vaddr, extracted.vaddr
            ),
        ));
    }
    let exec_filesz = usize::try_from(exec_seg.p_filesz).map_err(|_| {
        PackageError::new("E_PKG_UNVERIFIED_EXEC_BYTES", "PF_X p_filesz overflows usize")
    })?;
    let exec_off = usize::try_from(exec_seg.p_offset).map_err(|_| {
        PackageError::new("E_PKG_UNVERIFIED_EXEC_BYTES", "PF_X p_offset overflows usize")
    })?;
    if exec_filesz < extracted.bytes.len() {
        return Err(PackageError::new(
            "E_PKG_UNVERIFIED_EXEC_BYTES",
            "PF_X PT_LOAD smaller than extracted symbol length",
        ));
    }
    let trailing_len = exec_filesz - extracted.bytes.len();
    if trailing_len > MAX_BOUNDARY_EXEC_PADDING_BYTES {
        return Err(PackageError::new(
            "E_PKG_UNVERIFIED_EXEC_BYTES",
            format!(
                "PF_X PT_LOAD contains {trailing_len} unverified trailing bytes (max alignment padding is {MAX_BOUNDARY_EXEC_PADDING_BYTES})"
            ),
        ));
    }
    let exec_end = exec_off
        .checked_add(exec_filesz)
        .filter(|&end| end <= so_bytes.len())
        .ok_or_else(|| {
            PackageError::new(
                "E_PKG_UNVERIFIED_EXEC_BYTES",
                "PF_X PT_LOAD file range out of bounds",
            )
        })?;
    let exec_slice = &so_bytes[exec_off..exec_end];
    if &exec_slice[..extracted.bytes.len()] != extracted.bytes.as_slice() {
        return Err(PackageError::new(
            "E_PKG_UNVERIFIED_EXEC_BYTES",
            "PF_X PT_LOAD body disagrees with loader-view extracted symbol bytes",
        ));
    }
    if !exec_slice[extracted.bytes.len()..]
        .iter()
        .all(|&b| b == 0xCC || b == 0x90)
    {
        return Err(PackageError::new(
            "E_PKG_UNVERIFIED_EXEC_BYTES",
            "PF_X PT_LOAD contains non-padding (non-0xCC/0x90) unverified executable bytes",
        ));
    }

    // 3. Explicit PHDR W^X and PT_DYNAMIC forbidden-tag audit
    let e_phoff = usize::try_from(read_u64_le(so_bytes, 32)?).map_err(|_| {
        PackageError::new("E_PKG_ELF_PHDR", "e_phoff overflows usize")
    })?;
    let e_phentsize = usize::from(read_u16_le(so_bytes, 54)?);
    let e_phnum = usize::from(read_u16_le(so_bytes, 56)?);
    if e_phentsize != 56 || e_phnum == 0 {
        return Err(PackageError::new(
            "E_PKG_ELF_PHDR",
            format!("invalid ELF64 PHDR table (phentsize={e_phentsize}, phnum={e_phnum})"),
        ));
    }

    let mut pt_load_count = 0usize;
    let mut wx_clean = true;
    let mut dt_needed_count = 0usize;
    let mut dt_init_present = false;
    let mut dt_fini_present = false;
    let mut dt_textrel_present = false;
    let mut dt_reloc_present = false;
    let mut dynamic_found = false;

    for i in 0..e_phnum {
        let ph = e_phoff
            .checked_add(i.saturating_mul(e_phentsize))
            .ok_or_else(|| PackageError::new("E_PKG_ELF_PHDR", "PHDR offset overflow"))?;
        let p_type = read_u32_le(so_bytes, ph)?;
        let p_flags = read_u32_le(so_bytes, ph + 4)?;
        let p_offset = usize::try_from(read_u64_le(so_bytes, ph + 8)?).map_err(|_| {
            PackageError::new("E_PKG_ELF_PHDR", "p_offset overflows usize")
        })?;
        let p_filesz = usize::try_from(read_u64_le(so_bytes, ph + 32)?).map_err(|_| {
            PackageError::new("E_PKG_ELF_PHDR", "p_filesz overflows usize")
        })?;

        if p_type == PT_LOAD {
            pt_load_count += 1;
            if (p_flags & PF_W) != 0 && (p_flags & PF_X) != 0 {
                wx_clean = false;
            }
        } else if p_type == PT_DYNAMIC {
            dynamic_found = true;
            let dyn_end = p_offset
                .checked_add(p_filesz)
                .filter(|&end| end <= so_bytes.len())
                .ok_or_else(|| {
                    PackageError::new("E_PKG_ELF_DYNAMIC", "PT_DYNAMIC out of file bounds")
                })?;
            let mut pos = p_offset;
            while pos + 16 <= dyn_end {
                let d_tag = read_i64_le(so_bytes, pos)?;
                pos += 16;
                if d_tag == DT_NULL {
                    break;
                }
                match d_tag {
                    DT_NEEDED => dt_needed_count += 1,
                    DT_INIT | DT_INIT_ARRAY => dt_init_present = true,
                    DT_FINI | DT_FINI_ARRAY => dt_fini_present = true,
                    DT_TEXTREL => dt_textrel_present = true,
                    DT_RELA | DT_REL => dt_reloc_present = true,
                    _ => {}
                }
            }
        }
    }

    if !wx_clean {
        return Err(PackageError::new(
            "E_PKG_WX_VIOLATION",
            "ELF64 PT_LOAD segment violates W^X (PF_W | PF_X set)",
        ));
    }
    if !dynamic_found {
        return Err(PackageError::new(
            "E_PKG_ELF_DYNAMIC",
            "ET_DYN shared object is missing PT_DYNAMIC",
        ));
    }
    if pt_load_count != loader_img.pt_loads().len() {
        return Err(PackageError::new(
            "E_PKG_PT_LOAD_MISMATCH",
            format!(
                "PT_LOAD count mismatch (raw={pt_load_count}, loader_image={})",
                loader_img.pt_loads().len()
            ),
        ));
    }
    if dt_needed_count > 0 || dt_init_present || dt_fini_present || dt_textrel_present || dt_reloc_present {
        return Err(PackageError::new(
            "E_PKG_DYNAMIC_FORBIDDEN_TAG",
            format!(
                "forbidden PT_DYNAMIC entries: DT_NEEDED={dt_needed_count}, DT_INIT={dt_init_present}, DT_FINI={dt_fini_present}, DT_TEXTREL={dt_textrel_present}, DT_RELOC={dt_reloc_present}"
            ),
        ));
    }

    let summary = ElfSecuritySummary {
        elf_type: "ET_DYN".to_string(),
        wx_clean,
        pt_load_count,
        dt_needed_count,
        dt_init_present,
        dt_fini_present,
        dt_textrel_present,
        dt_reloc_present,
    };
    Ok((summary, extracted.vaddr, extracted.bytes))
}

fn derive_manifest_mac_key(payload: &BoundaryManifestPayload) -> [u8; 32] {
    let key_material = format!(
        "{}|{}|{}|{}|{}",
        payload.schema,
        payload.spec_id,
        payload.contract_id,
        payload.abi_id,
        payload.dossier_blake3
    );
    blake3::derive_key(MANIFEST_MAC_KEY_CONTEXT, key_material.as_bytes())
}

fn compute_manifest_digests(
    payload: &BoundaryManifestPayload,
) -> Result<(String, String), PackageError> {
    let canon = serde_json::to_vec(payload).map_err(|e| {
        PackageError::new(
            "E_PKG_MANIFEST_SER",
            format!("failed serializing canonical manifest payload: {e}"),
        )
    })?;
    let payload_blake3 = blake3::hash(&canon).to_hex().to_string();
    let mac_key = derive_manifest_mac_key(payload);
    let keyed_mac_blake3 = blake3::keyed_hash(&mac_key, &canon).to_hex().to_string();
    Ok((payload_blake3, keyed_mac_blake3))
}

fn decode_hex_32(raw: &str, field: &str) -> Result<[u8; 32], PackageError> {
    let hex = validate_hex_64(raw, field)?;
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = match bytes[i * 2] {
            b'0'..=b'9' => bytes[i * 2] - b'0',
            b'a'..=b'f' => bytes[i * 2] - b'a' + 10,
            _ => {
                return Err(PackageError::new(
                    "E_PKG_INVALID_DIGEST",
                    format!("invalid hex in `{field}`"),
                ));
            }
        };
        let lo = match bytes[i * 2 + 1] {
            b'0'..=b'9' => bytes[i * 2 + 1] - b'0',
            b'a'..=b'f' => bytes[i * 2 + 1] - b'a' + 10,
            _ => {
                return Err(PackageError::new(
                    "E_PKG_INVALID_DIGEST",
                    format!("invalid hex in `{field}`"),
                ));
            }
        };
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

/// Compute canonical domain-separated `impl_cert_blake3` binding Layer 3 `abi_id`,
/// packaged `.so`, extracted loader-view symbol text, canonical SSA, Merkle v2 node hash,
/// and triple-kernel `ReleaseReceipt` digest.
pub fn compute_impl_cert_blake3(
    abi_id: &str,
    so_blake3: &str,
    symbol_text_blake3: &str,
    ssa_blake3: &str,
    merkle_v2_blake3: &str,
    release_receipt_blake3: &str,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(IMPL_CERT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    for part in [
        abi_id,
        so_blake3,
        symbol_text_blake3,
        ssa_blake3,
        merkle_v2_blake3,
        release_receipt_blake3,
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part.as_bytes());
        h.update(&[0u8]);
    }
    h.finalize().to_hex().to_string()
}

/// Inputs required to validate a `noble-pcc` triple-kernel receipt AND caller-pinned
/// `"noble-lms-boundary-package/v1"` LMS signature envelope against a packaged `.so`.
pub struct PccReceiptBindingInputs<'a> {
    pub fn_name: &'a str,
    pub spec_id: &'a str,
    pub contract_id: &'a str,
    pub abi_id: &'a str,
    pub dossier_blake3: &'a str,
    pub ssa_blake3: &'a str,
    pub merkle_v2_blake3: &'a str,
    pub static_stack_bound_bytes: usize,
    pub so_bytes: &'a [u8],
    pub symbol_bytes: &'a [u8],
    pub alloc_map_bytes: &'a [u8],
    pub pcc_receipt_raw: &'a [u8],
    pub pcc_receipt_filename: &'a str,
    pub lms_envelope_raw: &'a [u8],
    pub lms_envelope_filename: &'a str,
    pub expected_lms_pubkey: &'a LmsPublicKey,
}

/// Fail-closed verification of a `noble-pcc` triple-kernel receipt PLUS REQUIRED caller-pinned
/// SP 800-208 LMS `"noble-lms-boundary-package/v1"` envelope against the exact packaged `.so`,
/// loader-view symbol text, alloc map, 4-layer dossier identity, and canonical `.nssa` digest.
///
/// Recomputes `artifact_blake3` (`blake3(symbol_bytes)`), `claim_id` (`Subject::claim_id`),
/// `elf_blake3` (`blake3(so_bytes)`), `text_blake3` (`hash_pcc_text_bytes(symbol_bytes)`),
/// `impl_cert_blake3`, requires `con_ron_passed == true`, calls
/// `noble_pcc::release::UntrustedReceipt::revalidate_against(&ReleasePolicy::pinned_435(), ...)`,
/// AND verifies the 11-field `"noble-lms-boundary-package/v1"` LMS signature against
/// `expected_lms_pubkey` — ZERO `Deserialize` bypasses, ZERO `..` wildcards.
pub fn verify_pcc_receipt_for_package(
    inputs: PccReceiptBindingInputs<'_>,
) -> Result<VerifiedPccAdmission, PackageError> {
    let PccReceiptBindingInputs {
        fn_name,
        spec_id,
        contract_id,
        abi_id,
        dossier_blake3,
        ssa_blake3,
        merkle_v2_blake3,
        static_stack_bound_bytes,
        so_bytes,
        symbol_bytes,
        alloc_map_bytes,
        pcc_receipt_raw,
        pcc_receipt_filename,
        lms_envelope_raw,
        lms_envelope_filename,
        expected_lms_pubkey,
    } = inputs;

    validate_safe_filename(pcc_receipt_filename, "pcc_receipt_filename")?;
    validate_safe_filename(lms_envelope_filename, "lms_envelope_filename")?;
    let pcc_receipt_blake3 = blake3::hash(pcc_receipt_raw).to_hex().to_string();

    let receipt_val = parse_strict_json_bytes(
        pcc_receipt_raw,
        "E_PKG_PCC_RECEIPT_PARSE",
        pcc_receipt_filename,
    )?;

    let status = receipt_val
        .get("status")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| PackageError::new("E_PKG_PCC_STATUS", "PCC receipt missing `status`"))?;
    if status != "verified" {
        return Err(PackageError::new(
            "E_PKG_PCC_STATUS",
            format!("PCC receipt status `{status}` != `verified`"),
        ));
    }
    let verified_flag = receipt_val
        .get("verified")
        .and_then(serde_json::Value::as_bool)
        .ok_or_else(|| PackageError::new("E_PKG_PCC_STATUS", "PCC receipt missing `verified`"))?;
    if !verified_flag {
        return Err(PackageError::new(
            "E_PKG_PCC_STATUS",
            "PCC receipt `verified` flag is false",
        ));
    }

    let trust_model = receipt_val
        .get("trust_model")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            PackageError::new("E_PKG_PCC_TRUST_MODEL", "PCC receipt missing `trust_model`")
        })?;
    if trust_model != RELEASE_TRUST_MODEL {
        return Err(PackageError::new(
            "E_PKG_PCC_TRUST_MODEL",
            format!(
                "PCC receipt trust_model `{trust_model}` != required `{RELEASE_TRUST_MODEL}`"
            ),
        ));
    }

    let receipt_schema = receipt_val
        .get("schema")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            PackageError::new("E_PKG_PCC_SCHEMA", "PCC receipt missing `schema`")
        })?
        .to_string();

    let receipt_fn = receipt_val
        .get("fn_name")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            PackageError::new("E_PKG_PCC_FN_MISMATCH", "PCC receipt missing `fn_name`")
        })?;
    if receipt_fn != fn_name {
        return Err(PackageError::new(
            "E_PKG_PCC_FN_MISMATCH",
            format!("PCC receipt fn_name `{receipt_fn}` != packaged fn_name `{fn_name}`"),
        ));
    }

    let ind = receipt_val
        .get("independent_kernel_recheck")
        .and_then(serde_json::Value::as_object)
        .ok_or_else(|| {
            PackageError::new(
                "E_PKG_PCC_KERNEL_FAILED",
                "PCC receipt missing `independent_kernel_recheck`",
            )
        })?;
    if ind.get("nanoda_passed").and_then(serde_json::Value::as_bool) != Some(true) {
        return Err(PackageError::new(
            "E_PKG_PCC_KERNEL_FAILED",
            "PCC receipt independent_kernel_recheck.nanoda_passed != true",
        ));
    }
    let ind_stack = ind
        .get("nanoda_stack_size_bytes")
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| {
            PackageError::new(
                "E_PKG_PCC_STACK_LIMIT",
                "PCC receipt missing independent_kernel_recheck.nanoda_stack_size_bytes",
            )
        })?;
    if ind_stack != RELEASE_NANODA_STACK_BYTES {
        return Err(PackageError::new(
            "E_PKG_PCC_STACK_LIMIT",
            format!(
                "PCC receipt nanoda_stack_size_bytes ({ind_stack}) != required ({RELEASE_NANODA_STACK_BYTES})"
            ),
        ));
    }
    if ind
        .get("leanchecker_paranoid_passed")
        .and_then(serde_json::Value::as_bool)
        != Some(true)
    {
        return Err(PackageError::new(
            "E_PKG_PCC_KERNEL_FAILED",
            "PCC receipt independent_kernel_recheck.leanchecker_paranoid_passed != true",
        ));
    }
    if ind
        .get("con_ron_passed")
        .and_then(serde_json::Value::as_bool)
        != Some(true)
    {
        return Err(PackageError::new(
            "E_PKG_PCC_KERNEL_FAILED",
            "PCC receipt independent_kernel_recheck.con_ron_passed != true (missing or false)",
        ));
    }

    let receipt_ssa = receipt_val
        .get("ssa_blake3")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| {
            PackageError::new("E_PKG_PCC_DIGEST_MISMATCH", "PCC receipt missing `ssa_blake3`")
        })?;
    if receipt_ssa != ssa_blake3 {
        return Err(PackageError::new(
            "E_PKG_PCC_DIGEST_MISMATCH",
            format!(
                "PCC receipt ssa_blake3 `{receipt_ssa}` != compiled canonical_ssa_blake3 `{ssa_blake3}`"
            ),
        ));
    }

    let stmt_blake3 = validate_hex_64(
        receipt_val
            .get("stmt_blake3")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                PackageError::new("E_PKG_PCC_DIGEST_MISMATCH", "PCC receipt missing `stmt_blake3`")
            })?,
        "stmt_blake3",
    )?;
    let semantics_blake3 = validate_hex_64(
        receipt_val
            .get("semantics_blake3")
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| {
                PackageError::new(
                    "E_PKG_PCC_DIGEST_MISMATCH",
                    "PCC receipt missing `semantics_blake3`",
                )
            })?,
        "semantics_blake3",
    )?;

    let release_receipt_val = receipt_val
        .get("release_receipt")
        .cloned()
        .ok_or_else(|| {
            PackageError::new(
                "E_PKG_MISSING_RELEASE_RECEIPT",
                "PCC receipt missing embedded v2 triple-kernel `release_receipt`",
            )
        })?;
    let untrusted_release: UntrustedReceipt = serde_json::from_value(release_receipt_val.clone())
        .map_err(|e| {
        PackageError::new(
            "E_PKG_PCC_RECEIPT_INVALID",
            format!("failed parsing embedded `release_receipt` as UntrustedReceipt: {e}"),
        )
    })?;

    let actual_so_blake3 = blake3::hash(so_bytes).to_hex().to_string();
    let actual_sym_raw_b3 = *blake3::hash(symbol_bytes).as_bytes();
    let actual_sym_raw_hex = blake3::Hash::from_bytes(actual_sym_raw_b3)
        .to_hex()
        .to_string();
    let actual_pcc_text_hex = hash_pcc_text_bytes(symbol_bytes);
    let actual_alloc_b3 = *blake3::hash(alloc_map_bytes).as_bytes();
    let actual_alloc_hex = blake3::Hash::from_bytes(actual_alloc_b3)
        .to_hex()
        .to_string();

    if let Some(elf_b3_str) = receipt_val
        .get("elf_blake3")
        .and_then(serde_json::Value::as_str)
        .filter(|s| !s.is_empty())
    {
        if elf_b3_str != actual_so_blake3 {
            return Err(PackageError::new(
                "E_PKG_PCC_DIGEST_MISMATCH",
                format!(
                    "PCC receipt elf_blake3 `{elf_b3_str}` != packaged .so blake3 `{actual_so_blake3}`"
                ),
            ));
        }
    }

    let ssa_b3 = decode_hex_32(ssa_blake3, "ssa_blake3")?;
    let stmt_b3 = decode_hex_32(&stmt_blake3, "stmt_blake3")?;
    let source_closure_b3 =
        decode_hex_32(&untrusted_release.source_closure_blake3, "source_closure_blake3")?;

    let expected_claim_id = match untrusted_release.subject_kind.as_str() {
        "store_world_regalloc" => {
            let rec_raw = receipt_val
                .get("raw_text_blake3")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    PackageError::new(
                        "E_PKG_PCC_DIGEST_MISMATCH",
                        "regalloc PCC receipt missing `raw_text_blake3`",
                    )
                })?;
            if rec_raw != actual_sym_raw_hex {
                return Err(PackageError::new(
                    "E_PKG_PCC_DIGEST_MISMATCH",
                    format!(
                        "PCC receipt raw_text_blake3 `{rec_raw}` != .so symbol blake3 `{actual_sym_raw_hex}`"
                    ),
                ));
            }
            let rec_text = receipt_val
                .get("elf_text_blake3")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    PackageError::new(
                        "E_PKG_PCC_DIGEST_MISMATCH",
                        "regalloc PCC receipt missing `elf_text_blake3`",
                    )
                })?;
            if rec_text != actual_pcc_text_hex {
                return Err(PackageError::new(
                    "E_PKG_PCC_DIGEST_MISMATCH",
                    format!(
                        "PCC receipt elf_text_blake3 `{rec_text}` != .so pcc text_blake3 `{actual_pcc_text_hex}`"
                    ),
                ));
            }
            let rec_alloc = receipt_val
                .get("alloc_map_blake3")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    PackageError::new(
                        "E_PKG_PCC_DIGEST_MISMATCH",
                        "regalloc PCC receipt missing `alloc_map_blake3`",
                    )
                })?;
            if rec_alloc != actual_alloc_hex {
                return Err(PackageError::new(
                    "E_PKG_PCC_DIGEST_MISMATCH",
                    format!(
                        "PCC receipt alloc_map_blake3 `{rec_alloc}` != packaged alloc_map blake3 `{actual_alloc_hex}`"
                    ),
                ));
            }
            if untrusted_release.source_closure_blake3
                != PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC
            {
                return Err(PackageError::new(
                    "E_PKG_PCC_SOURCE_CLOSURE",
                    format!(
                        "regalloc release_receipt source_closure_blake3 `{}` != compiled-in pin `{PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC}`",
                        untrusted_release.source_closure_blake3
                    ),
                ));
            }
            Subject::StoreWorldRegalloc {
                fn_name: fn_name.to_string(),
                ssa_blake3: ssa_b3,
                alloc_map_blake3: actual_alloc_b3,
                elf_text_blake3: actual_sym_raw_b3,
                stmt_blake3: stmt_b3,
            }
            .claim_id(&source_closure_b3)
        }
        "store_world" => {
            let rec_elf = receipt_val
                .get("elf_blake3")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    PackageError::new(
                        "E_PKG_PCC_DIGEST_MISMATCH",
                        "store_world PCC receipt missing `elf_blake3`",
                    )
                })?;
            if rec_elf != actual_so_blake3 {
                return Err(PackageError::new(
                    "E_PKG_PCC_DIGEST_MISMATCH",
                    format!(
                        "PCC receipt elf_blake3 `{rec_elf}` != packaged .so blake3 `{actual_so_blake3}`"
                    ),
                ));
            }
            let rec_raw = receipt_val
                .get("raw_linked_text_blake3")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    PackageError::new(
                        "E_PKG_PCC_DIGEST_MISMATCH",
                        "store_world PCC receipt missing `raw_linked_text_blake3`",
                    )
                })?;
            if rec_raw != actual_sym_raw_hex {
                return Err(PackageError::new(
                    "E_PKG_PCC_DIGEST_MISMATCH",
                    format!(
                        "PCC receipt raw_linked_text_blake3 `{rec_raw}` != .so symbol blake3 `{actual_sym_raw_hex}`"
                    ),
                ));
            }
            let rec_text = receipt_val
                .get("linked_text_blake3")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    PackageError::new(
                        "E_PKG_PCC_DIGEST_MISMATCH",
                        "store_world PCC receipt missing `linked_text_blake3`",
                    )
                })?;
            if rec_text != actual_pcc_text_hex {
                return Err(PackageError::new(
                    "E_PKG_PCC_DIGEST_MISMATCH",
                    format!(
                        "PCC receipt linked_text_blake3 `{rec_text}` != .so pcc text_blake3 `{actual_pcc_text_hex}`"
                    ),
                ));
            }
            if untrusted_release.source_closure_blake3 != PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD
            {
                return Err(PackageError::new(
                    "E_PKG_PCC_SOURCE_CLOSURE",
                    format!(
                        "store_world release_receipt source_closure_blake3 `{}` != compiled-in pin `{PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD}`",
                        untrusted_release.source_closure_blake3
                    ),
                ));
            }
            Subject::StoreWorld {
                fn_name: fn_name.to_string(),
                ssa_blake3: ssa_b3,
                elf_text_blake3: actual_sym_raw_b3,
                stmt_blake3: stmt_b3,
            }
            .claim_id(&source_closure_b3)
        }
        other => {
            return Err(PackageError::new(
                "E_PKG_PCC_UNSUPPORTED_SUBJECT",
                format!("unsupported PCC release_receipt subject_kind `{other}`"),
            ));
        }
    };

    let policy = ReleasePolicy::pinned_435();
    let validated = untrusted_release
        .revalidate_against(&policy, actual_sym_raw_b3, expected_claim_id)
        .map_err(|denial| {
            PackageError::new(
                "E_PKG_PCC_RECEIPT_INVALID",
                format!("noble-pcc ReleaseReceipt revalidation failed: {denial}"),
            )
        })?;

    if let Some(top_rb3) = receipt_val
        .get("release_receipt_blake3")
        .and_then(serde_json::Value::as_str)
    {
        if top_rb3 != validated.receipt_blake3() {
            return Err(PackageError::new(
                "E_PKG_PCC_DIGEST_MISMATCH",
                format!(
                    "PCC receipt top-level release_receipt_blake3 `{top_rb3}` != validated `{}`",
                    validated.receipt_blake3()
                ),
            ));
        }
    }

    let impl_cert_blake3 = compute_impl_cert_blake3(
        abi_id,
        &actual_so_blake3,
        &actual_sym_raw_hex,
        ssa_blake3,
        merkle_v2_blake3,
        validated.receipt_blake3(),
    );

    // REQUIRED caller-pinned SP 800-208 LMS `"noble-lms-boundary-package/v1"` envelope verification
    // binding ALL 11 fields:
    // (spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3,
    //  merkle_v2_blake3, static_stack_bound_bytes, receipt_blake3, symbol_text_blake3, claim_id).
    let lms_val = parse_strict_json_bytes(
        lms_envelope_raw,
        "E_PKG_LMS_INVALID",
        lms_envelope_filename,
    )?;
    let lms_envelope: UntrustedBoundaryPackageLmsEnvelope =
        serde_json::from_value(lms_val).map_err(|e| {
            PackageError::new(
                "E_PKG_LMS_INVALID",
                format!("invalid UntrustedBoundaryPackageLmsEnvelope: {e}"),
            )
        })?;
    let UntrustedBoundaryPackageLmsEnvelope {
        schema: ref lms_schema,
        signature_kind: ref lms_sig_kind,
        spec_id: ref lms_spec_id,
        contract_id: ref lms_contract_id,
        abi_id: ref lms_abi_id,
        dossier_blake3: ref lms_dossier_b3,
        so_blake3: ref lms_so_b3,
        impl_cert_blake3: ref lms_impl_cert_b3,
        merkle_v2_blake3: ref lms_merkle_v2_b3,
        static_stack_bound_bytes: lms_stack_bound,
        receipt_blake3: ref lms_receipt_b3,
        symbol_text_blake3: ref lms_sym_b3,
        claim_id: ref lms_claim_id,
        lms_signature_hex: ref lms_sig_hex,
    } = lms_envelope;

    if lms_schema != BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        return Err(PackageError::new(
            "E_PKG_LMS_INVALID",
            format!(
                "LMS envelope schema `{lms_schema}` != required `{BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA}`"
            ),
        ));
    }
    if lms_sig_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND {
        return Err(PackageError::new(
            "E_PKG_LMS_INVALID",
            format!(
                "LMS envelope signature_kind `{lms_sig_kind}` != required `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}`"
            ),
        ));
    }

    let claim_id_hex = validated.claim_id_hex();
    let static_stack_u64 = u64::try_from(static_stack_bound_bytes).map_err(|_| {
        PackageError::new("E_PKG_LMS_INVALID", "static_stack_bound_bytes overflows u64")
    })?;
    if lms_spec_id != spec_id
        || lms_contract_id != contract_id
        || lms_abi_id != abi_id
        || lms_dossier_b3 != dossier_blake3
        || lms_so_b3 != &actual_so_blake3
        || lms_impl_cert_b3 != &impl_cert_blake3
        || lms_merkle_v2_b3 != merkle_v2_blake3
        || lms_stack_bound != static_stack_u64
        || lms_receipt_b3 != validated.receipt_blake3()
        || lms_sym_b3 != &actual_sym_raw_hex
        || lms_claim_id != &claim_id_hex
    {
        return Err(PackageError::new(
            "E_PKG_LMS_BINDING_MISMATCH",
            "LMS boundary-package envelope fields disagree with recomputed package identity/proof bindings",
        ));
    }

    let spec_id_arr = decode_hex_32(spec_id, "spec_id")?;
    let contract_id_arr = decode_hex_32(contract_id, "contract_id")?;
    let abi_id_arr = decode_hex_32(abi_id, "abi_id")?;
    let dossier_b3_arr = decode_hex_32(dossier_blake3, "dossier_blake3")?;
    let so_b3_arr = *blake3::hash(so_bytes).as_bytes();
    let impl_cert_arr = decode_hex_32(&impl_cert_blake3, "impl_cert_blake3")?;
    let merkle_v2_arr = decode_hex_32(merkle_v2_blake3, "merkle_v2_blake3")?;
    let receipt_b3_arr = decode_hex_32(validated.receipt_blake3(), "receipt_blake3")?;

    let signing_msg = canonical_boundary_package_signing_message(&BoundaryPackageSigningInputs {
        spec_id: spec_id_arr,
        contract_id: contract_id_arr,
        abi_id: abi_id_arr,
        dossier_blake3: dossier_b3_arr,
        so_blake3: so_b3_arr,
        impl_cert_blake3: impl_cert_arr,
        merkle_v2_blake3: merkle_v2_arr,
        static_stack_bound_bytes: static_stack_u64,
        receipt_blake3: receipt_b3_arr,
        symbol_text_blake3: actual_sym_raw_b3,
        claim_id: expected_claim_id,
    });
    let sig = LmsSignature::from_hex(lms_sig_hex).map_err(|e| {
        PackageError::new(
            "E_PKG_LMS_INVALID",
            format!("malformed LMS signature in boundary-package envelope: {e}"),
        )
    })?;
    let verified_lms = verify_lms_signature(expected_lms_pubkey, &sig, &signing_msg).map_err(
        |e| {
            PackageError::new(
                "E_PKG_LMS_INVALID",
                format!("LMS boundary-package signature verification failed: {e}"),
            )
        },
    )?;

    let wire = BoundaryPccAdmissionWire {
        receipt_schema,
        subject_kind: validated.subject_kind().to_string(),
        trust_model: validated.trust_model().to_string(),
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        stmt_blake3,
        semantics_blake3,
        pcc_receipt_filename: pcc_receipt_filename.to_string(),
        pcc_receipt_blake3,
        release_receipt_blake3: validated.receipt_blake3().to_string(),
        release_receipt: release_receipt_val,
        lms_envelope_filename: lms_envelope_filename.to_string(),
        lms_envelope_blake3: blake3::hash(lms_envelope_raw).to_hex().to_string(),
        lms_pubkey_hex: expected_lms_pubkey.to_hex(),
        lms_leaf_index_q: verified_lms.leaf_index_q(),
        lms_envelope,
    };

    Ok(VerifiedPccAdmission {
        wire,
        impl_cert_blake3,
        claim_id_hex,
    })
}

/// Render a drop-in C header with exact System V AMD64 signature & ABI bounds.
pub fn render_boundary_c_header(
    art: &RegallocStoreWorldArtifact,
    dossier: &DossierIdentity,
) -> String {
    render_boundary_c_header_with_admission(
        &art.fn_name,
        &art.ssa_blake3,
        art.static_stack_bound_bytes,
        art.text_len,
        dossier,
        UNVERIFIED_BUILD_ARTIFACT_STATUS,
        None,
    )
}

fn render_boundary_c_header_with_admission(
    fn_name: &str,
    ssa_blake3: &str,
    static_stack_bound_bytes: usize,
    text_len: usize,
    dossier: &DossierIdentity,
    admission_status: &str,
    impl_cert_blake3: Option<&str>,
) -> String {
    let guard = format!(
        "NOBLE_BOUNDARY_{}_H",
        fn_name
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_uppercase() } else { '_' })
            .collect::<String>()
    );
    let cert_line = match impl_cert_blake3 {
        Some(cert) => format!(
            " *   impl_cert:      {cert}\n *   (Certified via noble-pcc triple-kernel ReleaseReceipt.)\n"
        ),
        None => " *   (Requires independent noble-pcc certification before production admission.)\n"
            .to_string(),
    };
    format!(
        "/* Auto-generated by noble-package ({BOUNDARY_PACKAGE_SCHEMA})\n\
         * Admission status: {admission_status}\n\
         {cert_line}\
         *\n\
         * 4-Layer Behavioral Identity:\n\
         *   spec_id:        {spec_id}\n\
         *   contract_id:    {contract_id}\n\
         *   abi_id:         {abi_id}\n\
         *   dossier_blake3: {dossier_blake3}\n\
         *   ssa_blake3:     {ssa_blake3}\n\
         */\n\
         #ifndef {guard}\n\
         #define {guard}\n\
         \n\
         #include <stddef.h>\n\
         #include <stdint.h>\n\
         \n\
         #ifdef __cplusplus\n\
         extern \"C\" {{\n\
         #endif\n\
         \n\
         #define NOBLE_BOUNDARY_REQ_BUF_BYTES     {req_bytes}u\n\
         #define NOBLE_BOUNDARY_POLICY_BUF_BYTES  {policy_bytes}u\n\
         #define NOBLE_BOUNDARY_STACK_BOUND_BYTES {stack_bytes}u\n\
         #define NOBLE_BOUNDARY_TEXT_BYTES        {text_bytes}u\n\
         \n\
         /* System V AMD64 4-arg StoreWorld ABI (rdi, rsi, rdx, rcx -> rax).\n\
          * Caller MUST supply {req_bytes} B readable `req` and {policy_bytes} B writable `policy` buffers.\n\
          * `req` is never mutated by the gatekeeper; audit results are written to `policy[96..128)`.\n\
          */\n\
         int64_t {fn_name}(\n\
             const uint8_t *req,\n\
             uint8_t *policy,\n\
             int64_t req_len,\n\
             int64_t flags\n\
         );\n\
         \n\
         #ifdef __cplusplus\n\
         }}\n\
         #endif\n\
         \n\
         #endif /* {guard} */\n",
        spec_id = dossier.spec_id,
        contract_id = dossier.contract_id,
        abi_id = dossier.abi_id,
        dossier_blake3 = dossier.dossier_blake3,
        ssa_blake3 = ssa_blake3,
        req_bytes = dossier.req_buffer_bytes,
        policy_bytes = dossier.policy_buffer_bytes,
        stack_bytes = static_stack_bound_bytes,
        text_bytes = text_len,
        fn_name = fn_name,
    )
}

/// Compile a StoreWorld `.nssa` file and package it into a drop-in `.so` bundle directory
/// (honest `"unverified-build-artifact"` when no PCC receipt is supplied).
pub fn build_boundary_package(
    ssa_path: &Path,
    dossier_path: &Path,
    out_dir: &Path,
) -> Result<BoundaryPackageBuildReport, PackageError> {
    build_boundary_package_with_admission(ssa_path, dossier_path, out_dir, None)
}

/// Compile (or package a pre-certified `.so`) for a StoreWorld `.nssa` file into a drop-in
/// `boundary-package/v1` bundle directory.
///
/// Emits `"admission_status": "triple-kernel-admitted"` ONLY when `admission` supplies a genuine,
/// digest-verified `noble-pcc` triple-kernel receipt matching the exact packaged `.so`, symbol
/// text, canonical `.nssa` digest, `RELEASE_TRUST_MODEL`, `nanoda_stack_size_bytes == 8_388_608`,
/// and optional LMS envelope. Otherwise emits honest `"unverified-build-artifact"`.
pub fn build_boundary_package_with_admission(
    ssa_path: &Path,
    dossier_path: &Path,
    out_dir: &Path,
    admission: Option<BoundaryAdmissionInputs<'_>>,
) -> Result<BoundaryPackageBuildReport, PackageError> {
    let ssa_src = fs::read_to_string(ssa_path).map_err(|e| {
        PackageError::new(
            "E_PKG_SSA_IO",
            format!("failed reading `.nssa` file `{}`: {e}", ssa_path.display()),
        )
    })?;
    let dossier = parse_dossier_identity(dossier_path)?;

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_sw = parse_store_world_ssa(&ssa_src, &reg).map_err(|e| {
        PackageError::new(
            "E_PKG_SSA_PARSE",
            format!("failed parsing StoreWorld `.nssa`: {e}"),
        )
    })?;
    let merkle_node = hash_store_world_as_merkle_v2(&parsed_sw).map_err(|e| {
        PackageError::new(
            "E_PKG_MERKLE",
            format!("failed computing StoreWorld Merkle v2 digest: {e}"),
        )
    })?;
    let merkle_v2_blake3 = merkle_node.merkle_blake3.as_str().to_string();

    let art = compile_store_world_ssa_regalloc(&ssa_src, None).map_err(|e| {
        PackageError::new(
            "E_PKG_COMPILE",
            format!("failed compiling StoreWorld `.nssa`: {e}"),
        )
    })?;

    let so_bytes =
        if let Some(prebuilt_path) = admission.as_ref().and_then(|a| a.prebuilt_so_path) {
            fs::read(prebuilt_path).map_err(|e| {
                PackageError::new(
                    "E_PKG_SO_IO",
                    format!(
                        "failed reading prebuilt `.so` `{}`: {e}",
                        prebuilt_path.display()
                    ),
                )
            })?
        } else {
            art.elf_bytes.clone()
        };
    let static_stack_bound_bytes = art.static_stack_bound_bytes;
    let frame_bytes = art.frame_bytes;
    let saved_callee_regs = art.saved_callee_regs.clone();

    if let Some(expected_sym) = dossier.entry_symbol.as_deref() {
        if expected_sym != art.fn_name {
            return Err(PackageError::new(
                "E_PKG_SYMBOL_MISMATCH",
                format!(
                    "dossier entry_symbol `{expected_sym}` != compiled `.nssa` fn_name `{}`",
                    art.fn_name
                ),
            ));
        }
    }

    // Self-check the `.so` via strict loader-view ELF64 audit (including unverified_text_bytes == 0)
    // and enforce exact compiled symbol-byte match (even for `--prebuilt-so`: zero hardcoded
    // `saved_callee_regs` or un-regallocated stack-bound fallbacks!).
    let (elf_security, symbol_vaddr, extracted_text) =
        inspect_elf64_so_security(&so_bytes, &art.fn_name)?;
    if extracted_text != art.text_bytes {
        return Err(PackageError::new(
            "E_PKG_SYMBOL_BYTES_MISMATCH",
            "extracted loader-view symbol bytes differ from compiled regalloc text_bytes",
        ));
    }

    if let Some(max_stack) = dossier.max_stack_bytes {
        if static_stack_bound_bytes > max_stack {
            return Err(PackageError::new(
                "E_PKG_STACK_BOUND",
                format!(
                    "compiled static_stack_bound_bytes ({static_stack_bound_bytes}) exceeds dossier ABI max_stack_bytes ({max_stack})"
                ),
            ));
        }
    }
    if let Some(max_text) = dossier.max_text_bytes {
        if extracted_text.len() > max_text {
            return Err(PackageError::new(
                "E_PKG_TEXT_BOUND",
                format!(
                    "compiled text_len ({}) exceeds dossier ABI max_text_bytes ({max_text})",
                    extracted_text.len()
                ),
            ));
        }
    }

    let so_filename = format!("{}.so", art.fn_name);
    let header_filename = format!("{}.h", art.fn_name);
    let alloc_map_filename = format!("{}.alloc_map.json", art.fn_name);
    validate_safe_filename(&so_filename, "so_filename")?;
    validate_safe_filename(&header_filename, "header_filename")?;
    validate_safe_filename(&alloc_map_filename, "alloc_map_filename")?;

    let alloc_map_json = serde_json::to_string_pretty(&art.alloc_map).map_err(|e| {
        PackageError::new(
            "E_PKG_ALLOC_MAP_SER",
            format!("failed serializing alloc_map JSON: {e}"),
        )
    })? + "\n";

    // Strictly verify PCC triple-kernel receipt + REQUIRED caller-pinned LMS envelope if supplied.
    let mut pcc_receipt_bytes_opt: Option<Vec<u8>> = None;
    let mut lms_envelope_bytes_opt: Option<Vec<u8>> = None;
    let verified_admission: Option<VerifiedPccAdmission> = if let Some(adm) = admission {
        let expected_lms_pubkey = LmsPublicKey::from_hex(adm.lms_pubkey_hex).map_err(|e| {
            PackageError::new("E_PKG_LMS_INVALID", format!("invalid caller-pinned LMS public key: {e}"))
        })?;
        let pcc_raw = fs::read(adm.pcc_receipt_path).map_err(|e| {
            PackageError::new(
                "E_PKG_PCC_RECEIPT_IO",
                format!(
                    "failed reading PCC receipt `{}`: {e}",
                    adm.pcc_receipt_path.display()
                ),
            )
        })?;
        let lms_raw = fs::read(adm.lms_envelope_path).map_err(|e| {
            PackageError::new(
                "E_PKG_LMS_IO",
                format!(
                    "failed reading LMS envelope `{}`: {e}",
                    adm.lms_envelope_path.display()
                ),
            )
        })?;
        let verified = verify_pcc_receipt_for_package(PccReceiptBindingInputs {
            fn_name: &art.fn_name,
            spec_id: &dossier.spec_id,
            contract_id: &dossier.contract_id,
            abi_id: &dossier.abi_id,
            dossier_blake3: &dossier.dossier_blake3,
            ssa_blake3: &art.ssa_blake3,
            merkle_v2_blake3: &merkle_v2_blake3,
            static_stack_bound_bytes,
            so_bytes: &so_bytes,
            symbol_bytes: &extracted_text,
            alloc_map_bytes: alloc_map_json.as_bytes(),
            pcc_receipt_raw: &pcc_raw,
            pcc_receipt_filename: "pcc-receipt.json",
            lms_envelope_raw: &lms_raw,
            lms_envelope_filename: "lms-envelope.json",
            expected_lms_pubkey: &expected_lms_pubkey,
        })?;
        pcc_receipt_bytes_opt = Some(pcc_raw);
        lms_envelope_bytes_opt = Some(lms_raw);
        Some(verified)
    } else {
        None
    };

    let (admission_status, trust_role, impl_cert_blake3, pcc_admission_wire) =
        match verified_admission.as_ref() {
            Some(v) => (
                TRIPLE_KERNEL_ADMITTED_STATUS.to_string(),
                "triple_kernel_pcc_admitted_boundary_artifact".to_string(),
                Some(v.impl_cert_blake3().to_string()),
                Some(v.wire().clone()),
            ),
            None => (
                UNVERIFIED_BUILD_ARTIFACT_STATUS.to_string(),
                "untrusted_build_artifact_requires_noble_pcc_certification".to_string(),
                None,
                None,
            ),
        };

    let header_text = render_boundary_c_header_with_admission(
        &art.fn_name,
        &art.ssa_blake3,
        static_stack_bound_bytes,
        extracted_text.len(),
        &dossier,
        &admission_status,
        impl_cert_blake3.as_deref(),
    );

    let so_blake3 = blake3::hash(&so_bytes).to_hex().to_string();
    let symbol_text_blake3 = blake3::hash(&extracted_text).to_hex().to_string();
    let alloc_map_blake3 = blake3::hash(alloc_map_json.as_bytes()).to_hex().to_string();
    let header_blake3 = blake3::hash(header_text.as_bytes()).to_hex().to_string();

    let payload = BoundaryManifestPayload {
        schema: BOUNDARY_PACKAGE_SCHEMA.to_string(),
        admission_status: admission_status.clone(),
        trust_role,
        fn_name: art.fn_name.clone(),
        so_filename: so_filename.clone(),
        header_filename: header_filename.clone(),
        alloc_map_filename: alloc_map_filename.clone(),
        spec_id: dossier.spec_id.clone(),
        contract_id: dossier.contract_id.clone(),
        abi_id: dossier.abi_id.clone(),
        dossier_blake3: dossier.dossier_blake3.clone(),
        ssa_blake3: art.ssa_blake3.clone(),
        merkle_v2_blake3: merkle_v2_blake3.clone(),
        so_blake3: so_blake3.clone(),
        so_size_bytes: so_bytes.len(),
        symbol_vaddr,
        symbol_text_len: extracted_text.len(),
        symbol_text_blake3: symbol_text_blake3.clone(),
        alloc_map_blake3,
        header_blake3,
        static_stack_bound_bytes,
        frame_bytes,
        saved_callee_regs,
        elf_security,
        impl_cert_blake3: impl_cert_blake3.clone(),
        pcc_admission: pcc_admission_wire,
    };

    let (payload_blake3, keyed_mac_blake3) = compute_manifest_digests(&payload)?;
    let mut export_aliases = BTreeMap::new();
    let alias_target = impl_cert_blake3
        .clone()
        .unwrap_or_else(|| merkle_v2_blake3.clone());
    export_aliases.insert(art.fn_name.clone(), alias_target);

    let envelope = BoundaryManifestEnvelope {
        payload,
        payload_blake3: payload_blake3.clone(),
        keyed_mac_blake3: keyed_mac_blake3.clone(),
        export_aliases: export_aliases.clone(),
    };
    let manifest_json = serde_json::to_string_pretty(&envelope).map_err(|e| {
        PackageError::new(
            "E_PKG_MANIFEST_SER",
            format!("failed serializing manifest JSON: {e}"),
        )
    })? + "\n";

    fs::create_dir_all(out_dir).map_err(|e| {
        PackageError::new(
            "E_PKG_OUT_IO",
            format!("failed creating out_dir `{}`: {e}", out_dir.display()),
        )
    })?;

    let so_path = out_dir.join(&so_filename);
    let header_path = out_dir.join(&header_filename);
    let alloc_map_path = out_dir.join(&alloc_map_filename);
    let manifest_path = out_dir.join("boundary-manifest.json");

    fs::write(&so_path, &so_bytes).map_err(|e| {
        PackageError::new("E_PKG_OUT_IO", format!("failed writing `{}`: {e}", so_path.display()))
    })?;
    fs::write(&header_path, header_text.as_bytes()).map_err(|e| {
        PackageError::new(
            "E_PKG_OUT_IO",
            format!("failed writing `{}`: {e}", header_path.display()),
        )
    })?;
    fs::write(&alloc_map_path, alloc_map_json.as_bytes()).map_err(|e| {
        PackageError::new(
            "E_PKG_OUT_IO",
            format!("failed writing `{}`: {e}", alloc_map_path.display()),
        )
    })?;
    if let Some(pcc_bytes) = pcc_receipt_bytes_opt {
        fs::write(out_dir.join("pcc-receipt.json"), &pcc_bytes).map_err(|e| {
            PackageError::new("E_PKG_OUT_IO", format!("failed writing pcc-receipt.json: {e}"))
        })?;
    }
    if let Some(lms_bytes) = lms_envelope_bytes_opt {
        fs::write(out_dir.join("lms-envelope.json"), &lms_bytes).map_err(|e| {
            PackageError::new("E_PKG_OUT_IO", format!("failed writing lms-envelope.json: {e}"))
        })?;
    }
    fs::write(&manifest_path, manifest_json.as_bytes()).map_err(|e| {
        PackageError::new(
            "E_PKG_OUT_IO",
            format!("failed writing `{}`: {e}", manifest_path.display()),
        )
    })?;

    Ok(BoundaryPackageBuildReport {
        status: "ok".to_string(),
        admission_status,
        fn_name: art.fn_name,
        out_dir: out_dir.display().to_string(),
        so_path: so_path.display().to_string(),
        header_path: header_path.display().to_string(),
        alloc_map_path: alloc_map_path.display().to_string(),
        manifest_path: manifest_path.display().to_string(),
        spec_id: dossier.spec_id,
        contract_id: dossier.contract_id,
        abi_id: dossier.abi_id,
        dossier_blake3: dossier.dossier_blake3,
        ssa_blake3: art.ssa_blake3,
        merkle_v2_blake3,
        so_blake3,
        symbol_text_len: extracted_text.len(),
        symbol_text_blake3,
        static_stack_bound_bytes,
        payload_blake3,
        keyed_mac_blake3,
        impl_cert_blake3,
        release_receipt_blake3: verified_admission
            .as_ref()
            .map(|v| v.release_receipt_blake3().to_string()),
        export_aliases,
    })
}

/// Fail-closed verification of a `boundary-package/v1` bundle directory.
/// Verifies strict duplicate-key-free JSON (`#[serde(deny_unknown_fields)]`), manifest integrity
/// (canonical BLAKE3 + keyed MAC), honest `admission_status`, exact ELF64 loader-view symbol
/// extraction, `PT_LOAD` W^X, `unverified_text_bytes == 0`, zero `DT_NEEDED`/`DT_INIT`/
/// `DT_FINI`/`DT_TEXTREL`, exact BLAKE3 match for `.so`, symbol bytes, header, and alloc_map,
/// AND — when `"triple-kernel-admitted"` — requires an explicit caller-pinned
/// `expected_lms_pubkey: Some(&LmsPublicKey)` (NEVER reading the trusted pubkey from the
/// untrusted manifest!) and re-validates BOTH the `noble-pcc` triple-kernel `ReleaseReceipt`
/// AND the 11-field `"noble-lms-boundary-package/v1"` LMS signature envelope fail-closed!
pub fn verify_boundary_manifest(
    bundle_dir: &Path,
    expected_lms_pubkey: Option<&LmsPublicKey>,
) -> Result<BoundaryManifestVerifyReport, PackageError> {
    let manifest_path: PathBuf = bundle_dir.join("boundary-manifest.json");
    let raw_manifest = fs::read_to_string(&manifest_path).map_err(|e| {
        PackageError::new(
            "E_PKG_MANIFEST_IO",
            format!("failed reading `{}`: {e}", manifest_path.display()),
        )
    })?;
    let env = parse_boundary_manifest_envelope(&raw_manifest)?;

    if env.payload.schema != BOUNDARY_PACKAGE_SCHEMA {
        return Err(PackageError::new(
            "E_PKG_SCHEMA_MISMATCH",
            format!(
                "unexpected schema `{}` (expected `{BOUNDARY_PACKAGE_SCHEMA}`)",
                env.payload.schema
            ),
        ));
    }

    let is_admitted = match env.payload.admission_status.as_str() {
        UNVERIFIED_BUILD_ARTIFACT_STATUS => {
            if env.payload.pcc_admission.is_some() || env.payload.impl_cert_blake3.is_some() {
                return Err(PackageError::new(
                    "E_PKG_FORGED_ADMISSION_STATUS",
                    "unverified-build-artifact manifest must not carry pcc_admission or impl_cert_blake3",
                ));
            }
            false
        }
        TRIPLE_KERNEL_ADMITTED_STATUS => true,
        other => {
            return Err(PackageError::new(
                "E_PKG_FORGED_ADMISSION_STATUS",
                format!(
                    "manifest admission_status `{other}` is forbidden for boundary-package/v1 (must be `{UNVERIFIED_BUILD_ARTIFACT_STATUS}` or `{TRIPLE_KERNEL_ADMITTED_STATUS}`)"
                ),
            ));
        }
    };

    // Validate all digest formats and safe filenames before touching disk.
    let _ = validate_hex_64(&env.payload.spec_id, "spec_id")?;
    let _ = validate_hex_64(&env.payload.contract_id, "contract_id")?;
    let _ = validate_hex_64(&env.payload.abi_id, "abi_id")?;
    let _ = validate_hex_64(&env.payload.dossier_blake3, "dossier_blake3")?;
    let _ = validate_hex_64(&env.payload.ssa_blake3, "ssa_blake3")?;
    let _ = validate_hex_64(&env.payload.merkle_v2_blake3, "merkle_v2_blake3")?;
    let _ = validate_hex_64(&env.payload.so_blake3, "so_blake3")?;
    let _ = validate_hex_64(&env.payload.symbol_text_blake3, "symbol_text_blake3")?;
    let _ = validate_hex_64(&env.payload.alloc_map_blake3, "alloc_map_blake3")?;
    let _ = validate_hex_64(&env.payload.header_blake3, "header_blake3")?;
    validate_safe_filename(&env.payload.so_filename, "so_filename")?;
    validate_safe_filename(&env.payload.header_filename, "header_filename")?;
    validate_safe_filename(&env.payload.alloc_map_filename, "alloc_map_filename")?;

    // 1. Recompute canonical payload BLAKE3 & keyed MAC (rejects any 1-bit manifest tamper)
    let (expected_payload_b3, expected_mac_b3) = compute_manifest_digests(&env.payload)?;
    if env.payload_blake3 != expected_payload_b3 {
        return Err(PackageError::new(
            "E_PKG_MANIFEST_TAMPERED",
            format!(
                "manifest payload_blake3 mismatch (recorded={}, recomputed={expected_payload_b3})",
                env.payload_blake3
            ),
        ));
    }
    if env.keyed_mac_blake3 != expected_mac_b3 {
        return Err(PackageError::new(
            "E_PKG_MANIFEST_MAC_MISMATCH",
            format!(
                "manifest keyed_mac_blake3 mismatch (recorded={}, recomputed={expected_mac_b3})",
                env.keyed_mac_blake3
            ),
        ));
    }

    // 2. Read & verify `.so` whole-file digest + loader-view ELF64 security + symbol bytes
    let so_path = bundle_dir.join(&env.payload.so_filename);
    let so_bytes = fs::read(&so_path).map_err(|e| {
        PackageError::new("E_PKG_SO_IO", format!("failed reading `{}`: {e}", so_path.display()))
    })?;
    if so_bytes.len() != env.payload.so_size_bytes {
        return Err(PackageError::new(
            "E_PKG_SO_SIZE_MISMATCH",
            format!(
                "`.so` size mismatch (recorded={}, actual={})",
                env.payload.so_size_bytes,
                so_bytes.len()
            ),
        ));
    }
    let actual_so_b3 = blake3::hash(&so_bytes).to_hex().to_string();
    if actual_so_b3 != env.payload.so_blake3 {
        return Err(PackageError::new(
            "E_PKG_SO_TAMPERED",
            format!(
                "`.so` BLAKE3 mismatch (recorded={}, actual={actual_so_b3})",
                env.payload.so_blake3
            ),
        ));
    }

    let (elf_security, symbol_vaddr, symbol_bytes) =
        inspect_elf64_so_security(&so_bytes, &env.payload.fn_name)?;
    if symbol_vaddr != env.payload.symbol_vaddr {
        return Err(PackageError::new(
            "E_PKG_SYMBOL_VADDR_MISMATCH",
            format!(
                "loader-view symbol vaddr mismatch (recorded=0x{:x}, actual=0x{symbol_vaddr:x})",
                env.payload.symbol_vaddr
            ),
        ));
    }
    if symbol_bytes.len() != env.payload.symbol_text_len {
        return Err(PackageError::new(
            "E_PKG_SYMBOL_LEN_MISMATCH",
            format!(
                "loader-view symbol len mismatch (recorded={}, actual={})",
                env.payload.symbol_text_len,
                symbol_bytes.len()
            ),
        ));
    }
    let actual_sym_b3 = blake3::hash(&symbol_bytes).to_hex().to_string();
    if actual_sym_b3 != env.payload.symbol_text_blake3 {
        return Err(PackageError::new(
            "E_PKG_SYMBOL_TAMPERED",
            format!(
                "loader-view symbol bytes BLAKE3 mismatch (recorded={}, actual={actual_sym_b3})",
                env.payload.symbol_text_blake3
            ),
        ));
    }
    if elf_security != env.payload.elf_security {
        return Err(PackageError::new(
            "E_PKG_ELF_SECURITY_MISMATCH",
            "recomputed ELF64 security summary differs from manifest",
        ));
    }

    // 3. Verify header & alloc_map digests
    let header_bytes = fs::read(bundle_dir.join(&env.payload.header_filename)).map_err(|e| {
        PackageError::new("E_PKG_HEADER_IO", format!("failed reading C header: {e}"))
    })?;
    let actual_header_b3 = blake3::hash(&header_bytes).to_hex().to_string();
    if actual_header_b3 != env.payload.header_blake3 {
        return Err(PackageError::new(
            "E_PKG_HEADER_TAMPERED",
            format!(
                "header BLAKE3 mismatch (recorded={}, actual={actual_header_b3})",
                env.payload.header_blake3
            ),
        ));
    }

    let alloc_map_bytes =
        fs::read(bundle_dir.join(&env.payload.alloc_map_filename)).map_err(|e| {
            PackageError::new(
                "E_PKG_ALLOC_MAP_IO",
                format!("failed reading alloc_map JSON: {e}"),
            )
        })?;
    let actual_alloc_b3 = blake3::hash(&alloc_map_bytes).to_hex().to_string();
    if actual_alloc_b3 != env.payload.alloc_map_blake3 {
        return Err(PackageError::new(
            "E_PKG_ALLOC_MAP_TAMPERED",
            format!(
                "alloc_map BLAKE3 mismatch (recorded={}, actual={actual_alloc_b3})",
                env.payload.alloc_map_blake3
            ),
        ));
    }

    // 4. If `triple-kernel-admitted`, require a caller-pinned `&LmsPublicKey` and strictly
    //    re-verify bundled PCC receipt + 11-field `"noble-lms-boundary-package/v1"` LMS envelope!
    let (verified_impl_cert, verified_release_b3) = if is_admitted {
        let pcc_wire = env.payload.pcc_admission.as_ref().ok_or_else(|| {
            PackageError::new(
                "E_PKG_MISSING_PCC_RECEIPT",
                "triple-kernel-admitted manifest is missing pcc_admission block",
            )
        })?;
        let caller_lms_pubkey = expected_lms_pubkey.ok_or_else(|| {
            PackageError::new(
                "E_PKG_LMS_MISSING_PUBKEY",
                "triple-kernel-admitted manifest requires an explicit caller-pinned LMS public key (--lms-pubkey-hex); never trusting manifest-embedded pubkeys",
            )
        })?;
        let recorded_impl_cert = env.payload.impl_cert_blake3.as_deref().ok_or_else(|| {
            PackageError::new(
                "E_PKG_MISSING_IMPL_CERT",
                "triple-kernel-admitted manifest is missing impl_cert_blake3",
            )
        })?;
        validate_safe_filename(&pcc_wire.pcc_receipt_filename, "pcc_receipt_filename")?;
        let pcc_bytes =
            fs::read(bundle_dir.join(&pcc_wire.pcc_receipt_filename)).map_err(|e| {
                PackageError::new(
                    "E_PKG_PCC_RECEIPT_IO",
                    format!(
                        "failed reading bundled PCC receipt `{}`: {e}",
                        pcc_wire.pcc_receipt_filename
                    ),
                )
            })?;
        let actual_pcc_file_b3 = blake3::hash(&pcc_bytes).to_hex().to_string();
        if actual_pcc_file_b3 != pcc_wire.pcc_receipt_blake3 {
            return Err(PackageError::new(
                "E_PKG_PCC_RECEIPT_TAMPERED",
                format!(
                    "bundled PCC receipt BLAKE3 mismatch (recorded={}, actual={actual_pcc_file_b3})",
                    pcc_wire.pcc_receipt_blake3
                ),
            ));
        }

        validate_safe_filename(&pcc_wire.lms_envelope_filename, "lms_envelope_filename")?;
        let lms_bytes =
            fs::read(bundle_dir.join(&pcc_wire.lms_envelope_filename)).map_err(|e| {
                PackageError::new(
                    "E_PKG_LMS_IO",
                    format!(
                        "failed reading bundled LMS envelope `{}`: {e}",
                        pcc_wire.lms_envelope_filename
                    ),
                )
            })?;
        let actual_lms_b3 = blake3::hash(&lms_bytes).to_hex().to_string();
        if pcc_wire.lms_envelope_blake3 != actual_lms_b3 {
            return Err(PackageError::new(
                "E_PKG_LMS_TAMPERED",
                "bundled LMS envelope BLAKE3 mismatch",
            ));
        }

        let verified = verify_pcc_receipt_for_package(PccReceiptBindingInputs {
            fn_name: &env.payload.fn_name,
            spec_id: &env.payload.spec_id,
            contract_id: &env.payload.contract_id,
            abi_id: &env.payload.abi_id,
            dossier_blake3: &env.payload.dossier_blake3,
            ssa_blake3: &env.payload.ssa_blake3,
            merkle_v2_blake3: &env.payload.merkle_v2_blake3,
            static_stack_bound_bytes: env.payload.static_stack_bound_bytes,
            so_bytes: &so_bytes,
            symbol_bytes: &symbol_bytes,
            alloc_map_bytes: &alloc_map_bytes,
            pcc_receipt_raw: &pcc_bytes,
            pcc_receipt_filename: &pcc_wire.pcc_receipt_filename,
            lms_envelope_raw: &lms_bytes,
            lms_envelope_filename: &pcc_wire.lms_envelope_filename,
            expected_lms_pubkey: caller_lms_pubkey,
        })?;

        if verified.wire() != pcc_wire {
            return Err(PackageError::new(
                "E_PKG_PCC_RECEIPT_TAMPERED",
                "recomputed PCC admission metadata disagrees with manifest pcc_admission block",
            ));
        }
        if verified.impl_cert_blake3() != recorded_impl_cert {
            return Err(PackageError::new(
                "E_PKG_IMPL_CERT_MISMATCH",
                format!(
                    "manifest impl_cert_blake3 `{recorded_impl_cert}` != recomputed `{}`",
                    verified.impl_cert_blake3()
                ),
            ));
        }
        if env.export_aliases.get(&env.payload.fn_name).map(String::as_str)
            != Some(verified.impl_cert_blake3())
        {
            return Err(PackageError::new(
                "E_PKG_EXPORT_ALIAS_MISMATCH",
                format!(
                    "outer export_aliases[`{}`] must bind exact impl_cert_blake3 `{}`",
                    env.payload.fn_name,
                    verified.impl_cert_blake3()
                ),
            ));
        }
        (
            Some(verified.impl_cert_blake3().to_string()),
            Some(verified.release_receipt_blake3().to_string()),
        )
    } else {
        (None, None)
    };

    Ok(BoundaryManifestVerifyReport {
        status: "ok".to_string(),
        admission_status: env.payload.admission_status,
        fn_name: env.payload.fn_name,
        so_blake3: actual_so_b3,
        symbol_vaddr,
        symbol_text_len: symbol_bytes.len(),
        symbol_text_blake3: actual_sym_b3,
        payload_blake3: expected_payload_b3,
        keyed_mac_blake3: expected_mac_b3,
        elf_security,
        impl_cert_blake3: verified_impl_cert,
        release_receipt_blake3: verified_release_b3,
        export_aliases: env.export_aliases,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEST_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

    fn repo_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("..")
            .join("..")
    }

    fn temp_test_dir(tag: &str) -> PathBuf {
        let id = TEST_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-package-{tag}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    /// Independent Rust reference oracle for `mcp_egress_filter`.
    fn mcp_egress_oracle_rust(
        req: &[u8; 4096],
        policy: &[u8; 128],
        req_len: u64,
        flags: u64,
    ) -> (i64, u64, i64, u64) {
        let rd_u64 = |off: usize| -> u64 {
            let mut b = [0u8; 8];
            b.copy_from_slice(&policy[off..off + 8]);
            u64::from_le_bytes(b)
        };
        let min_len = rd_u64(0);
        let max_len = rd_u64(8);
        let slot_count = rd_u64(16);
        let prefix_off = rd_u64(24);
        let strict_bs = (flags & 1) != 0;

        if !(2 <= min_len && min_len <= max_len && max_len <= 4096 && min_len <= req_len && req_len <= max_len) {
            return (-1, 0, -1, 0);
        }
        let n = req_len as usize;
        if req[0] != b'{' {
            return (-2, 0, -1, 1);
        }
        if req[n - 1] != b'}' {
            return (-2, (n - 1) as u64, -1, n as u64);
        }

        let mut prev: u8 = 0;
        for (i, &ch) in req[..n].iter().enumerate() {
            let bad_ctrl = ch < 0x20 && ch != b'\t' && ch != b'\n' && ch != b'\r';
            let is_forbid = bad_ctrl
                || ch == 0x7f
                || ch == b'`'
                || ch == b'|'
                || ch == b';'
                || (strict_bs && ch == b'\\');
            if is_forbid {
                return (-3, i as u64, -1, (i + 1) as u64);
            }
            if prev == b'$' && ch == b'(' {
                return (-3, (i - 1) as u64, -1, (i + 1) as u64);
            }
            if prev == b'.' && ch == b'.' {
                return (-4, (i - 1) as u64, -1, (i + 1) as u64);
            }
            prev = ch;
        }

        if !(1..=4).contains(&slot_count) || prefix_off >= req_len {
            return (-5, prefix_off, -1, n as u64);
        }
        let p_off = prefix_off as usize;
        for s in 0..(slot_count as usize) {
            let base = 32 + s * 16;
            let sl = policy[base] as usize;
            if (1..=15).contains(&sl)
                && sl <= n - p_off
                && policy[base + 1..base + 1 + sl] == req[p_off..p_off + sl]
            {
                return (0, 0, s as i64, n as u64);
            }
        }
        (-5, prefix_off, -1, n as u64)
    }

    #[test]
    fn build_and_verify_mcp_egress_package_and_tamper_controls() {
        let root = repo_root();
        let ssa_path = root.join("kernels/gatekeeper/mcp_egress_filter.nssa");
        let dossier_path = root.join("tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json");
        let out_dir = temp_test_dir("verify");

        let report = build_boundary_package(&ssa_path, &dossier_path, &out_dir)
            .expect("build_boundary_package must succeed on mcp_egress_filter.nssa");
        assert_eq!(report.fn_name, "mcp_egress_filter");
        assert_eq!(report.admission_status, UNVERIFIED_BUILD_ARTIFACT_STATUS);
        assert!(
            report.symbol_text_len <= 4096,
            "mcp_egress_filter .text {} B exceeds 4096 B ceiling",
            report.symbol_text_len
        );
        assert!(
            report.static_stack_bound_bytes <= 1024,
            "mcp_egress_filter stack {} B exceeds 1024 B ceiling",
            report.static_stack_bound_bytes
        );

        let verify = verify_boundary_manifest(&out_dir, None)
            .expect("verify_boundary_manifest must PASS on clean unverified bundle");
        assert_eq!(verify.fn_name, "mcp_egress_filter");
        assert_eq!(verify.admission_status, UNVERIFIED_BUILD_ARTIFACT_STATUS);
        assert!(verify.elf_security.wx_clean);
        assert_eq!(verify.elf_security.dt_needed_count, 0);
        assert!(!verify.elf_security.dt_init_present);
        assert!(!verify.elf_security.dt_fini_present);
        assert!(!verify.elf_security.dt_textrel_present);

        // Negative control 1: 1-bit flip inside `.so` symbol bytes MUST fail closed
        let so_path = out_dir.join("mcp_egress_filter.so");
        let orig_so = fs::read(&so_path).expect("read .so");
        let mut tampered_so = orig_so.clone();
        tampered_so[0x1000] ^= 0x01;
        fs::write(&so_path, &tampered_so).expect("write tampered .so");
        let err_so = verify_boundary_manifest(&out_dir, None)
            .expect_err("1-bit .so tamper MUST fail closed");
        assert_eq!(err_so.code, "E_PKG_SO_TAMPERED");
        fs::write(&so_path, &orig_so).expect("restore .so");

        // Negative control 2: 1-bit tamper in manifest keyed MAC MUST fail closed
        let manifest_path = out_dir.join("boundary-manifest.json");
        let orig_manifest = fs::read_to_string(&manifest_path).expect("read manifest");
        let mut env = parse_boundary_manifest_envelope(&orig_manifest).expect("parse manifest");
        env.payload.static_stack_bound_bytes += 8;
        fs::write(
            &manifest_path,
            serde_json::to_string_pretty(&env).expect("ser"),
        )
        .expect("write tampered manifest");
        let err_manifest = verify_boundary_manifest(&out_dir, None)
            .expect_err("1-bit manifest tamper MUST fail closed");
        assert_eq!(err_manifest.code, "E_PKG_MANIFEST_TAMPERED");

        // Negative control 3: forged admission_status MUST fail closed even with recomputed digests
        let mut forged_env =
            parse_boundary_manifest_envelope(&orig_manifest).expect("parse manifest");
        forged_env.payload.admission_status = "certified".to_string();
        let (pb3, mac) = compute_manifest_digests(&forged_env.payload).expect("digests");
        forged_env.payload_blake3 = pb3;
        forged_env.keyed_mac_blake3 = mac;
        fs::write(
            &manifest_path,
            serde_json::to_string_pretty(&forged_env).expect("ser"),
        )
        .expect("write forged manifest");
        let err_forged = verify_boundary_manifest(&out_dir, None)
            .expect_err("forged admission_status MUST fail closed");
        assert_eq!(err_forged.code, "E_PKG_FORGED_ADMISSION_STATUS");
        fs::write(&manifest_path, &orig_manifest).expect("restore manifest");

        // Negative control 4: 1-bit flip in C header MUST fail closed
        let header_path = out_dir.join("mcp_egress_filter.h");
        let orig_header = fs::read(&header_path).expect("read header");
        let mut tampered_header = orig_header.clone();
        tampered_header[0] ^= 0x01;
        fs::write(&header_path, &tampered_header).expect("write tampered header");
        let err_header = verify_boundary_manifest(&out_dir, None)
            .expect_err("1-bit header tamper MUST fail closed");
        assert_eq!(err_header.code, "E_PKG_HEADER_TAMPERED");
        fs::write(&header_path, &orig_header).expect("restore header");

        let _ = fs::remove_dir_all(&out_dir);
    }

    #[test]
    fn mcp_egress_5000_call_zen5_prot_none_silicon_parity_and_hotswap() {
        let root = repo_root();
        let ssa_path = root.join("kernels/gatekeeper/mcp_egress_filter.nssa");
        let dossier_path = root.join("tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json");
        let out_dir = temp_test_dir("silicon-5000");

        let report = build_boundary_package(&ssa_path, &dossier_path, &out_dir)
            .expect("build_boundary_package must succeed");
        let so_bytes = fs::read(out_dir.join("mcp_egress_filter.so")).expect("read .so");
        let (_, _, symbol_bytes) =
            inspect_elf64_so_security(&so_bytes, "mcp_egress_filter").expect("extract symbol");

        // Generate 5,000 deterministic test cases covering all 6 decision codes + boundaries
        // and evaluate each against the independent Rust reference oracle.
        const TOTAL_CALLS: usize = 5000;
        let mut rng: u64 = 0x5048_4153_4532_4D43;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let default_slots: [&[u8]; 4] = [
            b"tools/read",
            b"tools/list",
            b"resources/read",
            b"prompts/get",
        ];
        let methods: [&[u8]; 6] = [
            b"tools/read",
            b"tools/list",
            b"resources/read",
            b"prompts/get",
            b"tools/exec",
            b"admin/root",
        ];

        // Compact binary test vector file:
        // Header: u64 count
        // Per case: u64 req_len, u64 flags, u8 policy[128], u32 payload_len, u8 payload[payload_len],
        //           i64 exp_rc, u64 exp_off, i64 exp_slot, u64 exp_scan
        let mut vectors = Vec::with_capacity(TOTAL_CALLS * 260);
        vectors.extend_from_slice(&(TOTAL_CALLS as u64).to_le_bytes());

        let mut code_counts = [0usize; 6]; // idx 0..5 => decisions 0, -1, -2, -3, -4, -5

        for case_idx in 0..TOTAL_CALLS {
            let mut req = [0u8; 4096];
            let mut policy = [0u8; 128];

            let mut min_len: u64 = 2;
            let mut max_len: u64 = 4096;
            let mut slot_count: u64 = 4;
            let mut prefix_off: u64 = 11;
            let flags: u64 = next_u64() & 1;

            for (s, slot) in default_slots.iter().enumerate() {
                let base = 32 + s * 16;
                policy[base] = slot.len() as u8;
                policy[base + 1..base + 1 + slot.len()].copy_from_slice(slot);
            }

            let mode = case_idx % 16;
            let method = methods[(next_u64() as usize) % methods.len()];
            let mut payload = Vec::with_capacity(128);
            payload.extend_from_slice(b"{\"method\":\"");
            payload.extend_from_slice(method);
            payload.extend_from_slice(b"\",\"arg\":\"");
            let tag = format!("v{}", next_u64() & 0xffff);
            payload.extend_from_slice(tag.as_bytes());
            match mode {
                0..=3 => {
                    // Valid JSON + allowed/denied methods
                    payload.extend_from_slice(b"\"}");
                }
                4 => {
                    // Allowed whitespace (\t \n \r) + safe single dot + safe dollar
                    payload.extend_from_slice(b"\t\n\r$9.5\"}");
                }
                5 => {
                    // Path traversal `..` -> -4
                    payload.extend_from_slice(b"/../../etc/passwd\"}");
                }
                6 => {
                    // Command substitution `$(` -> -3
                    payload.extend_from_slice(b"$(whoami)\"}");
                }
                7 => {
                    // Backtick -> -3
                    payload.extend_from_slice(b"`id`\"}");
                }
                8 => {
                    // Pipe or semicolon -> -3
                    if (case_idx & 1) == 0 {
                        payload.extend_from_slice(b"a|b\"}");
                    } else {
                        payload.extend_from_slice(b"a;b\"}");
                    }
                }
                9 => {
                    // NUL or control byte or DEL -> -3
                    let bad = match case_idx % 3 {
                        0 => 0x00u8,
                        1 => 0x07u8,
                        _ => 0x7fu8,
                    };
                    payload.push(bad);
                    payload.extend_from_slice(b"\"}");
                }
                10 => {
                    // Backslash (denied iff flags & 1 == 1)
                    payload.extend_from_slice(b"a\\nb\"}");
                }
                11 => {
                    // Bad open brace -> -2
                    payload[0] = b'[';
                    payload.extend_from_slice(b"\"}");
                }
                12 => {
                    // Bad close brace -> -2
                    payload.extend_from_slice(b"\"]");
                }
                13 => {
                    // Bounds violation -> -1
                    payload.extend_from_slice(b"\"}");
                    if (case_idx & 1) == 0 {
                        min_len = 256;
                    } else {
                        max_len = 12;
                    }
                }
                14 => {
                    // slot_count == 0 or > 4 -> -5
                    payload.extend_from_slice(b"\"}");
                    slot_count = if (case_idx & 1) == 0 { 0 } else { 5 };
                }
                _ => {
                    // Exact 4096 B max-length boundary test (exercises hi PROT_NONE flush!)
                    payload.extend_from_slice(b"\"");
                    while payload.len() < 4095 {
                        payload.push(b' ');
                    }
                    payload.push(b'}');
                }
            }

            let req_len: u64 = if mode == 13 && (case_idx % 4) == 3 {
                u64::MAX // negative i64 (-1) -> must fail unsigned ule max_len!
            } else {
                payload.len() as u64
            };
            if mode == 14 && (case_idx % 4) == 3 {
                prefix_off = 4095;
            }

            policy[0..8].copy_from_slice(&min_len.to_le_bytes());
            policy[8..16].copy_from_slice(&max_len.to_le_bytes());
            policy[16..24].copy_from_slice(&slot_count.to_le_bytes());
            policy[24..32].copy_from_slice(&prefix_off.to_le_bytes());

            let copy_len = payload.len().min(4096);
            req[..copy_len].copy_from_slice(&payload[..copy_len]);

            let (exp_rc, exp_off, exp_slot, exp_scan) =
                mcp_egress_oracle_rust(&req, &policy, req_len, flags);
            let bucket = (-exp_rc) as usize;
            assert!(bucket < 6, "unexpected oracle decision {exp_rc}");
            code_counts[bucket] += 1;

            vectors.extend_from_slice(&req_len.to_le_bytes());
            vectors.extend_from_slice(&flags.to_le_bytes());
            vectors.extend_from_slice(&policy);
            vectors.extend_from_slice(&(copy_len as u32).to_le_bytes());
            vectors.extend_from_slice(&payload[..copy_len]);
            vectors.extend_from_slice(&exp_rc.to_le_bytes());
            vectors.extend_from_slice(&exp_off.to_le_bytes());
            vectors.extend_from_slice(&exp_slot.to_le_bytes());
            vectors.extend_from_slice(&exp_scan.to_le_bytes());
        }

        // Verify all 6 decision codes are exercised in the 5,000-call suite!
        for (idx, &cnt) in code_counts.iter().enumerate() {
            assert!(
                cnt > 0,
                "decision code -{} was not exercised in 5,000-call silicon suite",
                idx
            );
        }

        let sym_bin = out_dir.join("mcp_egress_symbol.bin");
        let vec_bin = out_dir.join("mcp_egress_vectors.bin");
        let tramp_s = out_dir.join("trampoline.S");
        let harness_c = out_dir.join("harness.c");
        let harness_bin = out_dir.join("mcp_egress_silicon_harness");

        let tramp_src = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

        let harness_src = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
    size_t total_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes, total };
    return g;
}

static GuardedMem load_guarded_rx(const uint8_t *code, size_t n) {
    size_t data_pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(data_pages);
    memset(g.data, 0xCC, data_pages);
    memcpy(g.data, code, n);
    if (mprotect(g.data, data_pages, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX");
        exit(2);
    }
    return g;
}

static uint64_t rd_u64(const uint8_t *p) {
    uint64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "usage: %s <symbol_bin> <vectors_bin>\n", argv[0]);
        return 2;
    }

    FILE *fc = fopen(argv[1], "rb");
    if (!fc) { perror("open symbol"); return 2; }
    fseek(fc, 0, SEEK_END);
    long csz = ftell(fc);
    rewind(fc);
    uint8_t *code = (uint8_t *)malloc((size_t)csz);
    if (!code || fread(code, 1, (size_t)csz, fc) != (size_t)csz) { perror("read symbol"); return 2; }
    fclose(fc);

    FILE *fv = fopen(argv[2], "rb");
    if (!fv) { perror("open vectors"); return 2; }
    uint64_t total_calls = 0;
    if (fread(&total_calls, 8, 1, fv) != 1) { perror("read count"); return 2; }

    /* Slot A: initial W^X PROT_READ|PROT_EXEC mapping */
    GuardedMem rx_a = load_guarded_rx(code, (size_t)csz);
    GuardedMem rx_b = { NULL, NULL, 0, 0 };
    void *active_fn = rx_a.data;

    /* 4096 B req flush against BOTH lo and hi PROT_NONE simultaneously;
     * 128 B policy alternating lo-guard and hi-guard PROT_NONE flush. */
    GuardedMem req_mem = alloc_guarded_rw(4096);
    GuardedMem pol_mem = alloc_guarded_rw(4096);
    uint8_t req_snap[4096];
    uint8_t pol_hdr_snap[96];

    uint64_t mismatches = 0;
    uint64_t clobbers = 0;
    uint64_t req_mutations = 0;
    uint64_t hotswaps = 0;

    for (uint64_t i = 0; i < total_calls; i++) {
        if (i == total_calls / 2) {
            /* Live W^X hot-swap A -> B via mprotect(PROT_READ|PROT_EXEC) and retire A to PROT_NONE */
            rx_b = load_guarded_rx(code, (size_t)csz);
            if (mprotect(rx_a.data, rx_a.data_size, PROT_NONE) != 0) {
                perror("retire slot A");
                return 2;
            }
            active_fn = rx_b.data;
            hotswaps++;
        }

        uint64_t req_len = 0, flags = 0;
        uint8_t pol_in[128];
        uint32_t plen = 0;
        if (fread(&req_len, 8, 1, fv) != 1 ||
            fread(&flags, 8, 1, fv) != 1 ||
            fread(pol_in, 1, 128, fv) != 128 ||
            fread(&plen, 4, 1, fv) != 1 ||
            plen > 4096) {
            fprintf(stderr, "corrupt vector at %llu\n", (unsigned long long)i);
            return 2;
        }
        memset(req_mem.data, 0, 4096);
        if (plen > 0 && fread(req_mem.data, 1, plen, fv) != plen) {
            fprintf(stderr, "corrupt payload at %llu\n", (unsigned long long)i);
            return 2;
        }
        int64_t exp_rc = 0, exp_slot = 0;
        uint64_t exp_off = 0, exp_scan = 0;
        if (fread(&exp_rc, 8, 1, fv) != 1 ||
            fread(&exp_off, 8, 1, fv) != 1 ||
            fread(&exp_slot, 8, 1, fv) != 1 ||
            fread(&exp_scan, 8, 1, fv) != 1) {
            fprintf(stderr, "corrupt expected at %llu\n", (unsigned long long)i);
            return 2;
        }

        uint8_t *pol = (i & 1) ? (pol_mem.data + 4096 - 128) : pol_mem.data;
        memcpy(pol, pol_in, 128);
        memcpy(req_snap, req_mem.data, 4096);
        memcpy(pol_hdr_snap, pol_in, 96);

        uint64_t clob = 0;
        uint64_t rc_u = call_abi_checked(
            active_fn,
            (uint64_t)(uintptr_t)req_mem.data,
            (uint64_t)(uintptr_t)pol,
            req_len,
            flags,
            &clob
        );
        int64_t got_rc = (int64_t)rc_u;
        int64_t got_dec = (int64_t)rd_u64(pol + 96);
        uint64_t got_off = rd_u64(pol + 104);
        int64_t got_slot = (int64_t)rd_u64(pol + 112);
        uint64_t got_scan = rd_u64(pol + 120);

        if (clob != 0) clobbers++;
        if (memcmp(req_mem.data, req_snap, 4096) != 0) req_mutations++;
        if (memcmp(pol, pol_hdr_snap, 96) != 0 ||
            got_rc != exp_rc ||
            got_dec != exp_rc ||
            got_off != exp_off ||
            got_slot != exp_slot ||
            got_scan != exp_scan) {
            if (mismatches < 5) {
                fprintf(stderr,
                    "MISMATCH call=%llu got=(rc=%lld dec=%lld off=%llu slot=%lld scan=%llu) exp=(rc=%lld off=%llu slot=%lld scan=%llu)\n",
                    (unsigned long long)i,
                    (long long)got_rc, (long long)got_dec, (unsigned long long)got_off,
                    (long long)got_slot, (unsigned long long)got_scan,
                    (long long)exp_rc, (unsigned long long)exp_off,
                    (long long)exp_slot, (unsigned long long)exp_scan);
            }
            mismatches++;
        }
    }

    fclose(fv);
    free(code);
    printf("CALLS=%llu MISMATCHES=%llu CLOBBERS=%llu REQ_MUTATIONS=%llu HOTSWAPS=%llu\n",
        (unsigned long long)total_calls,
        (unsigned long long)mismatches,
        (unsigned long long)clobbers,
        (unsigned long long)req_mutations,
        (unsigned long long)hotswaps);
    return (mismatches == 0 && clobbers == 0 && req_mutations == 0 && hotswaps == 1) ? 0 : 1;
}
"#;

        fs::write(&sym_bin, &symbol_bytes).expect("write symbol bin");
        fs::write(&vec_bin, &vectors).expect("write vectors bin");
        fs::write(&tramp_s, tramp_src.as_bytes()).expect("write trampoline.S");
        fs::write(&harness_c, harness_src.as_bytes()).expect("write harness.c");

        let cc = std::env::var("CC")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| {
                let nix_clang =
                    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
                if Path::new(nix_clang).is_file() {
                    nix_clang.to_string()
                } else {
                    "cc".to_string()
                }
            });

        let compile = Command::new(&cc)
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness_c)
            .arg(&tramp_s)
            .arg("-o")
            .arg(&harness_bin)
            .output()
            .expect("spawn host C compiler");
        assert!(
            compile.status.success(),
            "failed compiling silicon harness:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );

        let run = Command::new(&harness_bin)
            .arg(&sym_bin)
            .arg(&vec_bin)
            .output()
            .expect("run Zen 5 PROT_NONE silicon harness");
        let stdout = String::from_utf8_lossy(&run.stdout).trim().to_string();
        let stderr = String::from_utf8_lossy(&run.stderr).trim().to_string();
        assert!(
            run.status.success(),
            "5,000-call Zen 5 PROT_NONE parity harness failed (text_len={} B, stack={} B):\nstdout: {stdout}\nstderr: {stderr}",
            report.symbol_text_len,
            report.static_stack_bound_bytes
        );
        assert_eq!(
            stdout,
            "CALLS=5000 MISMATCHES=0 CLOBBERS=0 REQ_MUTATIONS=0 HOTSWAPS=1",
            "unexpected silicon harness output"
        );

        let _ = fs::remove_dir_all(&out_dir);
    }

    fn test_compute_release_receipt_blake3(v: &serde_json::Value) -> String {
        let mut h = blake3::Hasher::new();
        h.update(noble_pcc::release::receipt::RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
        h.update(&[0u8]);
        for k in [
            "schema",
            "subject_kind",
            "trust_model",
            "artifact_blake3",
            "claim_id",
            "source_closure_blake3",
            "base_closure_blake3",
            "export_blake3",
            "lean_binary_sha256",
            "libleanshared_sha256",
            "leanexport_sha256",
            "nanoda_sha256",
            "con_ron_sha256",
            "leanchecker_paranoid_sha256",
        ] {
            let s = v.get(k).and_then(serde_json::Value::as_str).expect(k);
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
            h.update(&[0u8]);
        }
        let stack = v["nanoda_stack_size_bytes"].as_u64().expect("stack");
        let cr_decls = v["con_ron_declarations_checked"].as_u64().expect("cr_decls");
        let axioms = v["axioms"].as_array().expect("axioms");
        h.update(&stack.to_le_bytes());
        h.update(&cr_decls.to_le_bytes());
        h.update(&(axioms.len() as u64).to_le_bytes());
        for ax in axioms {
            let s = ax.as_str().expect("ax");
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
            h.update(&[0u8]);
        }
        h.finalize().to_hex().to_string()
    }

    fn build_valid_regalloc_pcc_receipt_fixture(
        fn_name: &str,
        ssa_blake3: &str,
        so_bytes: &[u8],
        symbol_bytes: &[u8],
        alloc_map_bytes: &[u8],
    ) -> (serde_json::Value, [u8; 32], [u8; 32]) {
        let policy = ReleasePolicy::pinned_435();
        let sym_b3 = *blake3::hash(symbol_bytes).as_bytes();
        let sym_hex = blake3::Hash::from_bytes(sym_b3).to_hex().to_string();
        let pcc_text_hex = hash_pcc_text_bytes(symbol_bytes);
        let alloc_b3 = *blake3::hash(alloc_map_bytes).as_bytes();
        let alloc_hex = blake3::Hash::from_bytes(alloc_b3).to_hex().to_string();
        let ssa_b3 = decode_hex_32(ssa_blake3, "ssa_blake3").expect("ssa_b3");
        let stmt_b3 = *blake3::hash(b"test-stmt-binding-v1").as_bytes();
        let stmt_hex = blake3::Hash::from_bytes(stmt_b3).to_hex().to_string();
        let src_closure_hex = PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC;
        let src_closure_b3 = decode_hex_32(src_closure_hex, "src_closure").expect("src_closure");
        let claim_id = Subject::StoreWorldRegalloc {
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3,
            alloc_map_blake3: alloc_b3,
            elf_text_blake3: sym_b3,
            stmt_blake3: stmt_b3,
        }
        .claim_id(&src_closure_b3);
        let claim_hex = blake3::Hash::from_bytes(claim_id).to_hex().to_string();
        let base_hex = blake3::hash(b"test-base-closure").to_hex().to_string();
        let export_hex = blake3::hash(b"test-export-ndjson").to_hex().to_string();
        let sem_hex = blake3::hash(b"test-regalloc-sem").to_hex().to_string();

        let mut release_receipt = serde_json::json!({
            "schema": noble_pcc::release::RELEASE_RECEIPT_SCHEMA,
            "subject_kind": "store_world_regalloc",
            "trust_model": policy.expected_trust_model,
            "artifact_blake3": sym_hex,
            "claim_id": claim_hex,
            "source_closure_blake3": src_closure_hex,
            "base_closure_blake3": base_hex,
            "export_blake3": export_hex,
            "lean_binary_sha256": policy.expected_lean_binary_sha256,
            "libleanshared_sha256": policy.expected_libleanshared_sha256,
            "leanexport_sha256": policy.expected_leanexport_sha256,
            "nanoda_sha256": policy.expected_nanoda_sha256,
            "nanoda_stack_size_bytes": policy.required_nanoda_stack_size_bytes,
            "con_ron_sha256": policy.expected_con_ron_sha256,
            "con_ron_declarations_checked": 128,
            "leanchecker_paranoid_sha256": policy.expected_leanchecker_paranoid_sha256,
            "axioms": ["propext", "Quot.sound"],
            "receipt_blake3": "",
        });
        let rb3 = test_compute_release_receipt_blake3(&release_receipt);
        release_receipt["receipt_blake3"] = serde_json::Value::String(rb3.clone());

        let outer = serde_json::json!({
            "schema": "noble-pcc-store-world-regalloc-receipt/v1",
            "status": "verified",
            "verified": true,
            "trust_model": RELEASE_TRUST_MODEL,
            "fn_name": fn_name,
            "elf_symbol": fn_name,
            "ssa_blake3": ssa_blake3,
            "alloc_map_blake3": alloc_hex,
            "elf_blake3": blake3::hash(so_bytes).to_hex().to_string(),
            "raw_text_blake3": sym_hex,
            "elf_text_blake3": pcc_text_hex,
            "stmt_blake3": stmt_hex,
            "semantics_blake3": sem_hex,
            "independent_kernel_recheck": {
                "nanoda_passed": true,
                "nanoda_stack_size_bytes": RELEASE_NANODA_STACK_BYTES,
                "con_ron_passed": true,
                "leanchecker_paranoid_passed": true
            },
            "release_receipt_blake3": rb3,
            "release_receipt": release_receipt,
        });
        (outer, sym_b3, claim_id)
    }

    struct TestLmsSigner {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: [[u8; 32]; 64],
    }

    impl TestLmsSigner {
        fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, cur: &[u8; 32]) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(q_be);
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = j;
            buf[23..55].copy_from_slice(cur);
            noble_verify_core::pqc_lms::shake256_32(&buf)
        }

        fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            noble_verify_core::pqc_lms::shake256_32(&buf)
        }

        fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
            let mut nodes = [[0u8; 32]; 64];
            for q in 0..32u32 {
                let q_be = q.to_be_bytes();
                let mut kc_in = Vec::with_capacity(22 + 34 * 32);
                kc_in.extend_from_slice(&tree_i);
                kc_in.extend_from_slice(&q_be);
                kc_in.extend_from_slice(&[0x80, 0x80]);
                for i in 0..34u16 {
                    let mut tmp = Self::derive_secret(&seed, &tree_i, q, i);
                    for j in 0..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i, j, &tmp);
                    }
                    kc_in.extend_from_slice(&tmp);
                }
                let kc = noble_verify_core::pqc_lms::shake256_32(&kc_in);
                let mut leaf_in = [0u8; 54];
                leaf_in[0..16].copy_from_slice(&tree_i);
                leaf_in[16..20].copy_from_slice(&(32 + q).to_be_bytes());
                leaf_in[20..22].copy_from_slice(&[0x82, 0x82]);
                leaf_in[22..54].copy_from_slice(&kc);
                nodes[(32 + q) as usize] = noble_verify_core::pqc_lms::shake256_32(&leaf_in);
            }
            for r in (1..32usize).rev() {
                let mut intr = [0u8; 86];
                intr[0..16].copy_from_slice(&tree_i);
                intr[16..20].copy_from_slice(&(r as u32).to_be_bytes());
                intr[20..22].copy_from_slice(&[0x83, 0x83]);
                intr[22..54].copy_from_slice(&nodes[2 * r]);
                intr[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = noble_verify_core::pqc_lms::shake256_32(&intr);
            }
            Self { tree_i, seed, nodes }
        }

        fn pubkey_hex(&self) -> String {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&noble_verify_core::pqc_lms::LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&noble_verify_core::pqc_lms::LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            LmsPublicKey::from_bytes(&raw).expect("valid pubkey").to_hex()
        }

        fn sign_hex(&self, q: u32, c: [u8; 32], msg: &[u8]) -> String {
            let q_be = q.to_be_bytes();
            let mut q_in = Vec::with_capacity(54 + msg.len());
            q_in.extend_from_slice(&self.tree_i);
            q_in.extend_from_slice(&q_be);
            q_in.extend_from_slice(&[0x81, 0x81]);
            q_in.extend_from_slice(&c);
            q_in.extend_from_slice(msg);
            let q_hash = noble_verify_core::pqc_lms::shake256_32(&q_in);
            let mut cksm = 0u16;
            for &b in &q_hash {
                cksm = cksm.wrapping_add(u16::from(255u8 - b));
            }
            let mut q_cksm = [0u8; 34];
            q_cksm[0..32].copy_from_slice(&q_hash);
            q_cksm[32..34].copy_from_slice(&cksm.to_be_bytes());

            let mut sig = Vec::with_capacity(1292);
            sig.extend_from_slice(&q_be);
            sig.extend_from_slice(&noble_verify_core::pqc_lms::LMOTS_SHAKE_N32_W8.to_be_bytes());
            sig.extend_from_slice(&c);
            for (i, &a) in q_cksm.iter().enumerate() {
                let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                sig.extend_from_slice(&tmp);
            }
            sig.extend_from_slice(&noble_verify_core::pqc_lms::LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_num = (32 + q) as usize;
            for _ in 0..5 {
                sig.extend_from_slice(&self.nodes[node_num ^ 1]);
                node_num >>= 1;
            }
            noble_verify_core::pqc_lms::LmsSignature::from_bytes(&sig)
                .expect("valid sig")
                .to_hex()
        }
    }

    #[test]
    fn pcc_receipt_and_lms_envelope_admission_and_fail_closed_tamper_controls() {
        let root = repo_root();
        let ssa_path = root.join("kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa");
        let dossier_path =
            root.join("tools/noble-spec-dossier/dossiers/mcp-json-gatekeeper.v1.json");
        let unverified_dir = temp_test_dir("pcc-admit-unverified");
        let admitted_dir = temp_test_dir("pcc-admit-verified");

        // 1. Build unverified first to get exact deterministic .so + alloc_map bytes
        let base_report = build_boundary_package(&ssa_path, &dossier_path, &unverified_dir)
            .expect("unverified build succeeds");
        assert_eq!(base_report.admission_status, UNVERIFIED_BUILD_ARTIFACT_STATUS);
        assert!(base_report.impl_cert_blake3.is_none());

        let so_bytes = fs::read(&base_report.so_path).expect("read .so");
        let alloc_bytes = fs::read(&base_report.alloc_map_path).expect("read alloc_map");
        let (_, _, symbol_bytes) =
            inspect_elf64_so_security(&so_bytes, "mcp_json_egress_gatekeeper")
                .expect("extract symbol");

        let (receipt_val, artifact_b3, claim_id) = build_valid_regalloc_pcc_receipt_fixture(
            "mcp_json_egress_gatekeeper",
            &base_report.ssa_blake3,
            &so_bytes,
            &symbol_bytes,
            &alloc_bytes,
        );
        let receipt_path = unverified_dir.join("input-pcc-receipt.json");
        fs::write(
            &receipt_path,
            serde_json::to_string_pretty(&receipt_val).expect("ser receipt"),
        )
        .expect("write receipt");

        // Sign the 11-field `"noble-lms-boundary-package/v1"` envelope with a real SP 800-208 LMS keypair
        let kp = TestLmsSigner::from_seed(
            [0x42u8; 16],
            *blake3::hash(b"noble-package-lms-test-seed").as_bytes(),
        );
        let pubkey_hex = kp.pubkey_hex();
        let trusted_pk = LmsPublicKey::from_hex(&pubkey_hex).expect("parse trusted pk");
        let rb3_hex = receipt_val["release_receipt_blake3"].as_str().expect("rb3");
        let rb3_arr = decode_hex_32(rb3_hex, "rb3").expect("rb3 arr");
        let claim_hex = blake3::Hash::from_bytes(claim_id).to_hex().to_string();
        let impl_cert_expected = compute_impl_cert_blake3(
            &base_report.abi_id,
            &base_report.so_blake3,
            &base_report.symbol_text_blake3,
            &base_report.ssa_blake3,
            &base_report.merkle_v2_blake3,
            rb3_hex,
        );
        let signing_msg = canonical_boundary_package_signing_message(&BoundaryPackageSigningInputs {
            spec_id: decode_hex_32(&base_report.spec_id, "spec_id").unwrap(),
            contract_id: decode_hex_32(&base_report.contract_id, "contract_id").unwrap(),
            abi_id: decode_hex_32(&base_report.abi_id, "abi_id").unwrap(),
            dossier_blake3: decode_hex_32(&base_report.dossier_blake3, "dossier_blake3").unwrap(),
            so_blake3: decode_hex_32(&base_report.so_blake3, "so_blake3").unwrap(),
            impl_cert_blake3: decode_hex_32(&impl_cert_expected, "impl_cert_blake3").unwrap(),
            merkle_v2_blake3: decode_hex_32(&base_report.merkle_v2_blake3, "merkle_v2_blake3")
                .unwrap(),
            static_stack_bound_bytes: base_report.static_stack_bound_bytes as u64,
            receipt_blake3: rb3_arr,
            symbol_text_blake3: artifact_b3,
            claim_id,
        });
        let sig_hex = kp.sign_hex(5, [0x99u8; 32], &signing_msg);
        let lms_env = UntrustedBoundaryPackageLmsEnvelope {
            schema: BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA.to_string(),
            signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND.to_string(),
            spec_id: base_report.spec_id.clone(),
            contract_id: base_report.contract_id.clone(),
            abi_id: base_report.abi_id.clone(),
            dossier_blake3: base_report.dossier_blake3.clone(),
            so_blake3: base_report.so_blake3.clone(),
            impl_cert_blake3: impl_cert_expected.clone(),
            merkle_v2_blake3: base_report.merkle_v2_blake3.clone(),
            static_stack_bound_bytes: base_report.static_stack_bound_bytes as u64,
            receipt_blake3: rb3_hex.to_string(),
            symbol_text_blake3: base_report.symbol_text_blake3.clone(),
            claim_id: claim_hex,
            lms_signature_hex: sig_hex,
        };
        let lms_path = unverified_dir.join("input-lms-envelope.json");
        fs::write(
            &lms_path,
            serde_json::to_string_pretty(&lms_env).expect("ser lms"),
        )
        .expect("write lms");

        // 2. Build admitted bundle with --pcc-receipt + REQUIRED --lms-envelope + --lms-pubkey-hex
        let admit_report = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &admitted_dir,
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &receipt_path,
                lms_envelope_path: &lms_path,
                lms_pubkey_hex: &pubkey_hex,
                prebuilt_so_path: None,
            }),
        )
        .expect("certified admission build MUST succeed");
        assert_eq!(admit_report.admission_status, TRIPLE_KERNEL_ADMITTED_STATUS);
        let impl_cert = admit_report
            .impl_cert_blake3
            .as_deref()
            .expect("admitted bundle carries impl_cert_blake3");
        assert_eq!(impl_cert, impl_cert_expected);
        assert_eq!(
            admit_report
                .export_aliases
                .get("mcp_json_egress_gatekeeper")
                .map(String::as_str),
            Some(impl_cert)
        );

        let verify = verify_boundary_manifest(&admitted_dir, Some(&trusted_pk))
            .expect("verify_boundary_manifest MUST pass on admitted bundle with caller-pinned LMS pk");
        assert_eq!(verify.admission_status, TRIPLE_KERNEL_ADMITTED_STATUS);
        assert_eq!(verify.impl_cert_blake3.as_deref(), Some(impl_cert));
        assert_eq!(verify.release_receipt_blake3.as_deref(), Some(rb3_hex));

        // P0-3 Exploit A: verify_boundary_manifest WITHOUT caller-pinned LMS key MUST fail closed!
        let err_no_pk = verify_boundary_manifest(&admitted_dir, None)
            .expect_err("admitted bundle without caller-pinned LMS pubkey MUST fail closed");
        assert_eq!(err_no_pk.code, "E_PKG_LMS_MISSING_PUBKEY");

        // P0-3 Exploit A (2): verify_boundary_manifest with wrong caller-pinned LMS key MUST fail closed!
        let wrong_kp = TestLmsSigner::from_seed(
            [0x42u8; 16],
            *blake3::hash(b"wrong-lms-seed").as_bytes(),
        );
        let wrong_pk = LmsPublicKey::from_hex(&wrong_kp.pubkey_hex()).expect("wrong pk");
        let err_wrong_pk = verify_boundary_manifest(&admitted_dir, Some(&wrong_pk))
            .expect_err("admitted bundle against wrong caller-pinned LMS pubkey MUST fail closed");
        assert_eq!(err_wrong_pk.code, "E_PKG_LMS_INVALID");

        // 3. Negative controls: every single tamper MUST fail closed with exact E_PKG_* code!
        // (a) status != verified
        let mut bad_status = receipt_val.clone();
        bad_status["status"] = serde_json::Value::String("unverified".to_string());
        let bad_p = unverified_dir.join("bad-status.json");
        fs::write(&bad_p, serde_json::to_vec(&bad_status).unwrap()).unwrap();
        let err = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &temp_test_dir("neg-status"),
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &bad_p,
                lms_envelope_path: &lms_path,
                lms_pubkey_hex: &pubkey_hex,
                prebuilt_so_path: None,
            }),
        )
        .expect_err("non-verified status MUST fail");
        assert_eq!(err.code, "E_PKG_PCC_STATUS");

        // (b) downgraded trust_model
        let mut bad_tm = receipt_val.clone();
        bad_tm["trust_model"] = serde_json::Value::String("unpinned-dev".to_string());
        let bad_tm_p = unverified_dir.join("bad-tm.json");
        fs::write(&bad_tm_p, serde_json::to_vec(&bad_tm).unwrap()).unwrap();
        let err = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &temp_test_dir("neg-tm"),
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &bad_tm_p,
                lms_envelope_path: &lms_path,
                lms_pubkey_hex: &pubkey_hex,
                prebuilt_so_path: None,
            }),
        )
        .expect_err("downgraded trust_model MUST fail");
        assert_eq!(err.code, "E_PKG_PCC_TRUST_MODEL");

        // (c) wrong nanoda_stack_size_bytes (16 MiB != 8 MiB)
        let mut bad_stack = receipt_val.clone();
        bad_stack["independent_kernel_recheck"]["nanoda_stack_size_bytes"] =
            serde_json::json!(16_777_216u64);
        let bad_st_p = unverified_dir.join("bad-stack.json");
        fs::write(&bad_st_p, serde_json::to_vec(&bad_stack).unwrap()).unwrap();
        let err = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &temp_test_dir("neg-stack"),
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &bad_st_p,
                lms_envelope_path: &lms_path,
                lms_pubkey_hex: &pubkey_hex,
                prebuilt_so_path: None,
            }),
        )
        .expect_err("wrong nanoda stack size MUST fail");
        assert_eq!(err.code, "E_PKG_PCC_STACK_LIMIT");

        // (c2) P2-1: omitted `con_ron_passed` MUST fail closed (never skipped when None!)
        let mut missing_cr = receipt_val.clone();
        missing_cr["independent_kernel_recheck"]
            .as_object_mut()
            .unwrap()
            .remove("con_ron_passed");
        let missing_cr_p = unverified_dir.join("missing-con-ron.json");
        fs::write(&missing_cr_p, serde_json::to_vec(&missing_cr).unwrap()).unwrap();
        let err = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &temp_test_dir("neg-missing-cr"),
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &missing_cr_p,
                lms_envelope_path: &lms_path,
                lms_pubkey_hex: &pubkey_hex,
                prebuilt_so_path: None,
            }),
        )
        .expect_err("missing con_ron_passed MUST fail closed");
        assert_eq!(err.code, "E_PKG_PCC_KERNEL_FAILED");

        // (d) tampered release_receipt digest
        let mut bad_rr = receipt_val.clone();
        bad_rr["release_receipt"]["con_ron_declarations_checked"] = serde_json::json!(999u64);
        let bad_rr_p = unverified_dir.join("bad-rr.json");
        fs::write(&bad_rr_p, serde_json::to_vec(&bad_rr).unwrap()).unwrap();
        let err = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &temp_test_dir("neg-rr"),
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &bad_rr_p,
                lms_envelope_path: &lms_path,
                lms_pubkey_hex: &pubkey_hex,
                prebuilt_so_path: None,
            }),
        )
        .expect_err("tampered release_receipt MUST fail");
        assert_eq!(err.code, "E_PKG_PCC_RECEIPT_INVALID");

        // (e) mismatched elf_blake3
        let mut bad_elf = receipt_val.clone();
        bad_elf["elf_blake3"] = serde_json::Value::String("0".repeat(64));
        let bad_elf_p = unverified_dir.join("bad-elf.json");
        fs::write(&bad_elf_p, serde_json::to_vec(&bad_elf).unwrap()).unwrap();
        let err = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &temp_test_dir("neg-elf"),
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &bad_elf_p,
                lms_envelope_path: &lms_path,
                lms_pubkey_hex: &pubkey_hex,
                prebuilt_so_path: None,
            }),
        )
        .expect_err("mismatched elf_blake3 MUST fail");
        assert_eq!(err.code, "E_PKG_PCC_DIGEST_MISMATCH");

        // (f) wrong LMS pubkey -> E_PKG_LMS_INVALID
        let err = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &temp_test_dir("neg-lms"),
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &receipt_path,
                lms_envelope_path: &lms_path,
                lms_pubkey_hex: &wrong_kp.pubkey_hex(),
                prebuilt_so_path: None,
            }),
        )
        .expect_err("wrong LMS pubkey MUST fail");
        assert_eq!(err.code, "E_PKG_LMS_INVALID");

        // (f2) P0-3 Exploit B: replayed LMS envelope with swapped contract_id -> E_PKG_LMS_BINDING_MISMATCH
        let mut swapped_lms = lms_env.clone();
        swapped_lms.contract_id = "f".repeat(64);
        let swapped_lms_p = unverified_dir.join("swapped-lms.json");
        fs::write(&swapped_lms_p, serde_json::to_vec(&swapped_lms).unwrap()).unwrap();
        let err = build_boundary_package_with_admission(
            &ssa_path,
            &dossier_path,
            &temp_test_dir("neg-lms-swap"),
            Some(BoundaryAdmissionInputs {
                pcc_receipt_path: &receipt_path,
                lms_envelope_path: &swapped_lms_p,
                lms_pubkey_hex: &pubkey_hex,
                prebuilt_so_path: None,
            }),
        )
        .expect_err("swapped contract_id in LMS envelope MUST fail");
        assert_eq!(err.code, "E_PKG_LMS_BINDING_MISMATCH");

        // (g) forged admission_status="triple-kernel-admitted" without pcc_admission MUST fail
        let mpath = unverified_dir.join("boundary-manifest.json");
        let orig_m = fs::read_to_string(&mpath).expect("read manifest");
        let mut forged = parse_boundary_manifest_envelope(&orig_m).unwrap();
        forged.payload.admission_status = TRIPLE_KERNEL_ADMITTED_STATUS.to_string();
        let (pb3, mac) = compute_manifest_digests(&forged.payload).unwrap();
        forged.payload_blake3 = pb3;
        forged.keyed_mac_blake3 = mac;
        fs::write(&mpath, serde_json::to_string_pretty(&forged).unwrap()).unwrap();
        let err = verify_boundary_manifest(&unverified_dir, Some(&trusted_pk))
            .expect_err("forged triple-kernel-admitted without receipt MUST fail");
        assert_eq!(err.code, "E_PKG_MISSING_PCC_RECEIPT");

        // (h) P2-1: duplicate JSON keys in manifest MUST fail closed (`E_PKG_DUPLICATE_JSON_KEY`)
        let adm_mpath = admitted_dir.join("boundary-manifest.json");
        let orig_adm = fs::read_to_string(&adm_mpath).unwrap();
        let dup_adm = orig_adm.replacen("\"schema\":", "\"schema\": \"x\", \"schema\":", 1);
        fs::write(&adm_mpath, &dup_adm).unwrap();
        let err = verify_boundary_manifest(&admitted_dir, Some(&trusted_pk))
            .expect_err("duplicate JSON keys MUST fail closed");
        assert_eq!(err.code, "E_PKG_DUPLICATE_JSON_KEY");
        fs::write(&adm_mpath, &orig_adm).unwrap();

        // (i) tampered outer export_aliases on admitted bundle -> E_PKG_EXPORT_ALIAS_MISMATCH
        let mut bad_alias = parse_boundary_manifest_envelope(&orig_adm).unwrap();
        bad_alias
            .export_aliases
            .insert("mcp_json_egress_gatekeeper".to_string(), "f".repeat(64));
        fs::write(&adm_mpath, serde_json::to_string_pretty(&bad_alias).unwrap()).unwrap();
        let err = verify_boundary_manifest(&admitted_dir, Some(&trusted_pk))
            .expect_err("tampered export_aliases MUST fail");
        assert_eq!(err.code, "E_PKG_EXPORT_ALIAS_MISMATCH");

        let _ = fs::remove_dir_all(&unverified_dir);
        let _ = fs::remove_dir_all(&admitted_dir);
    }

    /// Independent Rust reference oracle for RFC 8259 `mcp_json_egress_gatekeeper`.
    fn mcp_json_gatekeeper_oracle_rust(
        req: &[u8; 4096],
        policy: &[u8; 512],
        req_len: u64,
        flags: u64,
    ) -> (i64, u64, i64, u64) {
        let rd_u64 = |off: usize| -> u64 {
            let mut b = [0u8; 8];
            b.copy_from_slice(&policy[off..off + 8]);
            u64::from_le_bytes(b)
        };
        let min_len = rd_u64(0);
        let max_len = rd_u64(8);
        let max_depth = rd_u64(16);
        let strict_bs = (flags & 1) != 0;
        let req_jsonrpc = (flags & 2) != 0;

        if !(2 <= min_len
            && min_len <= max_len
            && max_len <= 4096
            && min_len <= req_len
            && req_len <= max_len
            && (1..=32).contains(&max_depth))
        {
            return (-1, 0, -1, 0);
        }

        const METHODS: [&str; 6] = [
            "initialize",
            "tools/list",
            "tools/call",
            "resources/list",
            "resources/read",
            "ping",
        ];

        let key_sig = |cps: &[u32]| -> (u64, u64, u64) {
            let mut ascii = true;
            let mut w0: u64 = 0;
            let mut w1: u64 = 0;
            let mut h1: u64 = 0xcbf2_9ce4_8422_2325;
            let mut h2: u64 = 0x9e37_79b9_7f4a_7c15;
            for (idx, &cp) in cps.iter().enumerate() {
                if cp >= 128 {
                    ascii = false;
                }
                if idx < 8 {
                    w0 |= u64::from(cp & 0xff) << (idx * 8);
                } else if idx < 16 {
                    w1 |= u64::from(cp & 0xff) << ((idx - 8) * 8);
                }
                h1 = (h1 ^ u64::from(cp)).wrapping_mul(0x0000_0100_0000_01b3);
                h2 = (h2 ^ u64::from(cp))
                    .wrapping_mul(0xbf58_476d_1ce4_e5b9)
                    .wrapping_add(0x94d0_49bb_1331_11eb);
            }
            if cps.len() <= 16 && ascii {
                (cps.len() as u64, w0, w1)
            } else {
                ((cps.len() as u64) | 0x8000_0000, h1, h2)
            }
        };

        let n = req_len as usize;
        let max_d = max_depth as usize;
        let mut stack = [0u8; 32];
        let mut key_base = [0usize; 32];
        let mut scoped_keys: Vec<(u64, u64, u64)> = Vec::new();
        let mut err: i64 = 0;
        let mut err_off: u64 = 0;
        let mut expect: u8 = 0;
        let mut tok_mode: u8 = 0;
        let mut depth: usize = 0;
        let mut val_role: u8 = 0;
        let mut method_id: i64 = -1;
        let mut method_off: u64 = 0;
        let mut jsonrpc_state: u8 = 0;
        let mut jsonrpc_off: u64 = 0;
        let mut scanned: u64 = 0;

        let mut str_role: u8 = 0;
        let mut str_esc: u8 = 0;
        let mut u_rem: u8 = 0;
        let mut u_acc: u32 = 0;
        let mut esc_start_off: u64 = 0;
        let mut str_start_off: u64 = 0;
        let mut str_cps: Vec<u32> = Vec::new();
        let mut str_prev_dot = false;
        let mut str_prev_dot_off: u64 = 0;

        let mut lit_expect: &[u8] = b"";
        let mut lit_idx: usize = 0;
        let mut num_st: u8 = 0;

        for (i, &ch) in req[..n].iter().enumerate() {
            if err != 0 {
                break;
            }
            scanned = (i + 1) as u64;
            let mut consumed = false;
            let mut start_str = false;

            if tok_mode == 1 {
                consumed = true;
                let mut emit_cp: Option<(u32, u64)> = None;
                match str_esc {
                    0 => {
                        if ch == b'"' {
                            if str_role == 1 || str_role == 2 {
                                let sig = key_sig(&str_cps);
                                let obj_start = key_base[depth - 1];
                                if scoped_keys[obj_start..].contains(&sig) {
                                    err = -6;
                                    err_off = str_start_off;
                                } else if scoped_keys.len() >= 16 {
                                    err = -2;
                                    err_off = str_start_off;
                                } else {
                                    scoped_keys.push(sig);
                                    if str_role == 1 {
                                        let ascii: Option<String> = str_cps
                                            .iter()
                                            .all(|&c| c < 128)
                                            .then(|| {
                                                str_cps
                                                    .iter()
                                                    .map(|&c| c as u8 as char)
                                                    .collect()
                                            });
                                        val_role = match ascii.as_deref() {
                                            Some("method") => 1,
                                            Some("jsonrpc") => 2,
                                            _ => 0,
                                        };
                                    }
                                    expect = 3;
                                    tok_mode = 0;
                                }
                            } else {
                                if depth == 1 && val_role == 1 {
                                    let ascii: Option<String> = str_cps
                                        .iter()
                                        .all(|&c| c < 128)
                                        .then(|| {
                                            str_cps.iter().map(|&c| c as u8 as char).collect()
                                        });
                                    match ascii
                                        .as_deref()
                                        .and_then(|s| METHODS.iter().position(|&m| m == s))
                                    {
                                        Some(idx) => method_id = idx as i64,
                                        None => {
                                            method_id = -2;
                                            method_off = str_start_off;
                                        }
                                    }
                                    val_role = 0;
                                } else if depth == 1 && val_role == 2 {
                                    let is_20 = str_cps == [b'2' as u32, b'.' as u32, b'0' as u32];
                                    if is_20 {
                                        jsonrpc_state = 1;
                                    } else {
                                        jsonrpc_state = 2;
                                        jsonrpc_off = str_start_off;
                                    }
                                    val_role = 0;
                                }
                                expect = 6;
                                tok_mode = 0;
                            }
                        } else if ch == b'\\' {
                            str_esc = 1;
                            esc_start_off = i as u64;
                        } else if ch < 0x20 {
                            err = -3;
                            err_off = i as u64;
                        } else if ch >= 0x80 {
                            err = -2;
                            err_off = i as u64;
                        } else {
                            emit_cp = Some((u32::from(ch), i as u64));
                        }
                    }
                    1 => match ch {
                        b'"' => {
                            emit_cp = Some((0x22, esc_start_off));
                            str_esc = 0;
                        }
                        b'\\' => {
                            emit_cp = Some((0x5c, esc_start_off));
                            str_esc = 0;
                        }
                        b'/' => {
                            emit_cp = Some((0x2f, esc_start_off));
                            str_esc = 0;
                        }
                        b'b' => {
                            emit_cp = Some((0x08, esc_start_off));
                            str_esc = 0;
                        }
                        b'f' => {
                            emit_cp = Some((0x0c, esc_start_off));
                            str_esc = 0;
                        }
                        b'n' => {
                            emit_cp = Some((0x0a, esc_start_off));
                            str_esc = 0;
                        }
                        b'r' => {
                            emit_cp = Some((0x0d, esc_start_off));
                            str_esc = 0;
                        }
                        b't' => {
                            emit_cp = Some((0x09, esc_start_off));
                            str_esc = 0;
                        }
                        b'u' => {
                            str_esc = 2;
                            u_rem = 4;
                            u_acc = 0;
                        }
                        _ => {
                            err = -2;
                            err_off = i as u64;
                        }
                    },
                    _ => {
                        let nib = match ch {
                            b'0'..=b'9' => Some(u32::from(ch - b'0')),
                            b'a'..=b'f' => Some(u32::from(ch - b'a' + 10)),
                            b'A'..=b'F' => Some(u32::from(ch - b'A' + 10)),
                            _ => None,
                        };
                        match nib {
                            Some(nb) => {
                                u_acc = (u_acc << 4) | nb;
                                u_rem -= 1;
                                if u_rem == 0 {
                                    if u_acc >= 0x80 {
                                        err = -2;
                                        err_off = esc_start_off;
                                    } else {
                                        emit_cp = Some((u_acc, esc_start_off));
                                        str_esc = 0;
                                    }
                                }
                            }
                            None => {
                                err = -2;
                                err_off = i as u64;
                            }
                        }
                    }
                }
                if let Some((cp, cp_off)) = emit_cp {
                    let bad_ctrl = cp < 0x20 && cp != 9 && cp != 10 && cp != 13;
                    let forbid = bad_ctrl
                        || matches!(cp, 0x7f | 0x3b | 0x7c | 0x60 | 0x24)
                        || (strict_bs && cp == 0x5c);
                    if forbid {
                        err = -3;
                        err_off = cp_off;
                    } else if cp == 0x2e {
                        if str_prev_dot {
                            err = -4;
                            err_off = str_prev_dot_off;
                        } else {
                            str_prev_dot = true;
                            str_prev_dot_off = cp_off;
                        }
                    } else {
                        str_prev_dot = false;
                    }
                    if err == 0 {
                        str_cps.push(cp);
                    }
                }
            }

            if !consumed && tok_mode == 2 {
                consumed = true;
                if ch == lit_expect[lit_idx] {
                    lit_idx += 1;
                    if lit_idx == lit_expect.len() {
                        tok_mode = 0;
                        expect = 6;
                    }
                } else {
                    err = -2;
                    err_off = i as u64;
                }
            }

            if !consumed && tok_mode == 3 {
                let is_dig = ch.is_ascii_digit();
                let is_nz = (b'1'..=b'9').contains(&ch);
                let is_e = ch == b'e' || ch == b'E';
                let is_sgn = ch == b'+' || ch == b'-';
                match num_st {
                    0 => {
                        if ch == b'0' {
                            num_st = 1;
                            consumed = true;
                        } else if is_nz {
                            num_st = 2;
                            consumed = true;
                        } else {
                            err = -2;
                            err_off = i as u64;
                            consumed = true;
                        }
                    }
                    1 => {
                        if ch == b'.' {
                            num_st = 3;
                            consumed = true;
                        } else if is_e {
                            num_st = 5;
                            consumed = true;
                        } else {
                            tok_mode = 0;
                            expect = 6;
                        }
                    }
                    2 => {
                        if is_dig {
                            consumed = true;
                        } else if ch == b'.' {
                            num_st = 3;
                            consumed = true;
                        } else if is_e {
                            num_st = 5;
                            consumed = true;
                        } else {
                            tok_mode = 0;
                            expect = 6;
                        }
                    }
                    3 => {
                        if is_dig {
                            num_st = 4;
                            consumed = true;
                        } else {
                            err = -2;
                            err_off = i as u64;
                            consumed = true;
                        }
                    }
                    4 => {
                        if is_dig {
                            consumed = true;
                        } else if is_e {
                            num_st = 5;
                            consumed = true;
                        } else {
                            tok_mode = 0;
                            expect = 6;
                        }
                    }
                    5 => {
                        if is_sgn {
                            num_st = 6;
                            consumed = true;
                        } else if is_dig {
                            num_st = 7;
                            consumed = true;
                        } else {
                            err = -2;
                            err_off = i as u64;
                            consumed = true;
                        }
                    }
                    6 => {
                        if is_dig {
                            num_st = 7;
                            consumed = true;
                        } else {
                            err = -2;
                            err_off = i as u64;
                            consumed = true;
                        }
                    }
                    _ => {
                        if is_dig {
                            consumed = true;
                        } else {
                            tok_mode = 0;
                            expect = 6;
                        }
                    }
                }
            }

            if !consumed && err == 0 && tok_mode == 0 {
                let is_ws = matches!(ch, b' ' | b'\t' | b'\n' | b'\r');
                if !is_ws {
                    let mut parse_val = false;
                    match expect {
                        0 if ch == b'{' => {
                            stack[0] = 1;
                            key_base[0] = 0;
                            depth = 1;
                            expect = 1;
                        }
                        1 => {
                            if ch == b'}' {
                                depth -= 1;
                                scoped_keys.truncate(key_base[depth]);
                                expect = if depth == 0 { 7 } else { 6 };
                            } else if ch == b'"' {
                                start_str = true;
                                str_role = if depth == 1 { 1 } else { 2 };
                            } else {
                                err = -2;
                                err_off = i as u64;
                            }
                        }
                        2 if ch == b'"' => {
                            start_str = true;
                            str_role = if depth == 1 { 1 } else { 2 };
                        }
                        3 if ch == b':' => {
                            expect = 4;
                        }
                        4 => parse_val = true,
                        5 => {
                            if ch == b']' {
                                depth -= 1;
                                expect = if depth == 0 { 7 } else { 6 };
                            } else {
                                parse_val = true;
                            }
                        }
                        6 => {
                            let top_kind = stack[depth - 1];
                            if ch == b',' {
                                expect = if top_kind == 1 { 2 } else { 4 };
                            } else if ch == b'}' {
                                if top_kind == 1 {
                                    depth -= 1;
                                    scoped_keys.truncate(key_base[depth]);
                                    expect = if depth == 0 { 7 } else { 6 };
                                } else {
                                    err = -2;
                                    err_off = i as u64;
                                }
                            } else if ch == b']' {
                                if top_kind == 2 {
                                    depth -= 1;
                                    expect = if depth == 0 { 7 } else { 6 };
                                } else {
                                    err = -2;
                                    err_off = i as u64;
                                }
                            } else {
                                err = -2;
                                err_off = i as u64;
                            }
                        }
                        _ => {
                            err = -2;
                            err_off = i as u64;
                        }
                    }
                    if parse_val {
                        if depth == 1 && val_role != 0 && ch != b'"' {
                            err = -2;
                            err_off = i as u64;
                        } else if ch == b'"' {
                            start_str = true;
                            str_role = 3;
                        } else if ch == b'{' {
                            if depth < max_d {
                                stack[depth] = 1;
                                key_base[depth] = scoped_keys.len();
                                depth += 1;
                                expect = 1;
                            } else {
                                err = -2;
                                err_off = i as u64;
                            }
                        } else if ch == b'[' {
                            if depth < max_d {
                                stack[depth] = 2;
                                depth += 1;
                                expect = 5;
                            } else {
                                err = -2;
                                err_off = i as u64;
                            }
                        } else if ch == b't' {
                            tok_mode = 2;
                            lit_expect = b"rue";
                            lit_idx = 0;
                        } else if ch == b'f' {
                            tok_mode = 2;
                            lit_expect = b"alse";
                            lit_idx = 0;
                        } else if ch == b'n' {
                            tok_mode = 2;
                            lit_expect = b"ull";
                            lit_idx = 0;
                        } else if ch == b'-' {
                            tok_mode = 3;
                            num_st = 0;
                        } else if ch == b'0' {
                            tok_mode = 3;
                            num_st = 1;
                        } else if (b'1'..=b'9').contains(&ch) {
                            tok_mode = 3;
                            num_st = 2;
                        } else {
                            err = -2;
                            err_off = i as u64;
                        }
                    }
                }
            }

            if start_str {
                tok_mode = 1;
                str_esc = 0;
                u_rem = 0;
                u_acc = 0;
                str_start_off = i as u64;
                str_cps.clear();
                str_prev_dot = false;
                str_prev_dot_off = 0;
            }
        }

        if err != 0 {
            return (err, err_off, -1, scanned);
        }
        if tok_mode != 0 || expect != 7 || depth != 0 {
            return (-2, req_len, -1, scanned);
        }
        if jsonrpc_state == 2 {
            return (-5, jsonrpc_off, -1, scanned);
        }
        if req_jsonrpc && jsonrpc_state == 0 {
            return (-5, 0, -1, scanned);
        }
        if (0..=5).contains(&method_id) {
            return (0, 0, method_id, scanned);
        }
        (-5, method_off, -1, scanned)
    }

    #[test]
    fn mcp_json_egress_gatekeeper_5000_call_zen5_prot_none_silicon_parity_and_hotswap() {
        let root = repo_root();
        let ssa_path = root.join("kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa");
        let dossier_path =
            root.join("tools/noble-spec-dossier/dossiers/mcp-json-gatekeeper.v1.json");
        let out_dir = temp_test_dir("json-gk-silicon-5000");

        let report = build_boundary_package(&ssa_path, &dossier_path, &out_dir)
            .expect("build_boundary_package must succeed on mcp_json_egress_gatekeeper.nssa");
        let so_bytes = fs::read(out_dir.join("mcp_json_egress_gatekeeper.so")).expect("read .so");
        let (_, _, symbol_bytes) =
            inspect_elf64_so_security(&so_bytes, "mcp_json_egress_gatekeeper")
                .expect("extract symbol");

        const TOTAL_CALLS: usize = 5000;
        let mut rng: u64 = 0x5246_4338_3235_3947;
        let mut next_u64 = || -> u64 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            rng
        };

        let methods: [&str; 8] = [
            "initialize",
            "tools/list",
            "tools/call",
            "resources/list",
            "resources/read",
            "ping",
            "tools/exec",
            "admin/shell",
        ];

        let mut vectors = Vec::with_capacity(TOTAL_CALLS * 700);
        vectors.extend_from_slice(&(TOTAL_CALLS as u64).to_le_bytes());

        let mut code_counts = [0usize; 7]; // decisions 0, -1, -2, -3, -4, -5, -6

        for case_idx in 0..TOTAL_CALLS {
            let mut req = [0u8; 4096];
            let mut policy = [0u8; 512];
            let mut min_len: u64 = 2;
            let max_len: u64 = 4096;
            let mut max_depth: u64 = 16;
            let flags: u64 = next_u64() & 3;
            let method = methods[(next_u64() as usize) % methods.len()];
            let id = next_u64() & 0xffff;

            let mode = case_idx % 24;
            let payload_bytes: Vec<u8> = match mode {
                0..=1 => format!(
                    " \t\n{{\"method\":\"{method}\",\"jsonrpc\":\"2.0\",\"id\":{id},\"params\":{{\"ok\":true,\"f\":false,\"n\":null,\"v\":-3.14e+2,\"arr\":[1,2]}}}} \r\n"
                ).into_bytes(),
                2 => format!(
                    "{{\"jsonrpc\":\"2.0\",\"method\":\"{method}\",\"params\":{{\"a\":{{\"k\":1}},\"b\":{{\"k\":2}}}}}}"
                ).into_bytes(),
                3 => format!(
                    "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"{method}\",\"params\":{{}}}}"
                ).into_bytes(),
                4 => format!(
                    "{{\"method\":\"{method}\",\"params\":{{\"a\":{{}},\"b\":{{}},\"c\":{{\"k\":1}},\"d\":{{\"k\":2}}}}}}"
                ).into_bytes(),
                5 => format!(
                    "{{\"id\":{id},\"params\":{{\"nested\":{{\"method\":\"inner\"}}}},\"jsonrpc\":\"2.0\",\"method\":\"{method}\"}}"
                ).into_bytes(),
                6 => format!("{{\"\\u006dethod\":\"{method}\",\"jsonrpc\":\"2.0\"}}").into_bytes(),
                7 => format!("{{\"method\":\"{method}\",\"method\":\"ping\"}}").into_bytes(),
                8 => format!("{{\"method\":\"{method}\",\"\\u006dethod\":\"tools/exec\"}}").into_bytes(),
                9 => format!("{{\"method\":\"{method}\",\"p\":\"\\u002e\\u002e/etc/passwd\"}}").into_bytes(),
                10 => format!("{{\"method\":\"{method}\",\"p\":\".\\u002e/etc/shadow\"}}").into_bytes(),
                11 => format!("{{\"method\":\"{method}\",\"c\":\"a\\u003bb\"}}").into_bytes(),
                12 => format!("{{\"method\":\"{method}\",\"c\":\"a\\u007cb\"}}").into_bytes(),
                13 => format!("{{\"method\":\"{method}\",\"c\":\"\\u0060id\\u0060\"}}").into_bytes(),
                14 => format!("{{\"method\":\"{method}\",\"c\":\"\\u0024(id)\"}}").into_bytes(),
                15 => format!("{{\"method\":\"{method}\"}}{{\"method\":\"ping\"}}").into_bytes(),
                16 => format!("{{\"method\":\"{method}\",\"a\":[1,2}}]").into_bytes(),
                17 => {
                    if (case_idx & 1) == 0 {
                        format!("{{\"method\":\"{method}\",\"s\":\"a\\\\b\"}}").into_bytes()
                    } else {
                        format!("{{\"jsonrpc\":\"1.0\",\"method\":\"{method}\"}}").into_bytes()
                    }
                }
                18 => {
                    if (case_idx & 1) == 0 {
                        min_len = 512;
                    } else {
                        max_depth = 0;
                    }
                    format!("{{\"method\":\"{method}\"}}").into_bytes()
                }
                19 => format!(
                    "{{\"jsonrpc\":\"2.0\",\"method\":\"{method}\",\"params\":{{\"name\":\"safe\",\"name\":\"evil\"}}}}"
                ).into_bytes(),
                20 => format!(
                    "{{\"jsonrpc\":\"2.0\",\"method\":\"{method}\",\"params\":{{\"name\":\"safe\",\"\\u006eame\":\"evil\"}}}}"
                ).into_bytes(),
                21 => {
                    // Raw UTF-8 "é" (0xC3 0xA9) or overlong UTF-8 (0xC0 0xAE) -> -2
                    let mut v = format!("{{\"method\":\"{method}\",\"s\":\"").into_bytes();
                    if (case_idx & 1) == 0 {
                        v.extend_from_slice(&[0xc3, 0xa9]);
                    } else {
                        v.extend_from_slice(&[0xc0, 0xae]);
                    }
                    v.extend_from_slice(b"\"}");
                    v
                }
                22 => {
                    // Lone surrogate \uD83D or non-ASCII \u00e9 -> -2
                    if (case_idx & 1) == 0 {
                        format!("{{\"method\":\"{method}\",\"s\":\"\\uD83D\"}}").into_bytes()
                    } else {
                        format!("{{\"method\":\"{method}\",\"s\":\"\\u00e9\"}}").into_bytes()
                    }
                }
                _ => {
                    // Exact 4096 B max-length payload (exercises hi PROT_NONE flush!)
                    let mut s = format!("{{\"jsonrpc\":\"2.0\",\"method\":\"{method}\",\"pad\":\"");
                    while s.len() < 4094 {
                        s.push('x');
                    }
                    s.push_str("\"}");
                    s.into_bytes()
                }
            };
            let payload = payload_bytes.as_slice();
            let req_len = if mode == 18 && (case_idx % 4) == 3 {
                u64::MAX
            } else {
                payload.len() as u64
            };

            policy[0..8].copy_from_slice(&min_len.to_le_bytes());
            policy[8..16].copy_from_slice(&max_len.to_le_bytes());
            policy[16..24].copy_from_slice(&max_depth.to_le_bytes());
            let copy_len = payload.len().min(4096);
            req[..copy_len].copy_from_slice(&payload[..copy_len]);

            let (exp_rc, exp_off, exp_m, exp_scan) =
                mcp_json_gatekeeper_oracle_rust(&req, &policy, req_len, flags);
            let bucket = (-exp_rc) as usize;
            assert!(bucket < 7, "unexpected oracle decision {exp_rc}");
            code_counts[bucket] += 1;

            vectors.extend_from_slice(&req_len.to_le_bytes());
            vectors.extend_from_slice(&flags.to_le_bytes());
            vectors.extend_from_slice(&policy);
            vectors.extend_from_slice(&(copy_len as u32).to_le_bytes());
            vectors.extend_from_slice(&payload[..copy_len]);
            vectors.extend_from_slice(&exp_rc.to_le_bytes());
            vectors.extend_from_slice(&exp_off.to_le_bytes());
            vectors.extend_from_slice(&exp_m.to_le_bytes());
            vectors.extend_from_slice(&exp_scan.to_le_bytes());
        }

        for (idx, &cnt) in code_counts.iter().enumerate() {
            assert!(
                cnt > 0,
                "decision code -{} was not exercised in 5,000-call JSON gatekeeper silicon suite",
                idx
            );
        }

        let sym_bin = out_dir.join("gk_symbol.bin");
        let vec_bin = out_dir.join("gk_vectors.bin");
        let tramp_s = out_dir.join("trampoline.S");
        let harness_c = out_dir.join("harness.c");
        let harness_bin = out_dir.join("gk_silicon_harness");

        let tramp_src = r#"
.text
.globl call_abi_checked
.type call_abi_checked, @function
call_abi_checked:
    pushq %rbx
    pushq %rbp
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    subq $24, %rsp
    movq %rdi, 0(%rsp)
    movq %rsp, 8(%rsp)
    movq %r9, 16(%rsp)

    movq %rsi, %rdi
    movq %rdx, %rsi
    movq %rcx, %rdx
    movq %r8,  %rcx

    movabsq $0xA5A5A5A5DEADBEEF, %rax
    leaq -4096(%rsp), %r11
    movq $512, %rbx
.Lpoison_loop:
    movq %rax, (%r11)
    addq $8, %r11
    decq %rbx
    jnz .Lpoison_loop

    movabsq $0x1111222233334444, %rbx
    movabsq $0x2222333344445555, %rbp
    movabsq $0x3333444455556666, %r12
    movabsq $0x4444555566667777, %r13
    movabsq $0x5555666677778888, %r14
    movabsq $0x6666777788889999, %r15

    movq 0(%rsp), %r10
    call *%r10

    xorq %rcx, %rcx
    movabsq $0x1111222233334444, %rdx
    cmpq %rdx, %rbx
    je .Lok_rbx
    orq $1, %rcx
.Lok_rbx:
    movabsq $0x2222333344445555, %rdx
    cmpq %rdx, %rbp
    je .Lok_rbp
    orq $2, %rcx
.Lok_rbp:
    movabsq $0x3333444455556666, %rdx
    cmpq %rdx, %r12
    je .Lok_r12
    orq $4, %rcx
.Lok_r12:
    movabsq $0x4444555566667777, %rdx
    cmpq %rdx, %r13
    je .Lok_r13
    orq $8, %rcx
.Lok_r13:
    movabsq $0x5555666677778888, %rdx
    cmpq %rdx, %r14
    je .Lok_r14
    orq $16, %rcx
.Lok_r14:
    movabsq $0x6666777788889999, %rdx
    cmpq %rdx, %r15
    je .Lok_r15
    orq $32, %rcx
.Lok_r15:
    cmpq 8(%rsp), %rsp
    je .Lok_rsp
    orq $64, %rcx
.Lok_rsp:
    movq 16(%rsp), %r9
    movq %rcx, (%r9)

    addq $24, %rsp
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbp
    popq %rbx
    ret
.size call_abi_checked, .-call_abi_checked
.section .note.GNU-stack,"",@progbits
"#;

        let harness_src = r#"
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

extern uint64_t call_abi_checked(
    void *fn,
    uint64_t a0,
    uint64_t a1,
    uint64_t a2,
    uint64_t a3,
    uint64_t *clobber_mask
);

typedef struct {
    uint8_t *base;
    uint8_t *data;
    size_t data_size;
    size_t total_size;
} GuardedMem;

static GuardedMem alloc_guarded_rw(size_t data_pages_bytes) {
    const size_t page = 4096;
    size_t total = page + data_pages_bytes + page;
    void *raw = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap"); exit(2); }
    uint8_t *b = (uint8_t *)raw;
    if (mprotect(b, page, PROT_NONE) != 0) { perror("mprotect lo"); exit(2); }
    if (mprotect(b + page + data_pages_bytes, page, PROT_NONE) != 0) { perror("mprotect hi"); exit(2); }
    GuardedMem g = { b, b + page, data_pages_bytes, total };
    return g;
}

static GuardedMem load_guarded_rx(const uint8_t *code, size_t n) {
    size_t data_pages = ((n + 4095) / 4096) * 4096;
    GuardedMem g = alloc_guarded_rw(data_pages);
    memset(g.data, 0xCC, data_pages);
    memcpy(g.data, code, n);
    if (mprotect(g.data, data_pages, PROT_READ | PROT_EXEC) != 0) {
        perror("mprotect RX");
        exit(2);
    }
    return g;
}

static uint64_t rd_u64(const uint8_t *p) {
    uint64_t v = 0;
    memcpy(&v, p, 8);
    return v;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    FILE *fc = fopen(argv[1], "rb");
    if (!fc) return 2;
    fseek(fc, 0, SEEK_END);
    long csz = ftell(fc);
    rewind(fc);
    uint8_t *code = (uint8_t *)malloc((size_t)csz);
    if (!code || fread(code, 1, (size_t)csz, fc) != (size_t)csz) return 2;
    fclose(fc);

    FILE *fv = fopen(argv[2], "rb");
    if (!fv) return 2;
    uint64_t total_calls = 0;
    if (fread(&total_calls, 8, 1, fv) != 1) return 2;

    GuardedMem rx_a = load_guarded_rx(code, (size_t)csz);
    GuardedMem rx_b = { NULL, NULL, 0, 0 };
    void *active_fn = rx_a.data;

    GuardedMem req_mem = alloc_guarded_rw(4096);
    GuardedMem pol_mem = alloc_guarded_rw(4096);
    uint8_t req_snap[4096];
    uint8_t pol_hdr_snap[32];

    uint64_t mismatches = 0, clobbers = 0, req_mutations = 0, hotswaps = 0;

    for (uint64_t i = 0; i < total_calls; i++) {
        if (i == total_calls / 2) {
            rx_b = load_guarded_rx(code, (size_t)csz);
            if (mprotect(rx_a.data, rx_a.data_size, PROT_NONE) != 0) return 2;
            active_fn = rx_b.data;
            hotswaps++;
        }

        uint64_t req_len = 0, flags = 0;
        uint8_t pol_in[512];
        uint32_t plen = 0;
        if (fread(&req_len, 8, 1, fv) != 1 ||
            fread(&flags, 8, 1, fv) != 1 ||
            fread(pol_in, 1, 512, fv) != 512 ||
            fread(&plen, 4, 1, fv) != 1 ||
            plen > 4096) return 2;
        memset(req_mem.data, 0, 4096);
        if (plen > 0 && fread(req_mem.data, 1, plen, fv) != plen) return 2;
        int64_t exp_rc = 0, exp_m = 0;
        uint64_t exp_off = 0, exp_scan = 0;
        if (fread(&exp_rc, 8, 1, fv) != 1 ||
            fread(&exp_off, 8, 1, fv) != 1 ||
            fread(&exp_m, 8, 1, fv) != 1 ||
            fread(&exp_scan, 8, 1, fv) != 1) return 2;

        uint8_t *pol = (i & 1) ? (pol_mem.data + 4096 - 512) : pol_mem.data;
        memcpy(pol, pol_in, 512);
        memcpy(req_snap, req_mem.data, 4096);
        memcpy(pol_hdr_snap, pol_in, 32);

        uint64_t clob = 0;
        uint64_t rc_u = call_abi_checked(
            active_fn,
            (uint64_t)(uintptr_t)req_mem.data,
            (uint64_t)(uintptr_t)pol,
            req_len,
            flags,
            &clob
        );
        int64_t got_rc = (int64_t)rc_u;
        int64_t got_dec = (int64_t)rd_u64(pol + 96);
        uint64_t got_off = rd_u64(pol + 104);
        int64_t got_m = (int64_t)rd_u64(pol + 112);
        uint64_t got_scan = rd_u64(pol + 120);

        if (clob != 0) clobbers++;
        if (memcmp(req_mem.data, req_snap, 4096) != 0) req_mutations++;
        if (memcmp(pol, pol_hdr_snap, 32) != 0 ||
            got_rc != exp_rc ||
            got_dec != exp_rc ||
            got_off != exp_off ||
            got_m != exp_m ||
            got_scan != exp_scan) {
            if (mismatches < 5) {
                fprintf(stderr,
                    "MISMATCH call=%llu got=(rc=%lld dec=%lld off=%llu m=%lld scan=%llu) exp=(rc=%lld off=%llu m=%lld scan=%llu)\n",
                    (unsigned long long)i,
                    (long long)got_rc, (long long)got_dec, (unsigned long long)got_off,
                    (long long)got_m, (unsigned long long)got_scan,
                    (long long)exp_rc, (unsigned long long)exp_off,
                    (long long)exp_m, (unsigned long long)exp_scan);
            }
            mismatches++;
        }
    }

    fclose(fv);
    free(code);
    printf("CALLS=%llu MISMATCHES=%llu CLOBBERS=%llu REQ_MUTATIONS=%llu HOTSWAPS=%llu\n",
        (unsigned long long)total_calls,
        (unsigned long long)mismatches,
        (unsigned long long)clobbers,
        (unsigned long long)req_mutations,
        (unsigned long long)hotswaps);
    return (mismatches == 0 && clobbers == 0 && req_mutations == 0 && hotswaps == 1) ? 0 : 1;
}
"#;

        fs::write(&sym_bin, &symbol_bytes).expect("write symbol bin");
        fs::write(&vec_bin, &vectors).expect("write vectors bin");
        fs::write(&tramp_s, tramp_src.as_bytes()).expect("write trampoline.S");
        fs::write(&harness_c, harness_src.as_bytes()).expect("write harness.c");

        let cc = std::env::var("CC")
            .ok()
            .filter(|s| !s.trim().is_empty())
            .unwrap_or_else(|| {
                let nix_clang =
                    "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
                if Path::new(nix_clang).is_file() {
                    nix_clang.to_string()
                } else {
                    "cc".to_string()
                }
            });

        let compile = Command::new(&cc)
            .args(["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror"])
            .arg(&harness_c)
            .arg(&tramp_s)
            .arg("-o")
            .arg(&harness_bin)
            .output()
            .expect("spawn host C compiler");
        assert!(
            compile.status.success(),
            "failed compiling JSON gatekeeper silicon harness:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );

        let run = Command::new(&harness_bin)
            .arg(&sym_bin)
            .arg(&vec_bin)
            .output()
            .expect("run JSON gatekeeper Zen 5 PROT_NONE silicon harness");
        let stdout = String::from_utf8_lossy(&run.stdout).trim().to_string();
        let stderr = String::from_utf8_lossy(&run.stderr).trim().to_string();
        assert!(
            run.status.success(),
            "5,000-call JSON gatekeeper Zen 5 PROT_NONE parity harness failed (text_len={} B, stack={} B):\nstdout: {stdout}\nstderr: {stderr}",
            report.symbol_text_len,
            report.static_stack_bound_bytes
        );
        assert_eq!(
            stdout,
            "CALLS=5000 MISMATCHES=0 CLOBBERS=0 REQ_MUTATIONS=0 HOTSWAPS=1",
            "unexpected silicon harness output"
        );

        let _ = fs::remove_dir_all(&out_dir);
    }
}
