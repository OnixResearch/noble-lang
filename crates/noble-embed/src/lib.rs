#![forbid(unsafe_code)]
//! `noble-embed` — `inlean`-Inspired Hash-Addressed Rust Consumer Boundary Crate.
//!
//! Binds foreign Rust call sites strictly to content-addressed 4-layer behavioral identity
//! (`contract_id`, `abi_id`, `artifact_blake3`, and optional SP 800-208 `LMS_SHAKE_M32_H5`
//! public key), never trusting human filenames or C symbol names as identity.
//!
//! Security & TCB Invariants:
//! - `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digest,
//!   binding, serialization-check, or admission functions.
//! - [`VerifiedContractBinding`] has strictly PRIVATE fields, `Serialize` ONLY (**ZERO
//!   `Deserialize`**, **ZERO `Default`**), and is minted SOLELY after full fail-closed
//!   manifest MAC, ELF64 loader-view W^X + symbol extraction, `noble-pcc` triple-kernel
//!   `ReleaseReceipt` (`RELEASE_TRUST_MODEL`, `nanoda_stack_size_bytes == 8_388_608`,
//!   pinned `Subject::claim_id`), and optional LMS signature verification.
//! - Rejects `"unverified-build-artifact"` and ANY 1-bit manifest, `.so`, receipt, or
//!   signature tamper fail-closed.

use std::collections::BTreeMap;
use std::fmt;

use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
use noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only;
use noble_pcc::pqc_lms::LmsPublicKey;
use noble_pcc::release::custody::{
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC,
};
use noble_pcc::release::receipt::{
    verify_lms_signed_release_receipt, UntrustedLmsSignedReceiptEnvelope,
};
use noble_pcc::release::{
    ReleasePolicy, Subject, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use serde::{Deserialize, Serialize};

/// Canonical boundary package manifest schema accepted by `noble-embed`.
pub const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";

/// Pre-certification status (ALWAYS REJECTED by `noble-embed`).
pub const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";

/// Only admission status accepted by `noble-embed` (must additionally pass full cryptographic
/// `noble-pcc` triple-kernel `ReleaseReceipt` revalidation).
pub const TRIPLE_KERNEL_ADMITTED_STATUS: &str = "triple-kernel-admitted";

/// Canonical domain separator for `impl_cert_blake3`.
pub const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";

const MANIFEST_MAC_KEY_CONTEXT: &str = "noble/boundary-package/v1/manifest-mac";
const MAX_BOUNDARY_TEXT_BYTES: usize = 262_144;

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

/// Fail-closed structured error returned by `noble-embed` admission checks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmbedError {
    pub code: &'static str,
    pub message: String,
}

impl EmbedError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for EmbedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl std::error::Error for EmbedError {}

/// Compile-time or caller-supplied content-addressed pin for a foreign Rust consumer call site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractPin<'a> {
    pub contract_id: &'a str,
    pub abi_id: Option<&'a str>,
    pub artifact_blake3: Option<&'a str>,
    pub lms_pubkey_hex: Option<&'a str>,
}

/// Authenticated consumer binding minted SOLELY by [`load_admitted_boundary_package`] /
/// [`load_admitted_boundary_package_pinned`].
///
/// - Strictly PRIVATE fields
/// - `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**)
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedContractBinding {
    schema: String,
    admission_status: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    impl_cert_blake3: String,
    artifact_blake3: String,
    symbol_text_blake3: String,
    ssa_blake3: String,
    merkle_v2_blake3: String,
    release_receipt_blake3: String,
    claim_id_hex: String,
    export_alias: String,
    symbol_vaddr: u64,
    symbol_text_len: usize,
    static_stack_bound_bytes: usize,
    lms_authenticated_pubkey_hex: Option<String>,
    lms_leaf_index_q: Option<u32>,
}

impl VerifiedContractBinding {
    pub fn schema(&self) -> &str {
        &self.schema
    }

    pub fn admission_status(&self) -> &str {
        &self.admission_status
    }

    pub fn spec_id(&self) -> &str {
        &self.spec_id
    }

    pub fn contract_id(&self) -> &str {
        &self.contract_id
    }

    pub fn abi_id(&self) -> &str {
        &self.abi_id
    }

    pub fn impl_cert_blake3(&self) -> &str {
        &self.impl_cert_blake3
    }

    pub fn artifact_blake3(&self) -> &str {
        &self.artifact_blake3
    }

    pub fn symbol_text_blake3(&self) -> &str {
        &self.symbol_text_blake3
    }

    pub fn ssa_blake3(&self) -> &str {
        &self.ssa_blake3
    }

    pub fn merkle_v2_blake3(&self) -> &str {
        &self.merkle_v2_blake3
    }

    pub fn release_receipt_blake3(&self) -> &str {
        &self.release_receipt_blake3
    }

    pub fn claim_id_hex(&self) -> &str {
        &self.claim_id_hex
    }

    pub fn export_alias(&self) -> &str {
        &self.export_alias
    }

    pub const fn symbol_vaddr(&self) -> u64 {
        self.symbol_vaddr
    }

    pub const fn symbol_text_len(&self) -> usize {
        self.symbol_text_len
    }

    pub const fn static_stack_bound_bytes(&self) -> usize {
        self.static_stack_bound_bytes
    }

    pub fn lms_authenticated_pubkey_hex(&self) -> Option<&str> {
        self.lms_authenticated_pubkey_hex.as_deref()
    }

    pub const fn lms_leaf_index_q(&self) -> Option<u32> {
        self.lms_leaf_index_q
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct WireElfSecuritySummary {
    elf_type: String,
    wx_clean: bool,
    pt_load_count: usize,
    dt_needed_count: usize,
    dt_init_present: bool,
    dt_fini_present: bool,
    dt_textrel_present: bool,
    dt_reloc_present: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct WirePccAdmission {
    receipt_schema: String,
    subject_kind: String,
    trust_model: String,
    nanoda_stack_size_bytes: u64,
    stmt_blake3: String,
    semantics_blake3: String,
    pcc_receipt_filename: String,
    pcc_receipt_blake3: String,
    release_receipt_blake3: String,
    release_receipt: serde_json::Value,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lms_envelope_filename: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lms_envelope_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lms_pubkey_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lms_leaf_index_q: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    lms_envelope: Option<serde_json::Value>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
struct WireManifestPayload {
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    merkle_v2_blake3: Option<String>,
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
    elf_security: WireElfSecuritySummary,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    impl_cert_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pcc_admission: Option<WirePccAdmission>,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
struct WireManifestEnvelope {
    #[serde(flatten)]
    payload: WireManifestPayload,
    payload_blake3: String,
    keyed_mac_blake3: String,
    #[serde(default)]
    export_aliases: BTreeMap<String, String>,
}

fn validate_hex_64(raw: &str, field: &str) -> Result<String, EmbedError> {
    let trimmed = raw.trim();
    if trimmed.len() != 64 || !trimmed.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(EmbedError::new(
            "E_EMBED_INVALID_DIGEST",
            format!("field `{field}` must be 64 hex chars, got `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_ascii_lowercase())
}

fn decode_hex_32(raw: &str, field: &str) -> Result<[u8; 32], EmbedError> {
    let hex = validate_hex_64(raw, field)?;
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for i in 0..32 {
        let hi = match bytes[i * 2] {
            b'0'..=b'9' => bytes[i * 2] - b'0',
            b'a'..=b'f' => bytes[i * 2] - b'a' + 10,
            _ => {
                return Err(EmbedError::new(
                    "E_EMBED_INVALID_DIGEST",
                    format!("invalid hex in `{field}`"),
                ));
            }
        };
        let lo = match bytes[i * 2 + 1] {
            b'0'..=b'9' => bytes[i * 2 + 1] - b'0',
            b'a'..=b'f' => bytes[i * 2 + 1] - b'a' + 10,
            _ => {
                return Err(EmbedError::new(
                    "E_EMBED_INVALID_DIGEST",
                    format!("invalid hex in `{field}`"),
                ));
            }
        };
        out[i] = (hi << 4) | lo;
    }
    Ok(out)
}

fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, EmbedError> {
    let slice = bytes
        .get(off..off + 2)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "ELF truncated reading u16"))?;
    let mut arr = [0u8; 2];
    arr.copy_from_slice(slice);
    Ok(u16::from_le_bytes(arr))
}

fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, EmbedError> {
    let slice = bytes
        .get(off..off + 4)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "ELF truncated reading u32"))?;
    let mut arr = [0u8; 4];
    arr.copy_from_slice(slice);
    Ok(u32::from_le_bytes(arr))
}

fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, EmbedError> {
    let slice = bytes
        .get(off..off + 8)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "ELF truncated reading u64"))?;
    let mut arr = [0u8; 8];
    arr.copy_from_slice(slice);
    Ok(u64::from_le_bytes(arr))
}

fn read_i64_le(bytes: &[u8], off: usize) -> Result<i64, EmbedError> {
    Ok(i64::from_le_bytes(read_u64_le(bytes, off)?.to_le_bytes()))
}

fn inspect_so_loader_view(
    so_bytes: &[u8],
    fn_name: &str,
) -> Result<(WireElfSecuritySummary, u64, Vec<u8>), EmbedError> {
    if so_bytes.len() < 64 || so_bytes[0..4] != ELF_MAGIC {
        return Err(EmbedError::new(
            "E_EMBED_ELF_MAGIC",
            "input is not a valid ELF64 shared object",
        ));
    }
    if so_bytes[4] != 2 || so_bytes[5] != 1 {
        return Err(EmbedError::new(
            "E_EMBED_ELF_CLASS",
            "expected ELF64 little-endian shared object",
        ));
    }
    let e_type = read_u16_le(so_bytes, 16)?;
    if e_type != ET_DYN {
        return Err(EmbedError::new(
            "E_EMBED_ELF_TYPE",
            format!("expected ET_DYN ({ET_DYN}), got e_type={e_type}"),
        ));
    }
    let e_machine = read_u16_le(so_bytes, 18)?;
    if e_machine != EM_X86_64 {
        return Err(EmbedError::new(
            "E_EMBED_ELF_ARCH",
            format!("expected EM_X86_64 ({EM_X86_64}), got e_machine={e_machine}"),
        ));
    }

    let loader_img = LoaderImage::<DynamicCarrier>::from_bytes(so_bytes.to_vec(), 0).map_err(|e| {
        EmbedError::new(
            "E_EMBED_LOADER_IMAGE",
            format!("LoaderImage<DynamicCarrier> rejected .so: {e}"),
        )
    })?;

    let extracted = extract_elf_dynamic_symbol_text_loader_view_only(
        so_bytes,
        fn_name,
        MAX_BOUNDARY_TEXT_BYTES,
    )
    .map_err(|e| {
        EmbedError::new(
            "E_EMBED_SYMBOL_EXTRACT",
            format!("loader-view dynamic symbol extraction failed for `{fn_name}`: {e}"),
        )
    })?;

    let e_phoff = usize::try_from(read_u64_le(so_bytes, 32)?)
        .map_err(|_| EmbedError::new("E_EMBED_ELF_PHDR", "e_phoff overflows usize"))?;
    let e_phentsize = usize::from(read_u16_le(so_bytes, 54)?);
    let e_phnum = usize::from(read_u16_le(so_bytes, 56)?);
    if e_phentsize != 56 || e_phnum == 0 {
        return Err(EmbedError::new(
            "E_EMBED_ELF_PHDR",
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
            .ok_or_else(|| EmbedError::new("E_EMBED_ELF_PHDR", "PHDR offset overflow"))?;
        let p_type = read_u32_le(so_bytes, ph)?;
        let p_flags = read_u32_le(so_bytes, ph + 4)?;
        let p_offset = usize::try_from(read_u64_le(so_bytes, ph + 8)?)
            .map_err(|_| EmbedError::new("E_EMBED_ELF_PHDR", "p_offset overflows usize"))?;
        let p_filesz = usize::try_from(read_u64_le(so_bytes, ph + 32)?)
            .map_err(|_| EmbedError::new("E_EMBED_ELF_PHDR", "p_filesz overflows usize"))?;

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
                    EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC out of bounds")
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
        return Err(EmbedError::new(
            "E_EMBED_WX_VIOLATION",
            "ELF64 PT_LOAD violates W^X (PF_W | PF_X set)",
        ));
    }
    if !dynamic_found || pt_load_count != loader_img.pt_loads().len() {
        return Err(EmbedError::new(
            "E_EMBED_ELF_DYNAMIC",
            "invalid PT_DYNAMIC or PT_LOAD table",
        ));
    }
    if dt_needed_count > 0
        || dt_init_present
        || dt_fini_present
        || dt_textrel_present
        || dt_reloc_present
    {
        return Err(EmbedError::new(
            "E_EMBED_DYNAMIC_FORBIDDEN_TAG",
            "forbidden PT_DYNAMIC entry detected in boundary .so",
        ));
    }

    Ok((
        WireElfSecuritySummary {
            elf_type: "ET_DYN".to_string(),
            wx_clean,
            pt_load_count,
            dt_needed_count,
            dt_init_present,
            dt_fini_present,
            dt_textrel_present,
            dt_reloc_present,
        },
        extracted.vaddr,
        extracted.bytes,
    ))
}

fn compute_manifest_digests(payload: &WireManifestPayload) -> Result<(String, String), EmbedError> {
    let canon = serde_json::to_vec(payload).map_err(|e| {
        EmbedError::new(
            "E_EMBED_MANIFEST_SER",
            format!("failed serializing canonical manifest payload: {e}"),
        )
    })?;
    let payload_blake3 = blake3::hash(&canon).to_hex().to_string();
    let key_material = format!(
        "{}|{}|{}|{}|{}",
        payload.schema,
        payload.spec_id,
        payload.contract_id,
        payload.abi_id,
        payload.dossier_blake3
    );
    let mac_key = blake3::derive_key(MANIFEST_MAC_KEY_CONTEXT, key_material.as_bytes());
    let keyed_mac_blake3 = blake3::keyed_hash(&mac_key, &canon).to_hex().to_string();
    Ok((payload_blake3, keyed_mac_blake3))
}

fn compute_impl_cert_blake3(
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

/// Fail-closed consumer admission of a `boundary-package/v1` manifest + `.so` bytes pinned to
/// `expected_contract_id`.
///
/// Rejects `"unverified-build-artifact"` and ANY 1-bit tamper in the manifest, `.so`,
/// embedded `noble-pcc` triple-kernel `ReleaseReceipt`, or outer `export_aliases` table.
pub fn load_admitted_boundary_package(
    manifest_json: &str,
    so_bytes: &[u8],
    expected_contract_id: &str,
) -> Result<VerifiedContractBinding, EmbedError> {
    load_admitted_boundary_package_pinned(
        manifest_json,
        so_bytes,
        &ContractPin {
            contract_id: expected_contract_id,
            abi_id: None,
            artifact_blake3: None,
            lms_pubkey_hex: None,
        },
    )
}

/// Full content-addressed consumer admission pinned to `contract_id`, optional `abi_id`,
/// optional `artifact_blake3` (`.so` BLAKE3), and optional SP 800-208 LMS public key.
///
/// Exhaustively destructures every manifest & admission field (ZERO `..` wildcards).
pub fn load_admitted_boundary_package_pinned(
    manifest_json: &str,
    so_bytes: &[u8],
    pin: &ContractPin<'_>,
) -> Result<VerifiedContractBinding, EmbedError> {
    let ContractPin {
        contract_id: expected_contract_id,
        abi_id: expected_abi_id,
        artifact_blake3: expected_artifact_blake3,
        lms_pubkey_hex: expected_lms_pubkey_hex,
    } = *pin;

    let expected_contract_id = validate_hex_64(expected_contract_id, "expected_contract_id")?;
    let expected_abi_id = match expected_abi_id {
        Some(a) => Some(validate_hex_64(a, "expected_abi_id")?),
        None => None,
    };
    let expected_artifact_blake3 = match expected_artifact_blake3 {
        Some(a) => Some(validate_hex_64(a, "expected_artifact_blake3")?),
        None => None,
    };

    let env: WireManifestEnvelope = serde_json::from_str(manifest_json).map_err(|e| {
        EmbedError::new(
            "E_EMBED_MANIFEST_PARSE",
            format!("invalid boundary-manifest JSON: {e}"),
        )
    })?;

    let (recomputed_payload_b3, recomputed_mac_b3) = compute_manifest_digests(&env.payload)?;

    let WireManifestEnvelope {
        payload,
        payload_blake3,
        keyed_mac_blake3,
        export_aliases,
    } = env;

    let WireManifestPayload {
        schema,
        admission_status,
        trust_role: _,
        fn_name,
        so_filename: _,
        header_filename: _,
        alloc_map_filename: _,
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
        frame_bytes: _,
        saved_callee_regs: _,
        elf_security,
        impl_cert_blake3,
        pcc_admission,
    } = payload;

    if schema != BOUNDARY_PACKAGE_SCHEMA {
        return Err(EmbedError::new(
            "E_EMBED_SCHEMA_MISMATCH",
            format!("unexpected schema `{schema}` (expected `{BOUNDARY_PACKAGE_SCHEMA}`)"),
        ));
    }
    if admission_status == UNVERIFIED_BUILD_ARTIFACT_STATUS {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_ARTIFACT",
            "refusing to admit `unverified-build-artifact` (requires noble-pcc triple-kernel certification)",
        ));
    }
    if admission_status != TRIPLE_KERNEL_ADMITTED_STATUS {
        return Err(EmbedError::new(
            "E_EMBED_FORGED_ADMISSION",
            format!(
                "unsupported admission_status `{admission_status}` (required `{TRIPLE_KERNEL_ADMITTED_STATUS}`)"
            ),
        ));
    }

    let _ = validate_hex_64(&spec_id, "spec_id")?;
    let _ = validate_hex_64(&contract_id, "contract_id")?;
    let _ = validate_hex_64(&abi_id, "abi_id")?;
    let _ = validate_hex_64(&dossier_blake3, "dossier_blake3")?;
    let _ = validate_hex_64(&ssa_blake3, "ssa_blake3")?;
    let _ = validate_hex_64(&so_blake3, "so_blake3")?;
    let _ = validate_hex_64(&symbol_text_blake3, "symbol_text_blake3")?;
    let _ = validate_hex_64(&alloc_map_blake3, "alloc_map_blake3")?;
    let _ = validate_hex_64(&header_blake3, "header_blake3")?;

    if payload_blake3 != recomputed_payload_b3 {
        return Err(EmbedError::new(
            "E_EMBED_MANIFEST_TAMPERED",
            format!(
                "manifest payload_blake3 mismatch (recorded={payload_blake3}, recomputed={recomputed_payload_b3})"
            ),
        ));
    }
    if keyed_mac_blake3 != recomputed_mac_b3 {
        return Err(EmbedError::new(
            "E_EMBED_MANIFEST_MAC_MISMATCH",
            format!(
                "manifest keyed_mac_blake3 mismatch (recorded={keyed_mac_blake3}, recomputed={recomputed_mac_b3})"
            ),
        ));
    }

    if contract_id != expected_contract_id {
        return Err(EmbedError::new(
            "E_EMBED_CONTRACT_MISMATCH",
            format!("manifest contract_id `{contract_id}` != pinned `{expected_contract_id}`"),
        ));
    }
    if let Some(exp_abi) = expected_abi_id {
        if abi_id != exp_abi {
            return Err(EmbedError::new(
                "E_EMBED_ABI_MISMATCH",
                format!("manifest abi_id `{abi_id}` != pinned `{exp_abi}`"),
            ));
        }
    }

    if so_bytes.len() != so_size_bytes {
        return Err(EmbedError::new(
            "E_EMBED_SO_SIZE_MISMATCH",
            format!(".so byte length ({}) != manifest so_size_bytes ({so_size_bytes})", so_bytes.len()),
        ));
    }
    let actual_so_b3 = blake3::hash(so_bytes).to_hex().to_string();
    if actual_so_b3 != so_blake3 {
        return Err(EmbedError::new(
            "E_EMBED_SO_TAMPERED",
            format!(".so BLAKE3 `{actual_so_b3}` != manifest `{so_blake3}`"),
        ));
    }
    if let Some(exp_art) = expected_artifact_blake3 {
        if actual_so_b3 != exp_art {
            return Err(EmbedError::new(
                "E_EMBED_ARTIFACT_MISMATCH",
                format!(".so artifact_blake3 `{actual_so_b3}` != pinned `{exp_art}`"),
            ));
        }
    }

    let (actual_elf_sec, actual_vaddr, symbol_bytes) = inspect_so_loader_view(so_bytes, &fn_name)?;
    if actual_vaddr != symbol_vaddr
        || symbol_bytes.len() != symbol_text_len
        || actual_elf_sec != elf_security
    {
        return Err(EmbedError::new(
            "E_EMBED_SYMBOL_MISMATCH",
            "loader-view ELF64 symbol metadata disagrees with manifest",
        ));
    }
    let actual_sym_b3_arr = *blake3::hash(&symbol_bytes).as_bytes();
    let actual_sym_b3_hex = blake3::Hash::from_bytes(actual_sym_b3_arr)
        .to_hex()
        .to_string();
    if actual_sym_b3_hex != symbol_text_blake3 {
        return Err(EmbedError::new(
            "E_EMBED_SYMBOL_TAMPERED",
            format!(
                "loader-view symbol bytes BLAKE3 `{actual_sym_b3_hex}` != manifest `{symbol_text_blake3}`"
            ),
        ));
    }

    let merkle_v2_blake3 = merkle_v2_blake3.ok_or_else(|| {
        EmbedError::new(
            "E_EMBED_MISSING_MERKLE_V2",
            "admitted manifest missing merkle_v2_blake3",
        )
    })?;
    let _ = validate_hex_64(&merkle_v2_blake3, "merkle_v2_blake3")?;

    let recorded_impl_cert = impl_cert_blake3.ok_or_else(|| {
        EmbedError::new(
            "E_EMBED_MISSING_IMPL_CERT",
            "admitted manifest missing impl_cert_blake3",
        )
    })?;
    let _ = validate_hex_64(&recorded_impl_cert, "impl_cert_blake3")?;

    let pcc_wire = pcc_admission.ok_or_else(|| {
        EmbedError::new(
            "E_EMBED_MISSING_PCC_ADMISSION",
            "admitted manifest missing pcc_admission block",
        )
    })?;

    let WirePccAdmission {
        receipt_schema: _,
        subject_kind,
        trust_model,
        nanoda_stack_size_bytes,
        stmt_blake3,
        semantics_blake3: _,
        pcc_receipt_filename: _,
        pcc_receipt_blake3: _,
        release_receipt_blake3,
        release_receipt,
        lms_envelope_filename: _,
        lms_envelope_blake3: _,
        lms_pubkey_hex: wire_lms_pubkey_hex,
        lms_leaf_index_q: wire_lms_leaf_q,
        lms_envelope,
    } = pcc_wire;

    if trust_model != RELEASE_TRUST_MODEL {
        return Err(EmbedError::new(
            "E_EMBED_PCC_TRUST_MODEL",
            format!("pcc_admission trust_model `{trust_model}` != required `{RELEASE_TRUST_MODEL}`"),
        ));
    }
    if nanoda_stack_size_bytes != RELEASE_NANODA_STACK_BYTES {
        return Err(EmbedError::new(
            "E_EMBED_PCC_STACK_LIMIT",
            format!(
                "pcc_admission nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) != required ({RELEASE_NANODA_STACK_BYTES})"
            ),
        ));
    }

    let untrusted_release: UntrustedReceipt = serde_json::from_value(release_receipt).map_err(|e| {
        EmbedError::new(
            "E_EMBED_PCC_RECEIPT_INVALID",
            format!("invalid embedded UntrustedReceipt: {e}"),
        )
    })?;
    if untrusted_release.subject_kind != subject_kind {
        return Err(EmbedError::new(
            "E_EMBED_PCC_RECEIPT_INVALID",
            "pcc_admission subject_kind disagrees with embedded release_receipt.subject_kind",
        ));
    }

    let ssa_b3 = decode_hex_32(&ssa_blake3, "ssa_blake3")?;
    let stmt_b3 = decode_hex_32(&stmt_blake3, "stmt_blake3")?;
    let alloc_b3 = decode_hex_32(&alloc_map_blake3, "alloc_map_blake3")?;
    let src_closure_b3 = decode_hex_32(
        &untrusted_release.source_closure_blake3,
        "source_closure_blake3",
    )?;

    let expected_claim_id = match untrusted_release.subject_kind.as_str() {
        "store_world_regalloc" => {
            if untrusted_release.source_closure_blake3
                != PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC
            {
                return Err(EmbedError::new(
                    "E_EMBED_PCC_SOURCE_CLOSURE",
                    "release_receipt source_closure_blake3 disagrees with compiled-in StoreWorldRegalloc pin",
                ));
            }
            Subject::StoreWorldRegalloc {
                fn_name: fn_name.clone(),
                ssa_blake3: ssa_b3,
                alloc_map_blake3: alloc_b3,
                elf_text_blake3: actual_sym_b3_arr,
                stmt_blake3: stmt_b3,
            }
            .claim_id(&src_closure_b3)
        }
        "store_world" => {
            if untrusted_release.source_closure_blake3 != PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD
            {
                return Err(EmbedError::new(
                    "E_EMBED_PCC_SOURCE_CLOSURE",
                    "release_receipt source_closure_blake3 disagrees with compiled-in StoreWorld pin",
                ));
            }
            Subject::StoreWorld {
                fn_name: fn_name.clone(),
                ssa_blake3: ssa_b3,
                elf_text_blake3: actual_sym_b3_arr,
                stmt_blake3: stmt_b3,
            }
            .claim_id(&src_closure_b3)
        }
        other => {
            return Err(EmbedError::new(
                "E_EMBED_PCC_UNSUPPORTED_SUBJECT",
                format!("unsupported release_receipt subject_kind `{other}`"),
            ));
        }
    };

    let policy = ReleasePolicy::pinned_435();
    let validated = untrusted_release
        .revalidate_against(&policy, actual_sym_b3_arr, expected_claim_id)
        .map_err(|denial| {
            EmbedError::new(
                "E_EMBED_PCC_RECEIPT_INVALID",
                format!("noble-pcc triple-kernel ReleaseReceipt revalidation failed: {denial}"),
            )
        })?;
    if validated.receipt_blake3() != release_receipt_blake3 {
        return Err(EmbedError::new(
            "E_EMBED_PCC_RECEIPT_INVALID",
            "pcc_admission release_receipt_blake3 disagrees with revalidated receipt_blake3",
        ));
    }

    let recomputed_impl_cert = compute_impl_cert_blake3(
        &abi_id,
        &actual_so_b3,
        &actual_sym_b3_hex,
        &ssa_blake3,
        &merkle_v2_blake3,
        validated.receipt_blake3(),
    );
    if recomputed_impl_cert != recorded_impl_cert {
        return Err(EmbedError::new(
            "E_EMBED_IMPL_CERT_MISMATCH",
            format!(
                "impl_cert_blake3 `{recorded_impl_cert}` != recomputed `{recomputed_impl_cert}`"
            ),
        ));
    }
    if export_aliases.get(&fn_name).map(String::as_str) != Some(recomputed_impl_cert.as_str()) {
        return Err(EmbedError::new(
            "E_EMBED_EXPORT_ALIAS_MISMATCH",
            format!(
                "outer export_aliases[`{fn_name}`] must map to exact impl_cert_blake3 `{recomputed_impl_cert}`"
            ),
        ));
    }

    // Optional SP 800-208 LMS cryptographic signature verification when pinned by caller
    let (lms_authenticated_pubkey_hex, lms_leaf_index_q) = if let Some(pinned_pk_hex) =
        expected_lms_pubkey_hex
    {
        let pubkey = LmsPublicKey::from_hex(pinned_pk_hex).map_err(|e| {
            EmbedError::new("E_EMBED_LMS_INVALID_PUBKEY", format!("invalid pinned LMS pubkey: {e}"))
        })?;
        let env_val = lms_envelope.ok_or_else(|| {
            EmbedError::new(
                "E_EMBED_LMS_MISSING_ENVELOPE",
                "caller pinned LMS public key but manifest carries no lms_envelope",
            )
        })?;
        let lms_env: UntrustedLmsSignedReceiptEnvelope =
            serde_json::from_value(env_val).map_err(|e| {
                EmbedError::new(
                    "E_EMBED_LMS_INVALID_ENVELOPE",
                    format!("invalid UntrustedLmsSignedReceiptEnvelope: {e}"),
                )
            })?;
        let verified_lms = verify_lms_signed_release_receipt(
            &lms_env,
            &pubkey,
            &policy,
            actual_sym_b3_arr,
            expected_claim_id,
        )
        .map_err(|denial| {
            EmbedError::new(
                "E_EMBED_LMS_SIGNATURE_INVALID",
                format!("LMS-signed release receipt failed verification: {denial}"),
            )
        })?;
        if verified_lms.receipt_blake3() != validated.receipt_blake3() {
            return Err(EmbedError::new(
                "E_EMBED_LMS_RECEIPT_MISMATCH",
                "LMS envelope receipt_blake3 disagrees with admitted ReleaseReceipt",
            ));
        }
        if let Some(ref wpk) = wire_lms_pubkey_hex {
            if wpk != &pubkey.to_hex() {
                return Err(EmbedError::new(
                    "E_EMBED_LMS_PUBKEY_MISMATCH",
                    "manifest lms_pubkey_hex disagrees with caller-pinned LMS public key",
                ));
            }
        }
        if let Some(wq) = wire_lms_leaf_q {
            if wq != verified_lms.lms_signature().leaf_index_q() {
                return Err(EmbedError::new(
                    "E_EMBED_LMS_LEAF_MISMATCH",
                    "manifest lms_leaf_index_q disagrees with verified LMS signature leaf",
                ));
            }
        }
        (
            Some(pubkey.to_hex()),
            Some(verified_lms.lms_signature().leaf_index_q()),
        )
    } else {
        (None, None)
    };

    Ok(VerifiedContractBinding {
        schema,
        admission_status,
        spec_id,
        contract_id,
        abi_id,
        impl_cert_blake3: recomputed_impl_cert,
        artifact_blake3: actual_so_b3,
        symbol_text_blake3: actual_sym_b3_hex,
        ssa_blake3,
        merkle_v2_blake3,
        release_receipt_blake3: validated.receipt_blake3().to_string(),
        claim_id_hex: validated.claim_id_hex(),
        export_alias: fn_name,
        symbol_vaddr,
        symbol_text_len,
        static_stack_bound_bytes,
        lms_authenticated_pubkey_hex,
        lms_leaf_index_q,
    })
}

/// `inlean`-inspired declarative macro binding a foreign Rust call site strictly to a
/// compile-time-pinned `contract_id` + `abi_id` + `artifact_blake3` (and optional
/// SP 800-208 `lms_pubkey_hex`).
///
/// Enforces compile-time digest length invariants (`64` hex chars for BLAKE3 pins, `112` hex
/// chars for LMS public keys) and generates `load(manifest_json, so_bytes)` returning a
/// [`VerifiedContractBinding`] or failing closed on `"unverified-build-artifact"` or any tamper.
#[macro_export]
macro_rules! noble_bind_contract {
    (
        $vis:vis mod $mod_name:ident {
            contract_id: $contract_id:expr,
            abi_id: $abi_id:expr,
            artifact_blake3: $artifact_blake3:expr $(,)?
        }
    ) => {
        $vis mod $mod_name {
            pub const CONTRACT_ID: &str = $contract_id;
            pub const ABI_ID: &str = $abi_id;
            pub const ARTIFACT_BLAKE3: &str = $artifact_blake3;
            pub const LMS_PUBKEY_HEX: Option<&str> = None;

            const _: () = {
                assert!(CONTRACT_ID.len() == 64, "noble_bind_contract!: contract_id must be 64 hex chars");
                assert!(ABI_ID.len() == 64, "noble_bind_contract!: abi_id must be 64 hex chars");
                assert!(ARTIFACT_BLAKE3.len() == 64, "noble_bind_contract!: artifact_blake3 must be 64 hex chars");
            };

            pub const fn pin() -> $crate::ContractPin<'static> {
                $crate::ContractPin {
                    contract_id: CONTRACT_ID,
                    abi_id: Some(ABI_ID),
                    artifact_blake3: Some(ARTIFACT_BLAKE3),
                    lms_pubkey_hex: LMS_PUBKEY_HEX,
                }
            }

            pub fn load(
                manifest_json: &str,
                so_bytes: &[u8],
            ) -> Result<$crate::VerifiedContractBinding, $crate::EmbedError> {
                $crate::load_admitted_boundary_package_pinned(manifest_json, so_bytes, &pin())
            }
        }
    };
    (
        $vis:vis mod $mod_name:ident {
            contract_id: $contract_id:expr,
            abi_id: $abi_id:expr,
            artifact_blake3: $artifact_blake3:expr,
            lms_pubkey_hex: $lms_pubkey_hex:expr $(,)?
        }
    ) => {
        $vis mod $mod_name {
            pub const CONTRACT_ID: &str = $contract_id;
            pub const ABI_ID: &str = $abi_id;
            pub const ARTIFACT_BLAKE3: &str = $artifact_blake3;
            pub const LMS_PUBKEY_HEX: Option<&str> = Some($lms_pubkey_hex);

            const _: () = {
                assert!(CONTRACT_ID.len() == 64, "noble_bind_contract!: contract_id must be 64 hex chars");
                assert!(ABI_ID.len() == 64, "noble_bind_contract!: abi_id must be 64 hex chars");
                assert!(ARTIFACT_BLAKE3.len() == 64, "noble_bind_contract!: artifact_blake3 must be 64 hex chars");
                assert!(($lms_pubkey_hex).len() == 112, "noble_bind_contract!: lms_pubkey_hex must be 112 hex chars");
            };

            pub const fn pin() -> $crate::ContractPin<'static> {
                $crate::ContractPin {
                    contract_id: CONTRACT_ID,
                    abi_id: Some(ABI_ID),
                    artifact_blake3: Some(ARTIFACT_BLAKE3),
                    lms_pubkey_hex: LMS_PUBKEY_HEX,
                }
            }

            pub fn load(
                manifest_json: &str,
                so_bytes: &[u8],
            ) -> Result<$crate::VerifiedContractBinding, $crate::EmbedError> {
                $crate::load_admitted_boundary_package_pinned(manifest_json, so_bytes, &pin())
            }
        }
    };
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc::pqc_lms::{
        canonical_receipt_signing_message, shake256_32, LmsSignature, LMOTS_SHAKE_N32_W8,
        LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, LMS_SHAKE_M32_H5,
    };
    use noble_pcc::release::receipt::{
        LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA, RELEASE_RECEIPT_DIGEST_DOMAIN,
    };
    use noble_pcc::release::RELEASE_RECEIPT_SCHEMA;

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
            shake256_32(&buf)
        }

        fn derive_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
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
                let kc = shake256_32(&kc_in);
                let mut leaf_in = [0u8; 54];
                leaf_in[0..16].copy_from_slice(&tree_i);
                leaf_in[16..20].copy_from_slice(&(32 + q).to_be_bytes());
                leaf_in[20..22].copy_from_slice(&[0x82, 0x82]);
                leaf_in[22..54].copy_from_slice(&kc);
                nodes[(32 + q) as usize] = shake256_32(&leaf_in);
            }
            for r in (1..32usize).rev() {
                let mut intr = [0u8; 86];
                intr[0..16].copy_from_slice(&tree_i);
                intr[16..20].copy_from_slice(&(r as u32).to_be_bytes());
                intr[20..22].copy_from_slice(&[0x83, 0x83]);
                intr[22..54].copy_from_slice(&nodes[2 * r]);
                intr[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&intr);
            }
            Self { tree_i, seed, nodes }
        }

        fn pubkey_hex(&self) -> String {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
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
            let q_hash = shake256_32(&q_in);
            let mut cksm = 0u16;
            for &b in &q_hash {
                cksm = cksm.wrapping_add(u16::from(255u8 - b));
            }
            let mut q_cksm = [0u8; 34];
            q_cksm[0..32].copy_from_slice(&q_hash);
            q_cksm[32..34].copy_from_slice(&cksm.to_be_bytes());

            let mut sig = Vec::with_capacity(1292);
            sig.extend_from_slice(&q_be);
            sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            sig.extend_from_slice(&c);
            for (i, &a) in q_cksm.iter().enumerate() {
                let mut tmp = Self::derive_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                sig.extend_from_slice(&tmp);
            }
            sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_num = (32 + q) as usize;
            for _ in 0..5 {
                sig.extend_from_slice(&self.nodes[node_num ^ 1]);
                node_num >>= 1;
            }
            LmsSignature::from_bytes(&sig).expect("valid sig").to_hex()
        }
    }

    /// Build a minimal valid ELF64 PIC ET_DYN `.so` exporting `fn_name` with exact `code` bytes.
    fn build_minimal_et_dyn_so(fn_name: &str, code: &[u8]) -> Vec<u8> {
        let mut elf = vec![0u8; 0x3000];
        // ELF64 header
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = 2; // ELFCLASS64
        elf[5] = 1; // ELFDATA2LSB
        elf[6] = 1; // EV_CURRENT
        elf[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        elf[40..48].copy_from_slice(&0x2000u64.to_le_bytes()); // e_shoff
        elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        elf[56..58].copy_from_slice(&4u16.to_le_bytes()); // e_phnum = 4 (2 PT_LOAD + PT_DYNAMIC + PT_GNU_STACK)
        elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
        elf[60..62].copy_from_slice(&5u16.to_le_bytes()); // e_shnum = 5
        elf[62..64].copy_from_slice(&4u16.to_le_bytes()); // e_shstrndx = 4 (.shstrtab)

        // Layout:
        //   0x0000..0x1000: R-- headers + dynstr (0x400) + dynsym (0x500) + hash (0x600) + dynamic (0x700)
        //   0x1000..0x2000: R-X .text (code at 0x1000)
        //   0x2000..0x2400: section headers (5 * 64 = 320 B)
        //   0x2400..0x2500: .shstrtab
        let write_phdr = |buf: &mut [u8], idx: usize, p_type: u32, flags: u32, off: u64, vaddr: u64, sz: u64, align: u64| {
            let p = 64 + idx * 56;
            buf[p..p + 4].copy_from_slice(&p_type.to_le_bytes());
            buf[p + 4..p + 8].copy_from_slice(&flags.to_le_bytes());
            buf[p + 8..p + 16].copy_from_slice(&off.to_le_bytes());
            buf[p + 16..p + 24].copy_from_slice(&vaddr.to_le_bytes());
            buf[p + 24..p + 32].copy_from_slice(&vaddr.to_le_bytes());
            buf[p + 32..p + 40].copy_from_slice(&sz.to_le_bytes());
            buf[p + 40..p + 48].copy_from_slice(&sz.to_le_bytes());
            buf[p + 48..p + 56].copy_from_slice(&align.to_le_bytes());
        };
        write_phdr(&mut elf, 0, PT_LOAD, 4, 0, 0, 0x1000, 0x1000); // PF_R
        write_phdr(&mut elf, 1, PT_LOAD, 5, 0x1000, 0x1000, 0x1000, 0x1000); // PF_R | PF_X
        write_phdr(&mut elf, 2, PT_DYNAMIC, 4, 0x700, 0x700, 0x100, 8);
        write_phdr(&mut elf, 3, 0x6474_e551, 6, 0, 0, 0, 16); // PT_GNU_STACK (PF_R | PF_W)

        // .dynstr at 0x400: "\0<fn_name>\0"
        let dynstr_off = 0x400usize;
        elf[dynstr_off] = 0;
        elf[dynstr_off + 1..dynstr_off + 1 + fn_name.len()].copy_from_slice(fn_name.as_bytes());
        elf[dynstr_off + 1 + fn_name.len()] = 0;
        let strsz = (fn_name.len() + 2) as u64;

        // .dynsym at 0x500: entry 0 (null), entry 1 (STT_FUNC, STB_GLOBAL, shndx=3 .text)
        let sym1 = 0x500 + 24;
        elf[sym1..sym1 + 4].copy_from_slice(&1u32.to_le_bytes()); // st_name = 1
        elf[sym1 + 4] = (1 << 4) | 2; // STB_GLOBAL | STT_FUNC
        elf[sym1 + 6..sym1 + 8].copy_from_slice(&3u16.to_le_bytes()); // st_shndx = 3 (.text)
        elf[sym1 + 8..sym1 + 16].copy_from_slice(&0x1000u64.to_le_bytes()); // st_value
        elf[sym1 + 16..sym1 + 24].copy_from_slice(&(code.len() as u64).to_le_bytes()); // st_size

        // DT_HASH (SYSV hash) at 0x600: nbucket=1, nchain=2, bucket[0]=1, chain[0]=0, chain[1]=0
        let hash_off = 0x600usize;
        elf[hash_off..hash_off + 4].copy_from_slice(&1u32.to_le_bytes());
        elf[hash_off + 4..hash_off + 8].copy_from_slice(&2u32.to_le_bytes());
        elf[hash_off + 8..hash_off + 12].copy_from_slice(&1u32.to_le_bytes());

        // PT_DYNAMIC at 0x700
        let dyn_entries: [(i64, u64); 6] = [
            (4, 0x600),  // DT_HASH
            (5, 0x400),  // DT_STRTAB
            (6, 0x500),  // DT_SYMTAB
            (10, strsz), // DT_STRSZ
            (11, 24),    // DT_SYMENT
            (0, 0),      // DT_NULL
        ];
        for (i, (tag, val)) in dyn_entries.iter().enumerate() {
            let p = 0x700 + i * 16;
            elf[p..p + 8].copy_from_slice(&tag.to_le_bytes());
            elf[p + 8..p + 16].copy_from_slice(&val.to_le_bytes());
        }

        // .text at 0x1000
        elf[0x1000..0x1000 + code.len()].copy_from_slice(code);

        // .shstrtab at 0x2400
        let shstrtab = b"\0.dynsym\0.dynstr\0.text\0.shstrtab\0";
        elf[0x2400..0x2400 + shstrtab.len()].copy_from_slice(shstrtab);
        let write_shdr = |buf: &mut [u8], idx: usize, name: u32, ty: u32, flags: u64, addr: u64, off: u64, sz: u64, link: u32, info: u32, align: u64, entsz: u64| {
            let p = 0x2000 + idx * 64;
            buf[p..p + 4].copy_from_slice(&name.to_le_bytes());
            buf[p + 4..p + 8].copy_from_slice(&ty.to_le_bytes());
            buf[p + 8..p + 16].copy_from_slice(&flags.to_le_bytes());
            buf[p + 16..p + 24].copy_from_slice(&addr.to_le_bytes());
            buf[p + 24..p + 32].copy_from_slice(&off.to_le_bytes());
            buf[p + 32..p + 40].copy_from_slice(&sz.to_le_bytes());
            buf[p + 40..p + 44].copy_from_slice(&link.to_le_bytes());
            buf[p + 44..p + 48].copy_from_slice(&info.to_le_bytes());
            buf[p + 48..p + 56].copy_from_slice(&align.to_le_bytes());
            buf[p + 56..p + 64].copy_from_slice(&entsz.to_le_bytes());
        };
        write_shdr(&mut elf, 1, 1, 11, 2, 0x500, 0x500, 48, 2, 1, 8, 24); // .dynsym
        write_shdr(&mut elf, 2, 9, 3, 2, 0x400, 0x400, strsz, 0, 0, 1, 0); // .dynstr
        write_shdr(&mut elf, 3, 17, 1, 6, 0x1000, 0x1000, code.len() as u64, 0, 0, 16, 0); // .text
        write_shdr(&mut elf, 4, 23, 3, 0, 0, 0x2400, shstrtab.len() as u64, 0, 0, 1, 0); // .shstrtab
        elf
    }

    fn compute_test_receipt_b3(v: &serde_json::Value) -> String {
        let mut h = blake3::Hasher::new();
        h.update(RELEASE_RECEIPT_DIGEST_DOMAIN.as_bytes());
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
        h.update(&v["nanoda_stack_size_bytes"].as_u64().unwrap().to_le_bytes());
        h.update(&v["con_ron_declarations_checked"].as_u64().unwrap().to_le_bytes());
        let axioms = v["axioms"].as_array().unwrap();
        h.update(&(axioms.len() as u64).to_le_bytes());
        for ax in axioms {
            let s = ax.as_str().unwrap();
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
            h.update(&[0u8]);
        }
        h.finalize().to_hex().to_string()
    }

    fn make_admitted_fixture(with_lms: bool) -> (String, Vec<u8>, String, String, String, String) {
        let fn_name = "mcp_json_egress_gatekeeper";
        let code = [0x48u8, 0x31, 0xc0, 0xc3]; // xor rax, rax; ret
        let so_bytes = build_minimal_et_dyn_so(fn_name, &code);
        let so_blake3 = blake3::hash(&so_bytes).to_hex().to_string();
        let sym_b3_arr = *blake3::hash(&code).as_bytes();
        let sym_b3_hex = blake3::Hash::from_bytes(sym_b3_arr).to_hex().to_string();

        let spec_id = blake3::hash(b"embed-spec-v1").to_hex().to_string();
        let contract_id = "1111111111111111111111111111111111111111111111111111111111111111".to_string();
        let abi_id = "2222222222222222222222222222222222222222222222222222222222222222".to_string();
        let dossier_blake3 = blake3::hash(b"embed-dossier-v1").to_hex().to_string();
        let ssa_b3_arr = *blake3::hash(b"embed-ssa-v1").as_bytes();
        let ssa_blake3 = blake3::Hash::from_bytes(ssa_b3_arr).to_hex().to_string();
        let merkle_v2_blake3 = blake3::hash(b"embed-merkle-v2").to_hex().to_string();
        let alloc_b3_arr = *blake3::hash(b"embed-alloc-v1").as_bytes();
        let alloc_map_blake3 = blake3::Hash::from_bytes(alloc_b3_arr).to_hex().to_string();
        let header_blake3 = blake3::hash(b"embed-header-v1").to_hex().to_string();
        let stmt_b3_arr = *blake3::hash(b"embed-stmt-v1").as_bytes();
        let stmt_blake3 = blake3::Hash::from_bytes(stmt_b3_arr).to_hex().to_string();
        let sem_blake3 = blake3::hash(b"embed-sem-v1").to_hex().to_string();

        let policy = ReleasePolicy::pinned_435();
        let src_closure_hex = PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC;
        let src_closure_arr = decode_hex_32(src_closure_hex, "src_closure").unwrap();
        let claim_id = Subject::StoreWorldRegalloc {
            fn_name: fn_name.to_string(),
            ssa_blake3: ssa_b3_arr,
            alloc_map_blake3: alloc_b3_arr,
            elf_text_blake3: sym_b3_arr,
            stmt_blake3: stmt_b3_arr,
        }
        .claim_id(&src_closure_arr);
        let claim_hex = blake3::Hash::from_bytes(claim_id).to_hex().to_string();

        let mut rr = serde_json::json!({
            "schema": RELEASE_RECEIPT_SCHEMA,
            "subject_kind": "store_world_regalloc",
            "trust_model": policy.expected_trust_model,
            "artifact_blake3": sym_b3_hex,
            "claim_id": claim_hex,
            "source_closure_blake3": src_closure_hex,
            "base_closure_blake3": blake3::hash(b"base").to_hex().to_string(),
            "export_blake3": blake3::hash(b"export").to_hex().to_string(),
            "lean_binary_sha256": policy.expected_lean_binary_sha256,
            "libleanshared_sha256": policy.expected_libleanshared_sha256,
            "leanexport_sha256": policy.expected_leanexport_sha256,
            "nanoda_sha256": policy.expected_nanoda_sha256,
            "nanoda_stack_size_bytes": policy.required_nanoda_stack_size_bytes,
            "con_ron_sha256": policy.expected_con_ron_sha256,
            "con_ron_declarations_checked": 64,
            "leanchecker_paranoid_sha256": policy.expected_leanchecker_paranoid_sha256,
            "axioms": ["propext", "Quot.sound"],
            "receipt_blake3": "",
        });
        let rb3_hex = compute_test_receipt_b3(&rr);
        rr["receipt_blake3"] = serde_json::Value::String(rb3_hex.clone());
        let rb3_arr = decode_hex_32(&rb3_hex, "rb3").unwrap();

        let kp = TestLmsSigner::from_seed(
            [0x33u8; 16],
            *blake3::hash(b"noble-embed-lms-seed").as_bytes(),
        );
        let pubkey_hex = kp.pubkey_hex();
        let (lms_env_opt, lms_pk_opt, lms_q_opt) = if with_lms {
            let msg = canonical_receipt_signing_message(&rb3_arr, &sym_b3_arr, &claim_id);
            let sig_hex = kp.sign_hex(2, [0x77u8; 32], &msg);
            let env = serde_json::json!({
                "schema": LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA,
                "signature_kind": LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
                "receipt": rr,
                "lms_signature_hex": sig_hex,
            });
            (Some(env), Some(pubkey_hex.clone()), Some(2u32))
        } else {
            (None, None, None)
        };

        let impl_cert = compute_impl_cert_blake3(
            &abi_id,
            &so_blake3,
            &sym_b3_hex,
            &ssa_blake3,
            &merkle_v2_blake3,
            &rb3_hex,
        );

        let payload = WireManifestPayload {
            schema: BOUNDARY_PACKAGE_SCHEMA.to_string(),
            admission_status: TRIPLE_KERNEL_ADMITTED_STATUS.to_string(),
            trust_role: "triple_kernel_pcc_admitted_boundary_artifact".to_string(),
            fn_name: fn_name.to_string(),
            so_filename: format!("{fn_name}.so"),
            header_filename: format!("{fn_name}.h"),
            alloc_map_filename: format!("{fn_name}.alloc_map.json"),
            spec_id,
            contract_id: contract_id.clone(),
            abi_id: abi_id.clone(),
            dossier_blake3,
            ssa_blake3,
            merkle_v2_blake3: Some(merkle_v2_blake3),
            so_blake3: so_blake3.clone(),
            so_size_bytes: so_bytes.len(),
            symbol_vaddr: 0x1000,
            symbol_text_len: code.len(),
            symbol_text_blake3: sym_b3_hex,
            alloc_map_blake3,
            header_blake3,
            static_stack_bound_bytes: 512,
            frame_bytes: 464,
            saved_callee_regs: vec!["rbx".to_string()],
            elf_security: WireElfSecuritySummary {
                elf_type: "ET_DYN".to_string(),
                wx_clean: true,
                pt_load_count: 2,
                dt_needed_count: 0,
                dt_init_present: false,
                dt_fini_present: false,
                dt_textrel_present: false,
                dt_reloc_present: false,
            },
            impl_cert_blake3: Some(impl_cert.clone()),
            pcc_admission: Some(WirePccAdmission {
                receipt_schema: "noble-pcc-store-world-regalloc-receipt/v1".to_string(),
                subject_kind: "store_world_regalloc".to_string(),
                trust_model: RELEASE_TRUST_MODEL.to_string(),
                nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
                stmt_blake3,
                semantics_blake3: sem_blake3,
                pcc_receipt_filename: "pcc-receipt.json".to_string(),
                pcc_receipt_blake3: blake3::hash(b"pcc-file").to_hex().to_string(),
                release_receipt_blake3: rb3_hex,
                release_receipt: rr,
                lms_envelope_filename: lms_env_opt.as_ref().map(|_| "lms-envelope.json".to_string()),
                lms_envelope_blake3: lms_env_opt
                    .as_ref()
                    .map(|_| blake3::hash(b"lms-file").to_hex().to_string()),
                lms_pubkey_hex: lms_pk_opt,
                lms_leaf_index_q: lms_q_opt,
                lms_envelope: lms_env_opt,
            }),
        };
        let (pb3, mac) = compute_manifest_digests(&payload).unwrap();
        let mut export_aliases = BTreeMap::new();
        export_aliases.insert(fn_name.to_string(), impl_cert.clone());

        let mut env_json = serde_json::to_value(&payload).unwrap();
        env_json["payload_blake3"] = serde_json::Value::String(pb3);
        env_json["keyed_mac_blake3"] = serde_json::Value::String(mac);
        env_json["export_aliases"] = serde_json::to_value(&export_aliases).unwrap();
        let manifest_json = serde_json::to_string_pretty(&env_json).unwrap();
        (manifest_json, so_bytes, contract_id, abi_id, so_blake3, pubkey_hex)
    }

    noble_bind_contract! {
        mod test_bound_contract {
            contract_id: "1111111111111111111111111111111111111111111111111111111111111111",
            abi_id: "2222222222222222222222222222222222222222222222222222222222222222",
            artifact_blake3: "3333333333333333333333333333333333333333333333333333333333333333",
        }
    }

    #[test]
    fn load_admitted_boundary_package_and_lms_pin_succeed_and_reject_tamper() {
        let (manifest_json, so_bytes, contract_id, abi_id, so_blake3, pubkey_hex) =
            make_admitted_fixture(true);

        // 1. Standard admitted load
        let binding = load_admitted_boundary_package(&manifest_json, &so_bytes, &contract_id)
            .expect("valid triple-kernel-admitted bundle MUST load");
        assert_eq!(binding.admission_status(), TRIPLE_KERNEL_ADMITTED_STATUS);
        assert_eq!(binding.contract_id(), contract_id);
        assert_eq!(binding.abi_id(), abi_id);
        assert_eq!(binding.artifact_blake3(), so_blake3);
        assert_eq!(binding.export_alias(), "mcp_json_egress_gatekeeper");

        // 2. Full pinned load including SP 800-208 LMS public key
        let pinned = load_admitted_boundary_package_pinned(
            &manifest_json,
            &so_bytes,
            &ContractPin {
                contract_id: &contract_id,
                abi_id: Some(&abi_id),
                artifact_blake3: Some(&so_blake3),
                lms_pubkey_hex: Some(&pubkey_hex),
            },
        )
        .expect("LMS-pinned load MUST succeed");
        assert_eq!(pinned.lms_leaf_index_q(), Some(2));
        assert_eq!(pinned.lms_authenticated_pubkey_hex(), Some(pubkey_hex.as_str()));

        // 3. Macro-pinned artifact_blake3 mismatch MUST fail closed
        let err_macro = test_bound_contract::load(&manifest_json, &so_bytes)
            .expect_err("wrong pinned artifact_blake3 MUST fail closed");
        assert_eq!(err_macro.code, "E_EMBED_ARTIFACT_MISMATCH");

        // 4. Reject `unverified-build-artifact` fail-closed
        let mut unv: serde_json::Value = serde_json::from_str(&manifest_json).unwrap();
        unv["admission_status"] = serde_json::Value::String(UNVERIFIED_BUILD_ARTIFACT_STATUS.to_string());
        let err_unv = load_admitted_boundary_package(
            &serde_json::to_string(&unv).unwrap(),
            &so_bytes,
            &contract_id,
        )
        .expect_err("unverified-build-artifact MUST fail closed");
        assert_eq!(err_unv.code, "E_EMBED_UNVERIFIED_ARTIFACT");

        // 5. Reject 1-bit tamper in `.so` code bytes fail-closed
        let mut bad_so = so_bytes.clone();
        bad_so[0x1000] ^= 0x01;
        let err_so = load_admitted_boundary_package(&manifest_json, &bad_so, &contract_id)
            .expect_err("1-bit .so tamper MUST fail closed");
        assert_eq!(err_so.code, "E_EMBED_SO_TAMPERED");

        // 6. Reject 1-bit tamper in manifest JSON fail-closed
        let mut bad_m: serde_json::Value = serde_json::from_str(&manifest_json).unwrap();
        bad_m["static_stack_bound_bytes"] = serde_json::json!(520u64);
        let err_m = load_admitted_boundary_package(
            &serde_json::to_string(&bad_m).unwrap(),
            &so_bytes,
            &contract_id,
        )
        .expect_err("1-bit manifest tamper MUST fail closed");
        assert_eq!(err_m.code, "E_EMBED_MANIFEST_TAMPERED");

        // 7. Reject wrong contract_id fail-closed
        let err_cid = load_admitted_boundary_package(&manifest_json, &so_bytes, &"f".repeat(64))
            .expect_err("wrong contract_id MUST fail closed");
        assert_eq!(err_cid.code, "E_EMBED_CONTRACT_MISMATCH");

        // 8. Reject wrong LMS public key fail-closed
        let wrong_kp = TestLmsSigner::from_seed(
            [0x33u8; 16],
            *blake3::hash(b"wrong-embed-lms-seed").as_bytes(),
        );
        let err_lms = load_admitted_boundary_package_pinned(
            &manifest_json,
            &so_bytes,
            &ContractPin {
                contract_id: &contract_id,
                abi_id: Some(&abi_id),
                artifact_blake3: Some(&so_blake3),
                lms_pubkey_hex: Some(&wrong_kp.pubkey_hex()),
            },
        )
        .expect_err("wrong LMS public key MUST fail closed");
        assert_eq!(err_lms.code, "E_EMBED_LMS_SIGNATURE_INVALID");
    }
}
