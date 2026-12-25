#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]
//! `noble-embed` — `inlean`-Inspired Hash-Addressed Rust Consumer Boundary Crate.
//!
//! Binds foreign Rust call sites strictly to content-addressed 4-layer behavioral identity
//! (`contract_id`, `abi_id`, `artifact_blake3`, and REQUIRED caller-pinned NIST SP 800-208
//! `LMS_SHAKE_M32_H5` public key), never trusting human filenames, C symbol names, or
//! self-asserted manifest keys as identity.
//!
//! Security & TCB Invariants:
//! - `#![cfg_attr(not(feature = "std"), no_std)]` + `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digest,
//!   binding, serialization-check, or admission functions.
//! - Strict JSON parsing rejects duplicate keys at ANY nesting level (`E_EMBED_DUPLICATE_JSON_KEY`),
//!   unknown fields (`#[serde(deny_unknown_fields)]`), and `#[serde(default)]` on security fields.
//! - [`VerifiedContractBinding`] has strictly PRIVATE fields, `Serialize` ONLY (**ZERO
//!   `Deserialize`**, **ZERO `Default`**), and is minted SOLELY by
//!   [`load_admitted_boundary_package_pinned`] after:
//!   1. Strict JSON + manifest MAC + `impl_cert_blake3` + `export_aliases` verification,
//!   2. Loader-view ELF64 `ET_DYN` W^X + `unverified_text_bytes == 0` enforcement (exact certified
//!      symbol body + bounded `<= 63` B trailing `0xCC`/`0x90` alignment padding ONLY),
//!   3. `noble-pcc` triple-kernel `ReleaseReceipt` revalidation (`RELEASE_TRUST_MODEL`,
//!      `nanoda_stack_size_bytes == 8_388_608`, pinned `Subject::claim_id`), AND
//!   4. Dedicated domain-separated `"noble-lms-boundary-package/v1"` SP 800-208 LMS signature
//!      verification against a **caller-pinned** `LmsPublicKey` binding ALL 11 fields:
//!      `(spec_id, contract_id, abi_id, dossier_blake3, so_blake3, impl_cert_blake3,
//!        merkle_v2_blake3, static_stack_bound_bytes, receipt_blake3, symbol_text_blake3, claim_id)`.

extern crate alloc;
#[cfg(test)]
extern crate std;

#[cfg(feature = "std")]
use alloc::{
    borrow::ToOwned,
    collections::BTreeMap,
    format,
    string::ToString,
};
use alloc::{string::String, vec::Vec};
use core::fmt;

#[cfg(feature = "std")]
mod loader_view;
pub mod baremetal_hotswap;
pub use baremetal_hotswap::{
    BareMetalAdmissionLoader, BareMetalHotSwapReceipt, BareMetalHotswapError,
    BareMetalHotswapErrorKind, BareMetalWxDispatcher, ManagedWxSlot, VerifiedBareMetalCodeImage,
};
pub mod npkg;
pub use npkg::*;
pub mod npkg_v3;
pub use npkg_v3::*;
pub mod pvh_nsto_hotswap;
pub use pvh_nsto_hotswap::{
    BareMetalNstoDagDispatcher, DefaultPvhWxTransitionPort, PvhNstoHotSwapReceipt,
    PvhNstoHotSwapRequest, PvhNstoHotswapError, PvhNstoHotswapErrorKind, PvhNstoInstallReceipt,
    PvhNstoInstallRequest, PvhNstoSubtypeHotSwapRequest, PvhWxTransitionPort,
    PVH_CALLER_ADMITTED_UNDER_TIGHTER_CALLEE, PVH_MAX_NSTO_SLOTS,
};
pub mod spec_hotswap;
pub use spec_hotswap::{
    encode_spec_bao_stream, verify_bao_stream_4k_incremental, ActiveSpecExecView, FrozenSpecId,
    SpecBaoChunkPacket, SpecBaoStream, SpecHandle, SpecHotSwapError, SpecHotSwapErrorKind,
    SpecHotSwapReceipt, SpecRollbackReceipt,
};
pub mod shared_ring_io;
pub mod stage1_store_boot;
pub use stage1_store_boot::{
    admit_stage1_tcb_kernel, Stage1AdmittedKernelHandle, Stage1BootPackage, Stage1CallArgs,
    Stage1DispatchPolicy, Stage1HotSwapReceipt, Stage1SealedExec4ArgPort,
    Stage1SelfHostedTcbRegistry, Stage1TcbRole, E_STAGE1_TCB_KERNEL_NOT_ADMITTED,
};

#[cfg(feature = "std")]
use loader_view::{has_dynsym_section, sole_export_text};
#[cfg(feature = "std")]
use noble_pcc::loader_image::{DynamicCarrier, LoaderImage};
#[cfg(feature = "std")]
use noble_pcc::pcc_elf::extract_elf_dynamic_symbol_text_loader_view_only;
#[cfg(feature = "std")]
use noble_pcc::pqc_lms::{
    verify_lms_signature, LmsPublicKey, LmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};
#[cfg(feature = "std")]
use noble_pcc::release::custody::{
    PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD, PINNED_RELEASE_SOURCE_CLOSURE_STORE_WORLD_REGALLOC,
};
#[cfg(feature = "std")]
use noble_pcc::release::{
    ReleasePolicy, Subject, UntrustedReceipt, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use serde::{Deserialize, Serialize};

/// Canonical boundary package manifest schema accepted by `noble-embed`.
pub const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";

/// Pre-certification status (ALWAYS REJECTED by `noble-embed`).
pub const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";

/// Only admission status accepted by `noble-embed` (must additionally pass full cryptographic
/// `noble-pcc` triple-kernel `ReleaseReceipt` revalidation AND caller-pinned LMS authentication).
pub const TRIPLE_KERNEL_ADMITTED_STATUS: &str = "triple-kernel-admitted";

/// Canonical domain separator for `impl_cert_blake3`.
pub const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";

/// Canonical domain separator for LMS-authenticated boundary package envelopes.
pub const BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN: &str = "noble-lms-boundary-package/v1";

/// Schema identifier for LMS-authenticated boundary package envelopes.
pub const BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA: &str = "noble-lms-boundary-package-envelope/v1";

#[cfg(feature = "std")]
const MANIFEST_MAC_KEY_CONTEXT: &str = "noble/boundary-package/v1/manifest-mac";
#[cfg(feature = "std")]
const MAX_BOUNDARY_TEXT_BYTES: usize = 262_144;
#[cfg(feature = "std")]
const MAX_BOUNDARY_EXEC_PADDING_BYTES: usize = 63;

#[cfg(feature = "std")]
const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
#[cfg(feature = "std")]
const ET_DYN: u16 = 3;
#[cfg(feature = "std")]
const EM_X86_64: u16 = 62;
#[cfg(feature = "std")]
const PT_LOAD: u32 = 1;
#[cfg(feature = "std")]
const PT_DYNAMIC: u32 = 2;
#[cfg(feature = "std")]
const PF_X: u32 = 0x1;
#[cfg(feature = "std")]
const PF_W: u32 = 0x2;

#[cfg(feature = "std")]
const DT_NULL: i64 = 0;
#[cfg(feature = "std")]
const DT_NEEDED: i64 = 1;
#[cfg(feature = "std")]
const DT_RELA: i64 = 7;
#[cfg(feature = "std")]
const DT_INIT: i64 = 12;
#[cfg(feature = "std")]
const DT_FINI: i64 = 13;
#[cfg(feature = "std")]
const DT_REL: i64 = 17;
#[cfg(feature = "std")]
const DT_TEXTREL: i64 = 22;
#[cfg(feature = "std")]
const DT_INIT_ARRAY: i64 = 25;
#[cfg(feature = "std")]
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

impl core::error::Error for EmbedError {}

/// Strict duplicate-key-rejecting JSON object parser (mirrors `noble_ssa::nssa_call_ir::parse_strict_json_object`).
#[cfg(feature = "std")]
struct StrictJsonValueSeed<'a> {
    dup_key: &'a mut Option<String>,
}

#[cfg(feature = "std")]
impl<'de> serde::de::DeserializeSeed<'de> for StrictJsonValueSeed<'_> {
    type Value = serde_json::Value;

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: serde::Deserializer<'de>,
    {
        deserializer.deserialize_any(self)
    }
}

#[cfg(feature = "std")]
impl<'de> serde::de::Visitor<'de> for StrictJsonValueSeed<'_> {
    type Value = serde_json::Value;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("any valid JSON value without duplicate object keys")
    }

    fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Bool(v))
    }

    fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Number(v.into()))
    }

    fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Number(v.into()))
    }

    fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E>
    where
        E: serde::de::Error,
    {
        serde_json::Number::from_f64(v)
            .map(serde_json::Value::Number)
            .ok_or_else(|| E::custom("non-finite JSON float"))
    }

    fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
        Ok(serde_json::Value::String(v.to_owned()))
    }

    fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
        Ok(serde_json::Value::String(v))
    }

    fn visit_none<E>(self) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Null)
    }

    fn visit_unit<E>(self) -> Result<Self::Value, E> {
        Ok(serde_json::Value::Null)
    }

    fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::SeqAccess<'de>,
    {
        const MAX_JSON_SEQ_LEN: usize = 65_536;
        let initial = seq.size_hint().unwrap_or(0).min(MAX_JSON_SEQ_LEN);
        let mut vec = Vec::with_capacity(initial);
        while let Some(elem) = seq.next_element_seed(StrictJsonValueSeed {
            dup_key: self.dup_key,
        })? {
            if vec.len() >= MAX_JSON_SEQ_LEN {
                return Err(serde::de::Error::custom("JSON array exceeds maximum length"));
            }
            vec.push(elem);
        }
        Ok(serde_json::Value::Array(vec))
    }

    fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
    where
        A: serde::de::MapAccess<'de>,
    {
        let mut obj = serde_json::Map::new();
        while let Some(key) = map.next_key::<String>()? {
            if obj.contains_key(&key) {
                *self.dup_key = Some(key.clone());
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON object key `{key}`"
                )));
            }
            let val = map.next_value_seed(StrictJsonValueSeed {
                dup_key: self.dup_key,
            })?;
            obj.insert(key, val);
        }
        Ok(serde_json::Value::Object(obj))
    }
}

#[cfg(feature = "std")]
pub(crate) fn parse_strict_json_object(raw: &str) -> Result<serde_json::Value, EmbedError> {
    let mut dup_key = None;
    let mut de = serde_json::Deserializer::from_str(raw);
    let parsed = serde::de::DeserializeSeed::deserialize(
        StrictJsonValueSeed {
            dup_key: &mut dup_key,
        },
        &mut de,
    );
    if let Some(key) = dup_key {
        return Err(EmbedError::new(
            "E_EMBED_DUPLICATE_JSON_KEY",
            format!("duplicate JSON object key `{key}` in boundary manifest"),
        ));
    }
    let val = parsed.map_err(|e| {
        EmbedError::new(
            "E_EMBED_MANIFEST_PARSE",
            format!("invalid boundary-manifest JSON: {e}"),
        )
    })?;
    de.end().map_err(|e| {
        EmbedError::new(
            "E_EMBED_MANIFEST_PARSE",
            format!("trailing tokens in boundary-manifest JSON: {e}"),
        )
    })?;
    if !val.is_object() {
        return Err(EmbedError::new(
            "E_EMBED_MANIFEST_PARSE",
            "boundary-manifest root JSON value must be an object",
        ));
    }
    Ok(val)
}

/// Compile-time or caller-supplied content-addressed pin for a foreign Rust consumer call site.
///
/// `lms_pubkey_hex` is REQUIRED (non-optional) so unauthenticated admission is a compile-time
/// impossibility.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContractPin<'a> {
    pub contract_id: &'a str,
    pub abi_id: Option<&'a str>,
    pub artifact_blake3: Option<&'a str>,
    pub lms_pubkey_hex: &'a str,
}

/// All 11 fields cryptographically bound by the `"noble-lms-boundary-package/v1"` LMS signature.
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

/// Compute the canonical domain-separated `"noble-lms-boundary-package/v1"` signing message
/// (fixed 368 bytes, strictly `<= LMS_MAX_MSG_BYTES`) binding ALL 11 package identity and
/// proof fields with ZERO `..` wildcards.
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

    let msg_cap = BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN
        .len()
        .saturating_add(1)
        .saturating_add(10usize.saturating_mul(33))
        .saturating_add(8);
    let mut msg = Vec::with_capacity(msg_cap);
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

/// Authenticated consumer binding minted SOLELY by [`load_admitted_boundary_package_pinned`].
///
/// - Strictly PRIVATE fields
/// - `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**)
/// - Always carries a verified caller-pinned SP 800-208 LMS public key and leaf index `q`.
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
    lms_authenticated_pubkey_hex: String,
    lms_leaf_index_q: u32,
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

    pub fn lms_authenticated_pubkey_hex(&self) -> &str {
        &self.lms_authenticated_pubkey_hex
    }

    pub const fn lms_leaf_index_q(&self) -> u32 {
        self.lms_leaf_index_q
    }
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

#[cfg(feature = "std")]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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

#[cfg(feature = "std")]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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
    lms_envelope_filename: String,
    lms_envelope_blake3: String,
    lms_pubkey_hex: String,
    lms_leaf_index_q: u32,
    lms_envelope: UntrustedBoundaryPackageLmsEnvelope,
}

#[cfg(feature = "std")]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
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
    elf_security: WireElfSecuritySummary,
    impl_cert_blake3: String,
    pcc_admission: WirePccAdmission,
}

/// Flat wire envelope deserialization struct so `#[serde(deny_unknown_fields)]` works strictly
/// without `#[serde(flatten)]` and with ZERO `#[serde(default)]` on any security field.
#[cfg(feature = "std")]
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireManifestEnvelope {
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
    elf_security: WireElfSecuritySummary,
    impl_cert_blake3: Option<String>,
    pcc_admission: Option<WirePccAdmission>,
    payload_blake3: String,
    keyed_mac_blake3: String,
    export_aliases: BTreeMap<String, String>,
}

#[cfg(feature = "std")]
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

#[cfg(feature = "std")]
pub(crate) fn decode_hex_32(raw: &str, field: &str) -> Result<[u8; 32], EmbedError> {
    let hex = validate_hex_64(raw, field)?;
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let hi_idx = i.saturating_mul(2);
        let lo_idx = hi_idx.saturating_add(1);
        let hi_b = bytes[hi_idx];
        let lo_b = bytes[lo_idx];
        let hi = match hi_b {
            b'0'..=b'9' => hi_b.saturating_sub(b'0'),
            b'a'..=b'f' => hi_b.saturating_sub(b'a').saturating_add(10),
            _ => {
                return Err(EmbedError::new(
                    "E_EMBED_INVALID_DIGEST",
                    format!("invalid hex in `{field}`"),
                ));
            }
        };
        let lo = match lo_b {
            b'0'..=b'9' => lo_b.saturating_sub(b'0'),
            b'a'..=b'f' => lo_b.saturating_sub(b'a').saturating_add(10),
            _ => {
                return Err(EmbedError::new(
                    "E_EMBED_INVALID_DIGEST",
                    format!("invalid hex in `{field}`"),
                ));
            }
        };
        *slot = (hi << 4) | lo;
    }
    Ok(out)
}

#[cfg(feature = "std")]
pub(crate) fn read_u16_le(bytes: &[u8], off: usize) -> Result<u16, EmbedError> {
    let end = off
        .checked_add(2)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "u16 offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "ELF truncated reading u16"))?;
    let mut arr = [0u8; 2];
    arr.copy_from_slice(slice);
    Ok(u16::from_le_bytes(arr))
}

#[cfg(feature = "std")]
pub(crate) fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, EmbedError> {
    let end = off
        .checked_add(4)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "u32 offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "ELF truncated reading u32"))?;
    let mut arr = [0u8; 4];
    arr.copy_from_slice(slice);
    Ok(u32::from_le_bytes(arr))
}

#[cfg(feature = "std")]
pub(crate) fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, EmbedError> {
    let end = off
        .checked_add(8)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "u64 offset overflow"))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| EmbedError::new("E_EMBED_ELF_TRUNCATED", "ELF truncated reading u64"))?;
    let mut arr = [0u8; 8];
    arr.copy_from_slice(slice);
    Ok(u64::from_le_bytes(arr))
}

#[cfg(feature = "std")]
pub(crate) fn read_i64_le(bytes: &[u8], off: usize) -> Result<i64, EmbedError> {
    Ok(i64::from_le_bytes(read_u64_le(bytes, off)?.to_le_bytes()))
}

#[cfg(feature = "std")]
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

    // A `.dynsym` section header gets noble-pcc's section-versus-loader cross-check. Without one
    // (the release packer writes only `.text` and `.shstrtab`), `fn_name` is resolved through
    // `PT_DYNAMIC` as the dynamic loader does, and must be the only exported function.
    let (extracted_vaddr, extracted_bytes) = if has_dynsym_section(so_bytes)? {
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
        (extracted.vaddr, extracted.bytes)
    } else {
        sole_export_text(so_bytes, fn_name, MAX_BOUNDARY_TEXT_BYTES)?
    };

    // Enforce `unverified_text_bytes == 0` across ALL `PF_X` `PT_LOAD` segments:
    // - Exactly one `PF_X` `PT_LOAD` segment,
    // - File-backed only (`p_memsz == p_filesz`),
    // - Starts at exact certified symbol vaddr (`p_vaddr == extracted_vaddr`),
    // - Exact certified symbol body followed ONLY by bounded (`<= 63` B) `0xCC`/`0x90` padding.
    let exec_segs: Vec<_> = loader_img
        .pt_loads()
        .iter()
        .filter(|seg| (seg.p_flags & PF_X) != 0)
        .collect();
    if exec_segs.len() != 1 {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            format!(
                "expected exactly 1 PF_X PT_LOAD segment for unverified_text_bytes == 0, found {}",
                exec_segs.len()
            ),
        ));
    }
    let exec_seg = exec_segs[0];
    if exec_seg.p_memsz != exec_seg.p_filesz {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            format!(
                "PF_X PT_LOAD has non-file-backed executable bytes (p_filesz={}, p_memsz={})",
                exec_seg.p_filesz, exec_seg.p_memsz
            ),
        ));
    }
    if exec_seg.p_vaddr != extracted_vaddr {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            format!(
                "PF_X PT_LOAD vaddr 0x{:x} != certified symbol vaddr 0x{:x} (unverified prefix bytes)",
                exec_seg.p_vaddr, extracted_vaddr
            ),
        ));
    }
    let exec_filesz = usize::try_from(exec_seg.p_filesz).map_err(|_| {
        EmbedError::new("E_EMBED_UNVERIFIED_EXEC_BYTES", "PF_X p_filesz overflows usize")
    })?;
    let exec_off = usize::try_from(exec_seg.p_offset).map_err(|_| {
        EmbedError::new("E_EMBED_UNVERIFIED_EXEC_BYTES", "PF_X p_offset overflows usize")
    })?;
    if exec_filesz < extracted_bytes.len() {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            "PF_X PT_LOAD smaller than extracted symbol length",
        ));
    }
    let trailing_len = exec_filesz.saturating_sub(extracted_bytes.len());
    if trailing_len > MAX_BOUNDARY_EXEC_PADDING_BYTES {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            format!(
                "PF_X PT_LOAD contains {trailing_len} unverified trailing bytes (max alignment padding is {MAX_BOUNDARY_EXEC_PADDING_BYTES})"
            ),
        ));
    }
    let exec_end = exec_off
        .checked_add(exec_filesz)
        .filter(|&end| end <= so_bytes.len())
        .ok_or_else(|| {
            EmbedError::new(
                "E_EMBED_UNVERIFIED_EXEC_BYTES",
                "PF_X PT_LOAD file range out of bounds",
            )
        })?;
    let exec_slice = &so_bytes[exec_off..exec_end];
    if &exec_slice[..extracted_bytes.len()] != extracted_bytes.as_slice() {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            "PF_X PT_LOAD body disagrees with loader-view extracted symbol bytes",
        ));
    }
    if !exec_slice[extracted_bytes.len()..]
        .iter()
        .all(|&b| b == 0xCC || b == 0x90)
    {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            "PF_X PT_LOAD contains non-padding (non-0xCC/0x90) unverified executable bytes",
        ));
    }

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
        let p_flags = read_u32_le(so_bytes, ph.saturating_add(4))?;
        let p_offset = usize::try_from(read_u64_le(so_bytes, ph.saturating_add(8))?)
            .map_err(|_| EmbedError::new("E_EMBED_ELF_PHDR", "p_offset overflows usize"))?;
        let p_filesz = usize::try_from(read_u64_le(so_bytes, ph.saturating_add(32))?)
            .map_err(|_| EmbedError::new("E_EMBED_ELF_PHDR", "p_filesz overflows usize"))?;

        if p_type == PT_LOAD {
            pt_load_count = pt_load_count.saturating_add(1);
            if (p_flags & PF_W) != 0 && (p_flags & PF_X) != 0 {
                wx_clean = false;
            }
        } else if p_type == PT_DYNAMIC {
            dynamic_found = true;
            if noble_verified_cores::embed_core::check_boundary_dynsym_resolved(
                true,
                p_offset as u64 | 1,
                p_filesz as u64 | 1,
            )
            .is_err()
            {
                return Err(EmbedError::new(
                    "E_EMBED_ELF_DYNAMIC",
                    "Verus-verified PT_DYNAMIC boundary check rejected",
                ));
            }
            let dyn_end = p_offset
                .checked_add(p_filesz)
                .filter(|&end| end <= so_bytes.len())
                .ok_or_else(|| {
                    EmbedError::new("E_EMBED_ELF_DYNAMIC", "PT_DYNAMIC out of bounds")
                })?;
            let mut pos = p_offset;
            while pos.saturating_add(16) <= dyn_end {
                let d_tag = read_i64_le(so_bytes, pos)?;
                pos = pos.saturating_add(16);
                if d_tag == DT_NULL {
                    break;
                }
                match d_tag {
                    DT_NEEDED => dt_needed_count = dt_needed_count.saturating_add(1),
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
        extracted_vaddr,
        extracted_bytes,
    ))
}

#[cfg(feature = "std")]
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

#[cfg(feature = "std")]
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

/// Full content-addressed consumer admission pinned to `contract_id`, optional `abi_id`,
/// optional `artifact_blake3` (`.so` BLAKE3), and REQUIRED caller-pinned SP 800-208 LMS
/// public key (`pin.lms_pubkey_hex`).
///
/// Exhaustively destructures every manifest, receipt, and LMS envelope field (ZERO `..` wildcards).
#[cfg(feature = "std")]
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
    let pinned_pubkey = LmsPublicKey::from_hex(expected_lms_pubkey_hex).map_err(|e| {
        EmbedError::new(
            "E_EMBED_LMS_INVALID_PUBKEY",
            format!("invalid caller-pinned LMS public key: {e}"),
        )
    })?;

    // Strict JSON parse first: rejects duplicate keys at ANY nesting level.
    let strict_val = parse_strict_json_object(manifest_json)?;
    let env: WireManifestEnvelope = serde_json::from_value(strict_val).map_err(|e| {
        EmbedError::new(
            "E_EMBED_MANIFEST_PARSE",
            format!("invalid boundary-manifest schema: {e}"),
        )
    })?;

    let WireManifestEnvelope {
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
    } = env;

    if schema != BOUNDARY_PACKAGE_SCHEMA {
        return Err(EmbedError::new(
            "E_EMBED_SCHEMA_MISMATCH",
            format!("unexpected schema `{schema}` (expected `{BOUNDARY_PACKAGE_SCHEMA}`)"),
        ));
    }
    if admission_status == UNVERIFIED_BUILD_ARTIFACT_STATUS {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_ARTIFACT",
            "refusing to admit `unverified-build-artifact` (requires noble-pcc triple-kernel + LMS certification)",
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

    let recorded_impl_cert = impl_cert_blake3.ok_or_else(|| {
        EmbedError::new(
            "E_EMBED_MISSING_IMPL_CERT",
            "admitted manifest missing impl_cert_blake3",
        )
    })?;
    let pcc_wire = pcc_admission.ok_or_else(|| {
        EmbedError::new(
            "E_EMBED_MISSING_PCC_ADMISSION",
            "admitted manifest missing pcc_admission block",
        )
    })?;

    let payload = WireManifestPayload {
        schema: schema.clone(),
        admission_status: admission_status.clone(),
        trust_role,
        fn_name: fn_name.clone(),
        so_filename,
        header_filename,
        alloc_map_filename,
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        abi_id: abi_id.clone(),
        dossier_blake3: dossier_blake3.clone(),
        ssa_blake3: ssa_blake3.clone(),
        merkle_v2_blake3: merkle_v2_blake3.clone(),
        so_blake3: so_blake3.clone(),
        so_size_bytes,
        symbol_vaddr,
        symbol_text_len,
        symbol_text_blake3: symbol_text_blake3.clone(),
        alloc_map_blake3: alloc_map_blake3.clone(),
        header_blake3: header_blake3.clone(),
        static_stack_bound_bytes,
        frame_bytes,
        saved_callee_regs,
        elf_security: elf_security.clone(),
        impl_cert_blake3: recorded_impl_cert.clone(),
        pcc_admission: pcc_wire.clone(),
    };
    let (recomputed_payload_b3, recomputed_mac_b3) = compute_manifest_digests(&payload)?;

    let spec_id_arr = decode_hex_32(&spec_id, "spec_id")?;
    let contract_id_arr = decode_hex_32(&contract_id, "contract_id")?;
    let abi_id_arr = decode_hex_32(&abi_id, "abi_id")?;
    let dossier_b3_arr = decode_hex_32(&dossier_blake3, "dossier_blake3")?;
    let ssa_b3 = decode_hex_32(&ssa_blake3, "ssa_blake3")?;
    let merkle_v2_b3_arr = decode_hex_32(&merkle_v2_blake3, "merkle_v2_blake3")?;
    let _ = validate_hex_64(&so_blake3, "so_blake3")?;
    let _ = validate_hex_64(&symbol_text_blake3, "symbol_text_blake3")?;
    let alloc_b3 = decode_hex_32(&alloc_map_blake3, "alloc_map_blake3")?;
    let _ = validate_hex_64(&header_blake3, "header_blake3")?;
    let _ = validate_hex_64(&recorded_impl_cert, "impl_cert_blake3")?;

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
            format!(
                ".so byte length ({}) != manifest so_size_bytes ({so_size_bytes})",
                so_bytes.len()
            ),
        ));
    }
    let actual_so_b3_arr = *blake3::hash(so_bytes).as_bytes();
    let actual_so_b3 = blake3::Hash::from_bytes(actual_so_b3_arr)
        .to_hex()
        .to_string();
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
            format!(
                "pcc_admission trust_model `{trust_model}` != required `{RELEASE_TRUST_MODEL}`"
            ),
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

    let untrusted_release: UntrustedReceipt =
        serde_json::from_value(release_receipt).map_err(|e| {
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

    let stmt_b3 = decode_hex_32(&stmt_blake3, "stmt_blake3")?;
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

    // REQUIRED caller-pinned SP 800-208 LMS cryptographic authentication over ALL 11 fields
    // under domain `"noble-lms-boundary-package/v1"`.
    let UntrustedBoundaryPackageLmsEnvelope {
        schema: lms_schema,
        signature_kind: lms_sig_kind,
        spec_id: lms_spec_id,
        contract_id: lms_contract_id,
        abi_id: lms_abi_id,
        dossier_blake3: lms_dossier_b3,
        so_blake3: lms_so_b3,
        impl_cert_blake3: lms_impl_cert_b3,
        merkle_v2_blake3: lms_merkle_v2_b3,
        static_stack_bound_bytes: lms_stack_bound,
        receipt_blake3: lms_receipt_b3,
        symbol_text_blake3: lms_sym_b3,
        claim_id: lms_claim_id,
        lms_signature_hex,
    } = lms_envelope;

    if lms_schema != BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA {
        return Err(EmbedError::new(
            "E_EMBED_LMS_INVALID_ENVELOPE",
            format!(
                "LMS envelope schema `{lms_schema}` != required `{BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA}`"
            ),
        ));
    }
    if lms_sig_kind != LMS_DOSSIER_APPROVAL_SIGNATURE_KIND {
        return Err(EmbedError::new(
            "E_EMBED_LMS_INVALID_ENVELOPE",
            format!(
                "LMS envelope signature_kind `{lms_sig_kind}` != required `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}`"
            ),
        ));
    }

    let claim_id_hex = validated.claim_id_hex();
    let static_stack_u64 = u64::try_from(static_stack_bound_bytes).map_err(|_| {
        EmbedError::new(
            "E_EMBED_LMS_BINDING_MISMATCH",
            "static_stack_bound_bytes overflows u64",
        )
    })?;
    if lms_spec_id != spec_id
        || lms_contract_id != contract_id
        || lms_abi_id != abi_id
        || lms_dossier_b3 != dossier_blake3
        || lms_so_b3 != actual_so_b3
        || lms_impl_cert_b3 != recomputed_impl_cert
        || lms_merkle_v2_b3 != merkle_v2_blake3
        || lms_stack_bound != static_stack_u64
        || lms_receipt_b3 != validated.receipt_blake3()
        || lms_sym_b3 != actual_sym_b3_hex
        || lms_claim_id != claim_id_hex
    {
        return Err(EmbedError::new(
            "E_EMBED_LMS_BINDING_MISMATCH",
            "LMS boundary-package envelope fields disagree with recomputed package identity/proof bindings",
        ));
    }

    let impl_cert_b3_arr = decode_hex_32(&recomputed_impl_cert, "impl_cert_blake3")?;
    let receipt_b3_arr = decode_hex_32(validated.receipt_blake3(), "receipt_blake3")?;
    let signing_msg = canonical_boundary_package_signing_message(&BoundaryPackageSigningInputs {
        spec_id: spec_id_arr,
        contract_id: contract_id_arr,
        abi_id: abi_id_arr,
        dossier_blake3: dossier_b3_arr,
        so_blake3: actual_so_b3_arr,
        impl_cert_blake3: impl_cert_b3_arr,
        merkle_v2_blake3: merkle_v2_b3_arr,
        static_stack_bound_bytes: static_stack_u64,
        receipt_blake3: receipt_b3_arr,
        symbol_text_blake3: actual_sym_b3_arr,
        claim_id: expected_claim_id,
    });
    let sig = LmsSignature::from_hex(&lms_signature_hex).map_err(|e| {
        EmbedError::new(
            "E_EMBED_LMS_SIGNATURE_INVALID",
            format!("malformed LMS signature in boundary-package envelope: {e}"),
        )
    })?;
    let verified_lms = verify_lms_signature(&pinned_pubkey, &sig, &signing_msg).map_err(|e| {
        EmbedError::new(
            "E_EMBED_LMS_SIGNATURE_INVALID",
            format!("LMS boundary-package signature verification failed: {e}"),
        )
    })?;
    let pinned_pk_canonical = pinned_pubkey.to_hex();
    if wire_lms_pubkey_hex != pinned_pk_canonical {
        return Err(EmbedError::new(
            "E_EMBED_LMS_PUBKEY_MISMATCH",
            "manifest lms_pubkey_hex disagrees with caller-pinned LMS public key",
        ));
    }
    if wire_lms_leaf_q != verified_lms.leaf_index_q() {
        return Err(EmbedError::new(
            "E_EMBED_LMS_LEAF_MISMATCH",
            "manifest lms_leaf_index_q disagrees with verified LMS signature leaf",
        ));
    }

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
        claim_id_hex,
        export_alias: fn_name,
        symbol_vaddr,
        symbol_text_len,
        static_stack_bound_bytes,
        lms_authenticated_pubkey_hex: pinned_pk_canonical,
        lms_leaf_index_q: verified_lms.leaf_index_q(),
    })
}

/// `inlean`-inspired declarative macro binding a foreign Rust call site strictly to a
/// compile-time-pinned `contract_id` + `abi_id` + `artifact_blake3` + **REQUIRED**
/// SP 800-208 `lms_pubkey_hex`.
///
/// Unauthenticated bindings without `lms_pubkey_hex` are statically impossible.
#[cfg(feature = "std")]
#[macro_export]
macro_rules! noble_bind_contract {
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
            pub const LMS_PUBKEY_HEX: &str = $lms_pubkey_hex;

            const _: () = {
                assert!(
                    CONTRACT_ID.len() == 64,
                    "noble_bind_contract!: contract_id must be 64 hex chars"
                );
                assert!(
                    ABI_ID.len() == 64,
                    "noble_bind_contract!: abi_id must be 64 hex chars"
                );
                assert!(
                    ARTIFACT_BLAKE3.len() == 64,
                    "noble_bind_contract!: artifact_blake3 must be 64 hex chars"
                );
                assert!(
                    LMS_PUBKEY_HEX.len() == 112,
                    "noble_bind_contract!: lms_pubkey_hex must be 112 hex chars"
                );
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

