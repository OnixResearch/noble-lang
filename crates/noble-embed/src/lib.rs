#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]
//! `noble-embed` — Hash-Addressed Rust Consumer Boundary Crate.
//!
//! Binds foreign Rust call sites strictly to content-addressed 4-layer behavioral identity
//! (`contract_id`, `abi_id`, `artifact_blake3`, and caller-pinned cryptographic admission)
//! exclusively through `.npkg` v3 (`npkg_v3`) and `stage1_store_boot` containers — never
//! standalone `.so` files, human filenames, C symbol names, or self-asserted manifest keys.
//!
//! Security & TCB Invariants:
//! - `#![cfg_attr(not(feature = "std"), no_std)]` + `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in digest,
//!   binding, serialization-check, or admission functions.
//! - Strict JSON parsing rejects duplicate keys at ANY nesting level (`E_EMBED_DUPLICATE_JSON_KEY`),
//!   unknown fields (`#[serde(deny_unknown_fields)]`), and `#[serde(default)]` on security fields.
//! - Embedded `boundary-package/v1` approval envelopes inside `.npkg` containers are verified
//!   strictly crate-internally (`pub(crate)`) with ZERO public standalone `.so` loading API:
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
use alloc::{borrow::ToOwned, collections::BTreeMap, format, string::ToString};
use alloc::{string::String, vec::Vec};
#[cfg(feature = "std")]
use core::fmt;

macro_rules! define_coded_error {
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident;
    ) => {
        $(#[$meta])*
        $vis struct $name {
            pub code: &'static str,
            pub message: ::alloc::string::String,
        }

        impl $name {
            pub fn new(code: &'static str, message: impl Into<::alloc::string::String>) -> Self {
                Self {
                    code,
                    message: message.into(),
                }
            }
        }

        $crate::define_coded_error!(@traits $name);
    };
    (
        $(#[$meta:meta])*
        $vis:vis struct $name:ident ($kind:ty);
    ) => {
        $(#[$meta])*
        $vis struct $name {
            pub kind: $kind,
            pub code: &'static str,
            pub message: ::alloc::string::String,
        }

        impl $name {
            pub fn new(kind: $kind, message: impl Into<::alloc::string::String>) -> Self {
                Self {
                    kind,
                    code: kind.code(),
                    message: message.into(),
                }
            }
        }

        $crate::define_coded_error!(@traits $name);
    };
    (@traits $name:ident) => {
        impl ::core::fmt::Display for $name {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                write!(f, "{}: {}", self.code, self.message)
            }
        }

        impl ::core::error::Error for $name {}
    };
}
pub(crate) use define_coded_error;

pub mod baremetal_hotswap;
#[cfg(feature = "std")]
mod loader_view;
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

/// Canonical boundary package manifest schema accepted internally inside `.npkg` approvals.
#[cfg(feature = "std")]
pub(crate) const BOUNDARY_PACKAGE_SCHEMA: &str = "boundary-package/v1";

/// Pre-certification status (ALWAYS REJECTED by `noble-embed`).
#[cfg(feature = "std")]
const UNVERIFIED_BUILD_ARTIFACT_STATUS: &str = "unverified-build-artifact";

/// Only admission status accepted for embedded `boundary-package/v1` approvals (must additionally
/// pass full cryptographic `noble-pcc` triple-kernel `ReleaseReceipt` revalidation AND
/// caller-pinned LMS authentication).
#[cfg(feature = "std")]
const TRIPLE_KERNEL_ADMITTED_STATUS: &str = "triple-kernel-admitted";

/// Canonical domain separator for `impl_cert_blake3`.
#[cfg(feature = "std")]
const IMPL_CERT_DOMAIN: &str = "noble-impl-cert/v1";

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

define_coded_error!(
    /// Fail-closed structured error returned by `noble-embed` admission checks.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct EmbedError;
);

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
                return Err(serde::de::Error::custom(
                    "JSON array exceeds maximum length",
                ));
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

/// Crate-internal content-addressed pin for verifying `boundary-package/v1` approvals embedded
/// inside `.npkg` containers.
///
/// `lms_pubkey_hex` is REQUIRED (non-optional) so unauthenticated admission is a compile-time
/// impossibility.
#[cfg(feature = "std")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ContractPin<'a> {
    pub(crate) contract_id: &'a str,
    pub(crate) abi_id: Option<&'a str>,
    pub(crate) artifact_blake3: Option<&'a str>,
    pub(crate) lms_pubkey_hex: &'a str,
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
pub fn canonical_boundary_package_signing_message(
    inputs: &BoundaryPackageSigningInputs,
) -> Vec<u8> {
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

/// Crate-internal authenticated binding minted SOLELY by `load_admitted_boundary_package_pinned`
/// when verifying a `boundary-package/v1` approval embedded inside an `.npkg` container.
///
/// - Strictly PRIVATE fields
/// - `Serialize` ONLY (**ZERO `Deserialize`**, **ZERO `Default`**)
/// - Always carries a verified caller-pinned SP 800-208 LMS public key and leaf index `q`.
#[cfg(feature = "std")]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub(crate) struct VerifiedContractBinding {
    spec_id: String,
    lms_authenticated_pubkey_hex: String,
    lms_leaf_index_q: u32,
}

#[cfg(feature = "std")]
impl VerifiedContractBinding {
    pub(crate) fn spec_id(&self) -> &str {
        &self.spec_id
    }

    pub(crate) fn lms_authenticated_pubkey_hex(&self) -> &str {
        &self.lms_authenticated_pubkey_hex
    }

    pub(crate) const fn lms_leaf_index_q(&self) -> u32 {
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
pub(crate) fn ensure_embed(
    ok: bool,
    code: &'static str,
    msg: impl FnOnce() -> String,
) -> Result<(), EmbedError> {
    if ok {
        Ok(())
    } else {
        Err(EmbedError::new(code, msg()))
    }
}

#[cfg(feature = "std")]
fn decode_hex_nibble(b: u8, field: &str) -> Result<u8, EmbedError> {
    match b {
        b'0'..=b'9' => Ok(b.saturating_sub(b'0')),
        b'a'..=b'f' => Ok(b.saturating_sub(b'a').saturating_add(10)),
        _ => Err(EmbedError::new(
            "E_EMBED_INVALID_DIGEST",
            format!("invalid hex in `{field}`"),
        )),
    }
}

#[cfg(feature = "std")]
pub(crate) fn decode_hex_32(raw: &str, field: &str) -> Result<[u8; 32], EmbedError> {
    let hex = validate_hex_64(raw, field)?;
    let bytes = hex.as_bytes();
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        let hi_idx = i.saturating_mul(2);
        let hi = decode_hex_nibble(bytes[hi_idx], field)?;
        let lo = decode_hex_nibble(bytes[hi_idx.saturating_add(1)], field)?;
        *slot = (hi << 4) | lo;
    }
    Ok(out)
}

#[cfg(feature = "std")]
pub(crate) fn read_exact_bytes<const N: usize>(
    bytes: &[u8],
    off: usize,
    code: &'static str,
    overflow_msg: &'static str,
    trunc_msg: &'static str,
) -> Result<[u8; N], EmbedError> {
    let end = off
        .checked_add(N)
        .ok_or_else(|| EmbedError::new(code, overflow_msg))?;
    let slice = bytes
        .get(off..end)
        .ok_or_else(|| EmbedError::new(code, trunc_msg))?;
    let mut arr = [0u8; N];
    arr.copy_from_slice(slice);
    Ok(arr)
}

#[cfg(feature = "std")]
macro_rules! define_read_le {
    ($fn_name:ident, $ty:ident) => {
        pub(crate) fn $fn_name(bytes: &[u8], off: usize) -> Result<$ty, EmbedError> {
            Ok($ty::from_le_bytes(read_exact_bytes(
                bytes,
                off,
                "E_EMBED_ELF_TRUNCATED",
                concat!(stringify!($ty), " offset overflow"),
                concat!("ELF truncated reading ", stringify!($ty)),
            )?))
        }
    };
}

#[cfg(feature = "std")]
define_read_le!(read_u16_le, u16);
#[cfg(feature = "std")]
define_read_le!(read_u32_le, u32);
#[cfg(feature = "std")]
define_read_le!(read_u64_le, u64);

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
    ensure_embed(e_type == ET_DYN, "E_EMBED_ELF_TYPE", || {
        format!("expected ET_DYN ({ET_DYN}), got e_type={e_type}")
    })?;
    let e_machine = read_u16_le(so_bytes, 18)?;
    ensure_embed(e_machine == EM_X86_64, "E_EMBED_ELF_ARCH", || {
        format!("expected EM_X86_64 ({EM_X86_64}), got e_machine={e_machine}")
    })?;

    let loader_img =
        LoaderImage::<DynamicCarrier>::from_bytes(so_bytes.to_vec(), 0).map_err(|e| {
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
        EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            "PF_X p_filesz overflows usize",
        )
    })?;
    let exec_off = usize::try_from(exec_seg.p_offset).map_err(|_| {
        EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            "PF_X p_offset overflows usize",
        )
    })?;
    if exec_filesz < extracted_bytes.len() {
        return Err(EmbedError::new(
            "E_EMBED_UNVERIFIED_EXEC_BYTES",
            "PF_X PT_LOAD smaller than extracted symbol length",
        ));
    }
    let trailing_len = exec_filesz.saturating_sub(extracted_bytes.len());
    ensure_embed(
        trailing_len <= MAX_BOUNDARY_EXEC_PADDING_BYTES,
        "E_EMBED_UNVERIFIED_EXEC_BYTES",
        || {
            format!(
                "PF_X PT_LOAD contains {trailing_len} unverified trailing bytes (max alignment padding is {MAX_BOUNDARY_EXEC_PADDING_BYTES})"
            )
        },
    )?;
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

/// Crate-internal verifier for `boundary-package/v1` approvals embedded inside `.npkg` containers,
/// pinned to `contract_id`, optional `abi_id`, optional `artifact_blake3`, and REQUIRED
/// caller-pinned SP 800-208 LMS public key (`pin.lms_pubkey_hex`).
///
/// Strictly `pub(crate)` — ZERO public standalone `.so` loading API.
/// Exhaustively destructures every manifest, receipt, and LMS envelope field (ZERO `..` wildcards).
#[cfg(feature = "std")]
pub(crate) fn load_admitted_boundary_package_pinned(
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

    ensure_embed(
        payload_blake3 == recomputed_payload_b3,
        "E_EMBED_MANIFEST_TAMPERED",
        || {
            format!(
                "manifest payload_blake3 mismatch (recorded={payload_blake3}, recomputed={recomputed_payload_b3})"
            )
        },
    )?;
    ensure_embed(
        keyed_mac_blake3 == recomputed_mac_b3,
        "E_EMBED_MANIFEST_MAC_MISMATCH",
        || {
            format!(
                "manifest keyed_mac_blake3 mismatch (recorded={keyed_mac_blake3}, recomputed={recomputed_mac_b3})"
            )
        },
    )?;

    ensure_embed(
        contract_id == expected_contract_id,
        "E_EMBED_CONTRACT_MISMATCH",
        || format!("manifest contract_id `{contract_id}` != pinned `{expected_contract_id}`"),
    )?;
    if let Some(exp_abi) = expected_abi_id {
        ensure_embed(abi_id == exp_abi, "E_EMBED_ABI_MISMATCH", || {
            format!("manifest abi_id `{abi_id}` != pinned `{exp_abi}`")
        })?;
    }

    ensure_embed(
        so_bytes.len() == so_size_bytes,
        "E_EMBED_SO_SIZE_MISMATCH",
        || {
            format!(
                ".so byte length ({}) != manifest so_size_bytes ({so_size_bytes})",
                so_bytes.len()
            )
        },
    )?;
    let actual_so_b3_arr = *blake3::hash(so_bytes).as_bytes();
    let actual_so_b3 = blake3::Hash::from_bytes(actual_so_b3_arr)
        .to_hex()
        .to_string();
    ensure_embed(actual_so_b3 == so_blake3, "E_EMBED_SO_TAMPERED", || {
        format!(".so BLAKE3 `{actual_so_b3}` != manifest `{so_blake3}`")
    })?;
    if let Some(exp_art) = expected_artifact_blake3 {
        ensure_embed(actual_so_b3 == exp_art, "E_EMBED_ARTIFACT_MISMATCH", || {
            format!(".so artifact_blake3 `{actual_so_b3}` != pinned `{exp_art}`")
        })?;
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
    ensure_embed(
        actual_sym_b3_hex == symbol_text_blake3,
        "E_EMBED_SYMBOL_TAMPERED",
        || {
            format!(
                "loader-view symbol bytes BLAKE3 `{actual_sym_b3_hex}` != manifest `{symbol_text_blake3}`"
            )
        },
    )?;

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

    ensure_embed(
        trust_model == RELEASE_TRUST_MODEL,
        "E_EMBED_PCC_TRUST_MODEL",
        || format!("pcc_admission trust_model `{trust_model}` != required `{RELEASE_TRUST_MODEL}`"),
    )?;
    ensure_embed(
        nanoda_stack_size_bytes == RELEASE_NANODA_STACK_BYTES,
        "E_EMBED_PCC_STACK_LIMIT",
        || {
            format!(
                "pcc_admission nanoda_stack_size_bytes ({nanoda_stack_size_bytes}) != required ({RELEASE_NANODA_STACK_BYTES})"
            )
        },
    )?;

    let untrusted_release_json = serde_json::to_string(&release_receipt).map_err(|e| {
        EmbedError::new(
            "E_EMBED_PCC_RECEIPT_INVALID",
            format!("invalid embedded UntrustedReceipt json: {e}"),
        )
    })?;
    let untrusted_release: UntrustedReceipt =
        UntrustedReceipt::from_json_str(&untrusted_release_json).map_err(|e| {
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
    ensure_embed(
        recomputed_impl_cert == recorded_impl_cert,
        "E_EMBED_IMPL_CERT_MISMATCH",
        || {
            format!(
                "impl_cert_blake3 `{recorded_impl_cert}` != recomputed `{recomputed_impl_cert}`"
            )
        },
    )?;
    ensure_embed(
        export_aliases.get(&fn_name).map(String::as_str) == Some(recomputed_impl_cert.as_str()),
        "E_EMBED_EXPORT_ALIAS_MISMATCH",
        || {
            format!(
                "outer export_aliases[`{fn_name}`] must map to exact impl_cert_blake3 `{recomputed_impl_cert}`"
            )
        },
    )?;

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

    ensure_embed(
        lms_schema == BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA,
        "E_EMBED_LMS_INVALID_ENVELOPE",
        || {
            format!(
                "LMS envelope schema `{lms_schema}` != required `{BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA}`"
            )
        },
    )?;
    ensure_embed(
        lms_sig_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        "E_EMBED_LMS_INVALID_ENVELOPE",
        || {
            format!(
                "LMS envelope signature_kind `{lms_sig_kind}` != required `{LMS_DOSSIER_APPROVAL_SIGNATURE_KIND}`"
            )
        },
    )?;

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
        spec_id,
        lms_authenticated_pubkey_hex: pinned_pk_canonical,
        lms_leaf_index_q: verified_lms.leaf_index_q(),
    })
}
