use super::{check::decode_strict_lower_hex_32, custody::ReleaseDenial, dn, hex32};
use crate::{
    pqc_lms::{
        canonical_spec_manifest_signing_message, verify_lms_signature, LmsPublicKey, LmsSignature,
        VerifiedLmsSignature, E_LMS_ROOT_MISMATCH, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
    },
    strict_json::parse_strict_json_as,
};
pub use noble_ssa_ast::SwImportId;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
pub const SPEC_PROFILE_MANIFEST_SCHEMA: &str = "noble-pcc-spec-profile-manifest/v1";
pub const SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN: &str = "noble-spec-profile-manifest-digest/v1";
pub const MAX_MANIFEST_SW_IMPORTS: usize = 256;
pub_codes!(
    E_MANIFEST_DUPLICATE_JSON_KEY,
    E_MANIFEST_UNKNOWN_JSON_FIELD,
    E_MANIFEST_INVALID_JSON,
    E_MANIFEST_SCHEMA_MISMATCH,
    E_MANIFEST_SIGNATURE_KIND_MISMATCH,
    E_MANIFEST_INVALID_HEX,
    E_MANIFEST_SW_IMPORT_DUPLICATE,
    E_MANIFEST_TOO_MANY_SW_IMPORTS,
    E_MANIFEST_SW_IMPORT_UNRESOLVED,
    E_MANIFEST_DIGEST_MISMATCH,
    E_MANIFEST_SIGNATURE_MALFORMED,
    E_MANIFEST_SIGNATURE_INVALID
);
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct HardeningPolicy {
    pub require_pku_no_wrpkru: bool,
    pub require_constant_time: bool,
    pub require_zero_indirect_gadgets: bool,
    pub require_spectre_v1_slh: bool,
    pub require_w_xor_x: bool,
}
impl HardeningPolicy {
    pub const fn strict_all() -> Self {
        Self {
            require_pku_no_wrpkru: true,
            require_constant_time: true,
            require_zero_indirect_gadgets: true,
            require_spectre_v1_slh: true,
            require_w_xor_x: true,
        }
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            require_pku_no_wrpkru,
            require_constant_time,
            require_zero_indirect_gadgets,
            require_spectre_v1_slh,
            require_w_xor_x,
        } = *self;
        h.update(&[
            u8::from(require_pku_no_wrpkru),
            u8::from(require_constant_time),
            u8::from(require_zero_indirect_gadgets),
            u8::from(require_spectre_v1_slh),
            u8::from(require_w_xor_x),
        ]);
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestDisplayMetadata {
    pub label: Option<String>,
    pub notes: Option<String>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedSpecProfileManifest {
    pub schema: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub semantics_closure_blake3: String,
    pub target_theorem_ast_blake3: String,
    pub allowed_sw_imports: Vec<String>,
    pub max_stack_bytes: u64,
    pub max_unverified_rx_bytes: u64,
    pub hardening_policy: HardeningPolicy,
    pub manifest_blake3: String,
    pub signature_kind: String,
    pub lms_signature_hex: String,
    pub display_metadata: Option<ManifestDisplayMetadata>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecProfileIdentityInput {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub semantics_closure_blake3: [u8; 32],
    pub target_theorem_ast_blake3: [u8; 32],
    pub allowed_sw_imports: Vec<[u8; 32]>,
    pub max_stack_bytes: u64,
    pub max_unverified_rx_bytes: u64,
    pub hardening_policy: HardeningPolicy,
}
pub fn compute_spec_profile_manifest_blake3(input: &SpecProfileIdentityInput) -> [u8; 32] {
    let SpecProfileIdentityInput {
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
        ref allowed_sw_imports,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
    } = *input;
    let (mut sorted, mut h) = (allowed_sw_imports.clone(), blake3::Hasher::new());
    sorted.sort_unstable();
    h.update(SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN.as_bytes());
    h.update(&[0]);
    for b in [
        &spec_id,
        &contract_id,
        &abi_id,
        &semantics_closure_blake3,
        &target_theorem_ast_blake3,
    ] {
        h.update(b);
        h.update(&[0]);
    }
    h.update(&(sorted.len() as u64).to_le_bytes());
    for imp in &sorted {
        h.update(imp);
    }
    h.update(&[0]);
    h.update(&max_stack_bytes.to_le_bytes());
    h.update(&max_unverified_rx_bytes.to_le_bytes());
    h.update(&[0]);
    hardening_policy.hash_into(&mut h);
    *h.finalize().as_bytes()
}
fn serialize_sw_import_ids<S: serde::Serializer>(
    ids: &[SwImportId],
    s: S,
) -> Result<S::Ok, S::Error> {
    use serde::ser::SerializeSeq as _;
    let mut seq = s.serialize_seq(Some(ids.len()))?;
    for id in ids {
        seq.serialize_element(&id.to_hex())?;
    }
    seq.end()
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::{pqc_lms::VerifiedLmsSignature, release::spec_manifest::{HardeningPolicy, VerifiedSpecProfileManifest}}; fn forge(lms_signature: VerifiedLmsSignature) -> VerifiedSpecProfileManifest { VerifiedSpecProfileManifest { schema: String::new(), manifest_blake3: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), semantics_closure_blake3: String::new(), target_theorem_ast_blake3: String::new(), allowed_sw_imports: Vec::new(), max_stack_bytes: 0, max_unverified_rx_bytes: 0, hardening_policy: HardeningPolicy::strict_all(), lms_signature, manifest_blake3_bytes: [0u8; 32], spec_id_bytes: [0u8; 32], contract_id_bytes: [0u8; 32], abi_id_bytes: [0u8; 32], semantics_closure_blake3_bytes: [0u8; 32], target_theorem_ast_blake3_bytes: [0u8; 32] } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedSpecProfileManifest {
    schema: String,
    manifest_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    semantics_closure_blake3: String,
    target_theorem_ast_blake3: String,
    #[serde(serialize_with = "serialize_sw_import_ids")]
    allowed_sw_imports: Vec<SwImportId>,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: HardeningPolicy,
    lms_signature: VerifiedLmsSignature,
    #[serde(skip)]
    manifest_blake3_bytes: [u8; 32],
    #[serde(skip)]
    spec_id_bytes: [u8; 32],
    #[serde(skip)]
    contract_id_bytes: [u8; 32],
    #[serde(skip)]
    abi_id_bytes: [u8; 32],
    #[serde(skip)]
    semantics_closure_blake3_bytes: [u8; 32],
    #[serde(skip)]
    target_theorem_ast_blake3_bytes: [u8; 32],
}
impl VerifiedSpecProfileManifest {
    getters!(
        str schema: &str;
        slice allowed_sw_imports: SwImportId;
        copy max_stack_bytes: u64;
        copy max_unverified_rx_bytes: u64;
        copy hardening_policy: HardeningPolicy;
        ref lms_signature: VerifiedLmsSignature;
        str manifest_blake3_hex => manifest_blake3: &str;
        ref manifest_blake3 => manifest_blake3_bytes: [u8; 32];
        ref spec_id => spec_id_bytes: [u8; 32];
        ref contract_id => contract_id_bytes: [u8; 32];
        ref abi_id => abi_id_bytes: [u8; 32];
        ref semantics_closure_blake3 => semantics_closure_blake3_bytes: [u8; 32];
        ref target_theorem_ast_blake3 => target_theorem_ast_blake3_bytes: [u8; 32];
    );
}
pub fn parse_untrusted_spec_profile_manifest_json(
    raw: &str,
) -> Result<UntrustedSpecProfileManifest, ReleaseDenial> {
    parse_strict_json_as(
        raw,
        E_MANIFEST_DUPLICATE_JSON_KEY,
        E_MANIFEST_UNKNOWN_JSON_FIELD,
        E_MANIFEST_INVALID_JSON,
        "manifest",
        ReleaseDenial::new,
    )
}
pub fn verify_spec_profile_manifest_json(
    raw: &str,
    pubkey: &LmsPublicKey,
    imports: &[SwImportId],
) -> Result<VerifiedSpecProfileManifest, ReleaseDenial> {
    verify_spec_profile_manifest(
        &parse_untrusted_spec_profile_manifest_json(raw)?,
        pubkey,
        imports,
    )
}
pub fn verify_spec_profile_manifest(
    untrusted: &UntrustedSpecProfileManifest,
    pubkey: &LmsPublicKey,
    resolved_sw_imports: &[SwImportId],
) -> Result<VerifiedSpecProfileManifest, ReleaseDenial> {
    let UntrustedSpecProfileManifest {
        ref schema,
        ref spec_id,
        ref contract_id,
        ref abi_id,
        ref semantics_closure_blake3,
        ref target_theorem_ast_blake3,
        ref allowed_sw_imports,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
        ref manifest_blake3,
        ref signature_kind,
        ref lms_signature_hex,
        display_metadata: _,
    } = *untrusted;
    for (ok, code, msg) in [
        (
            schema == SPEC_PROFILE_MANIFEST_SCHEMA,
            E_MANIFEST_SCHEMA_MISMATCH,
            format!("unexpected schema `{schema}`"),
        ),
        (
            signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
            E_MANIFEST_SIGNATURE_KIND_MISMATCH,
            format!("unexpected signature_kind `{signature_kind}`"),
        ),
        (
            allowed_sw_imports.len() <= MAX_MANIFEST_SW_IMPORTS,
            E_MANIFEST_TOO_MANY_SW_IMPORTS,
            format!(
                "allowed_sw_imports {} > {MAX_MANIFEST_SW_IMPORTS}",
                allowed_sw_imports.len()
            ),
        ),
    ] {
        ensure_err!(ok, dn(code, msg));
    }
    let hx = |s: &str, f: &str| decode_strict_lower_hex_32(s, f, E_MANIFEST_INVALID_HEX);
    let [spec_id_bytes, contract_id_bytes, abi_id_bytes, semantics_closure_blake3_bytes, target_theorem_ast_blake3_bytes, claimed] =
        [
            (spec_id, "spec_id"),
            (contract_id, "contract_id"),
            (abi_id, "abi_id"),
            (semantics_closure_blake3, "semantics_closure_blake3"),
            (target_theorem_ast_blake3, "target_theorem_ast_blake3"),
            (manifest_blake3, "manifest_blake3"),
        ]
        .map(|(s, f)| hx(s, f))
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?
        .try_into()
        .unwrap_or([[0u8; 32]; 6]);
    let (mut set, mut list) = (
        BTreeSet::new(),
        Vec::with_capacity(allowed_sw_imports.len()),
    );
    for (idx, ih) in allowed_sw_imports.iter().enumerate() {
        let raw = hx(ih, &format!("allowed_sw_imports[{idx}]"))?;
        ensure_err!(
            set.insert(raw),
            dn(
                E_MANIFEST_SW_IMPORT_DUPLICATE,
                format!("duplicate SwImportId `{ih}`")
            )
        );
        list.push(raw);
    }
    list.sort_unstable();
    let recomputed = compute_spec_profile_manifest_blake3(&SpecProfileIdentityInput {
        spec_id: spec_id_bytes,
        contract_id: contract_id_bytes,
        abi_id: abi_id_bytes,
        semantics_closure_blake3: semantics_closure_blake3_bytes,
        target_theorem_ast_blake3: target_theorem_ast_blake3_bytes,
        allowed_sw_imports: list.clone(),
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
    });
    ensure_err!(
        recomputed == claimed,
        dn(
            E_MANIFEST_DIGEST_MISMATCH,
            format!(
                "manifest_blake3 `{manifest_blake3}` != `{}`",
                hex32(&recomputed)
            )
        )
    );
    let lms_signature = verify_lms_signature(
        pubkey,
        &LmsSignature::from_hex(lms_signature_hex).map_err(|e| {
            dn(
                E_MANIFEST_SIGNATURE_MALFORMED,
                format!("invalid LMS sig: {e}"),
            )
        })?,
        &canonical_spec_manifest_signing_message(
            &recomputed,
            &spec_id_bytes,
            &contract_id_bytes,
            &abi_id_bytes,
        ),
    )
    .map_err(|e| {
        dn(
            if e.code == E_LMS_ROOT_MISMATCH {
                E_MANIFEST_SIGNATURE_INVALID
            } else {
                E_MANIFEST_SIGNATURE_MALFORMED
            },
            format!("LMS verify failed: {e}"),
        )
    })?;
    let catalog: BTreeMap<_, _> = resolved_sw_imports
        .iter()
        .map(|&id| (*id.as_bytes(), id))
        .collect();
    let allowed_sw_imports = list
        .iter()
        .map(|raw| {
            catalog.get(raw).copied().ok_or_else(|| {
                dn(
                    E_MANIFEST_SW_IMPORT_UNRESOLVED,
                    format!("SwImportId `{}` absent", hex32(raw)),
                )
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(VerifiedSpecProfileManifest {
        schema: schema.clone(),
        manifest_blake3: hex32(&recomputed),
        spec_id: hex32(&spec_id_bytes),
        contract_id: hex32(&contract_id_bytes),
        abi_id: hex32(&abi_id_bytes),
        semantics_closure_blake3: hex32(&semantics_closure_blake3_bytes),
        target_theorem_ast_blake3: hex32(&target_theorem_ast_blake3_bytes),
        allowed_sw_imports,
        max_stack_bytes,
        max_unverified_rx_bytes,
        hardening_policy,
        lms_signature,
        manifest_blake3_bytes: recomputed,
        spec_id_bytes,
        contract_id_bytes,
        abi_id_bytes,
        semantics_closure_blake3_bytes,
        target_theorem_ast_blake3_bytes,
    })
}
