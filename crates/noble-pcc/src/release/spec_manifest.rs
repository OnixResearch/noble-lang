use super::{check::decode_strict_lower_hex_32, custody::ReleaseDenial, dn, hex32, RRes};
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

type Hp = HardeningPolicy;
type Raw = UntrustedSpecProfileManifest;
type Inp = SpecProfileIdentityInput;
type Ver = VerifiedSpecProfileManifest;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct HardeningPolicy {
    pub require_pku_no_wrpkru: bool,
    pub require_constant_time: bool,
    pub require_zero_indirect_gadgets: bool,
    pub require_spectre_v1_slh: bool,
    pub require_w_xor_x: bool,
}

impl Hp {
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
            require_pku_no_wrpkru: a,
            require_constant_time: b,
            require_zero_indirect_gadgets: c,
            require_spectre_v1_slh: d,
            require_w_xor_x: e,
        } = *self;
        h.update(&[a, b, c, d, e].map(u8::from));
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
    pub hardening_policy: Hp,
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
    pub hardening_policy: Hp,
}

pub fn compute_spec_profile_manifest_blake3(input: &Inp) -> [u8; 32] {
    let Inp {
        spec_id: s,
        contract_id: c,
        abi_id: a,
        semantics_closure_blake3: sc,
        target_theorem_ast_blake3: tt,
        ref allowed_sw_imports,
        max_stack_bytes: ms,
        max_unverified_rx_bytes: mu,
        hardening_policy: hp,
    } = *input;
    let (mut sorted, mut h) = (
        allowed_sw_imports.clone(),
        crate::HashBuf::new(SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN),
    );
    sorted.sort_unstable();
    for b in [&s, &c, &a, &sc, &tt] {
        h.raw(b);
        h.raw(&[0]);
    }
    h.u64(sorted.len() as u64);
    for imp in &sorted {
        h.raw(imp);
    }
    h.raw(&[0]);
    h.u64(ms);
    h.u64(mu);
    h.raw(&[0]);
    hp.hash_into(&mut h.0);
    h.bytes()
}

fn ser_imports<S: serde::Serializer>(ids: &[SwImportId], s: S) -> Result<S::Ok, S::Error> {
    s.collect_seq(ids.iter().map(SwImportId::to_hex))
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
    #[serde(serialize_with = "ser_imports")]
    allowed_sw_imports: Vec<SwImportId>,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: Hp,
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

impl Ver {
    getters!(
        str schema: &str;
        slice allowed_sw_imports: SwImportId;
        copy max_stack_bytes: u64;
        copy max_unverified_rx_bytes: u64;
        copy hardening_policy: Hp;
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

pub fn parse_untrusted_spec_profile_manifest_json(raw: &str) -> RRes<Raw> {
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
    pk: &LmsPublicKey,
    imps: &[SwImportId],
) -> RRes<Ver> {
    verify_spec_profile_manifest(&parse_untrusted_spec_profile_manifest_json(raw)?, pk, imps)
}

pub fn verify_spec_profile_manifest(
    untrusted: &Raw,
    pk: &LmsPublicKey,
    resolved: &[SwImportId],
) -> RRes<Ver> {
    let Raw {
        ref schema,
        spec_id: ref sid,
        contract_id: ref cid,
        abi_id: ref aid,
        semantics_closure_blake3: ref sc,
        target_theorem_ast_blake3: ref tt,
        allowed_sw_imports: ref imps,
        max_stack_bytes: ms,
        max_unverified_rx_bytes: mu,
        hardening_policy: hp,
        manifest_blake3: ref mb,
        signature_kind: ref sk,
        lms_signature_hex: ref sig_hex,
        display_metadata: _,
    } = *untrusted;
    ensure_dn!(
        schema == SPEC_PROFILE_MANIFEST_SCHEMA,
        E_MANIFEST_SCHEMA_MISMATCH,
        "schema"
    );
    ensure_dn!(
        sk == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        E_MANIFEST_SIGNATURE_KIND_MISMATCH,
        "sig_kind"
    );
    ensure_dn!(
        imps.len() <= MAX_MANIFEST_SW_IMPORTS,
        E_MANIFEST_TOO_MANY_SW_IMPORTS,
        "imports"
    );
    let hx = |s: &str| decode_strict_lower_hex_32(s, "hex", E_MANIFEST_INVALID_HEX);
    let (si, ci, ai, scb, ttb, claimed) = (hx(sid)?, hx(cid)?, hx(aid)?, hx(sc)?, hx(tt)?, hx(mb)?);
    let mut set = BTreeSet::new();
    for ih in imps {
        ensure_dn!(set.insert(hx(ih)?), E_MANIFEST_SW_IMPORT_DUPLICATE, "dup");
    }
    let list: Vec<_> = set.into_iter().collect();
    let rec = compute_spec_profile_manifest_blake3(&Inp {
        spec_id: si,
        contract_id: ci,
        abi_id: ai,
        semantics_closure_blake3: scb,
        target_theorem_ast_blake3: ttb,
        allowed_sw_imports: list.clone(),
        max_stack_bytes: ms,
        max_unverified_rx_bytes: mu,
        hardening_policy: hp,
    });
    ensure_dn!(rec == claimed, E_MANIFEST_DIGEST_MISMATCH, "digest");
    let sig = LmsSignature::from_hex(sig_hex)
        .map_err(|e| dn(E_MANIFEST_SIGNATURE_MALFORMED, e.to_string()))?;
    let lms_signature = verify_lms_signature(
        pk,
        &sig,
        &canonical_spec_manifest_signing_message(&rec, &si, &ci, &ai),
    )
    .map_err(|e| {
        dn(
            if e.code == E_LMS_ROOT_MISMATCH {
                E_MANIFEST_SIGNATURE_INVALID
            } else {
                E_MANIFEST_SIGNATURE_MALFORMED
            },
            e.to_string(),
        )
    })?;
    let cat: BTreeMap<_, _> = resolved.iter().map(|&id| (*id.as_bytes(), id)).collect();
    let allowed_sw_imports = list
        .iter()
        .map(|r| {
            cat.get(r)
                .copied()
                .ok_or_else(|| dn(E_MANIFEST_SW_IMPORT_UNRESOLVED, hex32(r)))
        })
        .collect::<RRes<Vec<_>>>()?;
    Ok(Ver {
        schema: schema.clone(),
        manifest_blake3: hex32(&rec),
        spec_id: hex32(&si),
        contract_id: hex32(&ci),
        abi_id: hex32(&ai),
        semantics_closure_blake3: hex32(&scb),
        target_theorem_ast_blake3: hex32(&ttb),
        allowed_sw_imports,
        max_stack_bytes: ms,
        max_unverified_rx_bytes: mu,
        hardening_policy: hp,
        lms_signature,
        manifest_blake3_bytes: rec,
        spec_id_bytes: si,
        contract_id_bytes: ci,
        abi_id_bytes: ai,
        semantics_closure_blake3_bytes: scb,
        target_theorem_ast_blake3_bytes: ttb,
    })
}
