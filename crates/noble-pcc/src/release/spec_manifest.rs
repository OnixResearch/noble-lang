use super::{
    check::decode_strict_lower_hex_32, chk, chks, custody::ReleaseDenial, dn, hex32, RRes,
};
use crate::{pqc_lms::*, strict_json::parse_strict_json_as};
pub use noble_ssa_ast::SwImportId;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
cs!(pub
    SPEC_PROFILE_MANIFEST_SCHEMA = "noble-pcc-spec-profile-manifest/v1",
    SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN = "noble-spec-profile-manifest-digest/v1"
);
pub const MAX_MANIFEST_SW_IMPORTS: usize = 256;
ecodes!(
    E_DK = E_MANIFEST_DUPLICATE_JSON_KEY,
    E_UF = E_MANIFEST_UNKNOWN_JSON_FIELD,
    E_IJ = E_MANIFEST_INVALID_JSON,
    E_SM = E_MANIFEST_SCHEMA_MISMATCH,
    E_SK = E_MANIFEST_SIGNATURE_KIND_MISMATCH,
    E_HX = E_MANIFEST_INVALID_HEX,
    E_DP = E_MANIFEST_SW_IMPORT_DUPLICATE,
    E_TM = E_MANIFEST_TOO_MANY_SW_IMPORTS,
    E_UR = E_MANIFEST_SW_IMPORT_UNRESOLVED,
    E_DM = E_MANIFEST_DIGEST_MISMATCH,
    E_SF = E_MANIFEST_SIGNATURE_MALFORMED,
    E_SI = E_MANIFEST_SIGNATURE_INVALID
);
ta!(
    S = String,
    B3 = [u8; 32],
    Hp = HardeningPolicy,
    Raw = UntrustedSpecProfileManifest,
    Inp = SpecProfileIdentityInput,
    Ver = VerifiedSpecProfileManifest
);
macro_rules! hp_def {
    ($($f:ident),+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Deserialize, Serialize)]
        #[serde(deny_unknown_fields)]
        pub struct HardeningPolicy { $(pub $f: bool,)+ }
        impl Hp {
            pub const fn strict_all() -> Self { Self { $($f: true,)+ } }
            fn hash_into(&self, h: &mut blake3::Hasher) {
                let Self { $($f,)+ } = *self;
                h.update(&[$($f),+].map(u8::from));
            }
        }
    };
}
hp_def!(
    require_pku_no_wrpkru,
    require_constant_time,
    require_zero_indirect_gadgets,
    require_spectre_v1_slh,
    require_w_xor_x
);
st!(#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)] #[serde(deny_unknown_fields)] pub ManifestDisplayMetadata {
    pub label, notes: Option<S>;
});
macro_rules! id_st {
    ($(#[$m:meta])* $n:ident, $h:ty, { $($($f:ident),+ : $t:ty;)* }) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        $(#[$m])*
        pub struct $n {
            pub spec_id: $h, pub contract_id: $h, pub abi_id: $h,
            pub semantics_closure_blake3: $h, pub target_theorem_ast_blake3: $h,
            pub allowed_sw_imports: Vec<$h>,
            pub max_stack_bytes: u64, pub max_unverified_rx_bytes: u64,
            pub hardening_policy: Hp,
            $($(pub $f: $t,)+)*
        }
    };
}
id_st!(
    #[derive(Deserialize, Serialize)] #[serde(deny_unknown_fields)]
    UntrustedSpecProfileManifest, S, {
        schema, manifest_blake3, signature_kind, lms_signature_hex: S;
        display_metadata: Option<ManifestDisplayMetadata>;
    }
);
id_st!(SpecProfileIdentityInput, B3, {});
pub fn compute_spec_profile_manifest_blake3(input: &Inp) -> B3 {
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
    for i in &sorted {
        h.raw(i);
    }
    h.raw(&[0]);
    h.u64(ms);
    h.u64(mu);
    h.raw(&[0]);
    hp.hash_into(&mut h.0);
    h.bytes()
}
fn ser_b3<Se: serde::Serializer>(b: &B3, s: Se) -> Result<Se::Ok, Se::Error> {
    s.serialize_str(&hex32(b))
}
fn ser_imports<Se: serde::Serializer>(ids: &[SwImportId], s: Se) -> Result<Se::Ok, Se::Error> {
    s.collect_seq(ids.iter().map(SwImportId::to_hex))
}
macro_rules! b3_ids {
    ($($f:ident),+) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize)]
        struct B3Ids { $(#[serde(serialize_with = "ser_b3")] $f: B3,)+ }
        impl Ver { $(pub fn $f(&self) -> &B3 { &self.i.$f })+ }
    };
}
b3_ids!(
    spec_id,
    contract_id,
    abi_id,
    semantics_closure_blake3,
    target_theorem_ast_blake3
);
#[doc = "```compile_fail,E0451\nuse noble_pcc::{pqc_lms::VerifiedLmsSignature, release::spec_manifest::{HardeningPolicy, VerifiedSpecProfileManifest}}; fn forge(lms_signature: VerifiedLmsSignature) -> VerifiedSpecProfileManifest { VerifiedSpecProfileManifest { schema: String::new(), manifest_blake3: String::new(), i: todo!(), allowed_sw_imports: Vec::new(), max_stack_bytes: 0, max_unverified_rx_bytes: 0, hardening_policy: HardeningPolicy::strict_all(), lms_signature, manifest_blake3_bytes: [0u8; 32] } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedSpecProfileManifest {
    schema: S,
    manifest_blake3: S,
    #[serde(flatten)]
    i: B3Ids,
    #[serde(serialize_with = "ser_imports")]
    allowed_sw_imports: Vec<SwImportId>,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: Hp,
    lms_signature: VerifiedLmsSignature,
    #[serde(skip)]
    manifest_blake3_bytes: [u8; 32],
}
impl Ver {
    getters!(
        str [schema, manifest_blake3_hex => manifest_blake3];
        slice [allowed_sw_imports]: SwImportId;
        copy [max_stack_bytes, max_unverified_rx_bytes]: u64;
        copy [hardening_policy]: Hp;
        ref [lms_signature]: VerifiedLmsSignature;
        ref [manifest_blake3 => manifest_blake3_bytes]: B3;
    );
}
pub fn parse_untrusted_spec_profile_manifest_json(raw: &str) -> RRes<Raw> {
    parse_strict_json_as(raw, E_DK, E_UF, E_IJ, "manifest", ReleaseDenial::new)
}
pub fn verify_spec_profile_manifest_json(
    raw: &str,
    pk: &LmsPublicKey,
    imps: &[SwImportId],
) -> RRes<Ver> {
    verify_spec_profile_manifest(&parse_untrusted_spec_profile_manifest_json(raw)?, pk, imps)
}
pub fn verify_spec_profile_manifest(u: &Raw, pk: &LmsPublicKey, res: &[SwImportId]) -> RRes<Ver> {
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
        lms_signature_hex: ref sh,
        display_metadata: _,
    } = *u;
    chks(&[
        (schema == SPEC_PROFILE_MANIFEST_SCHEMA, E_SM),
        (sk == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, E_SK),
        (imps.len() <= MAX_MANIFEST_SW_IMPORTS, E_TM),
    ])?;
    let hx = |s: &str| decode_strict_lower_hex_32(s, "h", E_HX);
    let [si, ci, ai, scb, ttb, cl] = [hx(sid)?, hx(cid)?, hx(aid)?, hx(sc)?, hx(tt)?, hx(mb)?];
    let mut set = BTreeSet::new();
    for ih in imps {
        chk(set.insert(hx(ih)?), E_DP)?;
    }
    let cat: BTreeMap<_, _> = res.iter().map(|&id| (*id.as_bytes(), id)).collect();
    let allowed_sw_imports = set
        .iter()
        .map(|r| cat.get(r).copied().ok_or_else(|| dn(E_UR, hex32(r))))
        .collect::<RRes<_>>()?;
    let rec = compute_spec_profile_manifest_blake3(&Inp {
        spec_id: si,
        contract_id: ci,
        abi_id: ai,
        semantics_closure_blake3: scb,
        target_theorem_ast_blake3: ttb,
        allowed_sw_imports: set.into_iter().collect(),
        max_stack_bytes: ms,
        max_unverified_rx_bytes: mu,
        hardening_policy: hp,
    });
    chk(rec == cl, E_DM)?;
    let sig = LmsSignature::from_hex(sh).map_err(|e| dn(E_SF, e.message))?;
    let msg = canonical_spec_manifest_signing_message(&rec, &si, &ci, &ai);
    let lms_signature = verify_lms_signature(pk, &sig, &msg).map_err(|e| {
        dn(
            if e.code == E_LMS_ROOT_MISMATCH {
                E_SI
            } else {
                E_SF
            },
            e.message,
        )
    })?;
    Ok(Ver {
        schema: schema.clone(),
        manifest_blake3: hex32(&rec),
        i: B3Ids {
            spec_id: si,
            contract_id: ci,
            abi_id: ai,
            semantics_closure_blake3: scb,
            target_theorem_ast_blake3: ttb,
        },
        allowed_sw_imports,
        max_stack_bytes: ms,
        max_unverified_rx_bytes: mu,
        hardening_policy: hp,
        lms_signature,
        manifest_blake3_bytes: rec,
    })
}
