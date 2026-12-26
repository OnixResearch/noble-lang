use super::{check::decode_strict_lower_hex_32, custody::ReleaseDenial, dn, hex32, RRes};
use crate::{pqc_lms::*, strict_json::parse_strict_json_as};
pub use noble_ssa_ast::SwImportId;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
pub const SPEC_PROFILE_MANIFEST_SCHEMA: &str = "noble-pcc-spec-profile-manifest/v1";
pub const SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN: &str = "noble-spec-profile-manifest-digest/v1";
pub const MAX_MANIFEST_SW_IMPORTS: usize = 256;
macro_rules! mcodes { ($($a:ident = $c:ident),+) => { $(pub const $c: SS = stringify!($c); const $a: SS = $c;)+ }; }
mcodes!(
    EDK = E_MANIFEST_DUPLICATE_JSON_KEY,
    EUF = E_MANIFEST_UNKNOWN_JSON_FIELD,
    EIJ = E_MANIFEST_INVALID_JSON,
    ESM = E_MANIFEST_SCHEMA_MISMATCH,
    ESK = E_MANIFEST_SIGNATURE_KIND_MISMATCH,
    EIH = E_MANIFEST_INVALID_HEX,
    ESD = E_MANIFEST_SW_IMPORT_DUPLICATE,
    ETM = E_MANIFEST_TOO_MANY_SW_IMPORTS,
    ESU = E_MANIFEST_SW_IMPORT_UNRESOLVED,
    EDM = E_MANIFEST_DIGEST_MISMATCH,
    ESF = E_MANIFEST_SIGNATURE_MALFORMED,
    ESI = E_MANIFEST_SIGNATURE_INVALID
);
type S = String;
type SS = &'static str;
type B3 = [u8; 32];
type Hp = HardeningPolicy;
type Raw = UntrustedSpecProfileManifest;
type Inp = SpecProfileIdentityInput;
type Ver = VerifiedSpecProfileManifest;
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
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestDisplayMetadata {
    pub label: Option<S>,
    pub notes: Option<S>,
}
macro_rules! id_st {
    ($(#[$m:meta])* $n:ident, $h:ty, { $($($f:ident),+ : $t:ty;)* }) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        $(#[$m])*
        pub struct $n {
            pub spec_id: $h,
            pub contract_id: $h,
            pub abi_id: $h,
            pub semantics_closure_blake3: $h,
            pub target_theorem_ast_blake3: $h,
            pub allowed_sw_imports: Vec<$h>,
            pub max_stack_bytes: u64,
            pub max_unverified_rx_bytes: u64,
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
fn ser_imports<Se: serde::Serializer>(ids: &[SwImportId], s: Se) -> Result<Se::Ok, Se::Error> {
    s.collect_seq(ids.iter().map(SwImportId::to_hex))
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::{pqc_lms::VerifiedLmsSignature, release::spec_manifest::{HardeningPolicy, VerifiedSpecProfileManifest}}; fn forge(lms_signature: VerifiedLmsSignature) -> VerifiedSpecProfileManifest { VerifiedSpecProfileManifest { schema: String::new(), manifest_blake3: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), semantics_closure_blake3: String::new(), target_theorem_ast_blake3: String::new(), allowed_sw_imports: Vec::new(), max_stack_bytes: 0, max_unverified_rx_bytes: 0, hardening_policy: HardeningPolicy::strict_all(), lms_signature, manifest_blake3_bytes: [0u8; 32], spec_id_bytes: [0u8; 32], contract_id_bytes: [0u8; 32], abi_id_bytes: [0u8; 32], semantics_closure_blake3_bytes: [0u8; 32], target_theorem_ast_blake3_bytes: [0u8; 32] } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedSpecProfileManifest {
    schema: S,
    manifest_blake3: S,
    spec_id: S,
    contract_id: S,
    abi_id: S,
    semantics_closure_blake3: S,
    target_theorem_ast_blake3: S,
    #[serde(serialize_with = "ser_imports")]
    allowed_sw_imports: Vec<SwImportId>,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: Hp,
    lms_signature: VerifiedLmsSignature,
    #[serde(skip)]
    manifest_blake3_bytes: [u8; 32],
    #[serde(skip)]
    spec_id_bytes: B3,
    #[serde(skip)]
    contract_id_bytes: B3,
    #[serde(skip)]
    abi_id_bytes: B3,
    #[serde(skip)]
    semantics_closure_blake3_bytes: B3,
    #[serde(skip)]
    target_theorem_ast_blake3_bytes: B3,
}
impl Ver {
    getters!(
        str schema: &str; slice allowed_sw_imports: SwImportId;
        copy max_stack_bytes: u64; copy max_unverified_rx_bytes: u64;
        copy hardening_policy: Hp; ref lms_signature: VerifiedLmsSignature;
        str manifest_blake3_hex => manifest_blake3: &str;
        ref manifest_blake3 => manifest_blake3_bytes: B3;
        ref spec_id => spec_id_bytes: B3; ref contract_id => contract_id_bytes: B3;
        ref abi_id => abi_id_bytes: B3;
        ref semantics_closure_blake3 => semantics_closure_blake3_bytes: B3;
        ref target_theorem_ast_blake3 => target_theorem_ast_blake3_bytes: B3;
    );
}
pub fn parse_untrusted_spec_profile_manifest_json(raw: &str) -> RRes<Raw> {
    parse_strict_json_as(raw, EDK, EUF, EIJ, "manifest", ReleaseDenial::new)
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
    for &(ok, c) in &[
        (schema == SPEC_PROFILE_MANIFEST_SCHEMA, ESM),
        (sk == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND, ESK),
        (imps.len() <= MAX_MANIFEST_SW_IMPORTS, ETM),
    ] {
        ensure_err!(ok, dn(c, c));
    }
    let hx = |s: &str| decode_strict_lower_hex_32(s, "h", EIH);
    let (si, ci, ai, scb, ttb, cl) = (hx(sid)?, hx(cid)?, hx(aid)?, hx(sc)?, hx(tt)?, hx(mb)?);
    let mut set = BTreeSet::new();
    for ih in imps {
        ensure_err!(set.insert(hx(ih)?), dn(ESD, ESD));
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
    ensure_err!(rec == cl, dn(EDM, EDM));
    let sig = LmsSignature::from_hex(sh).map_err(|e| dn(ESF, e.message))?;
    let msg = canonical_spec_manifest_signing_message(&rec, &si, &ci, &ai);
    let lms_signature = verify_lms_signature(pk, &sig, &msg).map_err(|e| {
        dn(
            if e.code == E_LMS_ROOT_MISMATCH {
                ESI
            } else {
                ESF
            },
            e.message,
        )
    })?;
    let cat: BTreeMap<_, _> = res.iter().map(|&id| (*id.as_bytes(), id)).collect();
    let allowed_sw_imports = list
        .iter()
        .map(|r| cat.get(r).copied().ok_or_else(|| dn(ESU, hex32(r))))
        .collect::<RRes<Vec<_>>>()?;
    let [manifest_blake3, spec_id, contract_id, abi_id, semantics_closure_blake3, target_theorem_ast_blake3] =
        [&rec, &si, &ci, &ai, &scb, &ttb].map(hex32);
    Ok(Ver {
        schema: schema.clone(),
        manifest_blake3,
        spec_id,
        contract_id,
        abi_id,
        semantics_closure_blake3,
        target_theorem_ast_blake3,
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
