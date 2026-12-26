use super::{check::decode_strict_lower_hex_32, custody::ReleaseDenial, dn, hex32, RRes};
use crate::{pqc_lms::*, strict_json::parse_strict_json_as};
use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::spec_api::*;
pub use noble_pcc_elf_core::tcb_parsers::pcc_claim_spec_core::spec_pub::*;
pub use noble_ssa_ast::SwImportId;
use serde::{Deserialize, Serialize};
ecodes!(E_SF = E_MANIFEST_SIGNATURE_MALFORMED);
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
            const fn bits(self) -> [bool; 5] { let Self { $($f,)+ } = self; [$($f),+] }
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
st!(#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)] #[serde(deny_unknown_fields)] pub ManifestDisplayMetadata { pub label, notes: Option<S>; });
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
id_st!(#[derive(Deserialize, Serialize)] #[serde(deny_unknown_fields)] UntrustedSpecProfileManifest, S, {
    schema, manifest_blake3, signature_kind, lms_signature_hex: S;
    display_metadata: Option<ManifestDisplayMetadata>;
});
id_st!(SpecProfileIdentityInput, B3, {});
pub fn compute_spec_profile_manifest_blake3(i: &Inp) -> B3 {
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
    } = *i;
    let mut sv = allowed_sw_imports.clone();
    sv.sort_unstable();
    hash_sorted(&[s, c, a, sc, tt], &sv, ms, mu, hp.bits())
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
        impl B3Ids {
            fn of([$($f),+]: [B3; 5]) -> Self { Self { $($f),+ } }
        }
        impl Ver {
            $(pub fn $f(&self) -> &B3 { &self.i.$f })+
        }
    };
}
b3_ids!(
    spec_id,
    contract_id,
    abi_id,
    semantics_closure_blake3,
    target_theorem_ast_blake3
);
#[doc = "```compile_fail,E0451\nuse noble_pcc::{pqc_lms::VerifiedLmsSignature as L, release::spec_manifest::{HardeningPolicy as H, VerifiedSpecProfileManifest as V}}; fn f(lms_signature: L) -> V { V { schema: todo!(), manifest_blake3: todo!(), i: todo!(), allowed_sw_imports: todo!(), max_stack_bytes: 0, max_unverified_rx_bytes: 0, hardening_policy: H::strict_all(), lms_signature, manifest_blake3_bytes: [0; 32] } }\n```"]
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
    r: &[SwImportId],
) -> RRes<Ver> {
    verify_spec_profile_manifest(&parse_untrusted_spec_profile_manifest_json(raw)?, pk, r)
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
    let ib: Vec<_> = imps.iter().map(S::as_bytes).collect();
    let cb: Vec<_> = res.iter().map(|id| *id.as_bytes()).collect();
    let (mut sv, mut ix) = (
        [[0u8; 32]; MAX_MANIFEST_SW_IMPORTS],
        [0; MAX_MANIFEST_SW_IMPORTS],
    );
    let w: Smw = v_manifest(
        schema.as_bytes(),
        sk.as_bytes(),
        [sid, cid, aid, sc, tt, mb].map(S::as_bytes),
        &ib,
        &cb,
        ms,
        mu,
        hp.bits(),
        &mut sv,
        &mut ix,
    )
    .map_err(|e| match e {
        Sce::ManifestSwImportUnresolved(k) => dn(e.error_code(), hex32(&sv[k])),
        _ => dn(e.error_code(), format!("{e:?}")),
    })?;
    let _ = decode_strict_lower_hex_32(mb, "mb", E_MANIFEST_INVALID_HEX)?;
    let sig = LmsSignature::from_hex(sh).map_err(|e| dn(E_SF, e.message))?;
    let lms = verify_lms_signature(pk, &sig, w.signing_message())
        .map_err(|e| dn(cls_lms_err(e.code.as_bytes()), e.message))?;
    let rec = w.manifest_blake3();
    Ok(Ver {
        schema: schema.clone(),
        manifest_blake3: hex32(&rec),
        i: B3Ids::of(w.ids5()),
        allowed_sw_imports: ix[..w.import_count()].iter().map(|&k| res[k]).collect(),
        max_stack_bytes: w.max_stack_bytes(),
        max_unverified_rx_bytes: w.max_unverified_rx_bytes(),
        hardening_policy: hp,
        lms_signature: lms,
        manifest_blake3_bytes: rec,
    })
}
