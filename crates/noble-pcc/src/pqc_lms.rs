use noble_verify_core::pqc_lms as c;
pub use noble_verify_core::pqc_lms::*;
use serde::{Deserialize, Serialize};
type S = String;
type Vls = VerifiedLmsSignature;
macro_rules! sfields {
    ($($f:ident),+) => {
        #[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
        #[serde(deny_unknown_fields)]
        pub struct UntrustedLmsDossierApproval { $(pub $f: S,)+ }
    };
}
sfields!(
    schema,
    dossier_blake3,
    spec_id,
    contract_id,
    abi_id,
    approved_by,
    approved_at_utc,
    signature_kind,
    lms_signature_hex
);
#[doc = "```compile_fail,E0451\nuse noble_pcc::pqc_lms::VerifiedLmsSignature; fn forge() -> VerifiedLmsSignature { VerifiedLmsSignature { algorithm: String::new(), lms_type: 0, lmots_type: 0, leaf_index_q: 0, tree_i_hex: String::new(), root_hex: String::new(), pubkey_blake3: String::new(), message_blake3: String::new(), signature_blake3: String::new() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsSignature {
    algorithm: S,
    lms_type: u32,
    lmots_type: u32,
    leaf_index_q: u32,
    tree_i_hex: S,
    root_hex: String,
    pubkey_blake3: String,
    message_blake3: S,
    signature_blake3: String,
}
impl Vls {
    fn from_core(v: &c::VerifiedLmsSignature) -> Self {
        Self {
            algorithm: v.algorithm().into(),
            lms_type: v.lms_type(),
            lmots_type: v.lmots_type(),
            leaf_index_q: v.leaf_index_q(),
            tree_i_hex: v.tree_i_hex().into(),
            root_hex: v.root_hex().into(),
            pubkey_blake3: v.pubkey_blake3().into(),
            message_blake3: v.message_blake3().into(),
            signature_blake3: v.signature_blake3().into(),
        }
    }
    getters!(
        str algorithm: &str; copy lms_type: u32; copy lmots_type: u32; copy leaf_index_q: u32;
        str tree_i_hex: &str; str root_hex: &str; str pubkey_blake3: &str;
        str message_blake3: &str; str signature_blake3: &str;
    );
}
pub fn verify_lms_signature(
    pk: &LmsPublicKey,
    s: &LmsSignature,
    m: &[u8],
) -> Result<Vls, LmsError> {
    c::verify_lms_signature(pk, s, m).map(|v| Vls::from_core(&v))
}
fn ser_th<Se: serde::Serializer>(h: &LmsTreeHeight, s: Se) -> Result<Se::Ok, Se::Error> {
    s.serialize_str(if matches!(h, LmsTreeHeight::H5) {
        "H5"
    } else {
        "H10"
    })
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::pqc_lms::{LmsTreeHeight, VerifiedHssAudit, VerifiedLmsSignature}; fn forge(level0_verification: VerifiedLmsSignature, level1_verification: VerifiedLmsSignature) -> VerifiedHssAudit { VerifiedHssAudit { algorithm: String::new(), levels: 2, tree_height: LmsTreeHeight::H5, level0_leaf_q: 0, level1_leaf_q: 0, root_pubkey_blake3: String::new(), child_pubkey_blake3: String::new(), message_blake3: String::new(), signature_blake3: String::new(), level0_verification, level1_verification } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedHssAudit {
    algorithm: S,
    levels: u32,
    #[serde(serialize_with = "ser_th")]
    tree_height: LmsTreeHeight,
    level0_leaf_q: u32,
    level1_leaf_q: u32,
    root_pubkey_blake3: String,
    child_pubkey_blake3: S,
    message_blake3: S,
    signature_blake3: S,
    level0_verification: VerifiedLmsSignature,
    level1_verification: VerifiedLmsSignature,
}
impl VerifiedHssAudit {
    getters!(
        str algorithm: &str; copy levels: u32; copy tree_height: LmsTreeHeight;
        copy level0_leaf_q: u32; copy level1_leaf_q: u32; str root_pubkey_blake3: &str;
        str child_pubkey_blake3: &str; str message_blake3: &str; str signature_blake3: &str;
        cref level0_verification: Vls; cref level1_verification: Vls;
    );
}
pub fn verify_hss_signature(
    pk: &HssPublicKey,
    m: &[u8],
    s: &HssSignature,
) -> Result<VerifiedHssAudit, PqcLmsError> {
    let a = c::verify_hss_signature(pk, m, s)?;
    Ok(VerifiedHssAudit {
        algorithm: a.algorithm().into(),
        levels: a.levels(),
        tree_height: a.tree_height(),
        level0_leaf_q: a.level0_leaf_q(),
        level1_leaf_q: a.level1_leaf_q(),
        root_pubkey_blake3: a.root_pubkey_blake3().into(),
        child_pubkey_blake3: a.child_pubkey_blake3().into(),
        message_blake3: a.message_blake3().into(),
        signature_blake3: a.signature_blake3().into(),
        level0_verification: Vls::from_core(a.level0_verification()),
        level1_verification: Vls::from_core(a.level1_verification()),
    })
}
