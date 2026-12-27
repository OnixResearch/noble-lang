use crate::strict_json::{DecodeObj, DecodeObjError};
use alloc::{borrow::ToOwned, string::String};
use noble_verify_core::ports::JsonWriter;
use noble_verify_core::pqc_lms as c;
pub use noble_verify_core::pqc_lms::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedLmsDossierApproval {
    pub schema: String,
    pub dossier_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub approved_by: String,
    pub approved_at_utc: String,
    pub signature_kind: String,
    pub lms_signature_hex: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl UntrustedLmsDossierApproval {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 9] = [
            "schema",
            "dossier_blake3",
            "spec_id",
            "contract_id",
            "abi_id",
            "approved_by",
            "approved_at_utc",
            "signature_kind",
            "lms_signature_hex",
        ];
        obj.check_keys(&allowed)?;
        Ok(Self {
            schema: obj.string("schema")?,
            dossier_blake3: obj.string("dossier_blake3")?,
            spec_id: obj.string("spec_id")?,
            contract_id: obj.string("contract_id")?,
            abi_id: obj.string("abi_id")?,
            approved_by: obj.string("approved_by")?,
            approved_at_utc: obj.string("approved_at_utc")?,
            signature_kind: obj.string("signature_kind")?,
            lms_signature_hex: obj.string("lms_signature_hex")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("schema", self.schema.as_str());
        w.field_str("dossier_blake3", self.dossier_blake3.as_str());
        w.field_str("spec_id", self.spec_id.as_str());
        w.field_str("contract_id", self.contract_id.as_str());
        w.field_str("abi_id", self.abi_id.as_str());
        w.field_str("approved_by", self.approved_by.as_str());
        w.field_str("approved_at_utc", self.approved_at_utc.as_str());
        w.field_str("signature_kind", self.signature_kind.as_str());
        w.field_str("lms_signature_hex", self.lms_signature_hex.as_str());
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        self.write_json(&mut w);
        w.finish()
    }
}

#[doc = "```compile_fail,E0451\nuse noble_pcc::pqc_lms::VerifiedLmsSignature; fn forge() -> VerifiedLmsSignature { VerifiedLmsSignature { algorithm: String::new(), lms_type: 0, lmots_type: 0, leaf_index_q: 0, tree_i_hex: String::new(), root_hex: String::new(), pubkey_blake3: String::new(), message_blake3: String::new(), signature_blake3: String::new() } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLmsSignature {
    algorithm: String,
    lms_type: u32,
    lmots_type: u32,
    leaf_index_q: u32,
    tree_i_hex: String,
    root_hex: String,
    pubkey_blake3: String,
    message_blake3: String,
    signature_blake3: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLmsSignature {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_core(v: &c::VerifiedLmsSignature) -> Self {
        Self {
            algorithm: v.algorithm().to_owned(),
            lms_type: v.lms_type(),
            lmots_type: v.lmots_type(),
            leaf_index_q: v.leaf_index_q(),
            tree_i_hex: v.tree_i_hex().to_owned(),
            root_hex: v.root_hex().to_owned(),
            pubkey_blake3: v.pubkey_blake3().to_owned(),
            message_blake3: v.message_blake3().to_owned(),
            signature_blake3: v.signature_blake3().to_owned(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn algorithm(&self) -> &str {
        self.algorithm.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lms_type(&self) -> u32 {
        self.lms_type
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn lmots_type(&self) -> u32 {
        self.lmots_type
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn leaf_index_q(&self) -> u32 {
        self.leaf_index_q
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn tree_i_hex(&self) -> &str {
        self.tree_i_hex.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn root_hex(&self) -> &str {
        self.root_hex.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pubkey_blake3(&self) -> &str {
        self.pubkey_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn message_blake3(&self) -> &str {
        self.message_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn signature_blake3(&self) -> &str {
        self.signature_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("algorithm", self.algorithm.as_str());
        w.field_u64("lms_type", self.lms_type as u64);
        w.field_u64("lmots_type", self.lmots_type as u64);
        w.field_u64("leaf_index_q", self.leaf_index_q as u64);
        w.field_str("tree_i_hex", self.tree_i_hex.as_str());
        w.field_str("root_hex", self.root_hex.as_str());
        w.field_str("pubkey_blake3", self.pubkey_blake3.as_str());
        w.field_str("message_blake3", self.message_blake3.as_str());
        w.field_str("signature_blake3", self.signature_blake3.as_str());
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        w.field_str("algorithm", self.algorithm.as_str());
        w.field_u64("lms_type", self.lms_type as u64);
        w.field_u64("lmots_type", self.lmots_type as u64);
        w.field_u64("leaf_index_q", self.leaf_index_q as u64);
        w.field_str("tree_i_hex", self.tree_i_hex.as_str());
        w.field_str("root_hex", self.root_hex.as_str());
        w.field_str("pubkey_blake3", self.pubkey_blake3.as_str());
        w.field_str("message_blake3", self.message_blake3.as_str());
        w.field_str("signature_blake3", self.signature_blake3.as_str());
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        self.write_json(&mut w);
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_lms_signature(
    pk: &LmsPublicKey,
    s: &LmsSignature,
    m: &[u8],
) -> Result<VerifiedLmsSignature, LmsError> {
    let v = c::verify_lms_signature(pk, s, m)?;
    Ok(VerifiedLmsSignature::from_core(&v))
}

#[doc = "```compile_fail,E0451\nuse noble_pcc::pqc_lms::{LmsTreeHeight, VerifiedHssAudit, VerifiedLmsSignature}; fn forge(level0_verification: VerifiedLmsSignature, level1_verification: VerifiedLmsSignature) -> VerifiedHssAudit { VerifiedHssAudit { algorithm: String::new(), levels: 2, tree_height: LmsTreeHeight::H5, level0_leaf_q: 0, level1_leaf_q: 0, root_pubkey_blake3: String::new(), child_pubkey_blake3: String::new(), message_blake3: String::new(), signature_blake3: String::new(), level0_verification, level1_verification } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedHssAudit {
    algorithm: String,
    levels: u32,
    tree_height: LmsTreeHeight,
    level0_leaf_q: u32,
    level1_leaf_q: u32,
    root_pubkey_blake3: String,
    child_pubkey_blake3: String,
    message_blake3: String,
    signature_blake3: String,
    level0_verification: VerifiedLmsSignature,
    level1_verification: VerifiedLmsSignature,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedHssAudit {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn algorithm(&self) -> &str {
        self.algorithm.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn levels(&self) -> u32 {
        self.levels
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tree_height(&self) -> LmsTreeHeight {
        self.tree_height
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn level0_leaf_q(&self) -> u32 {
        self.level0_leaf_q
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn level1_leaf_q(&self) -> u32 {
        self.level1_leaf_q
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn root_pubkey_blake3(&self) -> &str {
        self.root_pubkey_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn child_pubkey_blake3(&self) -> &str {
        self.child_pubkey_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn message_blake3(&self) -> &str {
        self.message_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn signature_blake3(&self) -> &str {
        self.signature_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn level0_verification(&self) -> &VerifiedLmsSignature {
        &self.level0_verification
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn level1_verification(&self) -> &VerifiedLmsSignature {
        &self.level1_verification
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("algorithm", self.algorithm.as_str());
        w.field_u64("levels", self.levels as u64);
        w.field_str(
            "tree_height",
            match self.tree_height {
                LmsTreeHeight::H5 => "H5",
                LmsTreeHeight::H10 => "H10",
            },
        );
        w.field_u64("level0_leaf_q", self.level0_leaf_q as u64);
        w.field_u64("level1_leaf_q", self.level1_leaf_q as u64);
        w.field_str("root_pubkey_blake3", self.root_pubkey_blake3.as_str());
        w.field_str("child_pubkey_blake3", self.child_pubkey_blake3.as_str());
        w.field_str("message_blake3", self.message_blake3.as_str());
        w.field_str("signature_blake3", self.signature_blake3.as_str());
        self.level0_verification
            .write_json_field("level0_verification", w);
        self.level1_verification
            .write_json_field("level1_verification", w);
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        self.write_json(&mut w);
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_hss_signature(
    pk: &HssPublicKey,
    m: &[u8],
    s: &HssSignature,
) -> Result<VerifiedHssAudit, PqcLmsError> {
    let a = c::verify_hss_signature(pk, m, s)?;
    Ok(VerifiedHssAudit {
        algorithm: a.algorithm().to_owned(),
        levels: a.levels(),
        tree_height: a.tree_height(),
        level0_leaf_q: a.level0_leaf_q(),
        level1_leaf_q: a.level1_leaf_q(),
        root_pubkey_blake3: a.root_pubkey_blake3().to_owned(),
        child_pubkey_blake3: a.child_pubkey_blake3().to_owned(),
        message_blake3: a.message_blake3().to_owned(),
        signature_blake3: a.signature_blake3().to_owned(),
        level0_verification: VerifiedLmsSignature::from_core(a.level0_verification()),
        level1_verification: VerifiedLmsSignature::from_core(a.level1_verification()),
    })
}
