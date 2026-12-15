#![forbid(unsafe_code)]
//! Zero-TCB-dependency `serde` adapters for `noble_verify_core::pqc_lms` types used by
//! `noble-human-signer`.
//!
//! - `height`: bit-exact `"H5"` / `"H10"` serde codec for [`LmsTreeHeight`].
//! - `verified_lms` / `verified_lms_opt` / `verified_hss` / `verified_hss_opt`:
//!   **`Serialize` ONLY** — ZERO `Deserialize` on verified signature / audit witnesses.

use noble_verify_core::pqc_lms::{LmsTreeHeight, VerifiedHssAudit, VerifiedLmsSignature};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

pub mod height {
    use super::*;

    #[derive(Clone, Copy, Serialize, Deserialize)]
    enum HeightWire {
        H5,
        H10,
    }

    pub fn serialize<S: Serializer>(val: &LmsTreeHeight, ser: S) -> Result<S::Ok, S::Error> {
        let wire = match val {
            LmsTreeHeight::H5 => HeightWire::H5,
            LmsTreeHeight::H10 => HeightWire::H10,
        };
        wire.serialize(ser)
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(de: D) -> Result<LmsTreeHeight, D::Error> {
        let wire = HeightWire::deserialize(de)?;
        Ok(match wire {
            HeightWire::H5 => LmsTreeHeight::H5,
            HeightWire::H10 => LmsTreeHeight::H10,
        })
    }
}

#[derive(Serialize)]
struct VerifiedLmsOut<'a> {
    algorithm: &'a str,
    lms_type: u32,
    lmots_type: u32,
    leaf_index_q: u32,
    tree_i_hex: &'a str,
    root_hex: &'a str,
    pubkey_blake3: &'a str,
    message_blake3: &'a str,
    signature_blake3: &'a str,
}

impl<'a> VerifiedLmsOut<'a> {
    fn from_verified(v: &'a VerifiedLmsSignature) -> Self {
        Self {
            algorithm: v.algorithm(),
            lms_type: v.lms_type(),
            lmots_type: v.lmots_type(),
            leaf_index_q: v.leaf_index_q(),
            tree_i_hex: v.tree_i_hex(),
            root_hex: v.root_hex(),
            pubkey_blake3: v.pubkey_blake3(),
            message_blake3: v.message_blake3(),
            signature_blake3: v.signature_blake3(),
        }
    }
}

#[derive(Serialize)]
struct VerifiedHssOut<'a> {
    algorithm: &'a str,
    levels: u32,
    #[serde(with = "height")]
    tree_height: LmsTreeHeight,
    level0_leaf_q: u32,
    level1_leaf_q: u32,
    root_pubkey_blake3: &'a str,
    child_pubkey_blake3: &'a str,
    message_blake3: &'a str,
    signature_blake3: &'a str,
    level0_verification: VerifiedLmsOut<'a>,
    level1_verification: VerifiedLmsOut<'a>,
}

impl<'a> VerifiedHssOut<'a> {
    fn from_verified(v: &'a VerifiedHssAudit) -> Self {
        Self {
            algorithm: v.algorithm(),
            levels: v.levels(),
            tree_height: v.tree_height(),
            level0_leaf_q: v.level0_leaf_q(),
            level1_leaf_q: v.level1_leaf_q(),
            root_pubkey_blake3: v.root_pubkey_blake3(),
            child_pubkey_blake3: v.child_pubkey_blake3(),
            message_blake3: v.message_blake3(),
            signature_blake3: v.signature_blake3(),
            level0_verification: VerifiedLmsOut::from_verified(v.level0_verification()),
            level1_verification: VerifiedLmsOut::from_verified(v.level1_verification()),
        }
    }
}

pub mod verified_lms {
    use super::*;

    pub fn serialize<S: Serializer>(
        val: &VerifiedLmsSignature,
        ser: S,
    ) -> Result<S::Ok, S::Error> {
        VerifiedLmsOut::from_verified(val).serialize(ser)
    }
}

pub mod verified_lms_opt {
    use super::*;

    pub fn serialize<S: Serializer>(
        val: &Option<VerifiedLmsSignature>,
        ser: S,
    ) -> Result<S::Ok, S::Error> {
        val.as_ref().map(VerifiedLmsOut::from_verified).serialize(ser)
    }
}

pub mod verified_hss {
    use super::*;

    pub fn serialize<S: Serializer>(val: &VerifiedHssAudit, ser: S) -> Result<S::Ok, S::Error> {
        VerifiedHssOut::from_verified(val).serialize(ser)
    }
}

pub mod verified_hss_opt {
    use super::*;

    pub fn serialize<S: Serializer>(
        val: &Option<VerifiedHssAudit>,
        ser: S,
    ) -> Result<S::Ok, S::Error> {
        val.as_ref().map(VerifiedHssOut::from_verified).serialize(ser)
    }
}
