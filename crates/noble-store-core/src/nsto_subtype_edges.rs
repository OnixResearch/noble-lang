#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Content-Addressed Refinement Subtyping Certificate Edges
//! (`refine_type_id_A <: refine_type_id_B`) and Zero-Reproof Callee Upgrade Certificates
//! (`C -> C'`) for `.nsto` artifacts and `noble-iroh-store`.
//!
//! Security & TCB Invariants:
//! - Strictly `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//!   ZERO `..` struct wildcards, ZERO `Deserialize` on verified certificate types.
//! - Every [`VerifiedNstoSubtypeEdge`] is minted SOLELY by calling
//!   [`noble_verify_core::vcgen_refine_pipeline::refinements::check_refinement_subtype`].
//! - Every [`VerifiedNstoUpgradeCert`] is minted SOLELY by calling
//!   [`noble_verify_core::vcgen_refine_pipeline::refinements::check_refinement_subtyping_variance`]
//!   (proving contravariant inputs `in_C <: in_C'`, covariant output `out_C' <: out_C`,
//!   and monotone resource bounds `stack' <= stack`, `insn' <= insn`).
//! - Untrusted wire / disk records are NEVER trusted by digest alone: decoding re-parses
//!   every refinement type, re-runs semantic entailment / variance checking, and verifies
//!   exact constant-time digest equality, failing closed with
//!   [`E_NSTO_SUBTYPE_VARIANCE_VIOLATION`] on any weakened variance or tamper.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use noble_verify_core::pqc_lms::ct_root_eq;
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    canonicalize_refinement_type, check_refinement_subtype, check_refinement_subtyping_variance,
    CanonFieldBase, CanonRefineExpr, CanonRefinePred, CanonicalRefinedType, RefinePrimType,
    RefineTypeId, RefinementCalleeContract, RefinementSubtypeEdge, RefinementUpgradeCertificate,
    E_NSTO_SUBTYPE_VARIANCE_VIOLATION, MAX_REFINE_PARAMS,
};
use serde::{Deserialize, Serialize};

use crate::core::{encode_hex_lower, reject_duplicate_json_keys, Blake3Hex32};

/// Schema identifier for content-addressed refinement subtyping edge wire records.
pub const NSTO_SUBTYPE_EDGE_WIRE_SCHEMA: &str = "noble-nsto-subtype-edge/v1";

/// Schema identifier for content-addressed zero-reproof callee upgrade certificate records.
pub const NSTO_UPGRADE_CERT_WIRE_SCHEMA: &str = "noble-nsto-upgrade-cert/v1";

/// Hard capacity cap on verified subtyping edges in [`NstoSubtypeEdgeCatalog`].
pub const MAX_NSTO_SUBTYPE_EDGES: usize = 4096;

/// Hard capacity cap on verified upgrade certificates in [`NstoSubtypeEdgeCatalog`].
pub const MAX_NSTO_UPGRADE_CERTS: usize = 4096;

/// Hard wire size cap on a single serialized edge or upgrade certificate JSON record (64 KiB).
pub const MAX_NSTO_SUBTYPE_WIRE_BYTES: usize = 64 * 1024;

/// Denial code for malformed or unsupported refinement subtyping edge wire payloads.
pub const E_NSTO_SUBTYPE_WIRE_INVALID: &str = "E_NSTO_SUBTYPE_WIRE_INVALID";

/// Denial code for digest mismatch between wire claim and consumer-recomputed BLAKE3 digest.
pub const E_NSTO_SUBTYPE_DIGEST_MISMATCH: &str = "E_NSTO_SUBTYPE_DIGEST_MISMATCH";

/// Denial code for bounded catalog capacity exhaustion.
pub const E_NSTO_SUBTYPE_CATALOG_FULL: &str = "E_NSTO_SUBTYPE_CATALOG_FULL";

/// Denial code for missing required subtyping edge or upgrade certificate.
pub const E_NSTO_SUBTYPE_EDGE_NOT_FOUND: &str = "E_NSTO_SUBTYPE_EDGE_NOT_FOUND";

/// Closed machine-readable error kind for `.nsto` refinement subtyping edge verification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NstoSubtypeErrorKind {
    VarianceViolation,
    WireInvalid,
    DigestMismatch,
    CatalogFull,
    EdgeNotFound,
}

impl NstoSubtypeErrorKind {
    pub const fn code(self) -> &'static str {
        match self {
            Self::VarianceViolation => E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
            Self::WireInvalid => E_NSTO_SUBTYPE_WIRE_INVALID,
            Self::DigestMismatch => E_NSTO_SUBTYPE_DIGEST_MISMATCH,
            Self::CatalogFull => E_NSTO_SUBTYPE_CATALOG_FULL,
            Self::EdgeNotFound => E_NSTO_SUBTYPE_EDGE_NOT_FOUND,
        }
    }
}

/// Fail-closed structured error returned by `.nsto` refinement subtyping verification and storage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NstoSubtypeError {
    pub kind: NstoSubtypeErrorKind,
    pub code: &'static str,
    pub message: String,
}

impl NstoSubtypeError {
    pub fn new(kind: NstoSubtypeErrorKind, message: impl Into<String>) -> Self {
        Self {
            kind,
            code: kind.code(),
            message: message.into(),
        }
    }
}

impl fmt::Display for NstoSubtypeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for NstoSubtypeError {}

/// Render a canonical [`CanonRefineExpr`] using explicit `self` for `DeBruijn(0)` so it
/// round-trips bit-identically through [`canonicalize_refinement_type`].
pub fn render_canon_expr_as_self(expr: &CanonRefineExpr) -> Result<String, NstoSubtypeError> {
    match expr {
        CanonRefineExpr::DeBruijn(0) => Ok("self".to_string()),
        CanonRefineExpr::DeBruijn(k) => Err(NstoSubtypeError::new(
            NstoSubtypeErrorKind::WireInvalid,
            format!("cannot serialize non-zero DeBruijn index #{k} in standalone subtype edge"),
        )),
        CanonRefineExpr::Imm(v) => Ok(format!("{v}")),
        CanonRefineExpr::Var(name) => Ok(name.clone()),
        CanonRefineExpr::FieldRef { base, field } => match base {
            CanonFieldBase::DeBruijn(0) => Ok(format!("self.{field}")),
            CanonFieldBase::DeBruijn(k) => Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("cannot serialize non-zero DeBruijn field base #{k}.{field}"),
            )),
            CanonFieldBase::Var(v) => Ok(format!("{v}.{field}")),
        },
        CanonRefineExpr::BinOp { op, lhs, rhs } => {
            let l = render_canon_expr_as_self(lhs)?;
            let r = render_canon_expr_as_self(rhs)?;
            Ok(format!("({l} {} {r})", op.as_str()))
        }
        CanonRefineExpr::BitNot(inner) => {
            let i = render_canon_expr_as_self(inner)?;
            Ok(format!("(~{i})"))
        }
    }
}

/// Render a canonical [`CanonRefinePred`] using `self` for `DeBruijn(0)` so it round-trips
/// bit-identically through [`canonicalize_refinement_type`].
pub fn render_canon_pred_as_self(pred: &CanonRefinePred) -> Result<String, NstoSubtypeError> {
    match pred {
        CanonRefinePred::BoolLit(true) => Ok("true".to_string()),
        CanonRefinePred::BoolLit(false) => Ok("false".to_string()),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            let l = render_canon_expr_as_self(lhs)?;
            let r = render_canon_expr_as_self(rhs)?;
            Ok(format!("({l} {} {r})", op.as_str()))
        }
        CanonRefinePred::Not(inner) => {
            let i = render_canon_pred_as_self(inner)?;
            Ok(format!("(!{i})"))
        }
        CanonRefinePred::And(items) => {
            if items.is_empty() {
                return Ok("true".to_string());
            }
            let mut parts = Vec::with_capacity(items.len());
            for item in items {
                parts.push(render_canon_pred_as_self(item)?);
            }
            Ok(format!("({})", parts.join(" && ")))
        }
        CanonRefinePred::Or(items) => {
            if items.is_empty() {
                return Ok("false".to_string());
            }
            let mut parts = Vec::with_capacity(items.len());
            for item in items {
                parts.push(render_canon_pred_as_self(item)?);
            }
            Ok(format!("({})", parts.join(" || ")))
        }
    }
}

/// Convenience helper to parse and canonicalize a standalone refinement type `prim where pred`
/// with `self` as its sole binder.
pub fn parse_canonical_refined_type(
    prim: RefinePrimType,
    pred_source: &str,
) -> Result<CanonicalRefinedType, NstoSubtypeError> {
    let empty_free = BTreeSet::new();
    canonicalize_refinement_type(prim, pred_source, Some("self"), &empty_free).map_err(|e| {
        NstoSubtypeError::new(
            NstoSubtypeErrorKind::WireInvalid,
            format!("canonicalize refinement type `{}` where `{pred_source}`: {e}", prim.as_str()),
        )
    })
}

/// Untrusted wire DTO for a single canonical refinement type (`base_prim` + `pred_expr` + `refine_type_id`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedRefinedTypeWire {
    pub base_prim: String,
    pub pred_expr: String,
    pub refine_type_id: String,
}

impl UntrustedRefinedTypeWire {
    fn from_canonical(ty: &CanonicalRefinedType) -> Result<Self, NstoSubtypeError> {
        let pred_expr = render_canon_pred_as_self(ty.canon_pred())?;
        Ok(Self {
            base_prim: ty.base_prim().as_str().to_string(),
            pred_expr,
            refine_type_id: ty.refine_type_id().to_hex(),
        })
    }

    /// Re-parse, re-canonicalize, and verify exact `refine_type_id` equality fail-closed.
    pub fn verify_and_parse(&self) -> Result<CanonicalRefinedType, NstoSubtypeError> {
        let UntrustedRefinedTypeWire {
            base_prim,
            pred_expr,
            refine_type_id,
        } = self;
        let prim = RefinePrimType::parse(base_prim).ok_or_else(|| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("unknown refinement base primitive `{base_prim}`"),
            )
        })?;
        let declared_id = Blake3Hex32::parse_hex(refine_type_id).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("invalid refine_type_id hex: {e}"),
            )
        })?;
        let canon = parse_canonical_refined_type(prim, pred_expr)?;
        if !ct_root_eq(canon.refine_type_id().as_bytes(), declared_id.as_bytes()) {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::DigestMismatch,
                format!(
                    "refine_type_id mismatch: declared {} != recomputed {}",
                    declared_id.to_hex(),
                    canon.refine_type_id().to_hex()
                ),
            ));
        }
        Ok(canon)
    }
}

/// Untrusted wire DTO for a content-addressed refinement subtyping edge (`sub <: sup`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedNstoSubtypeEdgeWire {
    pub schema: String,
    pub sub_type: UntrustedRefinedTypeWire,
    pub sup_type: UntrustedRefinedTypeWire,
    pub edge_digest_blake3: String,
}

/// Untrusted wire DTO for a callee contract (`param_types -> return_type`, resource bounds).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedCalleeContractWire {
    pub param_types: Vec<UntrustedRefinedTypeWire>,
    pub return_type: UntrustedRefinedTypeWire,
    pub max_stack_bytes: u64,
    pub max_insn_bound: u64,
    pub contract_id: String,
}

impl UntrustedCalleeContractWire {
    fn from_contract(contract: &RefinementCalleeContract) -> Result<Self, NstoSubtypeError> {
        let RefinementCalleeContract {
            param_types,
            return_type,
            max_stack_bytes,
            max_insn_bound,
        } = contract;
        let mut wire_params = Vec::with_capacity(param_types.len());
        for pt in param_types {
            wire_params.push(UntrustedRefinedTypeWire::from_canonical(pt)?);
        }
        let wire_ret = UntrustedRefinedTypeWire::from_canonical(return_type)?;
        let contract_id = contract.canonical_contract_id().map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("compute canonical_contract_id: {e}"),
            )
        })?;
        Ok(Self {
            param_types: wire_params,
            return_type: wire_ret,
            max_stack_bytes: *max_stack_bytes,
            max_insn_bound: *max_insn_bound,
            contract_id: encode_hex_lower(&contract_id),
        })
    }

    pub fn verify_and_parse(&self) -> Result<RefinementCalleeContract, NstoSubtypeError> {
        let UntrustedCalleeContractWire {
            param_types,
            return_type,
            max_stack_bytes,
            max_insn_bound,
            contract_id,
        } = self;
        if param_types.len() > MAX_REFINE_PARAMS {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!(
                    "callee param count {} exceeds MAX_REFINE_PARAMS ({MAX_REFINE_PARAMS})",
                    param_types.len()
                ),
            ));
        }
        let declared_cid = Blake3Hex32::parse_hex(contract_id).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("invalid contract_id hex: {e}"),
            )
        })?;
        let mut parsed_params = Vec::with_capacity(param_types.len());
        for pt in param_types {
            parsed_params.push(pt.verify_and_parse()?);
        }
        let parsed_ret = return_type.verify_and_parse()?;
        let contract = RefinementCalleeContract {
            param_types: parsed_params,
            return_type: parsed_ret,
            max_stack_bytes: *max_stack_bytes,
            max_insn_bound: *max_insn_bound,
        };
        let actual_cid = contract.canonical_contract_id().map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("recompute canonical_contract_id: {e}"),
            )
        })?;
        if !ct_root_eq(&actual_cid, declared_cid.as_bytes()) {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::DigestMismatch,
                format!(
                    "callee contract_id mismatch: declared {} != recomputed {}",
                    declared_cid.to_hex(),
                    encode_hex_lower(&actual_cid)
                ),
            ));
        }
        Ok(contract)
    }
}

/// Untrusted wire DTO for a zero-reproof callee upgrade certificate (`C -> C'`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedNstoUpgradeCertWire {
    pub schema: String,
    pub old_callee: UntrustedCalleeContractWire,
    pub new_callee: UntrustedCalleeContractWire,
    pub input_edge_digests: Vec<String>,
    pub output_edge_digest: String,
    pub certificate_blake3: String,
}

/// Sealed verified content-addressed refinement subtyping edge (`sub_type <: sup_type`).
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
/// Minted SOLELY by [`VerifiedNstoSubtypeEdge::prove`] or
/// [`VerifiedNstoSubtypeEdge::decode_and_verify_json`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNstoSubtypeEdge {
    sub_type: CanonicalRefinedType,
    sup_type: CanonicalRefinedType,
    core_edge: RefinementSubtypeEdge,
}

impl VerifiedNstoSubtypeEdge {
    /// Prove `sub <: sup` via [`check_refinement_subtype`] and mint a sealed edge.
    pub fn prove(
        sub: &CanonicalRefinedType,
        sup: &CanonicalRefinedType,
    ) -> Result<Self, NstoSubtypeError> {
        let core_edge = check_refinement_subtype(sub, sup).map_err(|e| {
            NstoSubtypeError::new(NstoSubtypeErrorKind::VarianceViolation, e.message)
        })?;
        Ok(Self {
            sub_type: sub.clone(),
            sup_type: sup.clone(),
            core_edge,
        })
    }

    pub fn sub_type(&self) -> &CanonicalRefinedType {
        &self.sub_type
    }

    pub fn sup_type(&self) -> &CanonicalRefinedType {
        &self.sup_type
    }

    pub const fn core_edge(&self) -> RefinementSubtypeEdge {
        self.core_edge
    }

    pub const fn sub_type_id(&self) -> RefineTypeId {
        self.core_edge.sub_type_id()
    }

    pub const fn sup_type_id(&self) -> RefineTypeId {
        self.core_edge.sup_type_id()
    }

    pub const fn edge_digest_blake3(&self) -> [u8; 32] {
        self.core_edge.edge_digest_blake3()
    }

    pub fn edge_digest_hex(&self) -> String {
        encode_hex_lower(&self.core_edge.edge_digest_blake3())
    }

    /// Encode this verified edge into canonical JSON wire bytes.
    pub fn encode_wire_json(&self) -> Result<Vec<u8>, NstoSubtypeError> {
        let Self {
            sub_type,
            sup_type,
            core_edge,
        } = self;
        let wire = UntrustedNstoSubtypeEdgeWire {
            schema: NSTO_SUBTYPE_EDGE_WIRE_SCHEMA.to_string(),
            sub_type: UntrustedRefinedTypeWire::from_canonical(sub_type)?,
            sup_type: UntrustedRefinedTypeWire::from_canonical(sup_type)?,
            edge_digest_blake3: encode_hex_lower(&core_edge.edge_digest_blake3()),
        };
        let bytes = serde_json::to_vec(&wire).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("serialize subtype edge wire JSON: {e}"),
            )
        })?;
        if bytes.len() > MAX_NSTO_SUBTYPE_WIRE_BYTES {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!(
                    "serialized subtype edge size {} exceeds cap {MAX_NSTO_SUBTYPE_WIRE_BYTES}",
                    bytes.len()
                ),
            ));
        }
        Ok(bytes)
    }

    /// Decode untrusted JSON wire bytes, reject duplicate JSON keys / unknown fields,
    /// re-canonicalize both types, re-run [`check_refinement_subtype`], and verify exact
    /// constant-time digest equality.
    pub fn decode_and_verify_json(raw: &[u8]) -> Result<Self, NstoSubtypeError> {
        if raw.len() > MAX_NSTO_SUBTYPE_WIRE_BYTES {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!(
                    "subtype edge wire payload {} exceeds cap {MAX_NSTO_SUBTYPE_WIRE_BYTES}",
                    raw.len()
                ),
            ));
        }
        reject_duplicate_json_keys(raw).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("duplicate JSON key in subtype edge wire: {e}"),
            )
        })?;
        let wire: UntrustedNstoSubtypeEdgeWire = serde_json::from_slice(raw).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("parse subtype edge wire JSON: {e}"),
            )
        })?;
        let UntrustedNstoSubtypeEdgeWire {
            schema,
            sub_type,
            sup_type,
            edge_digest_blake3,
        } = wire;
        if schema != NSTO_SUBTYPE_EDGE_WIRE_SCHEMA {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("unexpected subtype edge schema `{schema}`"),
            ));
        }
        let declared_digest = Blake3Hex32::parse_hex(&edge_digest_blake3).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("invalid edge_digest_blake3 hex: {e}"),
            )
        })?;
        let parsed_sub = sub_type.verify_and_parse()?;
        let parsed_sup = sup_type.verify_and_parse()?;
        let verified = Self::prove(&parsed_sub, &parsed_sup)?;
        if !ct_root_eq(&verified.edge_digest_blake3(), declared_digest.as_bytes()) {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::DigestMismatch,
                format!(
                    "subtype edge_digest_blake3 mismatch: declared {} != recomputed {}",
                    declared_digest.to_hex(),
                    verified.edge_digest_hex()
                ),
            ));
        }
        Ok(verified)
    }
}

/// Sealed verified zero-reproof live callee upgrade certificate (`old_callee -> new_callee`)
/// backed directly by [`check_refinement_subtyping_variance`].
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNstoUpgradeCert {
    old_callee: RefinementCalleeContract,
    new_callee: RefinementCalleeContract,
    core_cert: RefinementUpgradeCertificate,
}

impl VerifiedNstoUpgradeCert {
    /// Prove zero-reproof upgrade admissibility via [`check_refinement_subtyping_variance`].
    ///
    /// Rejects any weakened input (contravariant violation), weakened output (covariant
    /// violation), arity mismatch, or loosened `max_stack_bytes` / `max_insn_bound` fail-closed
    /// with [`E_NSTO_SUBTYPE_VARIANCE_VIOLATION`].
    pub fn prove(
        old_callee: &RefinementCalleeContract,
        new_callee: &RefinementCalleeContract,
    ) -> Result<Self, NstoSubtypeError> {
        let core_cert = check_refinement_subtyping_variance(old_callee, new_callee).map_err(
            |e| NstoSubtypeError::new(NstoSubtypeErrorKind::VarianceViolation, e.message),
        )?;
        Ok(Self {
            old_callee: old_callee.clone(),
            new_callee: new_callee.clone(),
            core_cert,
        })
    }

    pub fn old_callee(&self) -> &RefinementCalleeContract {
        &self.old_callee
    }

    pub fn new_callee(&self) -> &RefinementCalleeContract {
        &self.new_callee
    }

    pub fn core_cert(&self) -> &RefinementUpgradeCertificate {
        &self.core_cert
    }

    pub fn input_edges(&self) -> &[RefinementSubtypeEdge] {
        self.core_cert.input_edges()
    }

    pub const fn output_edge(&self) -> RefinementSubtypeEdge {
        self.core_cert.output_edge()
    }

    pub const fn old_contract_id(&self) -> [u8; 32] {
        self.core_cert.old_contract_id()
    }

    pub const fn new_contract_id(&self) -> [u8; 32] {
        self.core_cert.new_contract_id()
    }

    pub const fn certificate_blake3(&self) -> [u8; 32] {
        self.core_cert.certificate_blake3()
    }

    pub fn certificate_hex(&self) -> String {
        encode_hex_lower(&self.core_cert.certificate_blake3())
    }

    /// Extract all individual [`VerifiedNstoSubtypeEdge`]s (contravariant inputs + covariant output)
    /// proven by this upgrade certificate so they can be indexed and replicated individually.
    pub fn verified_edges(&self) -> Result<Vec<VerifiedNstoSubtypeEdge>, NstoSubtypeError> {
        let mut edges = Vec::with_capacity(self.old_callee.param_types.len().saturating_add(1));
        for (old_in, new_in) in self
            .old_callee
            .param_types
            .iter()
            .zip(self.new_callee.param_types.iter())
        {
            edges.push(VerifiedNstoSubtypeEdge::prove(old_in, new_in)?);
        }
        edges.push(VerifiedNstoSubtypeEdge::prove(
            &self.new_callee.return_type,
            &self.old_callee.return_type,
        )?);
        Ok(edges)
    }

    /// Encode this verified upgrade certificate into canonical JSON wire bytes.
    pub fn encode_wire_json(&self) -> Result<Vec<u8>, NstoSubtypeError> {
        let Self {
            old_callee,
            new_callee,
            core_cert,
        } = self;
        let input_edge_digests: Vec<String> = core_cert
            .input_edges()
            .iter()
            .map(|e| encode_hex_lower(&e.edge_digest_blake3()))
            .collect();
        let wire = UntrustedNstoUpgradeCertWire {
            schema: NSTO_UPGRADE_CERT_WIRE_SCHEMA.to_string(),
            old_callee: UntrustedCalleeContractWire::from_contract(old_callee)?,
            new_callee: UntrustedCalleeContractWire::from_contract(new_callee)?,
            input_edge_digests,
            output_edge_digest: encode_hex_lower(&core_cert.output_edge().edge_digest_blake3()),
            certificate_blake3: encode_hex_lower(&core_cert.certificate_blake3()),
        };
        let bytes = serde_json::to_vec(&wire).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("serialize upgrade cert wire JSON: {e}"),
            )
        })?;
        if bytes.len() > MAX_NSTO_SUBTYPE_WIRE_BYTES {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!(
                    "serialized upgrade cert size {} exceeds cap {MAX_NSTO_SUBTYPE_WIRE_BYTES}",
                    bytes.len()
                ),
            ));
        }
        Ok(bytes)
    }

    /// Decode untrusted JSON wire bytes, reject duplicate JSON keys / unknown fields,
    /// re-verify BOTH callee contracts, re-run [`check_refinement_subtyping_variance`],
    /// and verify exact constant-time equality of every input edge, output edge, and
    /// `certificate_blake3`.
    pub fn decode_and_verify_json(raw: &[u8]) -> Result<Self, NstoSubtypeError> {
        if raw.len() > MAX_NSTO_SUBTYPE_WIRE_BYTES {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!(
                    "upgrade cert wire payload {} exceeds cap {MAX_NSTO_SUBTYPE_WIRE_BYTES}",
                    raw.len()
                ),
            ));
        }
        reject_duplicate_json_keys(raw).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("duplicate JSON key in upgrade cert wire: {e}"),
            )
        })?;
        let wire: UntrustedNstoUpgradeCertWire = serde_json::from_slice(raw).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("parse upgrade cert wire JSON: {e}"),
            )
        })?;
        let UntrustedNstoUpgradeCertWire {
            schema,
            old_callee,
            new_callee,
            input_edge_digests,
            output_edge_digest,
            certificate_blake3,
        } = wire;
        if schema != NSTO_UPGRADE_CERT_WIRE_SCHEMA {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("unexpected upgrade cert schema `{schema}`"),
            ));
        }
        let declared_cert = Blake3Hex32::parse_hex(&certificate_blake3).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("invalid certificate_blake3 hex: {e}"),
            )
        })?;
        let declared_out_edge = Blake3Hex32::parse_hex(&output_edge_digest).map_err(|e| {
            NstoSubtypeError::new(
                NstoSubtypeErrorKind::WireInvalid,
                format!("invalid output_edge_digest hex: {e}"),
            )
        })?;
        let mut declared_in_edges = Vec::with_capacity(input_edge_digests.len());
        for hex in &input_edge_digests {
            declared_in_edges.push(Blake3Hex32::parse_hex(hex).map_err(|e| {
                NstoSubtypeError::new(
                    NstoSubtypeErrorKind::WireInvalid,
                    format!("invalid input_edge_digest hex: {e}"),
                )
            })?);
        }

        let parsed_old = old_callee.verify_and_parse()?;
        let parsed_new = new_callee.verify_and_parse()?;
        let verified = Self::prove(&parsed_old, &parsed_new)?;

        if declared_in_edges.len() != verified.input_edges().len() {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::DigestMismatch,
                format!(
                    "input_edge_digests count {} != proven count {}",
                    declared_in_edges.len(),
                    verified.input_edges().len()
                ),
            ));
        }
        for (idx, (decl, actual)) in declared_in_edges
            .iter()
            .zip(verified.input_edges().iter())
            .enumerate()
        {
            if !ct_root_eq(decl.as_bytes(), &actual.edge_digest_blake3()) {
                return Err(NstoSubtypeError::new(
                    NstoSubtypeErrorKind::DigestMismatch,
                    format!("input_edge_digests[{idx}] mismatch"),
                ));
            }
        }
        if !ct_root_eq(
            declared_out_edge.as_bytes(),
            &verified.output_edge().edge_digest_blake3(),
        ) {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::DigestMismatch,
                "output_edge_digest mismatch",
            ));
        }
        if !ct_root_eq(declared_cert.as_bytes(), &verified.certificate_blake3()) {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::DigestMismatch,
                format!(
                    "certificate_blake3 mismatch: declared {} != recomputed {}",
                    declared_cert.to_hex(),
                    verified.certificate_hex()
                ),
            ));
        }
        Ok(verified)
    }
}

/// Bounded `#![no_std]` content-addressed catalog of verified refinement subtyping edges
/// (`refine_type_id_A <: refine_type_id_B`) and zero-reproof callee upgrade certificates.
#[derive(Clone, Debug, Default)]
pub struct NstoSubtypeEdgeCatalog {
    edges_by_digest: BTreeMap<[u8; 32], VerifiedNstoSubtypeEdge>,
    edges_by_pair: BTreeMap<(RefineTypeId, RefineTypeId), [u8; 32]>,
    certs_by_digest: BTreeMap<[u8; 32], VerifiedNstoUpgradeCert>,
    certs_by_pair: BTreeMap<([u8; 32], [u8; 32]), [u8; 32]>,
}

impl NstoSubtypeEdgeCatalog {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn edge_count(&self) -> usize {
        self.edges_by_digest.len()
    }

    pub fn upgrade_cert_count(&self) -> usize {
        self.certs_by_digest.len()
    }

    /// Prove `sub <: sup` and store the resulting content-addressed edge.
    pub fn prove_and_insert_edge(
        &mut self,
        sub: &CanonicalRefinedType,
        sup: &CanonicalRefinedType,
    ) -> Result<VerifiedNstoSubtypeEdge, NstoSubtypeError> {
        let verified = VerifiedNstoSubtypeEdge::prove(sub, sup)?;
        self.insert_verified_edge(verified.clone())?;
        Ok(verified)
    }

    /// Insert an already-verified edge (bounded by [`MAX_NSTO_SUBTYPE_EDGES`]).
    pub fn insert_verified_edge(
        &mut self,
        edge: VerifiedNstoSubtypeEdge,
    ) -> Result<(), NstoSubtypeError> {
        let digest = edge.edge_digest_blake3();
        if self.edges_by_digest.contains_key(&digest) {
            return Ok(());
        }
        if self.edges_by_digest.len() >= MAX_NSTO_SUBTYPE_EDGES {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::CatalogFull,
                format!(
                    "NstoSubtypeEdgeCatalog reached MAX_NSTO_SUBTYPE_EDGES ({MAX_NSTO_SUBTYPE_EDGES})"
                ),
            ));
        }
        let pair = (edge.sub_type_id(), edge.sup_type_id());
        self.edges_by_digest.insert(digest, edge);
        self.edges_by_pair.insert(pair, digest);
        Ok(())
    }

    /// Prove `old_callee -> new_callee` zero-reproof upgrade admissibility and store BOTH
    /// the upgrade certificate and all constituent subtyping edges.
    pub fn prove_and_insert_upgrade_cert(
        &mut self,
        old_callee: &RefinementCalleeContract,
        new_callee: &RefinementCalleeContract,
    ) -> Result<VerifiedNstoUpgradeCert, NstoSubtypeError> {
        let cert = VerifiedNstoUpgradeCert::prove(old_callee, new_callee)?;
        self.insert_verified_upgrade_cert(cert.clone())?;
        Ok(cert)
    }

    /// Insert an already-verified upgrade certificate AND its constituent subtyping edges.
    pub fn insert_verified_upgrade_cert(
        &mut self,
        cert: VerifiedNstoUpgradeCert,
    ) -> Result<(), NstoSubtypeError> {
        let edges = cert.verified_edges()?;
        let new_edge_count = edges
            .iter()
            .filter(|e| !self.edges_by_digest.contains_key(&e.edge_digest_blake3()))
            .count();
        if self.edges_by_digest.len().saturating_add(new_edge_count) > MAX_NSTO_SUBTYPE_EDGES {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::CatalogFull,
                format!(
                    "inserting upgrade cert edges would exceed MAX_NSTO_SUBTYPE_EDGES ({MAX_NSTO_SUBTYPE_EDGES})"
                ),
            ));
        }
        let cert_digest = cert.certificate_blake3();
        let is_new_cert = !self.certs_by_digest.contains_key(&cert_digest);
        if is_new_cert && self.certs_by_digest.len() >= MAX_NSTO_UPGRADE_CERTS {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::CatalogFull,
                format!(
                    "NstoSubtypeEdgeCatalog reached MAX_NSTO_UPGRADE_CERTS ({MAX_NSTO_UPGRADE_CERTS})"
                ),
            ));
        }
        for edge in edges {
            let d = edge.edge_digest_blake3();
            let pair = (edge.sub_type_id(), edge.sup_type_id());
            self.edges_by_digest.insert(d, edge);
            self.edges_by_pair.insert(pair, d);
        }
        if is_new_cert {
            let pair = (cert.old_contract_id(), cert.new_contract_id());
            self.certs_by_digest.insert(cert_digest, cert);
            self.certs_by_pair.insert(pair, cert_digest);
        }
        Ok(())
    }

    /// Decode, semantically re-verify, and insert an untrusted edge wire JSON payload.
    pub fn ingest_edge_wire_json(
        &mut self,
        raw: &[u8],
    ) -> Result<VerifiedNstoSubtypeEdge, NstoSubtypeError> {
        let verified = VerifiedNstoSubtypeEdge::decode_and_verify_json(raw)?;
        self.insert_verified_edge(verified.clone())?;
        Ok(verified)
    }

    /// Decode, semantically re-verify, and insert an untrusted upgrade cert wire JSON payload.
    pub fn ingest_upgrade_cert_wire_json(
        &mut self,
        raw: &[u8],
    ) -> Result<VerifiedNstoUpgradeCert, NstoSubtypeError> {
        let verified = VerifiedNstoUpgradeCert::decode_and_verify_json(raw)?;
        self.insert_verified_upgrade_cert(verified.clone())?;
        Ok(verified)
    }

    pub fn get_edge_by_digest(&self, digest: &[u8; 32]) -> Option<&VerifiedNstoSubtypeEdge> {
        self.edges_by_digest.get(digest)
    }

    pub fn lookup_edge(
        &self,
        sub_id: RefineTypeId,
        sup_id: RefineTypeId,
    ) -> Option<&VerifiedNstoSubtypeEdge> {
        let digest = self.edges_by_pair.get(&(sub_id, sup_id))?;
        self.edges_by_digest.get(digest)
    }

    pub fn get_upgrade_cert_by_digest(
        &self,
        digest: &[u8; 32],
    ) -> Option<&VerifiedNstoUpgradeCert> {
        self.certs_by_digest.get(digest)
    }

    pub fn lookup_upgrade_cert(
        &self,
        old_contract_id: [u8; 32],
        new_contract_id: [u8; 32],
    ) -> Option<&VerifiedNstoUpgradeCert> {
        let digest = self.certs_by_pair.get(&(old_contract_id, new_contract_id))?;
        self.certs_by_digest.get(digest)
    }

    /// Check whether every required contravariant input edge and covariant output edge for
    /// `old_callee -> new_callee` is present in the catalog AND still satisfies monotone
    /// resource bounds, returning the verified [`VerifiedNstoUpgradeCert`].
    pub fn authorize_zero_reproof_upgrade(
        &self,
        old_callee: &RefinementCalleeContract,
        new_callee: &RefinementCalleeContract,
    ) -> Result<VerifiedNstoUpgradeCert, NstoSubtypeError> {
        // First run full variance verification (contravariant inputs, covariant output,
        // monotone stack & insn bounds) so any weakened variance immediately yields
        // `E_NSTO_SUBTYPE_VARIANCE_VIOLATION`.
        let cert = VerifiedNstoUpgradeCert::prove(old_callee, new_callee)?;

        // Also require that every constituent subtyping edge is registered in this catalog.
        for edge in cert.input_edges() {
            if self
                .lookup_edge(edge.sub_type_id(), edge.sup_type_id())
                .is_none()
            {
                return Err(NstoSubtypeError::new(
                    NstoSubtypeErrorKind::EdgeNotFound,
                    format!(
                        "required contravariant input subtyping edge {} <: {} not stored in catalog",
                        edge.sub_type_id(),
                        edge.sup_type_id()
                    ),
                ));
            }
        }
        let out_edge = cert.output_edge();
        if self
            .lookup_edge(out_edge.sub_type_id(), out_edge.sup_type_id())
            .is_none()
        {
            return Err(NstoSubtypeError::new(
                NstoSubtypeErrorKind::EdgeNotFound,
                format!(
                    "required covariant output subtyping edge {} <: {} not stored in catalog",
                    out_edge.sub_type_id(),
                    out_edge.sup_type_id()
                ),
            ));
        }
        Ok(cert)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    #[test]
    fn nlink_case_02b_contravariant_input_covariant_output_and_weakened_rejection() {
        // Old callee C : (u64 where self <= 1024) -> (u64 where self <= 4096)
        let in_c = parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024").expect("in_c");
        let out_c =
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096").expect("out_c");
        let c_old = RefinementCalleeContract {
            param_types: vec![in_c.clone()],
            return_type: out_c.clone(),
            max_stack_bytes: 256,
            max_insn_bound: 500,
        };

        // Candidate C' : (u64 where self <= 4096) -> (u64 where self <= 1024), tighter bounds!
        let in_c_prime =
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096").expect("in_c'");
        let out_c_prime =
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024").expect("out_c'");
        let c_prime = RefinementCalleeContract {
            param_types: vec![in_c_prime.clone()],
            return_type: out_c_prime.clone(),
            max_stack_bytes: 128,
            max_insn_bound: 300,
        };

        let mut catalog = NstoSubtypeEdgeCatalog::new();
        let cert = catalog
            .prove_and_insert_upgrade_cert(&c_old, &c_prime)
            .expect("C -> C' must succeed with contravariant input and covariant output");
        assert_eq!(cert.input_edges().len(), 1);
        assert_eq!(cert.input_edges()[0].sub_type_id(), in_c.refine_type_id());
        assert_eq!(
            cert.input_edges()[0].sup_type_id(),
            in_c_prime.refine_type_id()
        );
        assert_eq!(
            cert.output_edge().sub_type_id(),
            out_c_prime.refine_type_id()
        );
        assert_eq!(cert.output_edge().sup_type_id(), out_c.refine_type_id());

        // Round-trip wire JSON encoding & semantic re-verification!
        let wire = cert.encode_wire_json().expect("encode cert wire");
        let decoded = VerifiedNstoUpgradeCert::decode_and_verify_json(&wire)
            .expect("decode and re-verify cert wire");
        assert_eq!(decoded.certificate_blake3(), cert.certificate_blake3());

        // Catalog zero-reproof authorization succeeds when edges are stored.
        let authorized = catalog
            .authorize_zero_reproof_upgrade(&c_old, &c_prime)
            .expect("catalog authorizes C -> C'");
        assert_eq!(authorized.certificate_blake3(), cert.certificate_blake3());

        // Negative 1: weakened output C'' returning `u64 where self <= 8192` MUST fail closed!
        let out_c_weak =
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 8192").expect("out_c''");
        let c_weak_out = RefinementCalleeContract {
            param_types: vec![in_c_prime.clone()],
            return_type: out_c_weak,
            max_stack_bytes: 128,
            max_insn_bound: 300,
        };
        let err_out = VerifiedNstoUpgradeCert::prove(&c_old, &c_weak_out)
            .expect_err("weakened output MUST fail closed");
        assert_eq!(err_out.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);

        // Negative 2: narrowed input (covariant input violation: `self <= 512`) MUST fail closed!
        let in_c_narrow =
            parse_canonical_refined_type(RefinePrimType::U64, "self <= 512").expect("in_narrow");
        let c_narrow_in = RefinementCalleeContract {
            param_types: vec![in_c_narrow],
            return_type: out_c_prime.clone(),
            max_stack_bytes: 128,
            max_insn_bound: 300,
        };
        let err_in = VerifiedNstoUpgradeCert::prove(&c_old, &c_narrow_in)
            .expect_err("narrowed input MUST fail closed");
        assert_eq!(err_in.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);

        // Negative 3: loosened stack or insn bound MUST fail closed!
        let c_looser_stack = RefinementCalleeContract {
            param_types: vec![in_c_prime.clone()],
            return_type: out_c_prime.clone(),
            max_stack_bytes: 512,
            max_insn_bound: 300,
        };
        let err_stack = VerifiedNstoUpgradeCert::prove(&c_old, &c_looser_stack)
            .expect_err("loosened stack bound MUST fail closed");
        assert_eq!(err_stack.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);

        let c_looser_insn = RefinementCalleeContract {
            param_types: vec![in_c_prime],
            return_type: out_c_prime,
            max_stack_bytes: 128,
            max_insn_bound: 600,
        };
        let err_insn = VerifiedNstoUpgradeCert::prove(&c_old, &c_looser_insn)
            .expect_err("loosened insn bound MUST fail closed");
        assert_eq!(err_insn.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);

        // Negative 4: tampered wire JSON digest or predicate fails closed on decode!
        let mut tampered_wire: UntrustedNstoUpgradeCertWire =
            serde_json::from_slice(&wire).expect("parse wire");
        tampered_wire.new_callee.return_type.pred_expr = "(self <= 8192)".to_string();
        let tampered_bytes = serde_json::to_vec(&tampered_wire).expect("serialize tampered");
        let err_tamper = VerifiedNstoUpgradeCert::decode_and_verify_json(&tampered_bytes)
            .expect_err("tampered predicate wire MUST fail closed");
        assert_eq!(err_tamper.code, E_NSTO_SUBTYPE_DIGEST_MISMATCH);
    }
}
