use super::{
    check::{decode_hex_32, decode_strict_lower_hex_32, ReleaseEvidence},
    custody::{
        ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
    },
    dn, hex32,
};
use crate::{
    pcc_elf::{
        PINNED_CON_RON_435_SHA256, PINNED_LEANCHECKER_PARANOID_435_SHA256,
        PINNED_LEANEXPORT_435_SHA256, PINNED_LEAN_435_BINARY_SHA256,
        PINNED_LIBLEANSHARED_435_SHA256, PINNED_NANODA_435_SHA256,
    },
    pqc_lms::{
        canonical_receipt_signing_message, verify_lms_signature, LmsPublicKey, LmsSignature,
        VerifiedLmsSignature, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
    },
};
use noble_pcc_elf_core::{
    admission_core::{
        validate_receipt_bound_authority_coupling, CoreStatementAuthority, CoreVerificationDepth,
        ReceiptBoundCoreError,
    },
    option_b_receipt_core::verify_option_b_receipt_witness,
    receipt_admit_core::{
        classify_receipt_evidence, receipt_state_is_admitted, validate_proven_bound_non_forgery,
        CoreReceiptEvidenceKind, ProvenBoundNonForgeryError, ProvenBoundNonForgeryInput,
    },
};
pub use noble_verify_core::release_receipt_wire::{
    compute_certified_bound_blake3, compute_proven_bound_commitment, ReceiptDigestInput,
    CERTIFIED_BOUND_COMMITMENT_DOMAIN, RELEASE_RECEIPT_DIGEST_DOMAIN, RELEASE_RECEIPT_SCHEMA,
};
use noble_verify_core::{
    evidence::ExecutionModel,
    release_receipt_wire as core_receipt_wire,
    resource_bound::{AccountingRule, BoundExpr, ProvenBound, ResourceUnit},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
macro_rules! receipt_digest_of {
    ($s:expr) => {
        ReceiptDigestInput {
            schema: &$s.schema,
            subject_kind: &$s.subject_kind,
            trust_model: &$s.trust_model,
            artifact_blake3: &$s.artifact_blake3,
            claim_id: &$s.claim_id,
            source_closure_blake3: &$s.source_closure_blake3,
            base_closure_blake3: &$s.base_closure_blake3,
            export_blake3: &$s.export_blake3,
            lean_binary_sha256: &$s.lean_binary_sha256,
            libleanshared_sha256: &$s.libleanshared_sha256,
            leanexport_sha256: &$s.leanexport_sha256,
            nanoda_sha256: &$s.nanoda_sha256,
            nanoda_stack_size_bytes: $s.nanoda_stack_size_bytes,
            con_ron_sha256: &$s.con_ron_sha256,
            con_ron_declarations_checked: $s.con_ron_declarations_checked,
            leanchecker_paranoid_sha256: &$s.leanchecker_paranoid_sha256,
            axioms: &$s.axioms,
        }
    };
}
macro_rules! receipt_str_enum {
    ($ty:ident, $core:ident, $err:literal, $lbl:literal, [$( $(#[$m:meta])* $v:ident => $s:literal ),+ $(,)?]) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
        #[serde(rename_all = "snake_case")]
        pub enum $ty {
            $( $(#[$m])* $v ),+
        }
        impl $ty {
            pub const fn as_str(self) -> &'static str {
                match self {
                    $( Self::$v => $s ),+
                }
            }
            pub fn parse_strict(raw: &str) -> Result<Self, ReleaseDenial> {
                match raw {
                    $( $s => Ok(Self::$v), )+
                    o => Err(dn($err, format!("invalid {} `{o}`", $lbl))),
                }
            }
            const fn to_core(opt: Option<Self>) -> $core {
                match opt {
                    None => $core::None,
                    $( Some(Self::$v) => $core::$v ),+
                }
            }
        }
    };
}
receipt_str_enum!(
    VerificationDepth,
    CoreVerificationDepth,
    "E_RELEASE_RECEIPT_VERIFICATION_DEPTH",
    "verification_depth",
    [
        StatementChecked => "statement_checked",
        CompilationVerified => "compilation_verified",
        SpecVerified => "spec_verified"
    ]
);
receipt_str_enum!(
    OptionBStatementAuthority,
    CoreStatementAuthority,
    "E_RELEASE_RECEIPT_STATEMENT_AUTHORITY",
    "statement_authority",
    [
        ConsumerGenerated => "consumer_generated",
        #[doc(hidden)]
        LegacyCallerSupplied => "legacy_caller_supplied"
    ]
);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatementAuthorityPolicy {
    AllowLegacyAndConsumer,
    RequireConsumerGenerated,
}
pub(crate) const VALID_SUBJECT_KINDS: [&str; 10] = [
    "leaf",
    "linked",
    "store_world",
    "store_world_regalloc",
    "store_world_regalloc_linked",
    "composed_nvme_auth_e2e",
    "composed_nvme_auth_parametric",
    "transition_spec",
    "option_b_verified_export",
    "store_world_superopt",
];
const MAX_RECEIPT_AXIOMS: usize = 64;
pub const LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA: &str = "noble-pcc-lms-signed-receipt-envelope/v1";
pub fn compute_receipt_blake3_with_metadata(
    i: ReceiptDigestInput<'_>,
    d: Option<VerificationDepth>,
    a: Option<OptionBStatementAuthority>,
) -> String {
    compute_receipt_blake3_with_bound(i, d, a, None)
}
pub fn compute_receipt_blake3_with_bound(
    i: ReceiptDigestInput<'_>,
    d: Option<VerificationDepth>,
    a: Option<OptionBStatementAuthority>,
    cb: Option<&str>,
) -> String {
    core_receipt_wire::compute_receipt_blake3_with_bound(
        i,
        d.map(VerificationDepth::as_str),
        a.map(OptionBStatementAuthority::as_str),
        cb,
    )
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::{OptionBStatementAuthority, ReleaseReceipt, VerificationDepth}; fn forge() -> ReleaseReceipt { ReleaseReceipt { schema: String::new(), subject_kind: String::new(), trust_model: String::new(), verification_depth: VerificationDepth::SpecVerified, statement_authority: Some(OptionBStatementAuthority::ConsumerGenerated), certified_bound_blake3: None, artifact_blake3: String::new(), claim_id: String::new(), source_closure_blake3: String::new(), base_closure_blake3: String::new(), export_blake3: String::new(), lean_binary_sha256: String::new(), libleanshared_sha256: String::new(), leanexport_sha256: String::new(), nanoda_sha256: String::new(), nanoda_stack_size_bytes: 0, con_ron_sha256: String::new(), con_ron_declarations_checked: 0, leanchecker_paranoid_sha256: String::new(), axioms: Vec::new(), receipt_blake3: String::new() } }\n```"]
#[doc = "```compile_fail,E0277\nuse noble_pcc::release::ReleaseReceipt; fn forge_from_json(raw: &str) -> Result<ReleaseReceipt, serde_json::Error> { serde_json::from_str(raw) }\n```"]
pub struct ReleaseReceipt {
    schema: String,
    subject_kind: String,
    trust_model: String,
    verification_depth: VerificationDepth,
    #[serde(skip_serializing_if = "Option::is_none")]
    statement_authority: Option<OptionBStatementAuthority>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certified_bound_blake3: Option<String>,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    export_blake3: String,
    lean_binary_sha256: String,
    libleanshared_sha256: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    nanoda_stack_size_bytes: u64,
    con_ron_sha256: String,
    con_ron_declarations_checked: usize,
    leanchecker_paranoid_sha256: String,
    axioms: Vec<String>,
    receipt_blake3: String,
}
impl ReleaseReceipt {
    pub fn from_evidence(ev: &ReleaseEvidence) -> Result<Self, ReleaseDenial> {
        Self::build_from_evidence(ev, None)
    }
    pub fn from_evidence_with_proven_bound(
        ev: &ReleaseEvidence,
        bound: &ProvenBound,
    ) -> Result<Self, ReleaseDenial> {
        let (
            commitment_blake3,
            (is_const_bound, declared_bound_bytes),
            (has_proved_max_stack, proved_max_stack_bytes),
        ) = (
            compute_proven_bound_commitment(ev.claim_id(), ev.artifact_blake3(), bound),
            match bound.expr() {
                BoundExpr::Const(v) => (true, *v),
                _ => (false, 0),
            },
            ev.certified_max_stack_bytes()
                .map_or((false, 0), |v| (true, v)),
        );
        validate_proven_bound_non_forgery(&ProvenBoundNonForgeryInput {
            live_triple_kernel_replayed: true,
            consumer_owned_statement: ev.statement_authority()
                == Some(OptionBStatementAuthority::ConsumerGenerated),
            is_compilation_or_spec_depth: matches!(
                ev.verification_depth(),
                VerificationDepth::CompilationVerified | VerificationDepth::SpecVerified
            ),
            bound_claim_id: *ev.claim_id(),
            evidence_claim_id: *ev.claim_id(),
            bound_artifact_blake3: *ev.artifact_blake3(),
            evidence_artifact_blake3: *ev.artifact_blake3(),
            commitment_blake3,
            theorem_verified: ev
                .verified_theorems()
                .iter()
                .any(|t| t == bound.theorem_ref()),
            has_proved_max_stack,
            proved_max_stack_bytes,
            is_stack_bytes_unit: bound.unit() == ResourceUnit::StackBytes,
            is_static_peak_stack_rule: bound.accounting_rule()
                == AccountingRule::StaticPeakStackBytes,
            is_store_world_model: *bound.execution_model() == ExecutionModel::X86_64StoreWorld,
            input_domain_empty: bound.input_domain().params.is_empty(),
            is_const_bound,
            declared_bound_bytes,
        })
        .map_err(|err| {
            dn(
                match err {
                    ProvenBoundNonForgeryError::MissingLiveReplay => "E_RELEASE_RECEIPT_UNREPLAYED",
                    ProvenBoundNonForgeryError::EvidenceMismatch => {
                        "E_RELEASE_RECEIPT_BOUND_EVIDENCE_MISMATCH"
                    }
                    ProvenBoundNonForgeryError::ZeroDigest => "E_RELEASE_RECEIPT_ZERO_BOUND_DIGEST",
                    ProvenBoundNonForgeryError::LegacyForbidden => {
                        "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN"
                    }
                    ProvenBoundNonForgeryError::InvalidDepth => {
                        "E_RELEASE_RECEIPT_VERIFICATION_DEPTH"
                    }
                    ProvenBoundNonForgeryError::TheoremMismatch => {
                        "E_RELEASE_RECEIPT_BOUND_THEOREM_MISMATCH"
                    }
                    ProvenBoundNonForgeryError::Unproved => "E_RELEASE_RECEIPT_BOUND_UNPROVED",
                },
                format!("bound rejected: {err:?}"),
            )
        })?;
        Self::build_from_evidence(ev, Some(hex32(&commitment_blake3)))
    }
    fn build_from_evidence(
        ev: &ReleaseEvidence,
        certified_bound_blake3: Option<String>,
    ) -> Result<Self, ReleaseDenial> {
        let w = verify_option_b_receipt_witness(
            ev.nanoda_stack_size_bytes(),
            ev.nanoda_declarations_checked() as u64,
            ev.con_ron_passed(),
            ev.con_ron_declarations_checked() as u64,
            true,
            ev.axioms().len(),
            *ev.artifact_blake3(),
            *ev.export_blake3(),
            *ev.base_closure_blake3(),
        )
        .map_err(|c| {
            dn(
                "E_RELEASE_OPTB_RECEIPT_WITNESS_INVALID",
                format!("Verus option_b_receipt_core rejected witness (code {c})"),
            )
        })?;
        let mut r = Self {
            schema: RELEASE_RECEIPT_SCHEMA.into(),
            subject_kind: ev.subject().kind_tag().into(),
            trust_model: ev.trust_model().into(),
            verification_depth: ev.verification_depth(),
            statement_authority: ev.statement_authority(),
            certified_bound_blake3,
            artifact_blake3: hex32(&w.artifact_blake3()),
            claim_id: hex32(ev.claim_id()),
            source_closure_blake3: hex32(ev.source_closure_blake3()),
            base_closure_blake3: hex32(&w.base_closure_blake3()),
            export_blake3: hex32(&w.export_blake3()),
            lean_binary_sha256: ev.lean_binary_sha256().into(),
            libleanshared_sha256: ev.libleanshared_sha256().into(),
            leanexport_sha256: ev.leanexport_sha256().into(),
            nanoda_sha256: ev.nanoda_sha256().into(),
            nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
            con_ron_sha256: ev.con_ron_sha256().into(),
            con_ron_declarations_checked: ev.con_ron_declarations_checked(),
            leanchecker_paranoid_sha256: ev.leanchecker_paranoid_sha256().into(),
            axioms: ev.axioms().to_vec(),
            receipt_blake3: String::new(),
        };
        r.receipt_blake3 = compute_receipt_blake3_with_bound(
            receipt_digest_of!(r),
            Some(r.verification_depth),
            r.statement_authority,
            r.certified_bound_blake3.as_deref(),
        );
        Ok(r)
    }
    getters!(
        copy statement_authority: Option<OptionBStatementAuthority>;
        opt_str certified_bound_blake3: &str;
        str schema: &str;
        str subject_kind: &str;
        str trust_model: &str;
        copy verification_depth: VerificationDepth;
        str artifact_blake3: &str;
        str claim_id: &str;
        str source_closure_blake3: &str;
        str base_closure_blake3: &str;
        str export_blake3: &str;
        str lean_binary_sha256: &str;
        str nanoda_sha256: &str;
        copy nanoda_stack_size_bytes: u64;
        str leanchecker_paranoid_sha256: &str;
        str con_ron_sha256: &str;
        copy con_ron_declarations_checked: usize;
        str receipt_blake3: &str;
        ref axioms: [String];
    );
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleasePolicy {
    pub expected_trust_model: String,
    pub expected_lean_binary_sha256: String,
    pub expected_libleanshared_sha256: String,
    pub expected_leanexport_sha256: String,
    pub expected_nanoda_sha256: String,
    pub expected_con_ron_sha256: String,
    pub expected_leanchecker_paranoid_sha256: String,
    pub required_nanoda_stack_size_bytes: u64,
    pub permitted_axioms: Vec<String>,
    pub statement_authority_policy: StatementAuthorityPolicy,
}
impl ReleasePolicy {
    pub fn pinned_435() -> Self {
        Self {
            expected_trust_model: RELEASE_TRUST_MODEL.into(),
            expected_lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.into(),
            expected_libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256.into(),
            expected_leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.into(),
            expected_nanoda_sha256: PINNED_NANODA_435_SHA256.into(),
            expected_con_ron_sha256: PINNED_CON_RON_435_SHA256.into(),
            expected_leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.into(),
            required_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            permitted_axioms: RELEASE_PERMITTED_AXIOMS.iter().map(|&a| a.into()).collect(),
            statement_authority_policy: StatementAuthorityPolicy::RequireConsumerGenerated,
        }
    }
    pub fn pinned_435_consumer_only() -> Self {
        Self::pinned_435()
    }
    #[doc(hidden)]
    pub fn pinned_435_legacy_compat() -> Self {
        let mut p = Self::pinned_435();
        p.statement_authority_policy = StatementAuthorityPolicy::AllowLegacyAndConsumer;
        p
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatValidatedUnreplayed {
    subject_kind: String,
    trust_model: String,
    verification_depth: VerificationDepth,
    statement_authority: Option<OptionBStatementAuthority>,
    certified_bound_blake3: Option<String>,
    artifact_blake3: [u8; 32],
    claim_id: [u8; 32],
    source_closure_blake3: String,
    base_closure_blake3: String,
    con_ron_declarations_checked: usize,
    receipt_blake3: String,
}
impl FormatValidatedUnreplayed {
    getters!(
        str subject_kind: &str;
        str trust_model: &str;
        copy verification_depth: VerificationDepth;
        copy statement_authority: Option<OptionBStatementAuthority>;
        opt_str certified_bound_blake3: &str;
        ref artifact_blake3: [u8; 32];
        ref claim_id: [u8; 32];
        str source_closure_blake3: &str;
        str base_closure_blake3: &str;
        copy con_ron_declarations_checked: usize;
        str receipt_blake3: &str;
    );
    pub fn artifact_blake3_hex(&self) -> String {
        hex32(&self.artifact_blake3)
    }
    pub fn claim_id_hex(&self) -> String {
        hex32(&self.claim_id)
    }
    pub fn is_live_replayed(&self) -> bool {
        receipt_state_is_admitted(classify_receipt_evidence(
            CoreReceiptEvidenceKind::OfflineFormatRevalidated,
            false,
        ))
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedReceipt {
    pub schema: String,
    pub subject_kind: String,
    pub trust_model: String,
    pub verification_depth: Option<String>,
    pub statement_authority: Option<String>,
    pub certified_bound_blake3: Option<String>,
    pub artifact_blake3: String,
    pub claim_id: String,
    pub source_closure_blake3: String,
    pub base_closure_blake3: String,
    pub export_blake3: String,
    pub lean_binary_sha256: String,
    pub libleanshared_sha256: String,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_sha256: String,
    pub con_ron_declarations_checked: usize,
    pub leanchecker_paranoid_sha256: String,
    pub axioms: Vec<String>,
    pub receipt_blake3: String,
}
impl UntrustedReceipt {
    pub fn revalidate_against(
        &self,
        policy: &ReleasePolicy,
        expected_artifact_blake3: [u8; 32],
        expected_claim_id: [u8; 32],
    ) -> Result<FormatValidatedUnreplayed, ReleaseDenial> {
        let (hx, parsed_depth, parsed_auth) = (
            |s: &str, f: &str| decode_strict_lower_hex_32(s, f, "E_RELEASE_INVALID_HEX_DIGEST"),
            self.verification_depth
                .as_deref()
                .map(VerificationDepth::parse_strict)
                .transpose()?,
            self.statement_authority
                .as_deref()
                .map(OptionBStatementAuthority::parse_strict)
                .transpose()?,
        );
        let (has_bound, bound_nz) = match &self.certified_bound_blake3 {
            Some(h) => (true, hx(h, "certified_bound_blake3")? != [0u8; 32]),
            None => (false, false),
        };
        validate_receipt_bound_authority_coupling(
            has_bound,
            bound_nz,
            OptionBStatementAuthority::to_core(parsed_auth),
            VerificationDepth::to_core(parsed_depth),
        )
        .map_err(|e| {
            dn(
                match e {
                    ReceiptBoundCoreError::BoundTheoremMismatch => {
                        "E_RELEASE_RECEIPT_BOUND_THEOREM_MISMATCH"
                    }
                    ReceiptBoundCoreError::BoundUnproved => "E_RELEASE_RECEIPT_BOUND_UNPROVED",
                    ReceiptBoundCoreError::ZeroBoundDigest => "E_RELEASE_RECEIPT_ZERO_BOUND_DIGEST",
                    ReceiptBoundCoreError::LegacyStatementForbidden => {
                        "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN"
                    }
                    ReceiptBoundCoreError::InvalidVerificationDepth => {
                        "E_RELEASE_RECEIPT_VERIFICATION_DEPTH"
                    }
                },
                format!("bound coupling: {e:?}"),
            )
        })?;
        let ReleasePolicy {
            ref expected_trust_model,
            ref expected_lean_binary_sha256,
            ref expected_libleanshared_sha256,
            ref expected_leanexport_sha256,
            ref expected_nanoda_sha256,
            ref expected_con_ron_sha256,
            ref expected_leanchecker_paranoid_sha256,
            required_nanoda_stack_size_bytes,
            ref permitted_axioms,
            statement_authority_policy,
        } = *policy;
        let (optb_req, pins_ok) = (
            statement_authority_policy == StatementAuthorityPolicy::RequireConsumerGenerated
                && self.subject_kind == "option_b_verified_export",
            [
                (&self.lean_binary_sha256, expected_lean_binary_sha256),
                (&self.libleanshared_sha256, expected_libleanshared_sha256),
                (&self.leanexport_sha256, expected_leanexport_sha256),
                (&self.nanoda_sha256, expected_nanoda_sha256),
                (&self.con_ron_sha256, expected_con_ron_sha256),
                (
                    &self.leanchecker_paranoid_sha256,
                    expected_leanchecker_paranoid_sha256,
                ),
            ]
            .iter()
            .all(|(a, b)| a == b),
        );
        for (ok, code, msg) in [
            (
                statement_authority_policy != StatementAuthorityPolicy::RequireConsumerGenerated
                    || parsed_auth != Some(OptionBStatementAuthority::LegacyCallerSupplied),
                "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN",
                "forbids legacy statement_authority",
            ),
            (
                !optb_req || parsed_auth == Some(OptionBStatementAuthority::ConsumerGenerated),
                "E_RELEASE_RECEIPT_LEGACY_STATEMENT_FORBIDDEN",
                "Option B requires consumer_generated",
            ),
            (
                !optb_req
                    || matches!(
                        parsed_depth,
                        Some(
                            VerificationDepth::CompilationVerified
                                | VerificationDepth::SpecVerified
                        )
                    ),
                "E_RELEASE_RECEIPT_VERIFICATION_DEPTH",
                "Option B requires compilation/spec depth",
            ),
            (
                self.schema == RELEASE_RECEIPT_SCHEMA,
                "E_RELEASE_RECEIPT_SCHEMA",
                "bad schema",
            ),
            (
                VALID_SUBJECT_KINDS.contains(&self.subject_kind.as_str()),
                "E_RELEASE_RECEIPT_SUBJECT_KIND",
                "bad subject_kind",
            ),
            (
                &self.trust_model == expected_trust_model,
                "E_RELEASE_RECEIPT_TRUST_MODEL",
                "trust_model mismatch",
            ),
            (
                self.nanoda_stack_size_bytes == required_nanoda_stack_size_bytes,
                "E_RELEASE_RECEIPT_STACK_LIMIT",
                "stack mismatch",
            ),
            (
                self.con_ron_declarations_checked > 0,
                "E_RELEASE_RECEIPT_CON_RON_DECLS",
                "con_ron_decls == 0",
            ),
            (
                pins_ok,
                "E_RELEASE_RECEIPT_TOOLCHAIN_PIN",
                "toolchain SHA-256 mismatch",
            ),
            (
                self.axioms.len() <= MAX_RECEIPT_AXIOMS,
                "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
                "too many axioms",
            ),
        ] {
            ensure_err!(ok, dn(code, msg));
        }
        let mut seen = BTreeSet::new();
        for ax in &self.axioms {
            ensure_err!(
                permitted_axioms.contains(ax),
                dn(
                    "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
                    format!("unpermitted `{ax}`")
                )
            );
            ensure_err!(
                seen.insert(ax.as_str()),
                dn("E_RELEASE_RECEIPT_DUPLICATE_AXIOM", format!("dup `{ax}`"))
            );
        }
        let (parsed_artifact, parsed_claim) = (
            hx(&self.artifact_blake3, "artifact_blake3")?,
            hx(&self.claim_id, "claim_id")?,
        );
        for (h, f) in [
            (&self.source_closure_blake3, "source_closure_blake3"),
            (&self.base_closure_blake3, "base_closure_blake3"),
            (&self.export_blake3, "export_blake3"),
            (&self.receipt_blake3, "receipt_blake3"),
        ] {
            let _ = hx(h, f)?;
        }
        let recomputed = compute_receipt_blake3_with_bound(
            receipt_digest_of!(self),
            parsed_depth,
            parsed_auth,
            self.certified_bound_blake3.as_deref(),
        );
        for (ok, code, msg) in [
            (
                recomputed == self.receipt_blake3,
                "E_RELEASE_RECEIPT_TAMPERED",
                format!("receipt_blake3 `{}` != `{recomputed}`", self.receipt_blake3),
            ),
            (
                parsed_artifact == expected_artifact_blake3,
                "E_RELEASE_RECEIPT_ARTIFACT_MISMATCH",
                "artifact_blake3 mismatch".into(),
            ),
            (
                parsed_claim == expected_claim_id,
                "E_RELEASE_RECEIPT_CLAIM_MISMATCH",
                "claim_id mismatch".into(),
            ),
        ] {
            ensure_err!(ok, dn(code, msg));
        }
        Ok(FormatValidatedUnreplayed {
            subject_kind: self.subject_kind.clone(),
            trust_model: self.trust_model.clone(),
            verification_depth: parsed_depth.unwrap_or(VerificationDepth::StatementChecked),
            statement_authority: parsed_auth,
            certified_bound_blake3: self.certified_bound_blake3.clone(),
            artifact_blake3: parsed_artifact,
            claim_id: parsed_claim,
            source_closure_blake3: self.source_closure_blake3.clone(),
            base_closure_blake3: self.base_closure_blake3.clone(),
            con_ron_declarations_checked: self.con_ron_declarations_checked,
            receipt_blake3: self.receipt_blake3.clone(),
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedLmsSignedReceiptEnvelope {
    pub schema: String,
    pub signature_kind: String,
    pub receipt: UntrustedReceipt,
    pub lms_signature_hex: String,
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::{pqc_lms::VerifiedLmsSignature, release::receipt::{OptionBStatementAuthority, VerificationDepth, VerifiedLmsReceiptSignature}}; fn forge(lms_signature: VerifiedLmsSignature) -> VerifiedLmsReceiptSignature { VerifiedLmsReceiptSignature { offline_non_live_authentication: true, live_replayed: false, subject_kind: String::new(), trust_model: String::new(), verification_depth: VerificationDepth::SpecVerified, statement_authority: Some(OptionBStatementAuthority::ConsumerGenerated), receipt_blake3: String::new(), artifact_blake3: String::new(), claim_id: String::new(), signature_kind: String::new(), lms_signature } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsReceiptSignature {
    offline_non_live_authentication: bool,
    live_replayed: bool,
    subject_kind: String,
    trust_model: String,
    verification_depth: VerificationDepth,
    statement_authority: Option<OptionBStatementAuthority>,
    receipt_blake3: String,
    artifact_blake3: String,
    claim_id: String,
    signature_kind: String,
    lms_signature: VerifiedLmsSignature,
}
impl VerifiedLmsReceiptSignature {
    getters!(
        copy live_replayed: bool;
        copy offline_non_live_authentication: bool;
        str subject_kind: &str;
        str trust_model: &str;
        copy verification_depth: VerificationDepth;
        copy statement_authority: Option<OptionBStatementAuthority>;
        str receipt_blake3: &str;
        str artifact_blake3: &str;
        str claim_id: &str;
        str signature_kind: &str;
        ref lms_signature: VerifiedLmsSignature;
    );
    pub const fn is_live_replayed(&self) -> bool {
        self.live_replayed
    }
}
pub fn verify_lms_signed_release_receipt(
    envelope: &UntrustedLmsSignedReceiptEnvelope,
    pubkey: &LmsPublicKey,
    policy: &ReleasePolicy,
    expected_artifact_blake3: [u8; 32],
    expected_claim_id: [u8; 32],
) -> Result<VerifiedLmsReceiptSignature, ReleaseDenial> {
    let UntrustedLmsSignedReceiptEnvelope {
        ref schema,
        ref signature_kind,
        ref receipt,
        ref lms_signature_hex,
    } = *envelope;
    ensure_err!(
        schema == LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA,
        dn(
            "E_LMS_RECEIPT_ENVELOPE_SCHEMA",
            format!("bad schema `{schema}`")
        )
    );
    ensure_err!(
        signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        dn(
            "E_LMS_RECEIPT_SIGNATURE_KIND",
            format!("bad signature_kind `{signature_kind}`")
        )
    );
    let v = receipt.revalidate_against(policy, expected_artifact_blake3, expected_claim_id)?;
    let lms_signature = verify_lms_signature(
        pubkey,
        &LmsSignature::from_hex(lms_signature_hex).map_err(|e| dn(e.code, e.message))?,
        &canonical_receipt_signing_message(
            &decode_hex_32(v.receipt_blake3(), "receipt_blake3")?,
            v.artifact_blake3(),
            v.claim_id(),
        ),
    )
    .map_err(|e| dn(e.code, e.message))?;
    let live_replayed = receipt_state_is_admitted(classify_receipt_evidence(
        CoreReceiptEvidenceKind::OfflineLmsAuthenticated,
        false,
    ));
    Ok(VerifiedLmsReceiptSignature {
        offline_non_live_authentication: !live_replayed,
        live_replayed,
        subject_kind: v.subject_kind().into(),
        trust_model: v.trust_model().into(),
        verification_depth: v.verification_depth(),
        statement_authority: v.statement_authority(),
        receipt_blake3: v.receipt_blake3().into(),
        artifact_blake3: v.artifact_blake3_hex(),
        claim_id: v.claim_id_hex(),
        signature_kind: signature_kind.clone(),
        lms_signature,
    })
}
