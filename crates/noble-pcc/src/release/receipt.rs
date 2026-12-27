use super::{check::*, custody::*, de, dn, hex32, RRes};
use crate::{
    pcc_elf::*,
    pqc_lms::*,
    strict_json::{
        map_decode_err, parse_strict_json_object, DecodeObj, DecodeObjError, StrictJsonError,
    },
};
use alloc::{borrow::ToOwned, collections::BTreeSet, string::String, vec::Vec};
pub use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA;
use noble_pcc_elf_core::{
    receipt_admit_core::{
        classify_receipt_evidence, receipt_state_is_admitted, validate_proven_bound_non_forgery,
        CoreReceiptEvidenceKind as Ek,
    },
    tcb_parsers::pcc_receipt_ledger_core::*,
};
pub use noble_verify_core::release_receipt_wire::{
    compute_certified_bound_blake3, compute_proven_bound_commitment, ReceiptDigestInput,
    CERTIFIED_BOUND_COMMITMENT_DOMAIN, RELEASE_RECEIPT_DIGEST_DOMAIN, RELEASE_RECEIPT_SCHEMA,
};
use noble_verify_core::{
    evidence::ExecutionModel as Em, ports::JsonWriter, release_receipt_wire as wire,
    resource_bound::*,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type B3 = [u8; 32];

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn pce(e: PccReceiptLedgerError) -> ReleaseDenial {
    de(e.error_code())
}

#[repr(u8)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VerificationDepth {
    StatementChecked = 1,
    CompilationVerified = 2,
    SpecVerified = 3,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerificationDepth {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StatementChecked => "statement_checked",
            Self::CompilationVerified => "compilation_verified",
            Self::SpecVerified => "spec_verified",
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_strict(raw: &str) -> RRes<Self> {
        let r = match parse_verification_depth_rank(raw.as_bytes()) {
            Ok(v) => v,
            Err(e) => return Err(dn(e.error_code(), raw.to_owned())),
        };
        match r {
            1 => Ok(Self::StatementChecked),
            2 => Ok(Self::CompilationVerified),
            3 => Ok(Self::SpecVerified),
            _ => Err(dn("E_RECEIPT_INVALID_VERIFICATION_DEPTH", raw.to_owned())),
        }
    }
}

#[repr(u8)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OptionBStatementAuthority {
    ConsumerGenerated = 1,
    #[doc(hidden)]
    LegacyCallerSupplied = 2,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OptionBStatementAuthority {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ConsumerGenerated => "consumer_generated",
            Self::LegacyCallerSupplied => "legacy_caller_supplied",
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_strict(raw: &str) -> RRes<Self> {
        let r = match parse_statement_authority_rank(raw.as_bytes()) {
            Ok(v) => v,
            Err(e) => return Err(dn(e.error_code(), raw.to_owned())),
        };
        match r {
            1 => Ok(Self::ConsumerGenerated),
            2 => Ok(Self::LegacyCallerSupplied),
            _ => Err(dn("E_RECEIPT_INVALID_STATEMENT_AUTHORITY", raw.to_owned())),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatementAuthorityPolicy {
    AllowLegacyAndConsumer,
    RequireConsumerGenerated,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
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
    pub con_ron_sha256: String,
    pub leanchecker_paranoid_sha256: String,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_declarations_checked: usize,
    pub axioms: Vec<String>,
    pub receipt_blake3: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl UntrustedReceipt {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 21] = [
            "schema",
            "subject_kind",
            "trust_model",
            "verification_depth",
            "statement_authority",
            "certified_bound_blake3",
            "artifact_blake3",
            "claim_id",
            "source_closure_blake3",
            "base_closure_blake3",
            "export_blake3",
            "lean_binary_sha256",
            "libleanshared_sha256",
            "leanexport_sha256",
            "nanoda_sha256",
            "con_ron_sha256",
            "leanchecker_paranoid_sha256",
            "nanoda_stack_size_bytes",
            "con_ron_declarations_checked",
            "axioms",
            "receipt_blake3",
        ];
        obj.check_keys(&allowed)?;
        Ok(Self {
            schema: obj.string("schema")?,
            subject_kind: obj.string("subject_kind")?,
            trust_model: obj.string("trust_model")?,
            verification_depth: obj.opt_string("verification_depth")?,
            statement_authority: obj.opt_string("statement_authority")?,
            certified_bound_blake3: obj.opt_string("certified_bound_blake3")?,
            artifact_blake3: obj.string("artifact_blake3")?,
            claim_id: obj.string("claim_id")?,
            source_closure_blake3: obj.string("source_closure_blake3")?,
            base_closure_blake3: obj.string("base_closure_blake3")?,
            export_blake3: obj.string("export_blake3")?,
            lean_binary_sha256: obj.string("lean_binary_sha256")?,
            libleanshared_sha256: obj.string("libleanshared_sha256")?,
            leanexport_sha256: obj.string("leanexport_sha256")?,
            nanoda_sha256: obj.string("nanoda_sha256")?,
            con_ron_sha256: obj.string("con_ron_sha256")?,
            leanchecker_paranoid_sha256: obj.string("leanchecker_paranoid_sha256")?,
            nanoda_stack_size_bytes: obj.u64("nanoda_stack_size_bytes")?,
            con_ron_declarations_checked: obj.usize_val("con_ron_declarations_checked")?,
            axioms: obj.str_vec("axioms")?,
            receipt_blake3: obj.string("receipt_blake3")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_str(raw: &str) -> RRes<Self> {
        let map = match parse_strict_json_object(raw) {
            Ok(m) => m,
            Err(StrictJsonError::DuplicateKey(k)) => {
                return Err(dn(E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY, k))
            }
            Err(StrictJsonError::NonObjectRoot) => {
                return Err(dn(E_BOUNDARY_LEDGER_INVALID_JSON, "non-object".to_owned()))
            }
            Err(StrictJsonError::Syntax(m)) => return Err(dn(E_BOUNDARY_LEDGER_INVALID_JSON, m)),
        };
        let obj = DecodeObj::new(&map);
        match Self::from_json_obj(obj) {
            Ok(v) => Ok(v),
            Err(e) => {
                let (c, m) = map_decode_err(
                    e,
                    E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY,
                    E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
                    E_BOUNDARY_LEDGER_INVALID_JSON,
                    "receipt",
                );
                Err(ReleaseDenial::new(c, m))
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dig_bytes(&self) -> [&[u8]; 6] {
        [
            self.artifact_blake3.as_str().as_bytes(),
            self.claim_id.as_str().as_bytes(),
            self.source_closure_blake3.as_str().as_bytes(),
            self.base_closure_blake3.as_str().as_bytes(),
            self.export_blake3.as_str().as_bytes(),
            self.receipt_blake3.as_str().as_bytes(),
        ]
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rdig(&self) -> ReceiptDigestInput<'_> {
        ReceiptDigestInput {
            schema: self.schema.as_str(),
            subject_kind: self.subject_kind.as_str(),
            trust_model: self.trust_model.as_str(),
            artifact_blake3: self.artifact_blake3.as_str(),
            claim_id: self.claim_id.as_str(),
            source_closure_blake3: self.source_closure_blake3.as_str(),
            base_closure_blake3: self.base_closure_blake3.as_str(),
            export_blake3: self.export_blake3.as_str(),
            lean_binary_sha256: self.lean_binary_sha256.as_str(),
            libleanshared_sha256: self.libleanshared_sha256.as_str(),
            leanexport_sha256: self.leanexport_sha256.as_str(),
            nanoda_sha256: self.nanoda_sha256.as_str(),
            con_ron_sha256: self.con_ron_sha256.as_str(),
            leanchecker_paranoid_sha256: self.leanchecker_paranoid_sha256.as_str(),
            nanoda_stack_size_bytes: self.nanoda_stack_size_bytes,
            con_ron_declarations_checked: self.con_ron_declarations_checked,
            axioms: self.axioms.as_slice(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReleasePolicy {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pinned_435() -> Self {
        let mut ax: Vec<String> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= 3, decreases 3 - i))]
        while i < RELEASE_PERMITTED_AXIOMS.len() {
            ax.push(RELEASE_PERMITTED_AXIOMS[i].to_owned());
            i = i + 1;
        }
        Self {
            expected_trust_model: RELEASE_TRUST_MODEL.to_owned(),
            expected_lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256.to_owned(),
            expected_libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256.to_owned(),
            expected_leanexport_sha256: PINNED_LEANEXPORT_435_SHA256.to_owned(),
            expected_nanoda_sha256: PINNED_NANODA_435_SHA256.to_owned(),
            expected_con_ron_sha256: PINNED_CON_RON_435_SHA256.to_owned(),
            expected_leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256.to_owned(),
            required_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
            permitted_axioms: ax,
            statement_authority_policy: StatementAuthorityPolicy::RequireConsumerGenerated,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pinned_435_consumer_only() -> Self {
        Self::pinned_435()
    }
    #[doc(hidden)]
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn pinned_435_legacy_compat() -> Self {
        let mut p = Self::pinned_435();
        p.statement_authority_policy = StatementAuthorityPolicy::AllowLegacyAndConsumer;
        p
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pins_ok(&self, r: &UntrustedReceipt) -> bool {
        r.lean_binary_sha256.as_str() == self.expected_lean_binary_sha256.as_str()
            && r.libleanshared_sha256.as_str() == self.expected_libleanshared_sha256.as_str()
            && r.leanexport_sha256.as_str() == self.expected_leanexport_sha256.as_str()
            && r.nanoda_sha256.as_str() == self.expected_nanoda_sha256.as_str()
            && r.con_ron_sha256.as_str() == self.expected_con_ron_sha256.as_str()
            && r.leanchecker_paranoid_sha256.as_str()
                == self.expected_leanchecker_paranoid_sha256.as_str()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
struct ReceiptBody {
    schema: String,
    subject_kind: String,
    trust_model: String,
    verification_depth: VerificationDepth,
    statement_authority: Option<OptionBStatementAuthority>,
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
    con_ron_sha256: String,
    leanchecker_paranoid_sha256: String,
    nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize,
    axioms: Vec<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReceiptBody {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn rdig(&self) -> ReceiptDigestInput<'_> {
        ReceiptDigestInput {
            schema: self.schema.as_str(),
            subject_kind: self.subject_kind.as_str(),
            trust_model: self.trust_model.as_str(),
            artifact_blake3: self.artifact_blake3.as_str(),
            claim_id: self.claim_id.as_str(),
            source_closure_blake3: self.source_closure_blake3.as_str(),
            base_closure_blake3: self.base_closure_blake3.as_str(),
            export_blake3: self.export_blake3.as_str(),
            lean_binary_sha256: self.lean_binary_sha256.as_str(),
            libleanshared_sha256: self.libleanshared_sha256.as_str(),
            leanexport_sha256: self.leanexport_sha256.as_str(),
            nanoda_sha256: self.nanoda_sha256.as_str(),
            con_ron_sha256: self.con_ron_sha256.as_str(),
            leanchecker_paranoid_sha256: self.leanchecker_paranoid_sha256.as_str(),
            nanoda_stack_size_bytes: self.nanoda_stack_size_bytes,
            con_ron_declarations_checked: self.con_ron_declarations_checked,
            axioms: self.axioms.as_slice(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_json_fields(&self, w: &mut JsonWriter) {
        w.field_str("schema", self.schema.as_str());
        w.field_str("subject_kind", self.subject_kind.as_str());
        w.field_str("trust_model", self.trust_model.as_str());
        w.field_str("verification_depth", self.verification_depth.as_str());
        if let Some(sa) = self.statement_authority {
            w.field_str("statement_authority", sa.as_str());
        }
        if let Some(cb) = &self.certified_bound_blake3 {
            w.field_str("certified_bound_blake3", cb.as_str());
        }
        w.field_str("artifact_blake3", self.artifact_blake3.as_str());
        w.field_str("claim_id", self.claim_id.as_str());
        w.field_str("source_closure_blake3", self.source_closure_blake3.as_str());
        w.field_str("base_closure_blake3", self.base_closure_blake3.as_str());
        w.field_str("export_blake3", self.export_blake3.as_str());
        w.field_str("lean_binary_sha256", self.lean_binary_sha256.as_str());
        w.field_str("libleanshared_sha256", self.libleanshared_sha256.as_str());
        w.field_str("leanexport_sha256", self.leanexport_sha256.as_str());
        w.field_str("nanoda_sha256", self.nanoda_sha256.as_str());
        w.field_str("con_ron_sha256", self.con_ron_sha256.as_str());
        w.field_str(
            "leanchecker_paranoid_sha256",
            self.leanchecker_paranoid_sha256.as_str(),
        );
        w.field_u64("nanoda_stack_size_bytes", self.nanoda_stack_size_bytes);
        w.field_usize(
            "con_ron_declarations_checked",
            self.con_ron_declarations_checked,
        );
        w.field_str_slice("axioms", self.axioms.as_slice());
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_receipt_blake3_with_metadata(
    i: ReceiptDigestInput<'_>,
    d: Option<VerificationDepth>,
    a: Option<OptionBStatementAuthority>,
) -> String {
    compute_receipt_blake3_with_bound(i, d, a, None)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_receipt_blake3_with_bound(
    i: ReceiptDigestInput<'_>,
    d: Option<VerificationDepth>,
    a: Option<OptionBStatementAuthority>,
    cb: Option<&str>,
) -> String {
    let ds = match d {
        Some(v) => Some(v.as_str()),
        None => None,
    };
    let as_s = match a {
        Some(v) => Some(v.as_str()),
        None => None,
    };
    wire::compute_receipt_blake3_with_bound(i, ds, as_s, cb)
}

#[doc = "```compile_fail,E0451\nuse noble_pcc::release::ReleaseReceipt; fn f() -> ReleaseReceipt { ReleaseReceipt { b: todo!(), receipt_blake3: todo!() } }\n```"]
#[doc = "```compile_fail,E0277\nuse noble_pcc::release::ReleaseReceipt; fn forge_from_json(raw: &str) -> Result<ReleaseReceipt, serde_json::Error> { serde_json::from_str(raw) }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseReceipt {
    b: ReceiptBody,
    receipt_blake3: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReleaseReceipt {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn receipt_blake3(&self) -> &str {
        self.receipt_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn schema(&self) -> &str {
        self.b.schema.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn subject_kind(&self) -> &str {
        self.b.subject_kind.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn trust_model(&self) -> &str {
        self.b.trust_model.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3(&self) -> &str {
        self.b.artifact_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn claim_id(&self) -> &str {
        self.b.claim_id.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn source_closure_blake3(&self) -> &str {
        self.b.source_closure_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_closure_blake3(&self) -> &str {
        self.b.base_closure_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn export_blake3(&self) -> &str {
        self.b.export_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lean_binary_sha256(&self) -> &str {
        self.b.lean_binary_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn libleanshared_sha256(&self) -> &str {
        self.b.libleanshared_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leanexport_sha256(&self) -> &str {
        self.b.leanexport_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn nanoda_sha256(&self) -> &str {
        self.b.nanoda_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn con_ron_sha256(&self) -> &str {
        self.b.con_ron_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn leanchecker_paranoid_sha256(&self) -> &str {
        self.b.leanchecker_paranoid_sha256.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nanoda_stack_size_bytes(&self) -> u64 {
        self.b.nanoda_stack_size_bytes
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn con_ron_declarations_checked(&self) -> usize {
        self.b.con_ron_declarations_checked
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> {
        self.b.statement_authority
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> VerificationDepth {
        self.b.verification_depth
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certified_bound_blake3(&self) -> Option<&str> {
        match &self.b.certified_bound_blake3 {
            Some(s) => Some(s.as_str()),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms(&self) -> &[String] {
        self.b.axioms.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        self.b.write_json_fields(w);
        w.field_str("receipt_blake3", self.receipt_blake3.as_str());
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> String {
        let mut w = JsonWriter::new(false);
        self.write_json(&mut w);
        w.finish()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string_pretty(&self) -> String {
        let mut w = JsonWriter::new(true);
        self.write_json(&mut w);
        w.finish()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn build(ev: &ReleaseEvidence, cb: Option<String>) -> RRes<Self> {
        let (st, cnt, rks, digs) = ev.mint_args();
        let tc = ev.tc();
        let vd = ev.verification_depth();
        let sa = ev.statement_authority();
        let w = match verify_receipt_mint_args(st, cnt, rks, [true, cb.is_some()], digs) {
            Ok(v) => v,
            Err(e) => return Err(pce(e)),
        };
        let ar = hex32(&w.artifact_blake3());
        let cl = hex32(&w.claim_id());
        let bc = hex32(&w.base_closure_blake3());
        let ex = hex32(&w.export_blake3());
        let mut ax: Vec<String> = Vec::new();
        let src_ax = ev.axioms();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= src_ax@.len(), decreases src_ax@.len() - i))]
        while i < src_ax.len() {
            ax.push(src_ax[i].clone());
            i = i + 1;
        }
        let b = ReceiptBody {
            schema: RELEASE_RECEIPT_SCHEMA.to_owned(),
            subject_kind: ev.subject().kind_tag().to_owned(),
            trust_model: RELEASE_TRUST_MODEL.to_owned(),
            verification_depth: vd,
            statement_authority: sa,
            certified_bound_blake3: cb,
            artifact_blake3: ar,
            claim_id: cl,
            source_closure_blake3: bc.clone(),
            base_closure_blake3: bc,
            export_blake3: ex,
            lean_binary_sha256: tc.lean_binary_sha256().to_owned(),
            libleanshared_sha256: tc.libleanshared_sha256().to_owned(),
            leanexport_sha256: tc.leanexport_sha256().to_owned(),
            nanoda_sha256: tc.nanoda_sha256().to_owned(),
            con_ron_sha256: tc.con_ron_sha256().to_owned(),
            leanchecker_paranoid_sha256: tc.leanchecker_paranoid_sha256().to_owned(),
            nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
            con_ron_declarations_checked: cnt[1],
            axioms: ax,
        };
        let cb_ref = match &b.certified_bound_blake3 {
            Some(s) => Some(s.as_str()),
            None => None,
        };
        let receipt_blake3 = compute_receipt_blake3_with_bound(b.rdig(), Some(vd), sa, cb_ref);
        Ok(Self { b, receipt_blake3 })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_evidence(ev: &ReleaseEvidence) -> RRes<Self> {
        Self::build(ev, None)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_evidence_with_proven_bound(ev: &ReleaseEvidence, b: &ProvenBound) -> RRes<Self> {
        let (f4, d2, ms) = ev.bound_args(b.theorem_ref());
        let cl = d2[0];
        let ar = d2[1];
        let cb = compute_proven_bound_commitment(&cl, &ar, b);
        let bc = match b.expr() {
            BoundExpr::Const(v) => Some(*v),
            _ => None,
        };
        let f = [
            f4[0],
            f4[1],
            f4[2],
            f4[3],
            ms.is_some(),
            matches!(b.unit(), ResourceUnit::StackBytes),
            matches!(b.accounting_rule(), AccountingRule::StaticPeakStackBytes),
            matches!(*b.execution_model(), Em::X86_64StoreWorld),
            b.input_domain().params.is_empty(),
            bc.is_some(),
        ];
        let ms_v = match ms {
            Some(v) => v,
            None => 0u64,
        };
        let bc_v = match bc {
            Some(v) => v,
            None => 0u64,
        };
        let inp = build_proven_bound_input(f, [cl, ar, cb], [ms_v, bc_v]);
        match validate_proven_bound_non_forgery(&inp) {
            Ok(()) => {}
            Err(e) => return Err(pce(map_proven_bound_non_forgery_err(e))),
        }
        let bw = match verify_receipt_proven_bound_custody(&inp) {
            Ok(v) => v,
            Err(e) => return Err(pce(e)),
        };
        let cb_hex = if bw.has_certified_bound() {
            Some(hex32(&bw.receipt_blake3()))
        } else {
            None
        };
        Self::build(ev, cb_hex)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatValidatedUnreplayed(
    UntrustedReceipt,
    VerificationDepth,
    Option<OptionBStatementAuthority>,
    B3,
    B3,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FormatValidatedUnreplayed {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn subject_kind(&self) -> &str {
        self.0.subject_kind.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn trust_model(&self) -> &str {
        self.0.trust_model.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn source_closure_blake3(&self) -> &str {
        self.0.source_closure_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn base_closure_blake3(&self) -> &str {
        self.0.base_closure_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn receipt_blake3(&self) -> &str {
        self.0.receipt_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> VerificationDepth {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3(&self) -> &B3 {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn claim_id(&self) -> &B3 {
        &self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certified_bound_blake3(&self) -> Option<&str> {
        match &self.0.certified_bound_blake3 {
            Some(s) => Some(s.as_str()),
            None => None,
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn con_ron_declarations_checked(&self) -> usize {
        self.0.con_ron_declarations_checked
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3_hex(&self) -> String {
        hex32(&self.3)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn claim_id_hex(&self) -> String {
        hex32(&self.4)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn is_live_replayed(&self) -> bool {
        receipt_state_is_admitted(classify_receipt_evidence(
            Ek::OfflineFormatRevalidated,
            false,
        ))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn axioms_all_permitted(axs: &[String], perm: &[String]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= axs@.len(), decreases axs@.len() - i))]
    while i < axs.len() {
        let mut found = false;
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= perm@.len(), i < axs@.len(), decreases perm@.len() - j))]
        while j < perm.len() {
            if axs[i].as_str() == perm[j].as_str() {
                found = true;
            }
            j = j + 1;
        }
        if !found {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn axioms_all_unique(axs: &[String]) -> bool {
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= axs@.len(), decreases axs@.len() - i))]
    while i < axs.len() {
        if !seen.insert(axs[i].clone()) {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_bytes<'a>(o: &'a Option<String>) -> Option<&'a [u8]> {
    match o {
        Some(s) => Some(s.as_str().as_bytes()),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl UntrustedReceipt {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn revalidate_custody(
        &self,
        p: &ReleasePolicy,
        ea: B3,
        ec: B3,
    ) -> RRes<(FormatValidatedUnreplayed, VerifiedReceiptCustodyWitness)> {
        let pd = match &self.verification_depth {
            Some(raw) => Some(VerificationDepth::parse_strict(raw.as_str())?),
            None => None,
        };
        let pa = match &self.statement_authority {
            Some(raw) => Some(OptionBStatementAuthority::parse_strict(raw.as_str())?),
            None => None,
        };
        let cb_ref = match &self.certified_bound_blake3 {
            Some(s) => Some(s.as_str()),
            None => None,
        };
        let cmp = compute_receipt_blake3_with_bound(self.rdig(), pd, pa, cb_ref);
        let ss: [&[u8]; 6] = [
            self.schema.as_str().as_bytes(),
            self.subject_kind.as_str().as_bytes(),
            self.trust_model.as_str().as_bytes(),
            p.expected_trust_model.as_str().as_bytes(),
            cmp.as_str().as_bytes(),
            self.receipt_blake3.as_str().as_bytes(),
        ];
        let oo: [Option<&[u8]>; 3] = [
            opt_bytes(&self.verification_depth),
            opt_bytes(&self.statement_authority),
            opt_bytes(&self.certified_bound_blake3),
        ];
        let ff = [
            matches!(
                p.statement_authority_policy,
                StatementAuthorityPolicy::RequireConsumerGenerated
            ),
            p.pins_ok(self),
            axioms_all_permitted(self.axioms.as_slice(), p.permitted_axioms.as_slice()),
            axioms_all_unique(self.axioms.as_slice()),
        ];
        let u = [
            self.nanoda_stack_size_bytes,
            p.required_nanoda_stack_size_bytes,
        ];
        let n = [self.con_ron_declarations_checked, self.axioms.len()];
        let w = match verify_untrusted_receipt_args(ss, oo, self.dig_bytes(), u, n, ff, [ea, ec]) {
            Ok(v) => v,
            Err(e) => return Err(pce(e)),
        };
        let depth = match pd {
            Some(v) => v,
            None => VerificationDepth::StatementChecked,
        };
        let fv =
            FormatValidatedUnreplayed(self.clone(), depth, pa, w.artifact_blake3(), w.claim_id());
        Ok((fv, w))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn revalidate_against(
        &self,
        p: &ReleasePolicy,
        ea: B3,
        ec: B3,
    ) -> RRes<FormatValidatedUnreplayed> {
        let (fv, _) = self.revalidate_custody(p, ea, ec)?;
        Ok(fv)
    }
}

#[doc = "```compile_fail,E0451\nuse noble_pcc::release::receipt::VerifiedLmsReceiptSignature as V; fn f() -> V { V { offline_non_live_authentication: todo!(), live_replayed: todo!(), subject_kind: todo!(), trust_model: todo!(), verification_depth: todo!(), statement_authority: todo!(), receipt_blake3: todo!(), artifact_blake3: todo!(), claim_id: todo!(), signature_kind: todo!(), lms_signature: todo!() } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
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

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedLmsReceiptSignature {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn subject_kind(&self) -> &str {
        self.subject_kind.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn trust_model(&self) -> &str {
        self.trust_model.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn receipt_blake3(&self) -> &str {
        self.receipt_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3(&self) -> &str {
        self.artifact_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn claim_id(&self) -> &str {
        self.claim_id.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn signature_kind(&self) -> &str {
        self.signature_kind.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn live_replayed(&self) -> bool {
        self.live_replayed
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_live_replayed(&self) -> bool {
        self.live_replayed
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn offline_non_live_authentication(&self) -> bool {
        self.offline_non_live_authentication
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> VerificationDepth {
        self.verification_depth
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> {
        self.statement_authority
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn lms_signature(&self) -> &VerifiedLmsSignature {
        &self.lms_signature
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json_fields(&self, w: &mut JsonWriter) {
        w.field_bool(
            "offline_non_live_authentication",
            self.offline_non_live_authentication,
        );
        w.field_bool("live_replayed", self.live_replayed);
        w.field_str("subject_kind", self.subject_kind.as_str());
        w.field_str("trust_model", self.trust_model.as_str());
        w.field_str("verification_depth", self.verification_depth.as_str());
        let sa_opt = match self.statement_authority {
            Some(v) => Some(v.as_str()),
            None => None,
        };
        w.field_opt_str("statement_authority", sa_opt, false);
        w.field_str("receipt_blake3", self.receipt_blake3.as_str());
        w.field_str("artifact_blake3", self.artifact_blake3.as_str());
        w.field_str("claim_id", self.claim_id.as_str());
        w.field_str("signature_kind", self.signature_kind.as_str());
        self.lms_signature.write_json_field("lms_signature", w);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        self.write_json_fields(w);
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedLmsSignedReceiptEnvelope {
    pub schema: String,
    pub signature_kind: String,
    pub lms_signature_hex: String,
    pub receipt: UntrustedReceipt,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl UntrustedLmsSignedReceiptEnvelope {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 4] = ["schema", "signature_kind", "lms_signature_hex", "receipt"];
        obj.check_keys(&allowed)?;
        let rcpt_val = obj.req("receipt")?;
        let rcpt_map = rcpt_val.as_object()?;
        let rcpt = UntrustedReceipt::from_json_obj(DecodeObj::new(rcpt_map))?;
        Ok(Self {
            schema: obj.string("schema")?,
            signature_kind: obj.string("signature_kind")?,
            lms_signature_hex: obj.string("lms_signature_hex")?,
            receipt: rcpt,
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_lms_signed_release_receipt(
    env: &UntrustedLmsSignedReceiptEnvelope,
    pk: &LmsPublicKey,
    pol: &ReleasePolicy,
    ea: B3,
    ec: B3,
) -> RRes<VerifiedLmsReceiptSignature> {
    let sc = env.schema.as_str().as_bytes();
    let sk = env.signature_kind.as_str().as_bytes();
    match validate_lms_receipt_envelope_header(sc, sk) {
        Ok(()) => {}
        Err(e) => return Err(pce(e)),
    }
    let (FormatValidatedUnreplayed(u, vd, sa, _, _), rw) =
        env.receipt.revalidate_custody(pol, ea, ec)?;
    let ew = match verify_lms_receipt_envelope_custody(sc, sk, &rw) {
        Ok(v) => v,
        Err(e) => return Err(pce(e)),
    };
    let msg = canonical_receipt_signing_message(
        &ew.receipt_blake3(),
        &ew.artifact_blake3(),
        &ew.claim_id(),
    );
    let sig = match LmsSignature::from_hex(env.lms_signature_hex.as_str()) {
        Ok(v) => v,
        Err(e) => return Err(dn(e.code, e.message)),
    };
    let lms_signature = match verify_lms_signature(pk, &sig, msg.as_slice()) {
        Ok(v) => v,
        Err(e) => return Err(dn(e.code, e.message)),
    };
    Ok(VerifiedLmsReceiptSignature {
        offline_non_live_authentication: ew.offline_non_live_authentication(),
        live_replayed: ew.live_replayed(),
        subject_kind: u.subject_kind,
        trust_model: u.trust_model,
        verification_depth: vd,
        statement_authority: sa,
        receipt_blake3: u.receipt_blake3,
        artifact_blake3: u.artifact_blake3,
        claim_id: u.claim_id,
        signature_kind: env.signature_kind.clone(),
        lms_signature,
    })
}
