use super::{
    check::*, custody::*, dn, hex32, option_b_sandbox::PINNED_PERMITTED_AXIOM_MERKLE_PINS,
    receipt::*, spec_manifest::VerifiedSpecProfileManifest, RRes,
};
use crate::{
    strict_json::{
        map_decode_err, parse_strict_json_object, DecodeObj, DecodeObjError, StrictJsonError,
    },
    HashBuf,
};
use alloc::{borrow::ToOwned, string::String, vec::Vec};
pub use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::*;
use noble_verify_core::ports::JsonWriter;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod probe;

type B3 = [u8; 32];

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn trim_ascii<'a>(s: &'a str) -> &'a str {
    let b = s.as_bytes();
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= b@.len(), decreases b@.len() - lo))]
    while lo < b.len() && (b[lo] == 0x20u8 || b[lo] == 0x09u8 || b[lo] == 0x0Au8 || b[lo] == 0x0Du8)
    {
        lo = lo + 1;
    }
    let mut hi = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= hi <= b@.len(), decreases hi - lo))]
    while hi > lo
        && (b[hi - 1] == 0x20u8
            || b[hi - 1] == 0x09u8
            || b[hi - 1] == 0x0Au8
            || b[hi - 1] == 0x0Du8)
    {
        hi = hi - 1;
    }
    if lo <= hi && hi <= s.len() && s.is_char_boundary(lo) && s.is_char_boundary(hi) {
        let (_, tail) = s.split_at(lo);
        let len = hi - lo;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return mid;
        }
    }
    ""
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_vec_eq(a: &[String], b: &[String]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= a@.len(), a@.len() == b@.len(), decreases a@.len() - i))]
    while i < a.len() {
        if a[i].as_str() != b[i].as_str() {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn pe(e: PccReceiptLedgerError) -> ReleaseDenial {
    let c = e.error_code();
    let msg = if matches!(e, PccReceiptLedgerError::BoundaryInvalidInput) {
        ">0 obligations"
    } else {
        c
    };
    dn(c, msg.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res.is_ok() ==> noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::spec_valid_axiom_mask(res.unwrap()),
))]
fn ax_m(axs: &[String]) -> RRes<u8> {
    let mut m: u8 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= axs@.len(),
            noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::spec_valid_axiom_mask(m),
        decreases axs@.len() - i,
    ))]
    while i < axs.len() {
        let a = axs[i].as_str();
        m = match validate_permitted_axiom_and_set_bit(m, a.as_bytes()) {
            Ok(v) => v,
            Err(e) => return Err(dn(e.error_code(), a.to_owned())),
        };
        i = i + 1;
    }
    Ok(m)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ax_v(m: u8) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= 3, decreases 3 - i))]
    while i < 3 {
        if axiom_mask_contains(m, i) {
            out.push(PCC_SORTED_PERMITTED_AXIOMS[i].to_owned());
        }
        i = i + 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn vc_t(v: &VermilionCoreBoundarySummary) -> (&[u8], &[u8], bool, Option<bool>, bool, [u64; 4]) {
    (
        trim_ascii(v.status.as_str()).as_bytes(),
        v.solver_provenance_status.as_str().as_bytes(),
        v.all_target_modules_fully_verified,
        v.z3_used_for_lean_verified_obligations,
        v.zero_smt_discharge_modules.is_empty(),
        [
            v.total_obligations,
            v.passed_obligations,
            v.audited_verified_functions,
            v.audited_verified_obligations,
        ],
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn validate_vermilion_summary(v: &VermilionCoreBoundarySummary) -> RRes<()> {
    match verify_vermilion_tuple(vc_t(v)) {
        Ok(()) => Ok(()),
        Err(e) => Err(pe(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VerificationTier {
    T1NativeBytes,
    T1RtlHardware,
    T2PortableBytecode,
    T3AccelIr,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerificationTier {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::T1NativeBytes => "T1_NATIVE_BYTES",
            Self::T1RtlHardware => "T1_RTL_HARDWARE",
            Self::T2PortableBytecode => "T2_PORTABLE_BYTECODE",
            Self::T3AccelIr => "T3_ACCEL_IR",
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn parse_str(s: &str) -> Result<Self, DecodeObjError> {
        if s == "T1_NATIVE_BYTES" {
            Ok(Self::T1NativeBytes)
        } else if s == "T1_RTL_HARDWARE" {
            Ok(Self::T1RtlHardware)
        } else if s == "T2_PORTABLE_BYTECODE" {
            Ok(Self::T2PortableBytecode)
        } else if s == "T3_ACCEL_IR" {
            Ok(Self::T3AccelIr)
        } else {
            Err(DecodeObjError::Bad("invalid verification_tier".to_owned()))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FourLayerIdentity {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub ssa_blake3: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl FourLayerIdentity {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hf(&self, h: &mut HashBuf) {
        h.lstr0(self.spec_id.as_str());
        h.lstr0(self.contract_id.as_str());
        h.lstr0(self.abi_id.as_str());
        h.lstr0(self.artifact_blake3.as_str());
        h.lstr0(self.ssa_blake3.as_str());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 5] = [
            "spec_id",
            "contract_id",
            "abi_id",
            "artifact_blake3",
            "ssa_blake3",
        ];
        obj.check_keys(&allowed)?;
        Ok(Self {
            spec_id: obj.string("spec_id")?,
            contract_id: obj.string("contract_id")?,
            abi_id: obj.string("abi_id")?,
            artifact_blake3: obj.string("artifact_blake3")?,
            ssa_blake3: obj.string("ssa_blake3")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        w.field_str("spec_id", self.spec_id.as_str());
        w.field_str("contract_id", self.contract_id.as_str());
        w.field_str("abi_id", self.abi_id.as_str());
        w.field_str("artifact_blake3", self.artifact_blake3.as_str());
        w.field_str("ssa_blake3", self.ssa_blake3.as_str());
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedAxiomEntry {
    pub axiom_name: String,
    pub merkle_pin_blake3: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl PinnedAxiomEntry {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hf(&self, h: &mut HashBuf) {
        h.lstr0(self.axiom_name.as_str());
        h.lstr0(self.merkle_pin_blake3.as_str());
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 2] = ["axiom", "merkle_pin_blake3"];
        obj.check_keys(&allowed)?;
        Ok(Self {
            axiom_name: obj.string("axiom")?,
            merkle_pin_blake3: obj.string("merkle_pin_blake3")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("axiom", self.axiom_name.as_str());
        w.field_str("merkle_pin_blake3", self.merkle_pin_blake3.as_str());
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compiled_in_permitted_axiom_entries() -> Vec<PinnedAxiomEntry> {
    let mut out: Vec<PinnedAxiomEntry> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= 3, decreases 3 - i))]
    while i < PINNED_PERMITTED_AXIOM_MERKLE_PINS.len() {
        let (a, p) = PINNED_PERMITTED_AXIOM_MERKLE_PINS[i];
        out.push(PinnedAxiomEntry {
            axiom_name: a.to_owned(),
            merkle_pin_blake3: p.to_owned(),
        });
        i = i + 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenObligation {
    pub claim_id: String,
    pub subject_kind: String,
    pub target_theorem: String,
    pub trust_model: String,
    pub verification_depth: String,
    pub statement_authority: Option<String>,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub preflight_checked: bool,
    pub receipt_blake3: String,
    pub manifest_blake3: Option<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ProvenObligation {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hf(&self, h: &mut HashBuf) {
        h.lstr0(self.claim_id.as_str());
        h.lstr0(self.subject_kind.as_str());
        h.lstr0(self.target_theorem.as_str());
        h.lstr0(self.trust_model.as_str());
        h.lstr0(self.verification_depth.as_str());
        let sa = match &self.statement_authority {
            Some(s) => Some(s.as_str()),
            None => None,
        };
        h.opt_str(sa, true);
        h.u64(self.nanoda_stack_size_bytes);
        h.raw(&[if self.con_ron_passed { 1u8 } else { 0u8 }]);
        h.raw(&[if self.leanchecker_paranoid_passed {
            1u8
        } else {
            0u8
        }]);
        h.raw(&[if self.preflight_checked { 1u8 } else { 0u8 }]);
        h.lstr0(self.receipt_blake3.as_str());
        let mb = match &self.manifest_blake3 {
            Some(s) => Some(s.as_str()),
            None => None,
        };
        h.opt_str(mb, true);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 12] = [
            "claim_id",
            "subject_kind",
            "target_theorem",
            "trust_model",
            "verification_depth",
            "statement_authority",
            "nanoda_stack_size_bytes",
            "con_ron_passed",
            "leanchecker_paranoid_passed",
            "preflight_checked",
            "receipt_blake3",
            "manifest_blake3",
        ];
        obj.check_keys(&allowed)?;
        Ok(Self {
            claim_id: obj.string("claim_id")?,
            subject_kind: obj.string("subject_kind")?,
            target_theorem: obj.string("target_theorem")?,
            trust_model: obj.string("trust_model")?,
            verification_depth: obj.string("verification_depth")?,
            statement_authority: obj.opt_string("statement_authority")?,
            nanoda_stack_size_bytes: obj.u64("nanoda_stack_size_bytes")?,
            con_ron_passed: obj.bool_val("con_ron_passed")?,
            leanchecker_paranoid_passed: obj.bool_val("leanchecker_paranoid_passed")?,
            preflight_checked: obj.bool_val("preflight_checked")?,
            receipt_blake3: obj.string("receipt_blake3")?,
            manifest_blake3: obj.opt_string("manifest_blake3")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        w.field_str("claim_id", self.claim_id.as_str());
        w.field_str("subject_kind", self.subject_kind.as_str());
        w.field_str("target_theorem", self.target_theorem.as_str());
        w.field_str("trust_model", self.trust_model.as_str());
        w.field_str("verification_depth", self.verification_depth.as_str());
        if let Some(sa) = &self.statement_authority {
            w.field_str("statement_authority", sa.as_str());
        }
        w.field_u64("nanoda_stack_size_bytes", self.nanoda_stack_size_bytes);
        w.field_bool("con_ron_passed", self.con_ron_passed);
        w.field_bool(
            "leanchecker_paranoid_passed",
            self.leanchecker_paranoid_passed,
        );
        w.field_bool("preflight_checked", self.preflight_checked);
        w.field_str("receipt_blake3", self.receipt_blake3.as_str());
        let mb = match &self.manifest_blake3 {
            Some(s) => Some(s.as_str()),
            None => None,
        };
        w.field_opt_str("manifest_blake3", mb, false);
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VermilionCoreBoundarySummary {
    pub status: String,
    pub all_target_modules_fully_verified: bool,
    pub z3_used_for_lean_verified_obligations: Option<bool>,
    pub solver_provenance_status: String,
    pub zero_smt_discharge_modules: Vec<String>,
    pub total_obligations: u64,
    pub passed_obligations: u64,
    pub audited_verified_functions: u64,
    pub audited_verified_obligations: u64,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VermilionCoreBoundarySummary {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hf(&self, h: &mut HashBuf) {
        h.lstr0(self.status.as_str());
        h.raw(&[if self.all_target_modules_fully_verified {
            1u8
        } else {
            0u8
        }]);
        h.raw(&[
            z3_usage_from_option_bool(self.z3_used_for_lean_verified_obligations).digest_byte(),
        ]);
        h.lstr0(self.solver_provenance_status.as_str());
        h.strs(self.zero_smt_discharge_modules.as_slice(), true);
        h.u64(self.total_obligations);
        h.u64(self.passed_obligations);
        h.u64(self.audited_verified_functions);
        h.u64(self.audited_verified_obligations);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 9] = [
            "status",
            "all_target_modules_fully_verified",
            "z3_used_for_lean_verified_obligations",
            "solver_provenance_status",
            "zero_smt_discharge_modules",
            "total_obligations",
            "passed_obligations",
            "audited_verified_functions",
            "audited_verified_obligations",
        ];
        obj.check_keys(&allowed)?;
        Ok(Self {
            status: obj.string("status")?,
            all_target_modules_fully_verified: obj.bool_val("all_target_modules_fully_verified")?,
            z3_used_for_lean_verified_obligations: obj
                .opt_bool("z3_used_for_lean_verified_obligations")?,
            solver_provenance_status: obj.string("solver_provenance_status")?,
            zero_smt_discharge_modules: obj.str_vec("zero_smt_discharge_modules")?,
            total_obligations: obj.u64("total_obligations")?,
            passed_obligations: obj.u64("passed_obligations")?,
            audited_verified_functions: obj.u64("audited_verified_functions")?,
            audited_verified_obligations: obj.u64("audited_verified_obligations")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        w.field_str("status", self.status.as_str());
        w.field_bool(
            "all_target_modules_fully_verified",
            self.all_target_modules_fully_verified,
        );
        match self.z3_used_for_lean_verified_obligations {
            Some(b) => w.field_bool("z3_used_for_lean_verified_obligations", b),
            None => w.field_null("z3_used_for_lean_verified_obligations"),
        }
        w.field_str(
            "solver_provenance_status",
            self.solver_provenance_status.as_str(),
        );
        w.field_str_slice(
            "zero_smt_discharge_modules",
            self.zero_smt_discharge_modules.as_slice(),
        );
        w.field_u64("total_obligations", self.total_obligations);
        w.field_u64("passed_obligations", self.passed_obligations);
        w.field_u64(
            "audited_verified_functions",
            self.audited_verified_functions,
        );
        w.field_u64(
            "audited_verified_obligations",
            self.audited_verified_obligations,
        );
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidualTcbDisclosure {
    pub unverified_text_bytes: u64,
    pub isa_required: Vec<String>,
    pub vermilion_core_zero_smt_discharge_modules: Vec<String>,
    pub residual_assumptions: Vec<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ResidualTcbDisclosure {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn hf(&self, h: &mut HashBuf) {
        h.u64(self.unverified_text_bytes);
        h.strs(self.isa_required.as_slice(), true);
        h.strs(
            self.vermilion_core_zero_smt_discharge_modules.as_slice(),
            true,
        );
        h.strs(self.residual_assumptions.as_slice(), true);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 4] = [
            "unverified_text_bytes",
            "isa_required",
            "vermilion_core_zero_smt_discharge_modules",
            "residual_assumptions",
        ];
        obj.check_keys(&allowed)?;
        Ok(Self {
            unverified_text_bytes: obj.u64("unverified_text_bytes")?,
            isa_required: obj.str_vec("isa_required")?,
            vermilion_core_zero_smt_discharge_modules: obj
                .str_vec("vermilion_core_zero_smt_discharge_modules")?,
            residual_assumptions: obj.str_vec("residual_assumptions")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_json_field(&self, key: &str, w: &mut JsonWriter) {
        w.field_begin_obj(key);
        w.field_u64("unverified_text_bytes", self.unverified_text_bytes);
        w.field_str_slice("isa_required", self.isa_required.as_slice());
        w.field_str_slice(
            "vermilion_core_zero_smt_discharge_modules",
            self.vermilion_core_zero_smt_discharge_modules.as_slice(),
        );
        w.field_str_slice("residual_assumptions", self.residual_assumptions.as_slice());
        w.end_obj();
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedPreflightToken(());

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreflightEvidence {
    NotChecked,
    Checked(VerifiedPreflightToken),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegacyStatementToken(());

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedPreflightToken {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn from_verified_receipt(_r: &ReleaseReceipt) -> Self {
        Self(())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LegacyStatementToken {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_legacy_receipt(r: &ReleaseReceipt) -> RRes<Self> {
        let sa = match r.statement_authority() {
            Some(a) => a as u8,
            None => 0u8,
        };
        match validate_legacy_statement_token_policy(
            r.subject_kind().as_bytes(),
            r.verification_depth() as u8,
            sa,
        ) {
            Ok(()) => Ok(Self(())),
            Err(e) => Err(pe(e)),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryObligationContext {
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub ssa_blake3: B3,
    pub target_theorem: String,
    pub verification_tier: VerificationTier,
    pub preflight: PreflightEvidence,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub struct BoundaryLedgerDigestInput<'a> {
    pub schema: &'a str,
    pub identity: &'a FourLayerIdentity,
    pub proven: &'a ProvenObligation,
    pub permitted_axioms: &'a [PinnedAxiomEntry],
    pub declared_axioms: &'a [String],
    pub vermilion_core: &'a VermilionCoreBoundarySummary,
    pub residual_tcb: &'a ResidualTcbDisclosure,
    pub verification_tier: VerificationTier,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
struct BoundaryLedgerBody {
    schema: String,
    identity: FourLayerIdentity,
    proven: ProvenObligation,
    permitted_axioms: Vec<PinnedAxiomEntry>,
    declared_axioms: Vec<String>,
    vermilion_core: VermilionCoreBoundarySummary,
    residual_tcb: ResidualTcbDisclosure,
    verification_tier: VerificationTier,
    ledger_blake3: String,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BoundaryLedgerBody {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn digest(&self) -> String {
        compute_boundary_ledger_blake3(&BoundaryLedgerDigestInput {
            schema: self.schema.as_str(),
            identity: &self.identity,
            proven: &self.proven,
            permitted_axioms: self.permitted_axioms.as_slice(),
            declared_axioms: self.declared_axioms.as_slice(),
            vermilion_core: &self.vermilion_core,
            residual_tcb: &self.residual_tcb,
            verification_tier: self.verification_tier,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from_json_obj(obj: DecodeObj<'_>) -> Result<Self, DecodeObjError> {
        let allowed: [&str; 9] = [
            "schema",
            "identity",
            "verification_tier",
            "proven",
            "permitted_axioms",
            "declared_axioms",
            "vermilion_core",
            "residual_tcb",
            "ledger_blake3",
        ];
        obj.check_keys(&allowed)?;
        let id =
            FourLayerIdentity::from_json_obj(DecodeObj::new(obj.req("identity")?.as_object()?))?;
        let vt = VerificationTier::parse_str(obj.string("verification_tier")?.as_str())?;
        let pr = ProvenObligation::from_json_obj(DecodeObj::new(obj.req("proven")?.as_object()?))?;
        let pax_arr = obj.arr("permitted_axioms")?;
        let mut pax: Vec<PinnedAxiomEntry> = Vec::new();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= pax_arr@.len(), decreases pax_arr@.len() - i))]
        while i < pax_arr.len() {
            pax.push(PinnedAxiomEntry::from_json_obj(DecodeObj::new(
                pax_arr[i].as_object()?,
            ))?);
            i = i + 1;
        }
        let vc = VermilionCoreBoundarySummary::from_json_obj(DecodeObj::new(
            obj.req("vermilion_core")?.as_object()?,
        ))?;
        let rt = ResidualTcbDisclosure::from_json_obj(DecodeObj::new(
            obj.req("residual_tcb")?.as_object()?,
        ))?;
        Ok(Self {
            schema: obj.string("schema")?,
            identity: id,
            proven: pr,
            permitted_axioms: pax,
            declared_axioms: obj.str_vec("declared_axioms")?,
            vermilion_core: vc,
            residual_tcb: rt,
            verification_tier: vt,
            ledger_blake3: obj.string("ledger_blake3")?,
        })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_json_fields(&self, w: &mut JsonWriter) {
        w.field_str("schema", self.schema.as_str());
        self.identity.write_json_field("identity", w);
        w.field_str("verification_tier", self.verification_tier.as_str());
        self.proven.write_json_field("proven", w);
        w.field_begin_arr("permitted_axioms");
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.permitted_axioms@.len(), decreases self.permitted_axioms@.len() - i))]
        while i < self.permitted_axioms.len() {
            self.permitted_axioms[i].write_json(w);
            i = i + 1;
        }
        w.end_arr();
        w.field_str_slice("declared_axioms", self.declared_axioms.as_slice());
        self.vermilion_core.write_json_field("vermilion_core", w);
        self.residual_tcb.write_json_field("residual_tcb", w);
        w.field_str("ledger_blake3", self.ledger_blake3.as_str());
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_boundary_ledger_blake3(inp: &BoundaryLedgerDigestInput<'_>) -> String {
    let BoundaryLedgerDigestInput {
        schema,
        identity,
        verification_tier,
        proven,
        permitted_axioms,
        declared_axioms,
        vermilion_core,
        residual_tcb,
    } = *inp;
    let mut h = HashBuf::new(BOUNDARY_LEDGER_DIGEST_DOMAIN);
    h.lstr0(schema);
    identity.hf(&mut h);
    h.lstr0(verification_tier.as_str());
    proven.hf(&mut h);
    h.u64(permitted_axioms.len() as u64);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= permitted_axioms@.len(), decreases permitted_axioms@.len() - i))]
    while i < permitted_axioms.len() {
        permitted_axioms[i].hf(&mut h);
        i = i + 1;
    }
    h.strs(declared_axioms, true);
    vermilion_core.hf(&mut h);
    residual_tcb.hf(&mut h);
    h.hex()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBoundLedgerContext(
    FourLayerIdentity,
    VerificationTier,
    ProvenObligation,
    Vec<String>,
    u8,
    bool,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ClaimBoundLedgerContext {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn bind(
        r: &ReleaseReceipt,
        m: &VerifiedSpecProfileManifest,
        ctx: BoundaryObligationContext,
    ) -> RRes<Self> {
        Self::bind_inner(r, Some(m), ctx, false)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn identity(&self) -> &FourLayerIdentity {
        &self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_tier(&self) -> VerificationTier {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proven(&self) -> &ProvenObligation {
        &self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn declared_axioms(&self) -> &[String] {
        self.3.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn bind_inner(
        r: &ReleaseReceipt,
        man: Option<&VerifiedSpecProfileManifest>,
        ctx: BoundaryObligationContext,
        leg: bool,
    ) -> RRes<Self> {
        let s = ctx.spec_id;
        let c = ctx.contract_id;
        let a = ctx.abi_id;
        let b = ctx.ssa_blake3;
        let t = ctx.target_theorem;
        let vt = ctx.verification_tier;
        let pf = ctx.preflight;
        let vd = r.verification_depth();
        let sa = r.statement_authority();
        let cr = r.con_ron_declarations_checked();
        let (mf, ma) = match man {
            Some(m) => {
                let sc = m.semantics_closure_blake3();
                let ms = hex32(sc);
                let ok = noble_pcc_elf_core::pqc_lms_core::ct_root_eq(m.spec_id(), &s)
                    && noble_pcc_elf_core::pqc_lms_core::ct_root_eq(m.contract_id(), &c)
                    && noble_pcc_elf_core::pqc_lms_core::ct_root_eq(m.abi_id(), &a);
                let cl0 = r.source_closure_blake3() == ms.as_str();
                let cl1 = r.base_closure_blake3() == ms.as_str();
                (
                    [leg, true, ok, cl0, cl1],
                    Some((sc, m.target_theorem_ast_blake3())),
                )
            }
            None => ([leg, false, false, false, false], None),
        };
        let ss: [&[u8]; 6] = [
            trim_ascii(t.as_str()).as_bytes(),
            r.trust_model().as_bytes(),
            r.subject_kind().as_bytes(),
            r.artifact_blake3().as_bytes(),
            r.claim_id().as_bytes(),
            t.as_str().as_bytes(),
        ];
        let sa_u8 = match sa {
            Some(x) => x as u8,
            None => 0u8,
        };
        let ax_mask = match ax_m(r.axioms()) {
            Ok(v) => v,
            Err(_) => 255u8,
        };
        let u = (r.nanoda_stack_size_bytes(), cr, vd as u8, sa_u8, ax_mask);
        let w = match verify_boundary_claim_with_manifest(ss, u, mf, [&s, &c, &a, &b], ma) {
            Ok(v) => v,
            Err(e) => return Err(pe(e)),
        };
        let mk = w.declared_axiom_mask();
        let id = FourLayerIdentity {
            spec_id: hex32(&s),
            contract_id: hex32(&c),
            abi_id: hex32(&a),
            artifact_blake3: r.artifact_blake3().to_owned(),
            ssa_blake3: hex32(&b),
        };
        let sa_str = match sa {
            Some(x) => Some(x.as_str().to_owned()),
            None => None,
        };
        let mb_str = match man {
            Some(m) => Some(m.manifest_blake3_hex().to_owned()),
            None => None,
        };
        let po = ProvenObligation {
            claim_id: r.claim_id().to_owned(),
            subject_kind: r.subject_kind().to_owned(),
            target_theorem: t,
            trust_model: r.trust_model().to_owned(),
            verification_depth: vd.as_str().to_owned(),
            statement_authority: sa_str,
            nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
            con_ron_passed: cr > 0,
            leanchecker_paranoid_passed: true,
            preflight_checked: matches!(pf, PreflightEvidence::Checked(_)),
            receipt_blake3: r.receipt_blake3().to_owned(),
            manifest_blake3: mb_str,
        };
        Ok(ClaimBoundLedgerContext(
            id,
            vt,
            po,
            ax_v(mk),
            mk,
            w.is_option_b(),
        ))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryAuditLedger {
    body: BoundaryLedgerBody,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl BoundaryAuditLedger {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_tier(&self) -> VerificationTier {
        self.body.verification_tier
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn schema(&self) -> &str {
        self.body.schema.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn identity(&self) -> &FourLayerIdentity {
        &self.body.identity
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proven(&self) -> &ProvenObligation {
        &self.body.proven
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn permitted_axioms(&self) -> &[PinnedAxiomEntry] {
        self.body.permitted_axioms.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn declared_axioms(&self) -> &[String] {
        self.body.declared_axioms.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn vermilion_core(&self) -> &VermilionCoreBoundarySummary {
        &self.body.vermilion_core
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn residual_tcb(&self) -> &ResidualTcbDisclosure {
        &self.body.residual_tcb
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ledger_blake3(&self) -> &str {
        self.body.ledger_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        self.body.write_json_fields(w);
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
    pub fn from_claim_bound(
        bound: ClaimBoundLedgerContext,
        vc: VermilionCoreBoundarySummary,
        mut rt: ResidualTcbDisclosure,
    ) -> RRes<Self> {
        let ClaimBoundLedgerContext(identity, verification_tier, proven, declared_axioms, mk, ob) =
            bound;
        if mk > 7u8 {
            return Err(pe(PccReceiptLedgerError::BoundaryInvalidInput));
        }
        let rz_empty = rt.vermilion_core_zero_smt_discharge_modules.is_empty();
        let rz_eq = str_vec_eq(
            rt.vermilion_core_zero_smt_discharge_modules.as_slice(),
            vc.zero_smt_discharge_modules.as_slice(),
        );
        let w = match verify_boundary_audit_tuple(vc_t(&vc), [rz_empty, rz_eq, ob], mk) {
            Ok(v) => v,
            Err(e) => return Err(pe(e)),
        };
        if rz_empty {
            rt.vermilion_core_zero_smt_discharge_modules = vc.zero_smt_discharge_modules.clone();
        }
        let mut body = BoundaryLedgerBody {
            schema: BOUNDARY_LEDGER_SCHEMA.to_owned(),
            identity,
            verification_tier,
            proven,
            permitted_axioms: compiled_in_permitted_axiom_entries(),
            declared_axioms,
            vermilion_core: vc,
            residual_tcb: rt,
            ledger_blake3: String::new(),
        };
        if w.digest_verified() {
            body.ledger_blake3 = body.digest();
        }
        Ok(Self { body })
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_authenticated(
        r: &ReleaseReceipt,
        m: Option<&VerifiedSpecProfileManifest>,
        ctx: BoundaryObligationContext,
        vc: VermilionCoreBoundarySummary,
        res: ResidualTcbDisclosure,
    ) -> RRes<Self> {
        let b = ClaimBoundLedgerContext::bind_inner(r, m, ctx, false)?;
        Self::from_claim_bound(b, vc, res)
    }
    #[doc(hidden)]
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn from_authenticated_legacy_statement(
        r: &ReleaseReceipt,
        _tok: LegacyStatementToken,
        m: Option<&VerifiedSpecProfileManifest>,
        ctx: BoundaryObligationContext,
        vc: VermilionCoreBoundarySummary,
        res: ResidualTcbDisclosure,
    ) -> RRes<Self> {
        let b = ClaimBoundLedgerContext::bind_inner(r, m, ctx, true)?;
        Self::from_claim_bound(b, vc, res)
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedBoundaryLedger {
    offline_digest_verified_only: bool,
    live_replayed: bool,
    body: BoundaryLedgerBody,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedBoundaryLedger {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_tier(&self) -> VerificationTier {
        self.body.verification_tier
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn schema(&self) -> &str {
        self.body.schema.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn identity(&self) -> &FourLayerIdentity {
        &self.body.identity
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proven(&self) -> &ProvenObligation {
        &self.body.proven
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn permitted_axioms(&self) -> &[PinnedAxiomEntry] {
        self.body.permitted_axioms.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn declared_axioms(&self) -> &[String] {
        self.body.declared_axioms.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn vermilion_core(&self) -> &VermilionCoreBoundarySummary {
        &self.body.vermilion_core
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn residual_tcb(&self) -> &ResidualTcbDisclosure {
        &self.body.residual_tcb
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn ledger_blake3(&self) -> &str {
        self.body.ledger_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_offline_digest_verified_only(&self) -> bool {
        self.offline_digest_verified_only
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_live_replayed(&self) -> bool {
        self.live_replayed
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_boundary_ledger_json(raw: &str) -> RRes<VerifiedBoundaryLedger> {
    let e1 = BOUNDARY_JSON_ERR_CODES[0];
    let e2 = BOUNDARY_JSON_ERR_CODES[1];
    let e3 = BOUNDARY_JSON_ERR_CODES[2];
    let map = match parse_strict_json_object(raw) {
        Ok(m) => m,
        Err(StrictJsonError::DuplicateKey(k)) => return Err(dn(e1, k)),
        Err(StrictJsonError::NonObjectRoot) => return Err(dn(e3, "non-object".to_owned())),
        Err(StrictJsonError::Syntax(m)) => return Err(dn(e3, m)),
    };
    let body = match BoundaryLedgerBody::from_json_obj(DecodeObj::new(&map)) {
        Ok(v) => v,
        Err(e) => {
            let (c, m) = map_decode_err(e, e1, e2, e3, "l");
            return Err(ReleaseDenial::new(c, m));
        }
    };
    let cmp = body.digest();
    let pins = if body.permitted_axioms.len() == 3 {
        let a = &body.permitted_axioms[0];
        let b = &body.permitted_axioms[1];
        let c = &body.permitted_axioms[2];
        validate_pinned_axiom_entries([
            (
                a.axiom_name.as_str().as_bytes(),
                a.merkle_pin_blake3.as_str().as_bytes(),
            ),
            (
                b.axiom_name.as_str().as_bytes(),
                b.merkle_pin_blake3.as_str().as_bytes(),
            ),
            (
                c.axiom_name.as_str().as_bytes(),
                c.merkle_pin_blake3.as_str().as_bytes(),
            ),
        ])
    } else {
        false
    };
    let id = &body.identity;
    let pr = &body.proven;
    let vc = &body.vermilion_core;
    let rt = &body.residual_tcb;
    let s: [&[u8]; 7] = [
        body.schema.as_str().as_bytes(),
        pr.subject_kind.as_str().as_bytes(),
        trim_ascii(pr.target_theorem.as_str()).as_bytes(),
        pr.verification_depth.as_str().as_bytes(),
        pr.trust_model.as_str().as_bytes(),
        cmp.as_str().as_bytes(),
        body.ledger_blake3.as_str().as_bytes(),
    ];
    let d: [&[u8]; 8] = [
        id.spec_id.as_str().as_bytes(),
        id.contract_id.as_str().as_bytes(),
        id.abi_id.as_str().as_bytes(),
        id.artifact_blake3.as_str().as_bytes(),
        id.ssa_blake3.as_str().as_bytes(),
        pr.claim_id.as_str().as_bytes(),
        pr.receipt_blake3.as_str().as_bytes(),
        body.ledger_blake3.as_str().as_bytes(),
    ];
    let o0 = match &pr.manifest_blake3 {
        Some(x) => Some(x.as_str().as_bytes()),
        None => None,
    };
    let o1 = match &pr.statement_authority {
        Some(x) => Some(x.as_str().as_bytes()),
        None => None,
    };
    let f = [
        pr.con_ron_passed,
        pr.leanchecker_paranoid_passed,
        pins,
        str_vec_eq(
            rt.vermilion_core_zero_smt_discharge_modules.as_slice(),
            vc.zero_smt_discharge_modules.as_slice(),
        ),
    ];
    let ax_mask = match ax_m(body.declared_axioms.as_slice()) {
        Ok(v) => v,
        Err(_) => 255u8,
    };
    let u = (pr.nanoda_stack_size_bytes, ax_mask);
    let w = match verify_boundary_json_tuple(s, d, [o0, o1], u, f, vc_t(vc)) {
        Ok(v) => v,
        Err(e) => return Err(pe(e)),
    };
    Ok(VerifiedBoundaryLedger {
        offline_digest_verified_only: w.offline_digest_verified_only(),
        live_replayed: w.live_replayed(),
        body,
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OfflineBoundaryAuditReport {
    pub schema: &'static str,
    pub status: &'static str,
    pub note: &'static str,
    pub admitted: bool,
    pub live_replayed: bool,
    pub all_expected_pins_supplied: bool,
    pub pinned_fields: Vec<&'static str>,
    pub subject_kind: String,
    pub trust_model: String,
    pub artifact_blake3: String,
    pub claim_id: String,
    pub receipt_blake3: String,
    pub source_closure_blake3: String,
    pub base_closure_blake3: String,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_declarations_checked: usize,
    pub permitted_axioms: Vec<PinnedAxiomEntry>,
    pub declared_axioms: Vec<String>,
    pub vermilion_core: Option<VermilionCoreBoundarySummary>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl OfflineBoundaryAuditReport {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn status(&self) -> &'static str {
        self.status
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn all_expected_pins_supplied(&self) -> bool {
        self.all_expected_pins_supplied
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_admitted(&self) -> bool {
        self.admitted
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn is_live_replayed(&self) -> bool {
        self.live_replayed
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
    pub fn vermilion_core(&self) -> Option<&VermilionCoreBoundarySummary> {
        self.vermilion_core.as_ref()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn write_json(&self, w: &mut JsonWriter) {
        w.begin_obj();
        w.field_str("schema", self.schema);
        w.field_str("status", self.status);
        w.field_str("note", self.note);
        w.field_bool("admitted", self.admitted);
        w.field_bool("live_replayed", self.live_replayed);
        w.field_bool(
            "all_expected_pins_supplied",
            self.all_expected_pins_supplied,
        );
        w.field_static_str_slice("pinned_fields", self.pinned_fields.as_slice());
        w.field_str("subject_kind", self.subject_kind.as_str());
        w.field_str("trust_model", self.trust_model.as_str());
        w.field_str("artifact_blake3", self.artifact_blake3.as_str());
        w.field_str("claim_id", self.claim_id.as_str());
        w.field_str("receipt_blake3", self.receipt_blake3.as_str());
        w.field_str("source_closure_blake3", self.source_closure_blake3.as_str());
        w.field_str("base_closure_blake3", self.base_closure_blake3.as_str());
        w.field_u64("nanoda_stack_size_bytes", self.nanoda_stack_size_bytes);
        w.field_usize(
            "con_ron_declarations_checked",
            self.con_ron_declarations_checked,
        );
        w.field_begin_arr("permitted_axioms");
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.permitted_axioms@.len(), decreases self.permitted_axioms@.len() - i))]
        while i < self.permitted_axioms.len() {
            self.permitted_axioms[i].write_json(w);
            i = i + 1;
        }
        w.end_arr();
        w.field_str_slice("declared_axioms", self.declared_axioms.as_slice());
        match &self.vermilion_core {
            Some(vc) => vc.write_json_field("vermilion_core", w),
            None => w.field_null("vermilion_core"),
        }
        w.end_obj();
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string_pretty(&self) -> String {
        let mut w = JsonWriter::new(true);
        self.write_json(&mut w);
        w.finish()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn audit_untrusted_receipt_offline(
    r: &UntrustedReceipt,
    pol: &ReleasePolicy,
    ea: Option<B3>,
    ec: Option<B3>,
    vc: Option<VermilionCoreBoundarySummary>,
) -> RRes<OfflineBoundaryAuditReport> {
    if let Some(ref summary) = vc {
        validate_vermilion_summary(summary)?;
    }
    let mut pf: Vec<&'static str> = Vec::new();
    let a = match ea {
        Some(v) => {
            pf.push("artifact_blake3");
            v
        }
        None => decode_hex_32(r.artifact_blake3.as_str(), "artifact_blake3")?,
    };
    let c = match ec {
        Some(v) => {
            pf.push("claim_id");
            v
        }
        None => decode_hex_32(r.claim_id.as_str(), "claim_id")?,
    };
    let v = r.revalidate_against(pol, a, c)?;
    let declared_axioms = ax_v(ax_m(r.axioms.as_slice())?);
    Ok(OfflineBoundaryAuditReport {
        schema: OFFLINE_BOUNDARY_AUDIT_SCHEMA,
        status: OFFLINE_BOUNDARY_AUDIT_STATUS,
        admitted: false,
        live_replayed: v.is_live_replayed(),
        all_expected_pins_supplied: ea.is_some() && ec.is_some(),
        pinned_fields: pf,
        subject_kind: v.subject_kind().to_owned(),
        trust_model: v.trust_model().to_owned(),
        artifact_blake3: v.artifact_blake3_hex(),
        claim_id: v.claim_id_hex(),
        receipt_blake3: v.receipt_blake3().to_owned(),
        source_closure_blake3: v.source_closure_blake3().to_owned(),
        base_closure_blake3: v.base_closure_blake3().to_owned(),
        nanoda_stack_size_bytes: r.nanoda_stack_size_bytes,
        con_ron_declarations_checked: v.con_ron_declarations_checked(),
        permitted_axioms: compiled_in_permitted_axiom_entries(),
        declared_axioms,
        vermilion_core: vc,
        note: OFFLINE_BOUNDARY_AUDIT_NOTE,
    })
}
