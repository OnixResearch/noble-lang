use super::{
    check::{decode_hex_32, decode_strict_lower_hex_32, Subject},
    custody::{
        ReleaseDenial, RELEASE_NANODA_STACK_BYTES, RELEASE_PERMITTED_AXIOMS, RELEASE_TRUST_MODEL,
    },
    dn, hex32,
    option_b_sandbox::PINNED_PERMITTED_AXIOM_MERKLE_PINS,
    receipt::{
        OptionBStatementAuthority, ReleasePolicy, ReleaseReceipt, UntrustedReceipt,
        VerificationDepth, VALID_SUBJECT_KINDS,
    },
    spec_manifest::VerifiedSpecProfileManifest,
    RRes,
};
use crate::strict_json::{parse_strict_json_as, parse_strict_json_mapped};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
mod probe;
pub const BOUNDARY_LEDGER_SCHEMA: &str = "noble-boundary-ledger/v1";
pub const BOUNDARY_LEDGER_DIGEST_DOMAIN: &str = "noble-boundary-ledger/v1";
pub const OFFLINE_BOUNDARY_AUDIT_SCHEMA: &str = "noble-boundary-audit-offline/v1";
pub const VERMILION_CORE_PROBE_SCHEMA: &str = "noble-vermilion-core-probe/v3";
pub const VERMILION_SOLVER_PROVENANCE_STATUSES: [&str; 3] = [
    "measured_no_smt_discharge",
    "measured_smt_discharge",
    "unknown",
];
pub_codes!(
    E_BOUNDARY_LEDGER_INVALID_JSON,
    E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY,
    E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
    E_BOUNDARY_LEDGER_SCHEMA_MISMATCH,
    E_BOUNDARY_LEDGER_DIGEST_MISMATCH,
    E_BOUNDARY_LEDGER_INVALID_HEX,
    E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM,
    E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH,
    E_BOUNDARY_LEDGER_INVALID_INPUT,
    E_BOUNDARY_LEDGER_RECEIPT_MISMATCH,
    E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
);
const E_IN: &str = E_BOUNDARY_LEDGER_INVALID_INPUT;
const E_RM: &str = E_BOUNDARY_LEDGER_RECEIPT_MISMATCH;
type VD = VerificationDepth;
type SA = OptionBStatementAuthority;
type Vcs = VermilionCoreBoundarySummary;
type Rtd = ResidualTcbDisclosure;
fn validate_permitted_axioms(axioms: &[String]) -> RRes<Vec<String>> {
    axioms
        .iter()
        .map(|ax| {
            RELEASE_PERMITTED_AXIOMS
                .contains(&ax.as_str())
                .then(|| ax.clone())
                .ok_or_else(|| {
                    dn(
                        E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM,
                        format!("unpermitted axiom `{ax}`"),
                    )
                })
        })
        .collect::<RRes<BTreeSet<_>>>()
        .map(|s| s.into_iter().collect())
}
fn check_triple_kernel_policy(tm: &str, stack: u64, cr: bool, par: bool) -> RRes<()> {
    ensure_dn!(
        tm == RELEASE_TRUST_MODEL && stack == RELEASE_NANODA_STACK_BYTES && cr && par,
        E_RM,
        "violates triple-kernel policy"
    );
    Ok(())
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum VerificationTier {
    #[serde(rename = "T1_NATIVE_BYTES")]
    T1NativeBytes,
    #[serde(rename = "T1_RTL_HARDWARE")]
    T1RtlHardware,
    #[serde(rename = "T2_PORTABLE_BYTECODE")]
    T2PortableBytecode,
    #[serde(rename = "T3_ACCEL_IR")]
    T3AccelIr,
}
impl VerificationTier {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::T1NativeBytes => "T1_NATIVE_BYTES",
            Self::T1RtlHardware => "T1_RTL_HARDWARE",
            Self::T2PortableBytecode => "T2_PORTABLE_BYTECODE",
            Self::T3AccelIr => "T3_ACCEL_IR",
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FourLayerIdentity {
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub ssa_blake3: String,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedAxiomEntry {
    pub axiom: String,
    pub merkle_pin_blake3: String,
}
pub fn compiled_in_permitted_axiom_entries() -> Vec<PinnedAxiomEntry> {
    PINNED_PERMITTED_AXIOM_MERKLE_PINS
        .iter()
        .map(|&(a, p)| PinnedAxiomEntry {
            axiom: a.into(),
            merkle_pin_blake3: p.into(),
        })
        .collect()
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProvenObligation {
    pub claim_id: String,
    pub subject_kind: String,
    pub target_theorem: String,
    pub trust_model: String,
    pub verification_depth: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub statement_authority: Option<String>,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub preflight_checked: bool,
    pub receipt_blake3: String,
    pub manifest_blake3: Option<String>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResidualTcbDisclosure {
    pub unverified_text_bytes: u64,
    pub isa_required: Vec<String>,
    pub vermilion_core_zero_smt_discharge_modules: Vec<String>,
    pub residual_assumptions: Vec<String>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedPreflightToken {
    _sealed: (),
}
impl VerifiedPreflightToken {
    pub const fn from_verified_receipt(_r: &ReleaseReceipt) -> Self {
        Self { _sealed: () }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreflightEvidence {
    NotChecked,
    Checked(VerifiedPreflightToken),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegacyStatementToken {
    _sealed: (),
}
impl LegacyStatementToken {
    pub fn from_legacy_receipt(r: &ReleaseReceipt) -> RRes<Self> {
        ensure_dn!(
            r.subject_kind() == "option_b_verified_export"
                && (r.verification_depth() == VD::StatementChecked
                    || r.statement_authority() == Some(SA::LegacyCallerSupplied)),
            E_RM,
            "receipt is not a legacy option_b_verified_export statement"
        );
        Ok(Self { _sealed: () })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryObligationContext {
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub target_theorem: String,
    pub verification_tier: VerificationTier,
    pub preflight: PreflightEvidence,
}
fn validate_vermilion_summary(v: &Vcs) -> RRes<()> {
    let Vcs {
        ref status,
        all_target_modules_fully_verified: af,
        z3_used_for_lean_verified_obligations: z3,
        solver_provenance_status: ref sp,
        zero_smt_discharge_modules: ref zmods,
        total_obligations: tot,
        passed_obligations: pass,
        audited_verified_functions: fns,
        audited_verified_obligations: aud,
    } = *v;
    ensure_dn!(
        !status.trim().is_empty()
            && VERMILION_SOLVER_PROVENANCE_STATUSES.contains(&sp.as_str())
            && z3 != Some(false)
            && pass <= tot
            && aud <= pass
            && (z3 == Some(true)) == (sp == "measured_smt_discharge")
            && !(sp == "measured_no_smt_discharge" && (z3.is_some() || zmods.is_empty()))
            && !(sp == "unknown" && z3.is_some())
            && (!af || (tot > 0 && fns > 0 && fns <= tot && pass == tot && aud == tot)),
        E_IN,
        "invalid vermilion_core (`{sp}`): requires >0 obligations/functions"
    );
    Ok(())
}
pub struct BoundaryLedgerDigestInput<'a> {
    pub schema: &'a str,
    pub identity: &'a FourLayerIdentity,
    pub verification_tier: VerificationTier,
    pub proven: &'a ProvenObligation,
    pub permitted_axioms: &'a [PinnedAxiomEntry],
    pub declared_axioms: &'a [String],
    pub vermilion_core: &'a Vcs,
    pub residual_tcb: &'a Rtd,
}
pub fn compute_boundary_ledger_blake3(input: &BoundaryLedgerDigestInput<'_>) -> String {
    let BoundaryLedgerDigestInput {
        schema: sc,
        identity:
            FourLayerIdentity {
                spec_id: si,
                contract_id: ci,
                abi_id: ai,
                artifact_blake3: ab,
                ssa_blake3: sb,
            },
        verification_tier: vt,
        proven:
            ProvenObligation {
                claim_id: cl,
                subject_kind: sk,
                target_theorem: tt,
                trust_model: tm,
                verification_depth: vd,
                statement_authority: sa,
                nanoda_stack_size_bytes: ns,
                con_ron_passed: cr,
                leanchecker_paranoid_passed: lp,
                preflight_checked: pc,
                receipt_blake3: rb,
                manifest_blake3: mb,
            },
        permitted_axioms: pa,
        declared_axioms: da,
        vermilion_core:
            Vcs {
                status: vs,
                all_target_modules_fully_verified: af,
                z3_used_for_lean_verified_obligations: z3,
                solver_provenance_status: sp,
                zero_smt_discharge_modules: zm,
                total_obligations: to,
                passed_obligations: po,
                audited_verified_functions: afn,
                audited_verified_obligations: ao,
            },
        residual_tcb:
            Rtd {
                unverified_text_bytes: utb,
                isa_required: isa,
                vermilion_core_zero_smt_discharge_modules: rzm,
                residual_assumptions: ra,
            },
    } = *input;
    let mut h = crate::HashBuf::new(BOUNDARY_LEDGER_DIGEST_DOMAIN);
    for s in [sc, si, ci, ai, ab, sb, vt.as_str(), cl, sk, tt, tm, vd] {
        h.lstr0(s);
    }
    h.opt_str(sa.as_deref(), true);
    h.u64(*ns);
    h.raw(&[u8::from(*cr), u8::from(*lp), u8::from(*pc)]);
    h.lstr0(rb);
    h.opt_str(mb.as_deref(), true);
    h.u64(pa.len() as u64);
    for PinnedAxiomEntry {
        ref axiom,
        ref merkle_pin_blake3,
    } in pa
    {
        h.lstr0(axiom);
        h.lstr0(merkle_pin_blake3);
    }
    h.strs(da, true);
    h.lstr0(vs);
    h.raw(&[
        u8::from(*af),
        match z3 {
            Some(true) => 1,
            None => 0,
            Some(false) => 2,
        },
    ]);
    h.lstr0(sp);
    h.strs(zm, true);
    for n in [*to, *po, *afn, *ao, *utb] {
        h.u64(n);
    }
    for xs in [isa, rzm, ra] {
        h.strs(xs, true);
    }
    h.hex()
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBoundLedgerContext {
    identity: FourLayerIdentity,
    verification_tier: VerificationTier,
    proven: ProvenObligation,
    declared_axioms: Vec<String>,
}
impl ClaimBoundLedgerContext {
    pub fn bind(
        r: &ReleaseReceipt,
        m: &VerifiedSpecProfileManifest,
        ctx: BoundaryObligationContext,
    ) -> RRes<Self> {
        Self::bind_inner(r, Some(m), ctx, false)
    }
    getters!(
        ref identity: FourLayerIdentity;
        copy verification_tier: VerificationTier;
        ref proven: ProvenObligation;
        slice declared_axioms: String;
    );
    fn bind_inner(
        r: &ReleaseReceipt,
        manifest: Option<&VerifiedSpecProfileManifest>,
        ctx: BoundaryObligationContext,
        allow_legacy: bool,
    ) -> RRes<Self> {
        let BoundaryObligationContext {
            spec_id,
            contract_id,
            abi_id,
            ssa_blake3,
            target_theorem,
            verification_tier,
            preflight,
        } = ctx;
        ensure_dn!(
            !target_theorem.trim().is_empty(),
            E_IN,
            "target_theorem empty"
        );
        check_triple_kernel_policy(
            r.trust_model(),
            r.nanoda_stack_size_bytes(),
            r.con_ron_declarations_checked() > 0,
            true,
        )?;
        let (is_optb, declared_axioms, art_b3, cl_b3) = (
            r.subject_kind() == "option_b_verified_export",
            validate_permitted_axioms(r.axioms())?,
            decode_hex_32(r.artifact_blake3(), "receipt.artifact_blake3")?,
            decode_hex_32(r.claim_id(), "receipt.claim_id")?,
        );
        ensure_dn!(
            !(is_optb && !allow_legacy)
                || (r.statement_authority() == Some(SA::ConsumerGenerated)
                    && matches!(
                        r.verification_depth(),
                        VD::CompilationVerified | VD::SpecVerified
                    )),
            E_RM,
            "Option B ledger requires consumer_generated + compilation/spec depth"
        );
        let manifest_blake3 = if let Some(m) = manifest {
            let m_sem = hex32(m.semantics_closure_blake3());
            let cl_ok = if is_optb {
                r.source_closure_blake3() == m_sem && r.base_closure_blake3() == m_sem
            } else {
                r.source_closure_blake3() == m_sem || r.base_closure_blake3() == m_sem
            };
            ensure_dn!(
                *m.spec_id() == spec_id
                    && *m.contract_id() == contract_id
                    && *m.abi_id() == abi_id
                    && cl_ok
                    && (!is_optb
                        || cl_b3
                            == (Subject::OptionBVerifiedExport {
                                spec_id,
                                contract_id,
                                abi_id,
                                candidate_ssa_blake3: ssa_blake3,
                                artifact_blake3: art_b3,
                                theorem_name: target_theorem.clone(),
                                target_theorem_ast_blake3: *m.target_theorem_ast_blake3()
                            })
                            .claim_id(m.semantics_closure_blake3())),
                E_RM,
                "manifest identity/closure/claim_id mismatch"
            );
            Some(m.manifest_blake3_hex().into())
        } else {
            ensure_dn!(!is_optb, E_RM, "Option B requires manifest");
            None
        };
        Ok(Self {
            identity: FourLayerIdentity {
                spec_id: hex32(&spec_id),
                contract_id: hex32(&contract_id),
                abi_id: hex32(&abi_id),
                artifact_blake3: r.artifact_blake3().into(),
                ssa_blake3: hex32(&ssa_blake3),
            },
            verification_tier,
            declared_axioms,
            proven: ProvenObligation {
                claim_id: r.claim_id().into(),
                subject_kind: r.subject_kind().into(),
                target_theorem,
                trust_model: r.trust_model().into(),
                verification_depth: r.verification_depth().as_str().into(),
                statement_authority: r.statement_authority().map(|a| a.as_str().into()),
                nanoda_stack_size_bytes: r.nanoda_stack_size_bytes(),
                con_ron_passed: r.con_ron_declarations_checked() > 0,
                leanchecker_paranoid_passed: true,
                preflight_checked: matches!(preflight, PreflightEvidence::Checked(_)),
                receipt_blake3: r.receipt_blake3().into(),
                manifest_blake3,
            },
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct BoundaryLedgerBody {
    schema: String,
    identity: FourLayerIdentity,
    verification_tier: VerificationTier,
    proven: ProvenObligation,
    permitted_axioms: Vec<PinnedAxiomEntry>,
    declared_axioms: Vec<String>,
    vermilion_core: Vcs,
    residual_tcb: Rtd,
    ledger_blake3: String,
}
impl BoundaryLedgerBody {
    fn digest(&self) -> String {
        compute_boundary_ledger_blake3(&BoundaryLedgerDigestInput {
            schema: &self.schema,
            identity: &self.identity,
            verification_tier: self.verification_tier,
            proven: &self.proven,
            permitted_axioms: &self.permitted_axioms,
            declared_axioms: &self.declared_axioms,
            vermilion_core: &self.vermilion_core,
            residual_tcb: &self.residual_tcb,
        })
    }
}
macro_rules! ledger_body_getters {
    () => {
        pub const fn verification_tier(&self) -> VerificationTier {
            self.body.verification_tier
        }
        ledger_body_getters!(@r
            schema: &str,
            identity: &FourLayerIdentity,
            proven: &ProvenObligation,
            permitted_axioms: &[PinnedAxiomEntry],
            declared_axioms: &[String],
            vermilion_core: &Vcs,
            residual_tcb: &Rtd,
            ledger_blake3: &str
        );
    };
    (@r $($f:ident : $t:ty),+) => {
        $( pub fn $f(&self) -> $t { &self.body.$f } )+
    };
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryAuditLedger {
    #[serde(flatten)]
    body: BoundaryLedgerBody,
}
impl BoundaryAuditLedger {
    pub fn from_claim_bound(bound: ClaimBoundLedgerContext, vc: Vcs, mut rt: Rtd) -> RRes<Self> {
        let ClaimBoundLedgerContext {
            identity,
            verification_tier,
            proven,
            declared_axioms,
        } = bound;
        validate_vermilion_summary(&vc)?;
        if rt.vermilion_core_zero_smt_discharge_modules.is_empty()
            && !vc.zero_smt_discharge_modules.is_empty()
        {
            rt.vermilion_core_zero_smt_discharge_modules = vc.zero_smt_discharge_modules.clone();
        } else {
            ensure_dn!(
                rt.vermilion_core_zero_smt_discharge_modules == vc.zero_smt_discharge_modules,
                E_IN,
                "zero_smt_discharge_modules mismatch"
            );
        }
        let mut body = BoundaryLedgerBody {
            schema: BOUNDARY_LEDGER_SCHEMA.into(),
            identity,
            verification_tier,
            proven,
            permitted_axioms: compiled_in_permitted_axiom_entries(),
            declared_axioms,
            vermilion_core: vc,
            residual_tcb: rt,
            ledger_blake3: String::new(),
        };
        body.ledger_blake3 = body.digest();
        Ok(Self { body })
    }
    pub fn from_authenticated(
        r: &ReleaseReceipt,
        m: Option<&VerifiedSpecProfileManifest>,
        ctx: BoundaryObligationContext,
        vc: Vcs,
        res: Rtd,
    ) -> RRes<Self> {
        Self::from_claim_bound(
            ClaimBoundLedgerContext::bind_inner(r, m, ctx, false)?,
            vc,
            res,
        )
    }
    #[doc(hidden)]
    pub fn from_authenticated_legacy_statement(
        r: &ReleaseReceipt,
        _tok: LegacyStatementToken,
        m: Option<&VerifiedSpecProfileManifest>,
        ctx: BoundaryObligationContext,
        vc: Vcs,
        res: Rtd,
    ) -> RRes<Self> {
        Self::from_claim_bound(
            ClaimBoundLedgerContext::bind_inner(r, m, ctx, true)?,
            vc,
            res,
        )
    }
    ledger_body_getters!();
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedBoundaryLedger {
    offline_digest_verified_only: bool,
    live_replayed: bool,
    #[serde(flatten)]
    body: BoundaryLedgerBody,
}
impl VerifiedBoundaryLedger {
    pub const fn is_offline_digest_verified_only(&self) -> bool {
        self.offline_digest_verified_only
    }
    pub const fn is_live_replayed(&self) -> bool {
        self.live_replayed
    }
    ledger_body_getters!();
}
pub fn verify_boundary_ledger_json(raw_json: &str) -> RRes<VerifiedBoundaryLedger> {
    let body: BoundaryLedgerBody = parse_strict_json_as(
        raw_json,
        E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY,
        E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
        E_BOUNDARY_LEDGER_INVALID_JSON,
        "boundary ledger",
        ReleaseDenial::new,
    )?;
    let (id, pr, vc, rt) = (
        &body.identity,
        &body.proven,
        &body.vermilion_core,
        &body.residual_tcb,
    );
    ensure_dn!(
        body.schema == BOUNDARY_LEDGER_SCHEMA,
        E_BOUNDARY_LEDGER_SCHEMA_MISMATCH,
        "bad schema `{}`",
        body.schema
    );
    for (h, f) in [
        (&id.spec_id, "spec_id"),
        (&id.contract_id, "contract_id"),
        (&id.abi_id, "abi_id"),
        (&id.artifact_blake3, "artifact_blake3"),
        (&id.ssa_blake3, "ssa_blake3"),
        (&pr.claim_id, "claim_id"),
        (&pr.receipt_blake3, "receipt_blake3"),
        (&body.ledger_blake3, "ledger_blake3"),
    ]
    .into_iter()
    .chain(pr.manifest_blake3.as_ref().map(|m| (m, "manifest_blake3")))
    {
        let _ = decode_strict_lower_hex_32(h, f, E_BOUNDARY_LEDGER_INVALID_HEX)?;
    }
    ensure_dn!(
        VALID_SUBJECT_KINDS.contains(&pr.subject_kind.as_str())
            && !pr.target_theorem.trim().is_empty(),
        E_IN,
        "bad subject_kind/target_theorem"
    );
    let _ = VD::parse_strict(&pr.verification_depth).map_err(|e| dn(E_RM, e.message))?;
    if let Some(ref sa) = pr.statement_authority {
        let _ = SA::parse_strict(sa).map_err(|e| dn(E_RM, e.message))?;
    }
    check_triple_kernel_policy(
        &pr.trust_model,
        pr.nanoda_stack_size_bytes,
        pr.con_ron_passed,
        pr.leanchecker_paranoid_passed,
    )?;
    ensure_dn!(
        body.permitted_axioms == compiled_in_permitted_axiom_entries(),
        E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH,
        "permitted_axioms mismatch"
    );
    let _ = validate_permitted_axioms(&body.declared_axioms)?;
    validate_vermilion_summary(vc)?;
    ensure_dn!(
        rt.vermilion_core_zero_smt_discharge_modules == vc.zero_smt_discharge_modules,
        E_IN,
        "zero_smt_discharge_modules mismatch"
    );
    let got = body.digest();
    ensure_dn!(
        got == body.ledger_blake3,
        E_BOUNDARY_LEDGER_DIGEST_MISMATCH,
        "ledger_blake3 `{}` != `{got}`",
        body.ledger_blake3
    );
    Ok(VerifiedBoundaryLedger {
        offline_digest_verified_only: true,
        live_replayed: false,
        body,
    })
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct OfflineBoundaryAuditReport {
    schema: String,
    status: String,
    admitted: bool,
    live_replayed: bool,
    all_expected_pins_supplied: bool,
    pinned_fields: Vec<&'static str>,
    subject_kind: String,
    trust_model: String,
    artifact_blake3: String,
    claim_id: String,
    receipt_blake3: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize,
    permitted_axioms: Vec<PinnedAxiomEntry>,
    declared_axioms: Vec<String>,
    vermilion_core: Option<Vcs>,
    note: String,
}
impl OfflineBoundaryAuditReport {
    getters!(
        str schema: &str;
        str status: &str;
        copy all_expected_pins_supplied: bool;
        str receipt_blake3: &str;
        str artifact_blake3: &str;
        str claim_id: &str;
    );
    pub const fn is_admitted(&self) -> bool {
        self.admitted
    }
    pub const fn is_live_replayed(&self) -> bool {
        self.live_replayed
    }
    pub fn vermilion_core(&self) -> Option<&Vcs> {
        self.vermilion_core.as_ref()
    }
}
pub fn audit_untrusted_receipt_offline(
    r: &UntrustedReceipt,
    policy: &ReleasePolicy,
    exp_art: Option<[u8; 32]>,
    exp_cl: Option<[u8; 32]>,
    vermilion_core: Option<Vcs>,
) -> RRes<OfflineBoundaryAuditReport> {
    if let Some(ref vc) = vermilion_core {
        validate_vermilion_summary(vc)?;
    }
    let (mut pf, ea, ec) = (
        Vec::new(),
        exp_art.map_or_else(|| decode_hex_32(&r.artifact_blake3, "artifact_blake3"), Ok)?,
        exp_cl.map_or_else(|| decode_hex_32(&r.claim_id, "claim_id"), Ok)?,
    );
    if exp_art.is_some() {
        pf.push("artifact_blake3");
    }
    if exp_cl.is_some() {
        pf.push("claim_id");
    }
    let (v, declared_axioms) = (
        r.revalidate_against(policy, ea, ec)?,
        r.axioms
            .iter()
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
    );
    Ok(OfflineBoundaryAuditReport {
        schema: OFFLINE_BOUNDARY_AUDIT_SCHEMA.into(),
        status: "format_validated_unreplayed".into(),
        admitted: false,
        live_replayed: v.is_live_replayed(),
        all_expected_pins_supplied: exp_art.is_some() && exp_cl.is_some(),
        pinned_fields: pf,
        subject_kind: v.subject_kind().into(),
        trust_model: v.trust_model().into(),
        artifact_blake3: v.artifact_blake3_hex(),
        claim_id: v.claim_id_hex(),
        receipt_blake3: v.receipt_blake3().into(),
        source_closure_blake3: v.source_closure_blake3().into(),
        base_closure_blake3: v.base_closure_blake3().into(),
        nanoda_stack_size_bytes: r.nanoda_stack_size_bytes,
        con_ron_declarations_checked: v.con_ron_declarations_checked(),
        permitted_axioms: compiled_in_permitted_axiom_entries(),
        declared_axioms,
        vermilion_core,
        note:
            "Offline UntrustedReceipt revalidation only (admitted=false, live_replayed=false); \
               admitted noble-boundary-ledger/v1 ledgers require live triple-kernel ReleaseReceipt."
                .into(),
    })
}
