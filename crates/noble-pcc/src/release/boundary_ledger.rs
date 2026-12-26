use super::{
    check::*, chk, chks, custody::*, dn, hex32,
    option_b_sandbox::PINNED_PERMITTED_AXIOM_MERKLE_PINS, receipt::*,
    spec_manifest::VerifiedSpecProfileManifest as Man, RRes,
};
use crate::strict_json::{parse_strict_json_as, parse_strict_json_mapped};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
mod probe;
cs!(pub
    BOUNDARY_LEDGER_SCHEMA = "noble-boundary-ledger/v1",
    BOUNDARY_LEDGER_DIGEST_DOMAIN = "noble-boundary-ledger/v1",
    OFFLINE_BOUNDARY_AUDIT_SCHEMA = "noble-boundary-audit-offline/v1",
    VERMILION_CORE_PROBE_SCHEMA = "noble-vermilion-core-probe/v3"
);
pub const VERMILION_SOLVER_PROVENANCE_STATUSES: [SS; 3] = [
    "measured_no_smt_discharge",
    "measured_smt_discharge",
    "unknown",
];
ecodes!(
    E_IJ = E_BOUNDARY_LEDGER_INVALID_JSON,
    E_DK = E_BOUNDARY_LEDGER_DUPLICATE_JSON_KEY,
    E_UF = E_BOUNDARY_LEDGER_UNKNOWN_JSON_FIELD,
    E_SM = E_BOUNDARY_LEDGER_SCHEMA_MISMATCH,
    E_DM = E_BOUNDARY_LEDGER_DIGEST_MISMATCH,
    E_IH = E_BOUNDARY_LEDGER_INVALID_HEX,
    E_UA = E_BOUNDARY_LEDGER_UNPERMITTED_AXIOM,
    E_AP = E_BOUNDARY_LEDGER_AXIOM_PIN_MISMATCH,
    E_IN = E_BOUNDARY_LEDGER_INVALID_INPUT,
    E_RM = E_BOUNDARY_LEDGER_RECEIPT_MISMATCH,
    _E_VR = E_BOUNDARY_LEDGER_VERMILION_REPORT_INVALID
);
const OPTB_K: SS = "option_b_verified_export";
type O<T> = Option<T>;
type V<T> = Vec<T>;
type Bldi<'a> = BoundaryLedgerDigestInput<'a>;
ta!(
    S = String, SS = &'static str, B3 = [u8; 32], VD = VerificationDepth,
    SA = OptionBStatementAuthority, Vcs = VermilionCoreBoundarySummary, Rtd = ResidualTcbDisclosure,
    Vt = VerificationTier, Id4 = FourLayerIdentity, Pax = PinnedAxiomEntry, Po = ProvenObligation,
    Rec = ReleaseReceipt, Ctx = BoundaryObligationContext, Body = BoundaryLedgerBody,
    Bound = ClaimBoundLedgerContext, Bal = BoundaryAuditLedger, Vbl = VerifiedBoundaryLedger,
    Obar = OfflineBoundaryAuditReport, Den = ReleaseDenial
);
macro_rules! jst {
    ($v:vis $n:ident { $($($(#[$m:meta])* $f:ident),+ : $t:ty;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
        #[serde(deny_unknown_fields)]
        $v struct $n { $($($(#[$m])* $v $f: $t,)+)+ }
    };
}
fn chk_ax(axs: &[S]) -> RRes<V<S>> {
    let mut s = BTreeSet::new();
    for a in axs {
        ensure_dn!(RELEASE_PERMITTED_AXIOMS.contains(&a.as_str()), E_UA, "{a}");
        s.insert(a.clone());
    }
    Ok(s.into_iter().collect())
}
fn chk_tk(tm: &str, st: u64, cr: bool, par: bool) -> RRes<()> {
    chk(
        tm == RELEASE_TRUST_MODEL && st == RELEASE_NANODA_STACK_BYTES && cr && par,
        E_RM,
    )
}
macro_rules! vtier {
    ($($v:ident = $s:literal),+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
        pub enum VerificationTier {
            $(#[serde(rename = $s)] $v,)+
        }
        impl Vt {
            pub const fn as_str(self) -> SS {
                [$($s),+][self as usize]
            }
        }
    };
}
vtier!(
    T1NativeBytes = "T1_NATIVE_BYTES",
    T1RtlHardware = "T1_RTL_HARDWARE",
    T2PortableBytecode = "T2_PORTABLE_BYTECODE",
    T3AccelIr = "T3_ACCEL_IR"
);
jst!(pub FourLayerIdentity { spec_id, contract_id, abi_id, artifact_blake3, ssa_blake3: S; });
jst!(pub PinnedAxiomEntry { axiom, merkle_pin_blake3: S; });
pub fn compiled_in_permitted_axiom_entries() -> V<Pax> {
    PINNED_PERMITTED_AXIOM_MERKLE_PINS
        .iter()
        .map(|&(a, p)| Pax {
            axiom: a.into(),
            merkle_pin_blake3: p.into(),
        })
        .collect()
}
jst!(pub ProvenObligation {
    claim_id, subject_kind, target_theorem, trust_model, verification_depth, receipt_blake3: S;
    #[serde(default, skip_serializing_if = "Option::is_none")]
    statement_authority: O<S>;
    nanoda_stack_size_bytes: u64;
    con_ron_passed, leanchecker_paranoid_passed, preflight_checked: bool;
    manifest_blake3: O<S>;
});
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VermilionCoreBoundarySummary {
    pub status: S,
    pub solver_provenance_status: S,
    pub all_target_modules_fully_verified: bool,
    pub z3_used_for_lean_verified_obligations: O<bool>,
    pub zero_smt_discharge_modules: V<S>,
    pub total_obligations: u64,
    pub passed_obligations: u64,
    pub audited_verified_functions: u64,
    pub audited_verified_obligations: u64,
}
jst!(pub ResidualTcbDisclosure {
    unverified_text_bytes: u64;
    isa_required, vermilion_core_zero_smt_discharge_modules, residual_assumptions: V<S>;
});
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifiedPreflightToken(());
impl VerifiedPreflightToken {
    pub const fn from_verified_receipt(_: &Rec) -> Self {
        Self(())
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreflightEvidence {
    NotChecked,
    Checked(VerifiedPreflightToken),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegacyStatementToken(());
impl LegacyStatementToken {
    pub fn from_legacy_receipt(r: &Rec) -> RRes<Self> {
        chk(
            r.subject_kind() == OPTB_K
                && (r.verification_depth() == VD::StatementChecked
                    || r.statement_authority() == Some(SA::LegacyCallerSupplied)),
            E_RM,
        )?;
        Ok(Self(()))
    }
}
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub BoundaryObligationContext {
    pub spec_id, contract_id, abi_id, ssa_blake3: B3;
    pub target_theorem: S;
    pub verification_tier: Vt;
    pub preflight: PreflightEvidence;
});
fn validate_vermilion_summary(v: &Vcs) -> RRes<()> {
    let Vcs {
        ref status,
        all_target_modules_fully_verified: af,
        z3_used_for_lean_verified_obligations: z3,
        solver_provenance_status: ref sp,
        zero_smt_discharge_modules: ref zm,
        total_obligations: tot,
        passed_obligations: pass,
        audited_verified_functions: fns,
        audited_verified_obligations: aud,
    } = *v;
    let [no_smt, smt, unk] = VERMILION_SOLVER_PROVENANCE_STATUSES;
    let ok = !status.trim().is_empty()
        && VERMILION_SOLVER_PROVENANCE_STATUSES.contains(&sp.as_str())
        && z3 != Some(false)
        && pass <= tot
        && aud <= pass
        && (z3 == Some(true)) == (sp == smt)
        && !(sp == no_smt && (z3.is_some() || zm.is_empty()))
        && !(sp == unk && z3.is_some())
        && (!af || (tot > 0 && fns > 0 && fns <= tot && pass == tot && aud == tot));
    ensure_dn!(ok, E_IN, "`{sp}`: >0 obligations");
    Ok(())
}
st!(pub BoundaryLedgerDigestInput<'a> {
    pub schema: &'a str;
    pub identity: &'a Id4;
    pub verification_tier: Vt;
    pub proven: &'a Po;
    pub permitted_axioms: &'a [Pax];
    pub declared_axioms: &'a [S];
    pub vermilion_core: &'a Vcs;
    pub residual_tcb: &'a Rtd;
});
pub fn compute_boundary_ledger_blake3(input: &Bldi<'_>) -> S {
    let Bldi {
        schema: a,
        identity:
            Id4 {
                spec_id: b,
                contract_id: c,
                abi_id: d,
                artifact_blake3: e,
                ssa_blake3: f,
            },
        verification_tier: g,
        proven:
            Po {
                claim_id: i,
                subject_kind: j,
                target_theorem: k,
                trust_model: l,
                verification_depth: m,
                statement_authority: n,
                nanoda_stack_size_bytes: o,
                con_ron_passed: p,
                leanchecker_paranoid_passed: q,
                preflight_checked: r,
                receipt_blake3: s,
                manifest_blake3: t,
            },
        permitted_axioms: u,
        declared_axioms: v,
        vermilion_core:
            Vcs {
                status: w,
                all_target_modules_fully_verified: x,
                z3_used_for_lean_verified_obligations: y,
                solver_provenance_status: z,
                zero_smt_discharge_modules: aa,
                total_obligations: ab,
                passed_obligations: ac,
                audited_verified_functions: ad,
                audited_verified_obligations: ae,
            },
        residual_tcb:
            Rtd {
                unverified_text_bytes: af,
                isa_required: ag,
                vermilion_core_zero_smt_discharge_modules: ah,
                residual_assumptions: ai,
            },
    } = *input;
    let mut h = crate::HashBuf::new(BOUNDARY_LEDGER_DIGEST_DOMAIN);
    for x in [a, b, c, d, e, f, g.as_str(), i, j, k, l, m] {
        h.lstr0(x);
    }
    h.opt_str(n.as_deref(), true);
    h.u64(*o);
    h.raw(&[*p, *q, *r].map(u8::from));
    h.lstr0(s);
    h.opt_str(t.as_deref(), true);
    h.u64(u.len() as u64);
    for Pax {
        axiom: a,
        merkle_pin_blake3: m,
    } in u
    {
        h.lstr0(a);
        h.lstr0(m);
    }
    h.strs(v, true);
    h.lstr0(w);
    h.raw(&[u8::from(*x), y.map_or(0, |b| if b { 1 } else { 2 })]);
    h.lstr0(z);
    h.strs(aa, true);
    for n in [*ab, *ac, *ad, *ae, *af] {
        h.u64(n);
    }
    for xs in [ag, ah, ai] {
        h.strs(xs, true);
    }
    h.hex()
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBoundLedgerContext(Id4, Vt, Po, V<S>);
impl Bound {
    pub fn bind(r: &Rec, m: &Man, ctx: Ctx) -> RRes<Self> {
        Self::bind_inner(r, Some(m), ctx, false)
    }
    getters!(ref [identity => 0]: Id4; copy [verification_tier => 1]: Vt; ref [proven => 2]: Po; slice [declared_axioms => 3]: S;);
    fn bind_inner(r: &Rec, man: O<&Man>, ctx: Ctx, leg: bool) -> RRes<Self> {
        let Ctx {
            spec_id: s,
            contract_id: c,
            abi_id: a,
            ssa_blake3: b,
            target_theorem: t,
            verification_tier: vt,
            preflight: pf,
        } = ctx;
        chk(!t.trim().is_empty(), E_IN)?;
        let (cr, tm, ns, sk, vd, sa, ar_s, cl_s) = (
            r.con_ron_declarations_checked() > 0,
            r.trust_model(),
            r.nanoda_stack_size_bytes(),
            r.subject_kind(),
            r.verification_depth(),
            r.statement_authority(),
            r.artifact_blake3(),
            r.claim_id(),
        );
        chk_tk(tm, ns, cr, true)?;
        let (optb, da, art_b3, cl_b3) = (
            sk == OPTB_K,
            chk_ax(r.axioms())?,
            decode_hex_32(ar_s, "a")?,
            decode_hex_32(cl_s, "c")?,
        );
        chk(
            !(optb && !leg)
                || (sa == Some(SA::ConsumerGenerated)
                    && matches!(vd, VD::CompilationVerified | VD::SpecVerified)),
            E_RM,
        )?;
        let manifest_blake3 = if let Some(m) = man {
            let sc = m.semantics_closure_blake3();
            let ms = hex32(sc);
            let (sq, bq) = (
                r.source_closure_blake3() == ms,
                r.base_closure_blake3() == ms,
            );
            let sub = Subject::OptionBVerifiedExport {
                spec_id: s,
                contract_id: c,
                abi_id: a,
                candidate_ssa_blake3: b,
                artifact_blake3: art_b3,
                theorem_name: t.clone(),
                target_theorem_ast_blake3: *m.target_theorem_ast_blake3(),
            };
            chk(
                (m.spec_id(), m.contract_id(), m.abi_id()) == (&s, &c, &a)
                    && if optb { sq && bq } else { sq || bq }
                    && (!optb || cl_b3 == sub.claim_id(sc)),
                E_RM,
            )?;
            Some(m.manifest_blake3_hex().into())
        } else {
            chk(!optb, E_RM)?;
            None
        };
        let [si, ci, ai, sb] = [&s, &c, &a, &b].map(hex32);
        Ok(ClaimBoundLedgerContext(
            Id4 {
                spec_id: si,
                contract_id: ci,
                abi_id: ai,
                artifact_blake3: ar_s.into(),
                ssa_blake3: sb,
            },
            vt,
            Po {
                claim_id: cl_s.into(),
                subject_kind: sk.into(),
                target_theorem: t,
                trust_model: tm.into(),
                verification_depth: vd.as_str().into(),
                statement_authority: sa.map(|x| x.as_str().into()),
                nanoda_stack_size_bytes: ns,
                con_ron_passed: cr,
                leanchecker_paranoid_passed: true,
                preflight_checked: matches!(pf, PreflightEvidence::Checked(_)),
                receipt_blake3: r.receipt_blake3().into(),
                manifest_blake3,
            },
            da,
        ))
    }
}
jst!(BoundaryLedgerBody {
    schema, ledger_blake3: S;
    identity: Id4;
    verification_tier: Vt;
    proven: Po;
    permitted_axioms: V<Pax>;
    declared_axioms: V<S>;
    vermilion_core: Vcs;
    residual_tcb: Rtd;
});
impl Body {
    fn digest(&self) -> S {
        compute_boundary_ledger_blake3(&Bldi {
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
macro_rules! impl_bg {
    ($($ty:ident),+) => {$(
        impl $ty {
            pub const fn verification_tier(&self) -> Vt { self.body.verification_tier }
            impl_bg!(@f schema: &str, identity: &Id4, proven: &Po, permitted_axioms: &[Pax],
                declared_axioms: &[S], vermilion_core: &Vcs, residual_tcb: &Rtd, ledger_blake3: &str);
        }
    )+};
    (@f $($n:ident : $t:ty),+) => { $(pub fn $n(&self) -> $t { &self.body.$n })+ };
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryAuditLedger {
    #[serde(flatten)]
    body: Body,
}
impl Bal {
    pub fn from_claim_bound(
        ClaimBoundLedgerContext(identity, verification_tier, proven, declared_axioms): Bound,
        vc: Vcs,
        mut rt: Rtd,
    ) -> RRes<Self> {
        validate_vermilion_summary(&vc)?;
        let rz = &mut rt.vermilion_core_zero_smt_discharge_modules;
        if rz.is_empty() {
            *rz = vc.zero_smt_discharge_modules.clone();
        } else {
            chk(*rz == vc.zero_smt_discharge_modules, E_IN)?;
        }
        let mut body = Body {
            schema: BOUNDARY_LEDGER_SCHEMA.into(),
            identity,
            verification_tier,
            proven,
            permitted_axioms: compiled_in_permitted_axiom_entries(),
            declared_axioms,
            vermilion_core: vc,
            residual_tcb: rt,
            ledger_blake3: S::new(),
        };
        body.ledger_blake3 = body.digest();
        Ok(Self { body })
    }
    pub fn from_authenticated(r: &Rec, m: O<&Man>, ctx: Ctx, vc: Vcs, res: Rtd) -> RRes<Self> {
        let bound = Bound::bind_inner(r, m, ctx, false)?;
        Self::from_claim_bound(bound, vc, res)
    }
    #[doc(hidden)]
    pub fn from_authenticated_legacy_statement(
        r: &Rec,
        _: LegacyStatementToken,
        m: O<&Man>,
        ctx: Ctx,
        vc: Vcs,
        res: Rtd,
    ) -> RRes<Self> {
        Self::from_claim_bound(Bound::bind_inner(r, m, ctx, true)?, vc, res)
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedBoundaryLedger {
    offline_digest_verified_only: bool,
    live_replayed: bool,
    #[serde(flatten)]
    body: Body,
}
impl Vbl {
    getters!(copy [is_offline_digest_verified_only => offline_digest_verified_only, is_live_replayed => live_replayed]: bool;);
}
impl_bg!(Bal, Vbl);
pub fn verify_boundary_ledger_json(raw: &str) -> RRes<Vbl> {
    let body: Body = parse_strict_json_as(raw, E_DK, E_UF, E_IJ, "l", Den::new)?;
    let (id, pr, vc, rt) = (
        &body.identity,
        &body.proven,
        &body.vermilion_core,
        &body.residual_tcb,
    );
    chks(&[
        (body.schema == BOUNDARY_LEDGER_SCHEMA, E_SM),
        (
            VALID_SUBJECT_KINDS.contains(&pr.subject_kind.as_str())
                && !pr.target_theorem.trim().is_empty(),
            E_IN,
        ),
    ])?;
    for h in [
        &id.spec_id,
        &id.contract_id,
        &id.abi_id,
        &id.artifact_blake3,
        &id.ssa_blake3,
        &pr.claim_id,
        &pr.receipt_blake3,
        &body.ledger_blake3,
    ]
    .into_iter()
    .chain(&pr.manifest_blake3)
    {
        decode_strict_lower_hex_32(h, "h", E_IH)?;
    }
    let rm = |e: Den| dn(E_RM, e.message);
    VD::parse_strict(&pr.verification_depth).map_err(rm)?;
    if let Some(ref sa) = pr.statement_authority {
        SA::parse_strict(sa).map_err(rm)?;
    }
    chk_tk(
        &pr.trust_model,
        pr.nanoda_stack_size_bytes,
        pr.con_ron_passed,
        pr.leanchecker_paranoid_passed,
    )?;
    chk_ax(&body.declared_axioms)?;
    validate_vermilion_summary(vc)?;
    chks(&[
        (
            body.permitted_axioms == compiled_in_permitted_axiom_entries(),
            E_AP,
        ),
        (
            rt.vermilion_core_zero_smt_discharge_modules == vc.zero_smt_discharge_modules,
            E_IN,
        ),
        (body.digest() == body.ledger_blake3, E_DM),
    ])?;
    Ok(Vbl {
        offline_digest_verified_only: true,
        live_replayed: false,
        body,
    })
}
st!(#[derive(Clone, Debug, PartialEq, Eq, Serialize)] pub OfflineBoundaryAuditReport {
    schema, status, note: SS;
    admitted, live_replayed, all_expected_pins_supplied: bool;
    pinned_fields: V<SS>;
    subject_kind, trust_model, artifact_blake3, claim_id, receipt_blake3, source_closure_blake3, base_closure_blake3: S;
    nanoda_stack_size_bytes: u64;
    con_ron_declarations_checked: usize;
    permitted_axioms: V<Pax>;
    declared_axioms: V<S>;
    vermilion_core: O<Vcs>;
});
impl Obar {
    getters!(
        copy [schema, status]: SS;
        copy [all_expected_pins_supplied, is_admitted => admitted, is_live_replayed => live_replayed]: bool;
        str [receipt_blake3, artifact_blake3, claim_id];
    );
    pub fn vermilion_core(&self) -> O<&Vcs> {
        self.vermilion_core.as_ref()
    }
}
pub fn audit_untrusted_receipt_offline(
    r: &UntrustedReceipt,
    pol: &ReleasePolicy,
    ea: O<B3>,
    ec: O<B3>,
    vc: O<Vcs>,
) -> RRes<Obar> {
    vc.as_ref().map_or(Ok(()), validate_vermilion_summary)?;
    let mut pf = vec![];
    let mut pin = |o: O<B3>, raw: &str, k: SS| {
        o.inspect(|_| pf.push(k))
            .map_or_else(|| decode_hex_32(raw, k), Ok)
    };
    let v = r.revalidate_against(
        pol,
        pin(ea, &r.artifact_blake3, "artifact_blake3")?,
        pin(ec, &r.claim_id, "claim_id")?,
    )?;
    Ok(Obar {
        schema: OFFLINE_BOUNDARY_AUDIT_SCHEMA,
        status: "format_validated_unreplayed",
        admitted: false,
        live_replayed: v.is_live_replayed(),
        all_expected_pins_supplied: ea.is_some() && ec.is_some(),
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
        declared_axioms: chk_ax(&r.axioms)?,
        vermilion_core: vc,
        note: "offline revalidation only",
    })
}
