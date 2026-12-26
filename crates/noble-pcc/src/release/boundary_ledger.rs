use super::{
    check::*, custody::*, dn, hex32, option_b_sandbox::PINNED_PERMITTED_AXIOM_MERKLE_PINS,
    receipt::*, spec_manifest::VerifiedSpecProfileManifest as Man, RRes,
};
use crate::strict_json::{parse_strict_json_as, parse_strict_json_mapped};
pub use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::*;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
mod probe;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type Bldi<'a> = BoundaryLedgerDigestInput<'a>;
ta!(
    S = String, SS = &'static str, B3 = [u8; 32], Vcs = VermilionCoreBoundarySummary,
    Rtd = ResidualTcbDisclosure, Vt = VerificationTier, Id4 = FourLayerIdentity,
    Pax = PinnedAxiomEntry, Po = ProvenObligation, Rec = ReleaseReceipt,
    Ctx = BoundaryObligationContext, Body = BoundaryLedgerBody, Bound = ClaimBoundLedgerContext,
    Bal = BoundaryAuditLedger, Vbl = VerifiedBoundaryLedger, Obar = OfflineBoundaryAuditReport,
    Den = ReleaseDenial, Hb = crate::HashBuf
);
trait Hf {
    fn hf(&self, h: &mut Hb);
}
macro_rules! ihf {
    ($($t:ty => |$s:ident, $h:ident| $b:expr),+ $(,)?) => {
        $(impl Hf for $t { fn hf(&self, $h: &mut Hb) { let $s = self; $b } })+
    };
}
ihf!(
    S => |s, h| h.lstr0(s),
    O<S> => |s, h| h.opt_str(s.as_deref(), true),
    u64 => |s, h| h.u64(*s),
    bool => |s, h| h.raw(&[u8::from(*s)]),
    O<bool> => |s, h| h.raw(&[z3_usage_from_option_bool(*s).digest_byte()]),
    V<S> => |s, h| h.strs(s, true),
);
macro_rules! jhst {
    ($v:vis $n:ident { $($($(#[$m:meta])* $f:ident),+ : $t:ty;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
        #[serde(deny_unknown_fields)]
        $v struct $n { $($($(#[$m])* $v $f: $t,)+)+ }
        impl Hf for $n {
            fn hf(&self, h: &mut Hb) { $($(self.$f.hf(h);)+)+ }
        }
    };
}
fn pe(e: PccReceiptLedgerError) -> Den {
    let c = e.error_code();
    dn(
        c,
        if e == PccReceiptLedgerError::BoundaryInvalidInput {
            ">0 obligations"
        } else {
            c
        },
    )
}
fn ax_m(axs: &[S]) -> RRes<u8> {
    axs.iter().try_fold(0u8, |m, a| {
        validate_permitted_axiom_and_set_bit(m, a.as_bytes()).map_err(|e| dn(e.error_code(), a))
    })
}
fn ax_v(m: u8) -> V<S> {
    (0..3)
        .filter(|&i| axiom_mask_contains(m, i))
        .map(|i| PCC_SORTED_PERMITTED_AXIOMS[i].into())
        .collect()
}
fn vc_t(v: &Vcs) -> (&[u8], &[u8], bool, O<bool>, bool, [u64; 4]) {
    (
        v.status.trim().as_bytes(),
        v.solver_provenance_status.as_bytes(),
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
fn validate_vermilion_summary(v: &Vcs) -> RRes<()> {
    verify_vermilion_tuple(vc_t(v)).map_err(pe)
}
macro_rules! vtier {
    ($($v:ident = $s:literal),+) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
        pub enum VerificationTier { $(#[serde(rename = $s)] $v,)+ }
        impl Vt {
            pub const fn as_str(self) -> SS { [$($s),+][self as usize] }
        }
    };
}
vtier!(
    T1NativeBytes = "T1_NATIVE_BYTES",
    T1RtlHardware = "T1_RTL_HARDWARE",
    T2PortableBytecode = "T2_PORTABLE_BYTECODE",
    T3AccelIr = "T3_ACCEL_IR"
);
jhst!(pub FourLayerIdentity { spec_id, contract_id, abi_id, artifact_blake3, ssa_blake3: S; });
jhst!(pub PinnedAxiomEntry { axiom, merkle_pin_blake3: S; });
pub fn compiled_in_permitted_axiom_entries() -> V<Pax> {
    PINNED_PERMITTED_AXIOM_MERKLE_PINS
        .map(|(a, p)| Pax {
            axiom: a.into(),
            merkle_pin_blake3: p.into(),
        })
        .into()
}
jhst!(pub ProvenObligation {
    claim_id, subject_kind, target_theorem, trust_model, verification_depth: S;
    #[serde(default, skip_serializing_if = "Option::is_none")]
    statement_authority: O<S>;
    nanoda_stack_size_bytes: u64;
    con_ron_passed, leanchecker_paranoid_passed, preflight_checked: bool;
    receipt_blake3: S;
    manifest_blake3: O<S>;
});
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VermilionCoreBoundarySummary {
    pub status: S,
    pub all_target_modules_fully_verified: bool,
    pub z3_used_for_lean_verified_obligations: O<bool>,
    pub solver_provenance_status: S,
    pub zero_smt_discharge_modules: V<S>,
    pub total_obligations: u64,
    pub passed_obligations: u64,
    pub audited_verified_functions: u64,
    pub audited_verified_obligations: u64,
}
impl Hf for VermilionCoreBoundarySummary {
    fn hf(&self, h: &mut Hb) {
        self.status.hf(h);
        self.all_target_modules_fully_verified.hf(h);
        self.z3_used_for_lean_verified_obligations.hf(h);
        self.solver_provenance_status.hf(h);
        self.zero_smt_discharge_modules.hf(h);
        self.total_obligations.hf(h);
        self.passed_obligations.hf(h);
        self.audited_verified_functions.hf(h);
        self.audited_verified_obligations.hf(h);
    }
}
jhst!(pub ResidualTcbDisclosure {
    unverified_text_bytes: u64;
    isa_required, vermilion_core_zero_smt_discharge_modules, residual_assumptions: V<S>;
});
macro_rules! cp_eq { ($($i:item)+) => { $(#[derive(Clone, Copy, Debug, PartialEq, Eq)] $i)+ }; }
cp_eq!(
    pub struct VerifiedPreflightToken(());
    pub enum PreflightEvidence {
        NotChecked,
        Checked(VerifiedPreflightToken),
    }
    pub struct LegacyStatementToken(());
);
impl VerifiedPreflightToken {
    pub const fn from_verified_receipt(_: &Rec) -> Self {
        Self(())
    }
}
impl LegacyStatementToken {
    pub fn from_legacy_receipt(r: &Rec) -> RRes<Self> {
        let sa = r.statement_authority().map_or(0, |a| a as u8);
        validate_legacy_statement_token_policy(
            r.subject_kind().as_bytes(),
            r.verification_depth() as u8,
            sa,
        )
        .map_err(pe)?;
        Ok(Self(()))
    }
}
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub BoundaryObligationContext {
    pub spec_id, contract_id, abi_id, ssa_blake3: B3;
    pub target_theorem: S;
    pub verification_tier: Vt;
    pub preflight: PreflightEvidence;
});
macro_rules! bl_schema {
    (@g $ty:ident, $cf:ident : $ct:ty, $($rf:ident : $rbt:ty),+) => {
        impl $ty {
            pub const fn $cf(&self) -> $ct { self.body.$cf }
            $(pub fn $rf(&self) -> &$rbt { &self.body.$rf })+
            pub fn ledger_blake3(&self) -> &str { &self.body.ledger_blake3 }
        }
    };
    (
        ref_f: [$($rf:ident : $rt:ty => $rbt:ty),+];
        copy_f: [$cf:ident : $ct:ty];
        impl_for: [$t1:ident, $t2:ident];
    ) => {
        pub struct BoundaryLedgerDigestInput<'a> { $(pub $rf: &'a $rbt,)+ pub $cf: $ct }
        #[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
        #[serde(deny_unknown_fields)]
        struct BoundaryLedgerBody { $($rf: $rt,)+ $cf: $ct, ledger_blake3: S }
        impl Body {
            fn digest(&self) -> S {
                compute_boundary_ledger_blake3(&Bldi { $($rf: &self.$rf,)+ $cf: self.$cf })
            }
        }
        bl_schema!(@g $t1, $cf: $ct, $($rf: $rbt),+);
        bl_schema!(@g $t2, $cf: $ct, $($rf: $rbt),+);
    };
}
bl_schema!(
    ref_f: [
        schema: S => str, identity: Id4 => Id4, proven: Po => Po,
        permitted_axioms: V<Pax> => [Pax], declared_axioms: V<S> => [S],
        vermilion_core: Vcs => Vcs, residual_tcb: Rtd => Rtd
    ];
    copy_f: [verification_tier: Vt];
    impl_for: [Bal, Vbl];
);
pub fn compute_boundary_ledger_blake3(inp: &Bldi<'_>) -> S {
    let Bldi {
        schema,
        identity,
        verification_tier,
        proven,
        permitted_axioms,
        declared_axioms,
        vermilion_core,
        residual_tcb,
    } = *inp;
    let mut h = Hb::new(BOUNDARY_LEDGER_DIGEST_DOMAIN);
    h.lstr0(schema);
    identity.hf(&mut h);
    h.lstr0(verification_tier.as_str());
    proven.hf(&mut h);
    h.u64(permitted_axioms.len() as u64);
    for p in permitted_axioms {
        p.hf(&mut h);
    }
    h.strs(declared_axioms, true);
    vermilion_core.hf(&mut h);
    residual_tcb.hf(&mut h);
    h.hex()
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimBoundLedgerContext(Id4, Vt, Po, V<S>, u8, bool);
impl Bound {
    pub fn bind(r: &Rec, m: &Man, ctx: Ctx) -> RRes<Self> {
        Self::bind_inner(r, Some(m), ctx, false)
    }
    getters!(ref [identity => 0]: Id4; copy [verification_tier => 1]: Vt; ref [proven => 2]: Po; slice [declared_axioms => 3]: S;);
    fn bind_inner(r: &Rec, man: O<&Man>, ctx: Ctx, leg: bool) -> RRes<Self> {
        let [s, c, a, b] = [ctx.spec_id, ctx.contract_id, ctx.abi_id, ctx.ssa_blake3];
        let (t, vt, pf) = (ctx.target_theorem, ctx.verification_tier, ctx.preflight);
        let (vd, sa, cr) = (
            r.verification_depth(),
            r.statement_authority(),
            r.con_ron_declarations_checked(),
        );
        let (mf, ma) = match man {
            Some(m) => {
                let sc = m.semantics_closure_blake3();
                let ms = hex32(sc);
                let ok = (m.spec_id(), m.contract_id(), m.abi_id()) == (&s, &c, &a);
                let cl = [
                    r.source_closure_blake3() == ms,
                    r.base_closure_blake3() == ms,
                ];
                (
                    [leg, true, ok, cl[0], cl[1]],
                    Some((sc, m.target_theorem_ast_blake3())),
                )
            }
            None => ([leg, false, false, false, false], None),
        };
        let ss = [
            t.trim(),
            r.trust_model(),
            r.subject_kind(),
            r.artifact_blake3(),
            r.claim_id(),
            &t,
        ]
        .map(str::as_bytes);
        let u = (
            r.nanoda_stack_size_bytes(),
            cr,
            vd as u8,
            sa.map_or(0, |x| x as u8),
            ax_m(r.axioms()).unwrap_or(255),
        );
        let w = verify_boundary_claim_with_manifest(ss, u, mf, [&s, &c, &a, &b], ma).map_err(pe)?;
        let [si, ci, ai, sb] = [&s, &c, &a, &b].map(hex32);
        let mk = w.declared_axiom_mask();
        let id = Id4 {
            spec_id: si,
            contract_id: ci,
            abi_id: ai,
            artifact_blake3: r.artifact_blake3().into(),
            ssa_blake3: sb,
        };
        let po = Po {
            claim_id: r.claim_id().into(),
            subject_kind: r.subject_kind().into(),
            target_theorem: t,
            trust_model: r.trust_model().into(),
            verification_depth: vd.as_str().into(),
            statement_authority: sa.map(|x| x.as_str().into()),
            nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
            con_ron_passed: cr > 0,
            leanchecker_paranoid_passed: true,
            preflight_checked: matches!(pf, PreflightEvidence::Checked(_)),
            receipt_blake3: r.receipt_blake3().into(),
            manifest_blake3: man.map(|m| m.manifest_blake3_hex().into()),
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
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct BoundaryAuditLedger {
    #[serde(flatten)]
    body: Body,
}
impl Bal {
    pub fn from_claim_bound(
        ClaimBoundLedgerContext(identity, verification_tier, proven, declared_axioms, mk, ob): Bound,
        vc: Vcs,
        mut rt: Rtd,
    ) -> RRes<Self> {
        let rz = &mut rt.vermilion_core_zero_smt_discharge_modules;
        let f = [rz.is_empty(), *rz == vc.zero_smt_discharge_modules, ob];
        let w = verify_boundary_audit_tuple(vc_t(&vc), f, mk).map_err(pe)?;
        if rz.is_empty() {
            *rz = vc.zero_smt_discharge_modules.clone();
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
        if w.digest_verified() {
            body.ledger_blake3 = body.digest();
        }
        Ok(Self { body })
    }
    pub fn from_authenticated(r: &Rec, m: O<&Man>, ctx: Ctx, vc: Vcs, res: Rtd) -> RRes<Self> {
        let b = Bound::bind_inner(r, m, ctx, false)?;
        Self::from_claim_bound(b, vc, res)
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
pub fn verify_boundary_ledger_json(raw: &str) -> RRes<Vbl> {
    let [e1, e2, e3] = BOUNDARY_JSON_ERR_CODES;
    let body: Body = parse_strict_json_as(raw, e1, e2, e3, "l", Den::new)?;
    let (id, pr, vc, rt) = (
        &body.identity,
        &body.proven,
        &body.vermilion_core,
        &body.residual_tcb,
    );
    let cmp = body.digest();
    let pins = match body.permitted_axioms.as_slice() {
        [a, b, c] => validate_pinned_axiom_entries(
            [a, b, c].map(|p| (p.axiom.as_bytes(), p.merkle_pin_blake3.as_bytes())),
        ),
        _ => false,
    };
    let s = [
        &body.schema,
        &pr.subject_kind,
        pr.target_theorem.trim(),
        &pr.verification_depth,
        &pr.trust_model,
        &cmp,
        &body.ledger_blake3,
    ]
    .map(str::as_bytes);
    let d = [
        &id.spec_id,
        &id.contract_id,
        &id.abi_id,
        &id.artifact_blake3,
        &id.ssa_blake3,
        &pr.claim_id,
        &pr.receipt_blake3,
        &body.ledger_blake3,
    ]
    .map(S::as_bytes);
    let o = [&pr.manifest_blake3, &pr.statement_authority].map(|x| x.as_deref().map(str::as_bytes));
    let f = [
        pr.con_ron_passed,
        pr.leanchecker_paranoid_passed,
        pins,
        rt.vermilion_core_zero_smt_discharge_modules == vc.zero_smt_discharge_modules,
    ];
    let u = (
        pr.nanoda_stack_size_bytes,
        ax_m(&body.declared_axioms).unwrap_or(255),
    );
    let w = verify_boundary_json_tuple(s, d, o, u, f, vc_t(vc)).map_err(pe)?;
    Ok(Vbl {
        offline_digest_verified_only: w.offline_digest_verified_only(),
        live_replayed: w.live_replayed(),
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
    let a = pin(ea, &r.artifact_blake3, "artifact_blake3")?;
    let c = pin(ec, &r.claim_id, "claim_id")?;
    let v = r.revalidate_against(pol, a, c)?;
    Ok(Obar {
        schema: OFFLINE_BOUNDARY_AUDIT_SCHEMA,
        status: OFFLINE_BOUNDARY_AUDIT_STATUS,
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
        declared_axioms: ax_v(ax_m(&r.axioms)?),
        vermilion_core: vc,
        note: OFFLINE_BOUNDARY_AUDIT_NOTE,
    })
}
