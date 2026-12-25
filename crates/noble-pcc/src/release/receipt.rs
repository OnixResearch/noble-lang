use super::{
    check::{decode_strict_lower_hex_32, ReleaseEvidence},
    custody::*,
    dn, hex32, RRes,
};
use crate::{pcc_elf::*, pqc_lms::*};
use noble_pcc_elf_core::{
    admission_core::*, option_b_receipt_core::*, receipt_admit_core::*,
    tcb_parsers::option_b_custody_core::*,
};
pub use noble_verify_core::release_receipt_wire::{
    compute_certified_bound_blake3, compute_proven_bound_commitment, ReceiptDigestInput,
    CERTIFIED_BOUND_COMMITMENT_DOMAIN, RELEASE_RECEIPT_DIGEST_DOMAIN, RELEASE_RECEIPT_SCHEMA,
};
use noble_verify_core::{
    evidence::ExecutionModel,
    release_receipt_wire as wire,
    resource_bound::{AccountingRule, BoundExpr, ProvenBound, ResourceUnit},
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
type S = String;
type B3 = [u8; 32];
type VD = VerificationDepth;
type SA = OptionBStatementAuthority;
type SP = StatementAuthorityPolicy;
macro_rules! re {
    ($s:literal) => {
        concat!("E_RELEASE_RECEIPT_", $s)
    };
}
macro_rules! rc_get {
    (s [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.$n })+ rc_get!($($r)*); };
    (bs [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.b.$n })+ rc_get!($($r)*); };
    (bc [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.b.$n })+ rc_get!($($r)*); };
    (us [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.u.$n })+ rc_get!($($r)*); };
    (c [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$n })+ rc_get!($($r)*); };
    () => {};
}
macro_rules! r_enum {
    ($ty:ident, $core:ident, $err:expr, [$( $(#[$m:meta])* $v:ident => $s:literal ),+ $(,)?]) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
        #[serde(rename_all = "snake_case")]
        pub enum $ty { $( $(#[$m])* $v ),+ }
        impl $ty {
            pub const fn as_str(self) -> &'static str { match self { $( Self::$v => $s ),+ } }
            pub fn parse_strict(raw: &str) -> RRes<Self> {
                match raw { $( $s => Ok(Self::$v), )+ o => Err(dn($err, format!("bad `{o}`"))) }
            }
            const fn to_core(o: Option<Self>) -> $core {
                match o { None => $core::None, $( Some(Self::$v) => $core::$v ),+ }
            }
        }
    };
}
macro_rules! def_receipt_schema {
    (
        pre: [$($a:ident),+];
        opt: [$($b:ident),+];
        mid: [$($c:ident),+];
        tc: [$($t:ident => $pt:ident = $pc:ident),+ $(,)?];
    ) => {
        #[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
        #[serde(deny_unknown_fields)]
        pub struct UntrustedReceipt {
            $(pub $a: S,)+
            $(pub $b: Option<S>,)+
            $(pub $c: S,)+
            $(pub $t: S,)+
            pub nanoda_stack_size_bytes: u64,
            pub con_ron_declarations_checked: usize,
            pub axioms: Vec<S>,
            pub receipt_blake3: S,
        }
        macro_rules! rdig {
            ($s:expr) => {
                ReceiptDigestInput {
                    $($a: &$s.$a,)+
                    $($c: &$s.$c,)+
                    $($t: &$s.$t,)+
                    nanoda_stack_size_bytes: $s.nanoda_stack_size_bytes,
                    con_ron_declarations_checked: $s.con_ron_declarations_checked,
                    axioms: &$s.axioms,
                }
            };
        }
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct ReleasePolicy {
            pub expected_trust_model: S,
            $(pub $pt: S,)+
            pub required_nanoda_stack_size_bytes: u64,
            pub permitted_axioms: Vec<S>,
            pub statement_authority_policy: SP,
        }
        impl ReleasePolicy {
            pub fn pinned_435() -> Self {
                Self {
                    expected_trust_model: RELEASE_TRUST_MODEL.into(),
                    $($pt: $pc.into(),)+
                    required_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
                    permitted_axioms: RELEASE_PERMITTED_AXIOMS.map(S::from).into(),
                    statement_authority_policy: SP::RequireConsumerGenerated,
                }
            }
            pub fn pinned_435_consumer_only() -> Self {
                Self::pinned_435()
            }
            #[doc(hidden)]
            pub fn pinned_435_legacy_compat() -> Self {
                let mut p = Self::pinned_435();
                p.statement_authority_policy = SP::AllowLegacyAndConsumer;
                p
            }
            fn pins_ok(&self, r: &UntrustedReceipt) -> bool {
                $(r.$t == self.$pt)&&+
            }
        }
        #[derive(Clone, Debug, PartialEq, Eq, Serialize)]
        struct ReceiptBody {
            $($a: S,)+
            verification_depth: VD,
            #[serde(skip_serializing_if = "Option::is_none")]
            statement_authority: Option<SA>,
            #[serde(skip_serializing_if = "Option::is_none")]
            certified_bound_blake3: Option<S>,
            $($c: S,)+
            $($t: S,)+
            nanoda_stack_size_bytes: u64,
            con_ron_declarations_checked: usize,
            axioms: Vec<S>,
        }
        fn mk_receipt(ev: &ReleaseEvidence, w: &VerifiedOptionBReceiptWitness, cb: Option<S>) -> ReleaseReceipt {
            let (tc, bc) = (ev.tc(), hex32(&w.base_closure_blake3()));
            let b = ReceiptBody {
                schema: RELEASE_RECEIPT_SCHEMA.into(),
                subject_kind: ev.subject().kind_tag().into(),
                trust_model: RELEASE_TRUST_MODEL.into(),
                verification_depth: ev.verification_depth(),
                statement_authority: ev.statement_authority(),
                certified_bound_blake3: cb,
                artifact_blake3: hex32(&w.artifact_blake3()),
                claim_id: hex32(ev.claim_id()),
                source_closure_blake3: bc.clone(),
                base_closure_blake3: bc,
                export_blake3: hex32(&w.export_blake3()),
                $($t: tc.$t().into(),)+
                nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
                con_ron_declarations_checked: ev.con_ron_declarations_checked(),
                axioms: ev.axioms().to_vec(),
            };
            let receipt_blake3 = compute_receipt_blake3_with_bound(
                rdig!(b),
                Some(b.verification_depth),
                b.statement_authority,
                b.certified_bound_blake3.as_deref(),
            );
            ReleaseReceipt { b, receipt_blake3 }
        }
    };
}
def_receipt_schema!(
    pre: [schema, subject_kind, trust_model];
    opt: [verification_depth, statement_authority, certified_bound_blake3];
    mid: [artifact_blake3, claim_id, source_closure_blake3, base_closure_blake3, export_blake3];
    tc: [
        lean_binary_sha256 => expected_lean_binary_sha256 = PINNED_LEAN_435_BINARY_SHA256,
        libleanshared_sha256 => expected_libleanshared_sha256 = PINNED_LIBLEANSHARED_435_SHA256,
        leanexport_sha256 => expected_leanexport_sha256 = PINNED_LEANEXPORT_435_SHA256,
        nanoda_sha256 => expected_nanoda_sha256 = PINNED_NANODA_435_SHA256,
        con_ron_sha256 => expected_con_ron_sha256 = PINNED_CON_RON_435_SHA256,
        leanchecker_paranoid_sha256 => expected_leanchecker_paranoid_sha256 = PINNED_LEANCHECKER_PARANOID_435_SHA256,
    ];
);
const E_DEP: &str = re!("VERIFICATION_DEPTH");
const E_LEG: &str = re!("LEGACY_STATEMENT_FORBIDDEN");
const E_FAXI: &str = re!("FORBIDDEN_AXIOM");
r_enum!(
    VerificationDepth,
    CoreVerificationDepth,
    E_DEP,
    [
        StatementChecked => "statement_checked",
        CompilationVerified => "compilation_verified",
        SpecVerified => "spec_verified"
    ]
);
r_enum!(
    OptionBStatementAuthority,
    CoreStatementAuthority,
    re!("STATEMENT_AUTHORITY"),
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
pub const LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA: &str = "noble-pcc-lms-signed-receipt-envelope/v1";
pub fn compute_receipt_blake3_with_metadata(
    i: ReceiptDigestInput<'_>,
    d: Option<VD>,
    a: Option<SA>,
) -> S {
    compute_receipt_blake3_with_bound(i, d, a, None)
}
pub fn compute_receipt_blake3_with_bound(
    i: ReceiptDigestInput<'_>,
    d: Option<VD>,
    a: Option<SA>,
    cb: Option<&str>,
) -> S {
    wire::compute_receipt_blake3_with_bound(i, d.map(VD::as_str), a.map(SA::as_str), cb)
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::ReleaseReceipt; fn f() -> ReleaseReceipt { ReleaseReceipt { b: todo!(), receipt_blake3: todo!() } }\n```"]
#[doc = "```compile_fail,E0277\nuse noble_pcc::release::ReleaseReceipt; fn forge_from_json(raw: &str) -> Result<ReleaseReceipt, serde_json::Error> { serde_json::from_str(raw) }\n```"]
pub struct ReleaseReceipt {
    #[serde(flatten)]
    b: ReceiptBody,
    receipt_blake3: String,
}
pub(super) fn verify_receipt_witness(
    stack: u64,
    nan: usize,
    cr: usize,
    par: bool,
    ax: usize,
    art: B3,
    exp: B3,
    base: B3,
) -> RRes<VerifiedOptionBReceiptWitness> {
    verify_option_b_receipt_witness(stack, nan as u64, true, cr as u64, par, ax, art, exp, base)
        .map_err(|c| dn("E_RELEASE_OPTB_RECEIPT_WITNESS_INVALID", format!("w({c})")))
}
impl ReleaseReceipt {
    pub fn from_evidence(ev: &ReleaseEvidence) -> RRes<Self> {
        Self::build(ev, None)
    }
    pub fn from_evidence_with_proven_bound(ev: &ReleaseEvidence, b: &ProvenBound) -> RRes<Self> {
        let (cl, ar) = (*ev.claim_id(), *ev.artifact_blake3());
        let cb = compute_proven_bound_commitment(&cl, &ar, b);
        let (ic, db) = match b.expr() {
            BoundExpr::Const(v) => (true, *v),
            _ => (false, 0),
        };
        let (hp, pm) = ev
            .certified_max_stack_bytes()
            .map_or((false, 0), |v| (true, v));
        validate_proven_bound_non_forgery(&ProvenBoundNonForgeryInput {
            live_triple_kernel_replayed: true,
            consumer_owned_statement: ev.statement_authority() == Some(SA::ConsumerGenerated),
            is_compilation_or_spec_depth: ev.verification_depth() != VD::StatementChecked,
            bound_claim_id: cl,
            evidence_claim_id: cl,
            bound_artifact_blake3: ar,
            evidence_artifact_blake3: ar,
            commitment_blake3: cb,
            theorem_verified: ev.verified_theorems().iter().any(|t| t == b.theorem_ref()),
            has_proved_max_stack: hp,
            proved_max_stack_bytes: pm,
            is_stack_bytes_unit: b.unit() == ResourceUnit::StackBytes,
            is_static_peak_stack_rule: b.accounting_rule() == AccountingRule::StaticPeakStackBytes,
            is_store_world_model: *b.execution_model() == ExecutionModel::X86_64StoreWorld,
            input_domain_empty: b.input_domain().params.is_empty(),
            is_const_bound: ic,
            declared_bound_bytes: db,
        })
        .map_err(|e| {
            use ProvenBoundNonForgeryError as E;
            dn(
                match e {
                    E::MissingLiveReplay => re!("UNREPLAYED"),
                    E::EvidenceMismatch => re!("BOUND_EVIDENCE_MISMATCH"),
                    E::ZeroDigest => re!("ZERO_BOUND_DIGEST"),
                    E::LegacyForbidden => E_LEG,
                    E::InvalidDepth => E_DEP,
                    E::TheoremMismatch => re!("BOUND_THEOREM_MISMATCH"),
                    E::Unproved => re!("BOUND_UNPROVED"),
                },
                format!("{e:?}"),
            )
        })?;
        Self::build(ev, Some(hex32(&cb)))
    }
    fn build(ev: &ReleaseEvidence, cb: Option<S>) -> RRes<Self> {
        let w = verify_receipt_witness(
            ev.nanoda_stack_size_bytes(),
            ev.nanoda_declarations_checked(),
            ev.con_ron_declarations_checked(),
            true,
            ev.axioms().len(),
            *ev.artifact_blake3(),
            *ev.export_blake3(),
            *ev.base_closure_blake3(),
        )?;
        Ok(mk_receipt(ev, &w, cb))
    }
    rc_get!(
        bs [
            schema, subject_kind, trust_model, artifact_blake3, claim_id, source_closure_blake3,
            base_closure_blake3, export_blake3, lean_binary_sha256, nanoda_sha256,
            leanchecker_paranoid_sha256, con_ron_sha256
        ];
        s [receipt_blake3];
        bc [statement_authority]: Option<SA>;
        bc [verification_depth]: VD;
        bc [nanoda_stack_size_bytes]: u64;
        bc [con_ron_declarations_checked]: usize;
    );
    pub fn certified_bound_blake3(&self) -> Option<&str> {
        self.b.certified_bound_blake3.as_deref()
    }
    pub fn axioms(&self) -> &[S] {
        &self.b.axioms
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FormatValidatedUnreplayed {
    u: UntrustedReceipt,
    d: VD,
    a: Option<SA>,
    art: B3,
    cl: B3,
    rec: B3,
}
impl FormatValidatedUnreplayed {
    rc_get!(
        us [subject_kind, trust_model, source_closure_blake3, base_closure_blake3, receipt_blake3];
    );
    pub const fn verification_depth(&self) -> VD {
        self.d
    }
    pub const fn statement_authority(&self) -> Option<SA> {
        self.a
    }
    pub fn artifact_blake3(&self) -> &B3 {
        &self.art
    }
    pub fn claim_id(&self) -> &B3 {
        &self.cl
    }
    pub fn certified_bound_blake3(&self) -> Option<&str> {
        self.u.certified_bound_blake3.as_deref()
    }
    pub const fn con_ron_declarations_checked(&self) -> usize {
        self.u.con_ron_declarations_checked
    }
    pub fn artifact_blake3_hex(&self) -> S {
        hex32(&self.art)
    }
    pub fn claim_id_hex(&self) -> S {
        hex32(&self.cl)
    }
    pub fn is_live_replayed(&self) -> bool {
        receipt_state_is_admitted(classify_receipt_evidence(
            CoreReceiptEvidenceKind::OfflineFormatRevalidated,
            false,
        ))
    }
}
impl UntrustedReceipt {
    pub fn revalidate_against(
        &self,
        p: &ReleasePolicy,
        ea: B3,
        ec: B3,
    ) -> RRes<FormatValidatedUnreplayed> {
        let hx = |s: &str| decode_strict_lower_hex_32(s, "digest", "E_RELEASE_INVALID_HEX_DIGEST");
        let (pd, pa) = (
            self.verification_depth
                .as_deref()
                .map(VD::parse_strict)
                .transpose()?,
            self.statement_authority
                .as_deref()
                .map(SA::parse_strict)
                .transpose()?,
        );
        let (hb, bnz) = match &self.certified_bound_blake3 {
            Some(h) => (true, hx(h)? != [0u8; 32]),
            None => (false, false),
        };
        validate_receipt_bound_authority_coupling(hb, bnz, SA::to_core(pa), VD::to_core(pd))
            .map_err(|e| {
                use ReceiptBoundCoreError as E;
                dn(
                    match e {
                        E::BoundTheoremMismatch => re!("BOUND_THEOREM_MISMATCH"),
                        E::BoundUnproved => re!("BOUND_UNPROVED"),
                        E::ZeroBoundDigest => re!("ZERO_BOUND_DIGEST"),
                        E::LegacyStatementForbidden => E_LEG,
                        E::InvalidVerificationDepth => E_DEP,
                    },
                    format!("{e:?}"),
                )
            })?;
        let req_c = p.statement_authority_policy == SP::RequireConsumerGenerated;
        let optb = req_c && self.subject_kind == "option_b_verified_export";
        verify_statement_authority_policy(req_c, pa != Some(SA::LegacyCallerSupplied))
            .map_err(|_| dn(E_LEG, "legacy"))?;
        verify_statement_authority_policy(optb, pa == Some(SA::ConsumerGenerated))
            .map_err(|_| dn(E_LEG, "consumer"))?;
        if optb {
            let rank = match pd {
                Some(VD::StatementChecked) => CUSTODY_DEPTH_STATEMENT_CHECKED,
                Some(VD::CompilationVerified) => CUSTODY_DEPTH_COMPILATION_VERIFIED,
                Some(VD::SpecVerified) => CUSTODY_DEPTH_SPEC_VERIFIED,
                None => CUSTODY_DEPTH_UNKNOWN,
            };
            verify_depth_meets_minimum(rank, CUSTODY_DEPTH_COMPILATION_VERIFIED)
                .map_err(|_| dn(E_DEP, "depth"))?;
        }
        for (ok, c) in [
            (self.schema == RELEASE_RECEIPT_SCHEMA, re!("SCHEMA")),
            (
                VALID_SUBJECT_KINDS.contains(&self.subject_kind.as_str()),
                re!("SUBJECT_KIND"),
            ),
            (
                self.trust_model == p.expected_trust_model,
                re!("TRUST_MODEL"),
            ),
            (
                self.nanoda_stack_size_bytes == p.required_nanoda_stack_size_bytes,
                re!("STACK_LIMIT"),
            ),
            (self.con_ron_declarations_checked > 0, re!("CON_RON_DECLS")),
            (p.pins_ok(self), re!("TOOLCHAIN_PIN")),
            (self.axioms.len() <= 64, E_FAXI),
        ] {
            ensure_err!(ok, dn(c, c));
        }
        let mut seen = BTreeSet::new();
        for ax in &self.axioms {
            ensure_dn!(p.permitted_axioms.contains(ax), E_FAXI, "`{ax}`");
            ensure_dn!(seen.insert(ax.as_str()), re!("DUPLICATE_AXIOM"), "`{ax}`");
        }
        let (art, cl, src, base, exp, rec) = (
            hx(&self.artifact_blake3)?,
            hx(&self.claim_id)?,
            hx(&self.source_closure_blake3)?,
            hx(&self.base_closure_blake3)?,
            hx(&self.export_blake3)?,
            hx(&self.receipt_blake3)?,
        );
        ensure_err!(
            compute_receipt_blake3_with_bound(
                rdig!(self),
                pd,
                pa,
                self.certified_bound_blake3.as_deref()
            ) == self.receipt_blake3,
            dn(re!("TAMPERED"), "tampered")
        );
        let nz = |x| x != [0u8; 32];
        verify_option_b_custody_chain(
            nz(art),
            nz(cl),
            nz(src),
            nz(base),
            nz(exp),
            nz(rec),
            art == ea,
            cl == ec,
        )
        .map_err(|e| {
            let c = match e {
                CoreCustodyError::ArtifactMismatch => re!("ARTIFACT_MISMATCH"),
                CoreCustodyError::ClaimIdMismatch => re!("CLAIM_MISMATCH"),
                _ => re!("HEX"),
            };
            dn(c, c)
        })?;
        Ok(FormatValidatedUnreplayed {
            u: self.clone(),
            d: pd.unwrap_or(VD::StatementChecked),
            a: pa,
            art,
            cl,
            rec,
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UntrustedLmsSignedReceiptEnvelope {
    pub schema: S,
    pub signature_kind: S,
    pub receipt: UntrustedReceipt,
    pub lms_signature_hex: S,
}
#[doc = "```compile_fail,E0451\nuse noble_pcc::release::receipt::VerifiedLmsReceiptSignature as V; fn f() -> V { V { offline_non_live_authentication: todo!(), live_replayed: todo!(), subject_kind: todo!(), trust_model: todo!(), verification_depth: todo!(), statement_authority: todo!(), receipt_blake3: todo!(), artifact_blake3: todo!(), claim_id: todo!(), signature_kind: todo!(), lms_signature: todo!() } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedLmsReceiptSignature {
    offline_non_live_authentication: bool,
    live_replayed: bool,
    subject_kind: S,
    trust_model: S,
    verification_depth: VD,
    statement_authority: Option<SA>,
    receipt_blake3: String,
    artifact_blake3: S,
    claim_id: S,
    signature_kind: S,
    lms_signature: VerifiedLmsSignature,
}
impl VerifiedLmsReceiptSignature {
    rc_get!(
        c [live_replayed, offline_non_live_authentication]: bool;
        s [subject_kind, trust_model, receipt_blake3, artifact_blake3, claim_id, signature_kind];
        c [verification_depth]: VD;
        c [statement_authority]: Option<SA>;
    );
    pub fn lms_signature(&self) -> &VerifiedLmsSignature {
        &self.lms_signature
    }
    pub const fn is_live_replayed(&self) -> bool {
        self.live_replayed
    }
}
pub fn verify_lms_signed_release_receipt(
    env: &UntrustedLmsSignedReceiptEnvelope,
    pk: &LmsPublicKey,
    pol: &ReleasePolicy,
    ea: B3,
    ec: B3,
) -> RRes<VerifiedLmsReceiptSignature> {
    ensure_err!(
        env.schema == LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA,
        dn("E_LMS_RECEIPT_ENVELOPE_SCHEMA", "s")
    );
    ensure_err!(
        env.signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        dn("E_LMS_RECEIPT_SIGNATURE_KIND", "k")
    );
    let (v, me) = (
        env.receipt.revalidate_against(pol, ea, ec)?,
        |e: LmsError| dn(e.code, e.message),
    );
    let sig = verify_lms_signature(
        pk,
        &LmsSignature::from_hex(&env.lms_signature_hex).map_err(me)?,
        &canonical_receipt_signing_message(&v.rec, &v.art, &v.cl),
    )
    .map_err(me)?;
    let live = receipt_state_is_admitted(classify_receipt_evidence(
        CoreReceiptEvidenceKind::OfflineLmsAuthenticated,
        false,
    ));
    Ok(VerifiedLmsReceiptSignature {
        offline_non_live_authentication: !live,
        live_replayed: live,
        subject_kind: v.u.subject_kind,
        trust_model: v.u.trust_model,
        verification_depth: v.d,
        statement_authority: v.a,
        receipt_blake3: v.u.receipt_blake3,
        artifact_blake3: v.u.artifact_blake3,
        claim_id: v.u.claim_id,
        signature_kind: env.signature_kind.clone(),
        lms_signature: sig,
    })
}
