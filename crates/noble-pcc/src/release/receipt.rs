use super::{check::*, chk, chks, custody::*, de, dn, hex32, RRes};
use crate::{pcc_elf::*, pqc_lms::*};
use noble_pcc_elf_core::{
    admission_core::{ReceiptBoundCoreError as Rbe, *},
    option_b_receipt_core::*,
    receipt_admit_core::{ProvenBoundNonForgeryError as Pbe, *},
    tcb_parsers::option_b_custody_core::{CoreCustodyError as Cce, *},
};
pub use noble_verify_core::release_receipt_wire::{
    compute_certified_bound_blake3, compute_proven_bound_commitment, ReceiptDigestInput,
    CERTIFIED_BOUND_COMMITMENT_DOMAIN, RELEASE_RECEIPT_DIGEST_DOMAIN, RELEASE_RECEIPT_SCHEMA,
};
use noble_verify_core::{
    evidence::ExecutionModel as Em, release_receipt_wire as wire, resource_bound::*,
};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
type O<T> = Option<T>;
type Rdi<'a> = ReceiptDigestInput<'a>;
ta!(
    S = String, SS = &'static str, B3 = [u8; 32], U = usize,
    VD = VerificationDepth, SA = OptionBStatementAuthority, SP = StatementAuthorityPolicy,
    Ev = ReleaseEvidence, Ur = UntrustedReceipt, Rp = ReleasePolicy,
    Fv = FormatValidatedUnreplayed, Vlr = VerifiedLmsReceiptSignature,
    Ule = UntrustedLmsSignedReceiptEnvelope, Ek = CoreReceiptEvidenceKind
);
macro_rules! re {
    ($s:literal) => {
        concat!("E_RELEASE_RECEIPT_", $s)
    };
}
cs!(
    E_DEP = re!("VERIFICATION_DEPTH"),
    E_LEG = re!("LEGACY_STATEMENT_FORBIDDEN"),
    E_FAXI = re!("FORBIDDEN_AXIOM"),
    E_BT = re!("BOUND_THEOREM_MISMATCH"),
    E_BU = re!("BOUND_UNPROVED"),
    E_ZB = re!("ZERO_BOUND_DIGEST")
);
macro_rules! deq { ($($i:item)+) => { $(#[derive(Clone, Debug, PartialEq, Eq)] $i)+ }; }
fn is_adm(k: Ek) -> bool {
    receipt_state_is_admitted(classify_receipt_evidence(k, false))
}
macro_rules! r_enum {
    ($ty:ident, $core:ident, $err:expr, [$( $(#[$m:meta])* $v:ident = $d:literal => $s:literal ),+]) => {
        #[repr(u8)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
        #[serde(rename_all = "snake_case")]
        pub enum $ty { $( $(#[$m])* $v = $d ),+ }
        impl $ty {
            pub const fn as_str(self) -> SS { [$($s),+][self as U - 1] }
            pub fn parse_strict(raw: &str) -> RRes<Self> { match raw { $( $s => Ok(Self::$v), )+ _ => Err(dn($err, raw)) } }
            const fn to_core(o: O<Self>) -> $core { match o { None => $core::None, $( Some(Self::$v) => $core::$v ),+ } }
        }
    };
}
macro_rules! def_receipt_schema {
    (
        pre: [$($a:ident),+]; opt: [$vd:ident, $sa:ident, $cb:ident]; mid: [$($c:ident),+];
        tc: [$($t:ident => $pt:ident = $pc:ident),+]; tail: [$($tn:ident : $tt:ty),+];
    ) => {
        deq!(
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            pub struct UntrustedReceipt {
                $(pub $a: S,)+ pub $vd: O<S>, pub $sa: O<S>, pub $cb: O<S>,
                $(pub $c: S,)+ $(pub $t: S,)+ $(pub $tn: $tt,)+ pub axioms: Vec<S>, pub receipt_blake3: S,
            }
            pub struct ReleasePolicy {
                pub expected_trust_model: S, $(pub $pt: S,)+
                pub required_nanoda_stack_size_bytes: u64, pub permitted_axioms: Vec<S>, pub statement_authority_policy: SP,
            }
            #[derive(Serialize)]
            struct ReceiptBody {
                $($a: S,)+ $vd: VD,
                #[serde(skip_serializing_if = "Option::is_none")] $sa: O<SA>,
                #[serde(skip_serializing_if = "Option::is_none")] $cb: O<S>,
                $($c: S,)+ $($t: S,)+ $($tn: $tt,)+ axioms: Vec<S>,
            }
        );
        impl Ur {
            fn dig_strs(&self) -> [&str; 6] { [$(&self.$c,)+ &self.receipt_blake3] }
        }
        macro_rules! rdig {
            ($s:expr) => {
                ReceiptDigestInput { $($a: &$s.$a,)+ $($c: &$s.$c,)+ $($t: &$s.$t,)+ $($tn: $s.$tn,)+ axioms: &$s.axioms }
            };
        }
        impl Rp {
            pub fn pinned_435() -> Self {
                Self {
                    expected_trust_model: RELEASE_TRUST_MODEL.into(), $($pt: $pc.into(),)+
                    required_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
                    permitted_axioms: RELEASE_PERMITTED_AXIOMS.map(S::from).into(),
                    statement_authority_policy: SP::RequireConsumerGenerated,
                }
            }
            pub fn pinned_435_consumer_only() -> Self { Self::pinned_435() }
            #[doc(hidden)]
            pub fn pinned_435_legacy_compat() -> Self {
                let mut p = Self::pinned_435();
                p.statement_authority_policy = SP::AllowLegacyAndConsumer;
                p
            }
            fn pins_ok(&self, r: &Ur) -> bool { $(r.$t == self.$pt)&&+ }
        }
        impl ReleaseReceipt {
            getters!(
                str [receipt_blake3];
                str [$($a => b.$a),+, $($c => b.$c),+, $($t => b.$t),+];
                $(copy [$tn => b.$tn]: $tt;)+
                copy [$sa => b.$sa]: O<SA>;
                copy [$vd => b.$vd]: VD;
                opt_str [$cb => b.$cb];
                slice [axioms => b.axioms]: S;
            );
            fn build(ev: &Ev, cb: O<S>) -> RRes<Self> {
                let (tc, vd, sa, cr, ax) = (ev.tc(), ev.$vd(), ev.$sa(), ev.con_ron_declarations_checked(), ev.axioms());
                let w = vrw(
                    ev.nanoda_stack_size_bytes(),
                    [ev.nanoda_declarations_checked(), cr, ax.len()],
                    true,
                    [*ev.artifact_blake3(), *ev.export_blake3(), *ev.base_closure_blake3()],
                )?;
                let [ar, cl, bc, ex] = [&w.artifact_blake3(), ev.claim_id(), &w.base_closure_blake3(), &w.export_blake3()].map(hex32);
                let b = ReceiptBody {
                    schema: RELEASE_RECEIPT_SCHEMA.into(), subject_kind: ev.subject().kind_tag().into(),
                    trust_model: RELEASE_TRUST_MODEL.into(), $vd: vd, $sa: sa, $cb: cb,
                    artifact_blake3: ar, claim_id: cl, source_closure_blake3: bc.clone(), base_closure_blake3: bc,
                    export_blake3: ex, $($t: tc.$t().into(),)+
                    nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
                    con_ron_declarations_checked: cr, axioms: ax.to_vec(),
                };
                let receipt_blake3 = rhash(rdig!(b), Some(vd), sa, b.$cb.as_deref());
                Ok(Self { b, receipt_blake3 })
            }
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
        leanchecker_paranoid_sha256 => expected_leanchecker_paranoid_sha256 = PINNED_LEANCHECKER_PARANOID_435_SHA256
    ];
    tail: [nanoda_stack_size_bytes: u64, con_ron_declarations_checked: U];
);
r_enum!(VerificationDepth, CoreVerificationDepth, E_DEP, [
    StatementChecked = 1 => "statement_checked",
    CompilationVerified = 2 => "compilation_verified",
    SpecVerified = 3 => "spec_verified"
]);
r_enum!(OptionBStatementAuthority, CoreStatementAuthority, re!("STATEMENT_AUTHORITY"), [
    ConsumerGenerated = 1 => "consumer_generated",
    #[doc(hidden)] LegacyCallerSupplied = 2 => "legacy_caller_supplied"
]);
pub(crate) const VALID_SUBJECT_KINDS: [SS; 10] = [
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
pub const LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA: SS = "noble-pcc-lms-signed-receipt-envelope/v1";
use self::compute_receipt_blake3_with_bound as rhash;
pub fn compute_receipt_blake3_with_metadata(i: Rdi<'_>, d: O<VD>, a: O<SA>) -> S {
    rhash(i, d, a, None)
}
pub fn compute_receipt_blake3_with_bound(i: Rdi<'_>, d: O<VD>, a: O<SA>, cb: O<&str>) -> S {
    wire::compute_receipt_blake3_with_bound(i, d.map(VD::as_str), a.map(SA::as_str), cb)
}
deq!(
    #[derive(Copy)]
    pub enum StatementAuthorityPolicy {
        AllowLegacyAndConsumer,
        RequireConsumerGenerated,
    }
    #[derive(Serialize)]
    #[doc = "```compile_fail,E0451\nuse noble_pcc::release::ReleaseReceipt; fn f() -> ReleaseReceipt { ReleaseReceipt { b: todo!(), receipt_blake3: todo!() } }\n```"]
    #[doc = "```compile_fail,E0277\nuse noble_pcc::release::ReleaseReceipt; fn forge_from_json(raw: &str) -> Result<ReleaseReceipt, serde_json::Error> { serde_json::from_str(raw) }\n```"]
    pub struct ReleaseReceipt {
        #[serde(flatten)]
        b: ReceiptBody,
        receipt_blake3: String,
    }
    pub struct FormatValidatedUnreplayed(Ur, VD, O<SA>, B3, B3, B3);
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct UntrustedLmsSignedReceiptEnvelope {
        pub schema: S,
        pub signature_kind: S,
        pub receipt: Ur,
        pub lms_signature_hex: S,
    }
    #[doc = "```compile_fail,E0451\nuse noble_pcc::release::receipt::VerifiedLmsReceiptSignature as V; fn f() -> V { V { offline_non_live_authentication: todo!(), live_replayed: todo!(), subject_kind: todo!(), trust_model: todo!(), verification_depth: todo!(), statement_authority: todo!(), receipt_blake3: todo!(), artifact_blake3: todo!(), claim_id: todo!(), signature_kind: todo!(), lms_signature: todo!() } }\n```"]
    #[derive(Serialize)]
    pub struct VerifiedLmsReceiptSignature {
        offline_non_live_authentication: bool,
        live_replayed: bool,
        subject_kind: S,
        trust_model: S,
        verification_depth: VD,
        statement_authority: O<SA>,
        receipt_blake3: String,
        artifact_blake3: S,
        claim_id: S,
        signature_kind: S,
        lms_signature: VerifiedLmsSignature,
    }
);
pub(super) fn vrw(
    st: u64,
    d: [U; 3],
    par: bool,
    h: [B3; 3],
) -> RRes<VerifiedOptionBReceiptWitness> {
    let ec = "E_RELEASE_OPTB_RECEIPT_WITNESS_INVALID";
    noble_pcc_elf_core::tcb_parsers::linked_admission_core::verify_receipt_quorum_upgrade_policy(
        3,
        if par { 3 } else { 2 },
        true,
        false,
        false,
    )
    .map_err(|_| de(ec))?;
    verify_option_b_receipt_witness(
        st,
        d[0] as u64,
        true,
        d[1] as u64,
        par,
        d[2],
        h[0],
        h[1],
        h[2],
    )
    .map_err(|_| de(ec))
}
impl ReleaseReceipt {
    pub fn from_evidence(ev: &Ev) -> RRes<Self> {
        Self::build(ev, None)
    }
    pub fn from_evidence_with_proven_bound(ev: &Ev, b: &ProvenBound) -> RRes<Self> {
        let (cl, ar, ms) = (
            *ev.claim_id(),
            *ev.artifact_blake3(),
            ev.certified_max_stack_bytes(),
        );
        let cb = compute_proven_bound_commitment(&cl, &ar, b);
        let bc = match *b.expr() {
            BoundExpr::Const(v) => Some(v),
            _ => None,
        };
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
            has_proved_max_stack: ms.is_some(),
            proved_max_stack_bytes: ms.unwrap_or(0),
            is_stack_bytes_unit: b.unit() == ResourceUnit::StackBytes,
            is_static_peak_stack_rule: b.accounting_rule() == AccountingRule::StaticPeakStackBytes,
            is_store_world_model: *b.execution_model() == Em::X86_64StoreWorld,
            input_domain_empty: b.input_domain().params.is_empty(),
            is_const_bound: bc.is_some(),
            declared_bound_bytes: bc.unwrap_or(0),
        })
        .map_err(|e| {
            use Pbe::*;
            de(match e {
                MissingLiveReplay => re!("UNREPLAYED"),
                EvidenceMismatch => re!("BOUND_EVIDENCE_MISMATCH"),
                ZeroDigest => E_ZB,
                LegacyForbidden => E_LEG,
                InvalidDepth => E_DEP,
                TheoremMismatch => E_BT,
                Unproved => E_BU,
            })
        })?;
        Self::build(ev, Some(hex32(&cb)))
    }
}
macro_rules! uget { ($($n:ident),+) => { $(pub fn $n(&self) -> &str { &self.0.$n })+ }; }
impl Fv {
    uget!(
        subject_kind,
        trust_model,
        source_closure_blake3,
        base_closure_blake3,
        receipt_blake3
    );
    getters!(
        copy [verification_depth => 1]: VD;
        copy [statement_authority => 2]: O<SA>;
        ref [artifact_blake3 => 3, claim_id => 4]: B3;
        opt_str [certified_bound_blake3 => 0.certified_bound_blake3];
        copy [con_ron_declarations_checked => 0.con_ron_declarations_checked]: U;
    );
    pub fn artifact_blake3_hex(&self) -> S {
        hex32(&self.3)
    }
    pub fn claim_id_hex(&self) -> S {
        hex32(&self.4)
    }
    pub fn is_live_replayed(&self) -> bool {
        is_adm(Ek::OfflineFormatRevalidated)
    }
}
fn hx(s: &str) -> RRes<B3> {
    decode_strict_lower_hex_32(s, "d", "E_RELEASE_INVALID_HEX_DIGEST")
}
impl Ur {
    pub fn revalidate_against(&self, p: &Rp, ea: B3, ec: B3) -> RRes<Fv> {
        let (s, sk, cb) = (
            self,
            self.subject_kind.as_str(),
            self.certified_bound_blake3.as_deref(),
        );
        let (pd, pa) = (
            s.verification_depth
                .as_deref()
                .map(VD::parse_strict)
                .transpose()?,
            s.statement_authority
                .as_deref()
                .map(SA::parse_strict)
                .transpose()?,
        );
        let bnz = cb.map(hx).transpose()?.is_some_and(|x| x != [0; 32]);
        validate_receipt_bound_authority_coupling(
            cb.is_some(),
            bnz,
            SA::to_core(pa),
            VD::to_core(pd),
        )
        .map_err(|e| {
            use Rbe::*;
            de(match e {
                BoundTheoremMismatch => E_BT,
                BoundUnproved => E_BU,
                ZeroBoundDigest => E_ZB,
                LegacyStatementForbidden => E_LEG,
                InvalidVerificationDepth => E_DEP,
            })
        })?;
        let req_c = p.statement_authority_policy == SP::RequireConsumerGenerated;
        let optb = req_c && sk == VALID_SUBJECT_KINDS[8];
        verify_statement_authority_policy(req_c, pa != Some(SA::LegacyCallerSupplied))
            .map_err(|_| de(E_LEG))?;
        verify_statement_authority_policy(optb, pa == Some(SA::ConsumerGenerated))
            .map_err(|_| de(E_LEG))?;
        if optb {
            verify_depth_meets_minimum(
                pd.map_or(0, |d| d as u8),
                CUSTODY_DEPTH_COMPILATION_VERIFIED,
            )
            .map_err(|_| de(E_DEP))?;
        }
        chks(&[
            (s.schema == RELEASE_RECEIPT_SCHEMA, re!("SCHEMA")),
            (VALID_SUBJECT_KINDS.contains(&sk), re!("SUBJECT_KIND")),
            (s.trust_model == p.expected_trust_model, re!("TRUST_MODEL")),
            (
                s.nanoda_stack_size_bytes == p.required_nanoda_stack_size_bytes,
                re!("STACK_LIMIT"),
            ),
            (s.con_ron_declarations_checked > 0, re!("CON_RON_DECLS")),
            (p.pins_ok(s), re!("TOOLCHAIN_PIN")),
            (s.axioms.len() <= 64, E_FAXI),
        ])?;
        let mut seen = BTreeSet::new();
        for ax in &s.axioms {
            chk(p.permitted_axioms.contains(ax), E_FAXI)?;
            chk(seen.insert(ax), re!("DUPLICATE_AXIOM"))?;
        }
        let mut ds = [[0; 32]; 6];
        for (dst, src) in ds.iter_mut().zip(s.dig_strs()) {
            *dst = hx(src)?;
        }
        chk(
            rhash(rdig!(s), pd, pa, cb) == s.receipt_blake3,
            re!("TAMPERED"),
        )?;
        let [na, nc, ns, nb, ne, nr] = ds.map(|x| x != [0; 32]);
        verify_option_b_custody_chain(na, nc, ns, nb, ne, nr, ds[0] == ea, ds[1] == ec).map_err(
            |e| {
                use Cce::*;
                de(match e {
                    ArtifactMismatch => re!("ARTIFACT_MISMATCH"),
                    ClaimIdMismatch => re!("CLAIM_MISMATCH"),
                    _ => re!("HEX"),
                })
            },
        )?;
        Ok(FormatValidatedUnreplayed(
            s.clone(),
            pd.unwrap_or(VD::StatementChecked),
            pa,
            ds[0],
            ds[1],
            ds[5],
        ))
    }
}
impl Vlr {
    getters!(
        str [subject_kind, trust_model, receipt_blake3, artifact_blake3, claim_id, signature_kind];
        copy [live_replayed, offline_non_live_authentication, is_live_replayed => live_replayed]: bool;
        copy [verification_depth]: VD;
        copy [statement_authority]: O<SA>;
        ref [lms_signature]: VerifiedLmsSignature;
    );
}
pub fn verify_lms_signed_release_receipt(
    env: &Ule,
    pk: &LmsPublicKey,
    pol: &Rp,
    ea: B3,
    ec: B3,
) -> RRes<Vlr> {
    chks(&[
        (
            env.schema == LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA,
            "E_LMS_RECEIPT_ENVELOPE_SCHEMA",
        ),
        (
            env.signature_kind == LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
            "E_LMS_RECEIPT_SIGNATURE_KIND",
        ),
    ])?;
    let FormatValidatedUnreplayed(u, vd, sa, art, cl, rec) =
        env.receipt.revalidate_against(pol, ea, ec)?;
    let me = |e: LmsError| dn(e.code, e.message);
    let lms_signature = verify_lms_signature(
        pk,
        &LmsSignature::from_hex(&env.lms_signature_hex).map_err(me)?,
        &canonical_receipt_signing_message(&rec, &art, &cl),
    )
    .map_err(me)?;
    let live = is_adm(Ek::OfflineLmsAuthenticated);
    Ok(Vlr {
        offline_non_live_authentication: !live,
        live_replayed: live,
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
