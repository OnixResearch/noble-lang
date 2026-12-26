use super::{check::*, custody::*, de, dn, hex32, RRes};
use crate::{pcc_elf::*, pqc_lms::*};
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
    Ule = UntrustedLmsSignedReceiptEnvelope
);
fn pce(e: PccReceiptLedgerError) -> ReleaseDenial {
    de(e.error_code())
}
macro_rules! deq { ($($i:item)+) => { $(#[derive(Clone, Debug, PartialEq, Eq)] $i)+ }; }
macro_rules! r_enum {
    ($ty:ident, $pf:ident, [$($(#[$m:meta])* $v:ident = $d:literal => $s:literal),+]) => {
        #[repr(u8)]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
        #[serde(rename_all = "snake_case")]
        pub enum $ty { $($(#[$m])* $v = $d),+ }
        impl $ty {
            pub const fn as_str(self) -> SS { [$($s),+][self as U - 1] }
            pub fn parse_strict(raw: &str) -> RRes<Self> {
                let r = $pf(raw.as_bytes()).map_err(|e| dn(e.error_code(), raw))?;
                Ok([$(Self::$v),+][r as U - 1])
            }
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
        macro_rules! rdig {
            ($s:expr) => {
                ReceiptDigestInput { $($a: &$s.$a,)+ $($c: &$s.$c,)+ $($t: &$s.$t,)+ $($tn: $s.$tn,)+ axioms: &$s.axioms }
            };
        }
        impl Ur {
            fn dig_bytes(&self) -> [&[u8]; 6] { [$(self.$c.as_bytes(),)+ self.receipt_blake3.as_bytes()] }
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
                let (st, cnt, rks, digs) = ev.mint_args();
                let (tc, vd, sa) = (ev.tc(), ev.$vd(), ev.$sa());
                let w = verify_receipt_mint_args(st, cnt, rks, [true, cb.is_some()], digs).map_err(pce)?;
                let [ar, cl, bc, ex] = [&w.artifact_blake3(), &w.claim_id(), &w.base_closure_blake3(), &w.export_blake3()].map(hex32);
                let b = ReceiptBody {
                    schema: RELEASE_RECEIPT_SCHEMA.into(), subject_kind: ev.subject().kind_tag().into(),
                    trust_model: RELEASE_TRUST_MODEL.into(), $vd: vd, $sa: sa, $cb: cb,
                    artifact_blake3: ar, claim_id: cl, source_closure_blake3: bc.clone(), base_closure_blake3: bc,
                    export_blake3: ex, $($t: tc.$t().into(),)+
                    nanoda_stack_size_bytes: w.nanoda_stack_bytes(),
                    con_ron_declarations_checked: cnt[1], axioms: ev.axioms().to_vec(),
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
r_enum!(VerificationDepth, parse_verification_depth_rank, [
    StatementChecked = 1 => "statement_checked",
    CompilationVerified = 2 => "compilation_verified",
    SpecVerified = 3 => "spec_verified"
]);
r_enum!(OptionBStatementAuthority, parse_statement_authority_rank, [
    ConsumerGenerated = 1 => "consumer_generated",
    #[doc(hidden)] LegacyCallerSupplied = 2 => "legacy_caller_supplied"
]);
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
    pub struct FormatValidatedUnreplayed(Ur, VD, O<SA>, B3, B3);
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
st!(#[derive(Clone, Debug, PartialEq, Eq, Deserialize)] #[serde(deny_unknown_fields)] pub UntrustedLmsSignedReceiptEnvelope {
    pub schema, signature_kind, lms_signature_hex: S;
    pub receipt: Ur;
});
impl ReleaseReceipt {
    pub fn from_evidence(ev: &Ev) -> RRes<Self> {
        Self::build(ev, None)
    }
    pub fn from_evidence_with_proven_bound(ev: &Ev, b: &ProvenBound) -> RRes<Self> {
        let ([f0, f1, f2, f3], [cl, ar], ms) = ev.bound_args(b.theorem_ref());
        let cb = compute_proven_bound_commitment(&cl, &ar, b);
        let bc = match *b.expr() {
            BoundExpr::Const(v) => Some(v),
            _ => None,
        };
        let f = [
            f0,
            f1,
            f2,
            f3,
            ms.is_some(),
            b.unit() == ResourceUnit::StackBytes,
            b.accounting_rule() == AccountingRule::StaticPeakStackBytes,
            *b.execution_model() == Em::X86_64StoreWorld,
            b.input_domain().params.is_empty(),
            bc.is_some(),
        ];
        let inp = build_proven_bound_input(f, [cl, ar, cb], [ms.unwrap_or(0), bc.unwrap_or(0)]);
        validate_proven_bound_non_forgery(&inp)
            .map_err(|e| pce(map_proven_bound_non_forgery_err(e)))?;
        let bw = verify_receipt_proven_bound_custody(&inp).map_err(pce)?;
        Self::build(
            ev,
            bw.has_certified_bound()
                .then(|| hex32(&bw.receipt_blake3())),
        )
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
        receipt_state_is_admitted(classify_receipt_evidence(
            Ek::OfflineFormatRevalidated,
            false,
        ))
    }
}
impl Ur {
    fn revalidate_custody(
        &self,
        p: &Rp,
        ea: B3,
        ec: B3,
    ) -> RRes<(Fv, VerifiedReceiptCustodyWitness)> {
        let s = self;
        let pd = s
            .verification_depth
            .as_deref()
            .map(VD::parse_strict)
            .transpose()?;
        let pa = s
            .statement_authority
            .as_deref()
            .map(SA::parse_strict)
            .transpose()?;
        let cmp = rhash(rdig!(s), pd, pa, s.certified_bound_blake3.as_deref());
        let mut seen = BTreeSet::new();
        let ss = [
            &s.schema,
            &s.subject_kind,
            &s.trust_model,
            &p.expected_trust_model,
            &cmp,
            &s.receipt_blake3,
        ]
        .map(S::as_bytes);
        let oo = [
            &s.verification_depth,
            &s.statement_authority,
            &s.certified_bound_blake3,
        ]
        .map(|o| o.as_deref().map(str::as_bytes));
        let ff = [
            p.statement_authority_policy == SP::RequireConsumerGenerated,
            p.pins_ok(s),
            s.axioms.iter().all(|a| p.permitted_axioms.contains(a)),
            s.axioms.iter().all(|a| seen.insert(a)),
        ];
        let u = [
            s.nanoda_stack_size_bytes,
            p.required_nanoda_stack_size_bytes,
        ];
        let n = [s.con_ron_declarations_checked, s.axioms.len()];
        let w = verify_untrusted_receipt_args(ss, oo, s.dig_bytes(), u, n, ff, [ea, ec])
            .map_err(pce)?;
        let fv = FormatValidatedUnreplayed(
            s.clone(),
            pd.unwrap_or(VD::StatementChecked),
            pa,
            w.artifact_blake3(),
            w.claim_id(),
        );
        Ok((fv, w))
    }
    pub fn revalidate_against(&self, p: &Rp, ea: B3, ec: B3) -> RRes<Fv> {
        Ok(self.revalidate_custody(p, ea, ec)?.0)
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
    let (sc, sk) = (env.schema.as_bytes(), env.signature_kind.as_bytes());
    validate_lms_receipt_envelope_header(sc, sk).map_err(pce)?;
    let (FormatValidatedUnreplayed(u, vd, sa, _, _), rw) =
        env.receipt.revalidate_custody(pol, ea, ec)?;
    let ew = verify_lms_receipt_envelope_custody(sc, sk, &rw).map_err(pce)?;
    let me = |e: LmsError| dn(e.code, e.message);
    let msg = canonical_receipt_signing_message(
        &ew.receipt_blake3(),
        &ew.artifact_blake3(),
        &ew.claim_id(),
    );
    let sig = LmsSignature::from_hex(&env.lms_signature_hex).map_err(me)?;
    let lms_signature = verify_lms_signature(pk, &sig, &msg).map_err(me)?;
    Ok(Vlr {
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
