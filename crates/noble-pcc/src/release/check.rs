use super::{
    custody::*, de, dn, option_b_sandbox::*, option_b_stmt_builder::*, receipt::*,
    spec_manifest::*, RRes,
};
use crate::pqc_lms::LmsPublicKey;
use alloc::{borrow::ToOwned, collections::BTreeMap, string::String, vec::Vec};
pub use noble_pcc_elf_core::tcb_parsers::pcc_receipt_ledger_core::RELEASE_CLAIM_ID_DOMAIN;
use noble_pcc_elf_core::tcb_parsers::{
    pcc_receipt_ledger_core::*, release_checker_core::check_no_olean_cache_configured,
};
use noble_ssa_ast::SwImportId;
use noble_verify_core::{
    evidence::ExecutionModel as Em, linked_admission::ValidatedLinkedGraph, ports::HostIoPort,
    resource_bound::*,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type B3 = [u8; 32];

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn rce(e: PccReceiptLedgerError) -> ReleaseDenial {
    de(e.error_code())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_hex_32(h: &str, f: &str) -> RRes<B3> {
    match decode_trimmed_hex32_nostd(h.as_bytes()) {
        Ok(v) => Ok(v),
        Err(e) => Err(dn(e.error_code(), f.to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn decode_strict_lower_hex_32(h: &str, f: &str, c: &'static str) -> RRes<B3> {
    match decode_strict_lower_hex32_nostd(h.as_bytes()) {
        Ok(v) => Ok(v),
        Err(_) => Err(dn(c, f.to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Subject {
    StoreWorld {
        fn_name: String,
        ssa_blake3: B3,
        elf_text_blake3: B3,
        stmt_blake3: B3,
    },
    StoreWorldRegalloc {
        fn_name: String,
        ssa_blake3: B3,
        alloc_map_blake3: B3,
        elf_text_blake3: B3,
        stmt_blake3: B3,
    },
    OptionBVerifiedExport {
        spec_id: B3,
        contract_id: B3,
        abi_id: B3,
        candidate_ssa_blake3: B3,
        artifact_blake3: B3,
        theorem_name: String,
        target_theorem_ast_blake3: B3,
    },
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Subject {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn eval(&self, src: Option<&B3>) -> (&'static str, B3) {
        match self {
            Self::StoreWorld {
                fn_name: n,
                ssa_blake3: a,
                elf_text_blake3: e,
                stmt_blake3: s,
            } => (
                "store_world",
                match src {
                    Some(c) => compute_store_world_claim_id(c, n.as_str().as_bytes(), a, e, s),
                    None => *e,
                },
            ),
            Self::StoreWorldRegalloc {
                fn_name: n,
                ssa_blake3: a,
                alloc_map_blake3: m,
                elf_text_blake3: e,
                stmt_blake3: s,
            } => (
                "store_world_regalloc",
                match src {
                    Some(c) => {
                        compute_store_world_regalloc_claim_id(c, n.as_str().as_bytes(), a, m, e, s)
                    }
                    None => *e,
                },
            ),
            Self::OptionBVerifiedExport {
                spec_id: s,
                contract_id: c,
                abi_id: a,
                candidate_ssa_blake3: k,
                artifact_blake3: r,
                theorem_name: t,
                target_theorem_ast_blake3: g,
            } => (
                "option_b_verified_export",
                match src {
                    Some(x) => {
                        compute_option_b_export_claim_id(x, s, c, a, k, r, t.as_str().as_bytes(), g)
                    }
                    None => *r,
                },
            ),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn kind_tag(&self) -> &'static str {
        self.eval(None).0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn artifact_blake3(&self) -> B3 {
        self.eval(None).1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn claim_id(&self, src: &B3) -> B3 {
        self.eval(Some(src)).1
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn axioms_permitted_all(axs: &[String]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= axs@.len(), decreases axs@.len() - i))]
    while i < axs.len() {
        let a = axs[i].as_str();
        if !is_release_permitted_axiom_bytes(a.as_bytes()) {
            return false;
        }
        let mut ok = false;
        let mut j: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= 3, decreases 3 - j))]
        while j < RELEASE_PERMITTED_AXIOMS.len() {
            if a == RELEASE_PERMITTED_AXIOMS[j] {
                ok = true;
            }
            j = j + 1;
        }
        if !ok {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn str_slice_eq(a: &[String], b: &[String]) -> bool {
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
fn admit_optb(
    e: &VerifiedOptionBExport,
    v: &OptionBReplayVerdict,
    m: &VerifiedSpecProfileManifest,
    st: u64,
    art: B3,
    warm: Option<bool>,
) -> RRes<VerifiedReleaseCheckWitness> {
    let b = e.binding();
    let ax = e.axioms();
    let ap = axioms_permitted_all(ax);
    let f = [
        noble_pcc_elf_core::pqc_lms_core::ct_root_eq(&v.export_blake3(), &e.export_blake3()),
        v.binding().structural_eq(b),
        (v.verification_depth() as u8) == (e.verification_depth() as u8),
        (v.statement_authority() as u8) == (e.statement_authority() as u8),
        v.trust_model() == RELEASE_TRUST_MODEL,
        v.leanchecker_paranoid_passed(),
        str_slice_eq(v.axioms(), ax),
        ap,
        noble_pcc_elf_core::pqc_lms_core::ct_root_eq(m.spec_id(), &b.spec_id),
        noble_pcc_elf_core::pqc_lms_core::ct_root_eq(m.contract_id(), &b.contract_id),
        noble_pcc_elf_core::pqc_lms_core::ct_root_eq(m.abi_id(), &b.abi_id),
        noble_pcc_elf_core::pqc_lms_core::ct_root_eq(
            m.semantics_closure_blake3(),
            &e.base_closure_blake3(),
        ),
        noble_pcc_elf_core::pqc_lms_core::ct_root_eq(
            m.target_theorem_ast_blake3(),
            &e.target_theorem_ast_blake3(),
        ),
    ];
    let u = [v.nanoda_stack_size_bytes(), st];
    let n = [
        v.nanoda_declarations_checked(),
        e.dag_decl_count(),
        v.con_ron_declarations_checked(),
        e.dag_top_level_decl_count(),
    ];
    let d = [art, e.export_blake3(), e.base_closure_blake3()];
    let res = match warm {
        Some(wm) => {
            let g = [
                wm,
                matches!(
                    e.statement_authority(),
                    OptionBStatementAuthority::ConsumerGenerated
                ),
                matches!(e.verification_depth(), VerificationDepth::StatementChecked),
                true,
            ];
            verify_release_check_args(f, g, u, n, ax.len(), d)
        }
        None => verify_bound_cutover_args(f, u, n, d),
    };
    match res {
        Ok(w) => Ok(w),
        Err(err) => Err(rce(err)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct BoundObligation<'a>(
    Subject,
    &'a VerifiedOptionBExport,
    &'a OptionBReplayVerdict,
    &'a VerifiedSpecProfileManifest,
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> BoundObligation<'a> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn for_option_b_export(
        ve: &'a VerifiedOptionBExport,
        rv: &'a OptionBReplayVerdict,
        m: &'a VerifiedSpecProfileManifest,
    ) -> RRes<Self> {
        let b = ve.binding();
        let w = admit_optb(
            ve,
            rv,
            m,
            RELEASE_NANODA_STACK_BYTES,
            b.artifact_blake3,
            None,
        )?;
        let sub = Subject::OptionBVerifiedExport {
            spec_id: b.spec_id,
            contract_id: b.contract_id,
            abi_id: b.abi_id,
            candidate_ssa_blake3: b.candidate_ssa_blake3,
            artifact_blake3: w.artifact_blake3(),
            theorem_name: b.theorem_name.clone(),
            target_theorem_ast_blake3: ve.target_theorem_ast_blake3(),
        };
        Ok(Self(sub, ve, rv, m))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn subject(&self) -> &Subject {
        &self.0
    }
}

#[doc = "```compile_fail,E0451\nuse noble_pcc::release::ReleaseEvidence as E; fn f() -> E { E { s: todo!(), a: todo!(), c: todo!(), bc: todo!(), export_blake3: todo!(), tc: todo!(), ns: todo!(), nd: todo!(), cd: todo!(), ax: todo!(), vt: todo!(), ms: todo!(), vd: todo!(), sa: todo!() } }\n```"]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseEvidence {
    s: Subject,
    a: B3,
    c: B3,
    bc: B3,
    export_blake3: [u8; 32],
    tc: PinnedToolchain,
    ns: u64,
    nd: usize,
    cd: usize,
    ax: Vec<String>,
    vt: Vec<String>,
    ms: Option<u64>,
    vd: VerificationDepth,
    sa: Option<OptionBStatementAuthority>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReleaseEvidence {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn subject(&self) -> &Subject {
        &self.s
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn artifact_blake3(&self) -> &B3 {
        &self.a
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn claim_id(&self) -> &B3 {
        &self.c
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn base_closure_blake3(&self) -> &B3 {
        &self.bc
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn source_closure_blake3(&self) -> &B3 {
        &self.bc
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn export_blake3(&self) -> &B3 {
        &self.export_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn tc(&self) -> &PinnedToolchain {
        &self.tc
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nanoda_stack_size_bytes(&self) -> u64 {
        self.ns
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn nanoda_declarations_checked(&self) -> usize {
        self.nd
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn con_ron_declarations_checked(&self) -> usize {
        self.cd
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn certified_max_stack_bytes(&self) -> Option<u64> {
        self.ms
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> VerificationDepth {
        self.vd
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn statement_authority(&self) -> Option<OptionBStatementAuthority> {
        self.sa
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms(&self) -> &[String] {
        self.ax.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verified_theorems(&self) -> &[String] {
        self.vt.as_slice()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn trust_model(&self) -> &'static str {
        RELEASE_TRUST_MODEL
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) fn mint_args(&self) -> (u64, [usize; 3], [u8; 2], [B3; 4]) {
        let sa_u8 = match self.sa {
            Some(x) => x as u8,
            None => 0u8,
        };
        (
            self.ns,
            [self.nd, self.cd, self.ax.len()],
            [self.vd as u8, sa_u8],
            [self.a, self.c, self.export_blake3, self.bc],
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(super) fn bound_args(&self, thm: &str) -> ([bool; 4], [B3; 2], Option<u64>) {
        let mut has_thm = false;
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= self.vt@.len(), decreases self.vt@.len() - i))]
        while i < self.vt.len() {
            if self.vt[i].as_str() == thm {
                has_thm = true;
            }
            i = i + 1;
        }
        (
            [
                true,
                matches!(self.sa, Some(OptionBStatementAuthority::ConsumerGenerated)),
                !matches!(self.vd, VerificationDepth::StatementChecked),
                has_thm,
            ],
            [self.c, self.a],
            self.ms,
        )
    }
}

type Ctx<'a> = (
    &'a OptionBPinnedBaseClosure,
    &'a UntrustedSpecProfileManifest,
    &'a LmsPublicKey,
    &'a [SwImportId],
);

#[cfg_attr(verus_keep_ghost, verus_verify)]
enum Src<'a> {
    Sb(
        &'a OptionBSandboxPolicy,
        &'a str,
        &'a str,
        &'a [&'a str],
        Option<&'a str>,
    ),
    Raw(&'a [u8]),
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct OptionBExportCertifyRequest<'a> {
    pub raw_ndjson: &'a [u8],
    pub binding: &'a OptionBTargetBinding,
    #[doc(hidden)]
    pub expected_theorem_ast: &'a OptionBExprAst,
    pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey,
    pub admitted_sw_imports: &'a [SwImportId],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct OptionBCertifyRequest<'a> {
    pub sandbox_policy: &'a OptionBSandboxPolicy,
    pub module_name: &'a str,
    pub untrusted_lean_source: &'a str,
    pub export_roots: &'a [&'a str],
    pub staged_base_olean_dir: Option<&'a str>,
    pub binding: &'a OptionBTargetBinding,
    #[doc(hidden)]
    pub expected_theorem_ast: &'a OptionBExprAst,
    pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey,
    pub admitted_sw_imports: &'a [SwImportId],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct OptionBConsumerSsaCertifyRequest<'a> {
    pub sandbox_policy: &'a OptionBSandboxPolicy,
    pub module_name: &'a str,
    pub untrusted_lean_source: &'a str,
    pub export_roots: &'a [&'a str],
    pub staged_base_olean_dir: Option<&'a str>,
    pub consumer_spec: ConsumerStoreWorldSpec<'a>,
    pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey,
    pub admitted_sw_imports: &'a [SwImportId],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct OptionBExportConsumerSsaCertifyRequest<'a> {
    pub raw_ndjson: &'a [u8],
    pub consumer_spec: ConsumerStoreWorldSpec<'a>,
    pub pinned_base: &'a OptionBPinnedBaseClosure,
    pub untrusted_manifest: &'a UntrustedSpecProfileManifest,
    pub pinned_lms_pubkey: &'a LmsPublicKey,
    pub admitted_sw_imports: &'a [SwImportId],
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn certify_option_b_export<P: HostIoPort>(
    io: &P,
    t: PinnedToolchain,
    m: u64,
    r: OptionBExportCertifyRequest<'_>,
) -> RRes<ReleaseReceipt> {
    ReleaseChecker::new(t, m, None).certify_option_b_export(io, r)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn certify_option_b<P: HostIoPort>(
    io: &P,
    t: PinnedToolchain,
    m: u64,
    r: OptionBCertifyRequest<'_>,
) -> RRes<ReleaseReceipt> {
    ReleaseChecker::new(t, m, None).certify_option_b(io, r)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn certify_option_b_from_ssa<P: HostIoPort>(
    io: &P,
    t: PinnedToolchain,
    m: u64,
    r: OptionBConsumerSsaCertifyRequest<'_>,
) -> RRes<ReleaseReceipt> {
    ReleaseChecker::new(t, m, None).certify_option_b_from_ssa(io, r)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn certify_linked_option_b_from_ssa<P: HostIoPort>(
    io: &P,
    t: PinnedToolchain,
    m: u64,
    r: OptionBConsumerSsaCertifyRequest<'_>,
    c: &str,
    g: &ValidatedLinkedGraph,
) -> RRes<ReleaseReceipt> {
    ReleaseChecker::new(t, m, None).certify_linked_option_b_from_ssa(io, r, c, g)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn certify_option_b_export_from_ssa<P: HostIoPort>(
    io: &P,
    t: PinnedToolchain,
    m: u64,
    r: OptionBExportConsumerSsaCertifyRequest<'_>,
) -> RRes<ReleaseReceipt> {
    ReleaseChecker::new(t, m, None).certify_option_b_export_from_ssa(io, r)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn certify_linked_option_b_export_from_ssa<P: HostIoPort>(
    io: &P,
    t: PinnedToolchain,
    m: u64,
    r: OptionBExportConsumerSsaCertifyRequest<'_>,
    c: &str,
    g: &ValidatedLinkedGraph,
) -> RRes<ReleaseReceipt> {
    ReleaseChecker::new(t, m, None).certify_linked_option_b_export_from_ssa(io, r, c, g)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug)]
pub struct ReleaseChecker {
    tc: PinnedToolchain,
    ms: u64,
    warm: Option<String>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ReleaseChecker {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(tc: PinnedToolchain, ms: u64, warm: Option<String>) -> Self {
        Self { tc, ms, warm }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn nc(&self) -> RRes<()> {
        match check_no_olean_cache_configured(self.warm.is_some()) {
            Ok(()) => Ok(()),
            Err(e) => Err(rce(map_release_checker_core_err(e))),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify_option_b_export<P: HostIoPort>(
        &self,
        io: &P,
        r: OptionBExportCertifyRequest<'_>,
    ) -> RRes<ReleaseReceipt> {
        let ctx = (
            r.pinned_base,
            r.untrusted_manifest,
            r.pinned_lms_pubkey,
            r.admitted_sw_imports,
        );
        self.pipe(
            io,
            Src::Raw(r.raw_ndjson),
            ctx,
            Statement::External(r.binding, r.expected_theorem_ast),
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify_option_b<P: HostIoPort>(
        &self,
        io: &P,
        r: OptionBCertifyRequest<'_>,
    ) -> RRes<ReleaseReceipt> {
        let ctx = (
            r.pinned_base,
            r.untrusted_manifest,
            r.pinned_lms_pubkey,
            r.admitted_sw_imports,
        );
        self.pipe(
            io,
            Src::Sb(
                r.sandbox_policy,
                r.module_name,
                r.untrusted_lean_source,
                r.export_roots,
                r.staged_base_olean_dir,
            ),
            ctx,
            Statement::External(r.binding, r.expected_theorem_ast),
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify_option_b_from_ssa<P: HostIoPort>(
        &self,
        io: &P,
        r: OptionBConsumerSsaCertifyRequest<'_>,
    ) -> RRes<ReleaseReceipt> {
        let ctx = (
            r.pinned_base,
            r.untrusted_manifest,
            r.pinned_lms_pubkey,
            r.admitted_sw_imports,
        );
        self.ssa(
            io,
            Src::Sb(
                r.sandbox_policy,
                r.module_name,
                r.untrusted_lean_source,
                r.export_roots,
                r.staged_base_olean_dir,
            ),
            ctx,
            &r.consumer_spec,
            None,
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify_linked_option_b_from_ssa<P: HostIoPort>(
        &self,
        io: &P,
        r: OptionBConsumerSsaCertifyRequest<'_>,
        c: &str,
        g: &ValidatedLinkedGraph,
    ) -> RRes<ReleaseReceipt> {
        let ctx = (
            r.pinned_base,
            r.untrusted_manifest,
            r.pinned_lms_pubkey,
            r.admitted_sw_imports,
        );
        self.ssa(
            io,
            Src::Sb(
                r.sandbox_policy,
                r.module_name,
                r.untrusted_lean_source,
                r.export_roots,
                r.staged_base_olean_dir,
            ),
            ctx,
            &r.consumer_spec,
            Some((c, g)),
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify_option_b_export_from_ssa<P: HostIoPort>(
        &self,
        io: &P,
        r: OptionBExportConsumerSsaCertifyRequest<'_>,
    ) -> RRes<ReleaseReceipt> {
        let ctx = (
            r.pinned_base,
            r.untrusted_manifest,
            r.pinned_lms_pubkey,
            r.admitted_sw_imports,
        );
        self.ssa(io, Src::Raw(r.raw_ndjson), ctx, &r.consumer_spec, None)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify_linked_option_b_export_from_ssa<P: HostIoPort>(
        &self,
        io: &P,
        r: OptionBExportConsumerSsaCertifyRequest<'_>,
        c: &str,
        g: &ValidatedLinkedGraph,
    ) -> RRes<ReleaseReceipt> {
        let ctx = (
            r.pinned_base,
            r.untrusted_manifest,
            r.pinned_lms_pubkey,
            r.admitted_sw_imports,
        );
        self.ssa(
            io,
            Src::Raw(r.raw_ndjson),
            ctx,
            &r.consumer_spec,
            Some((c, g)),
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn pipe<P: HostIoPort>(
        &self,
        io: &P,
        src: Src<'_>,
        ctx: Ctx<'_>,
        stmt: Statement<'_>,
    ) -> RRes<ReleaseReceipt> {
        let (pb, um, pk, imps) = ctx;
        self.nc()?;
        let b = match stmt {
            Statement::External(b, _) => b,
            Statement::Consumer(b) => b.binding(),
        };
        let m = verify_spec_profile_manifest(um, pk, imps)?;
        let pc = pb.closure_blake3();
        match verify_pipeline_manifest_arr(
            [
                m.spec_id(),
                m.contract_id(),
                m.abi_id(),
                m.semantics_closure_blake3(),
            ],
            [&b.spec_id, &b.contract_id, &b.abi_id, &pc],
        ) {
            Ok(()) => {}
            Err(e) => return Err(rce(e)),
        }
        let buf: Option<SandboxExportBytes>;
        let nd: &[u8] = match src {
            Src::Sb(pol, mn, s, roots, base) => {
                buf = Some(elaborate_and_export_in_sandbox(
                    io, pol, &self.tc, mn, s, roots, base,
                )?);
                match &buf {
                    Some(v) => v.raw_ndjson(),
                    None => &[],
                }
            }
            Src::Raw(raw) => raw,
        };
        if let Statement::Consumer(built) = &stmt {
            match verify_release_consumer_stack_match(built.max_stack(), m.max_stack_bytes()) {
                Ok(()) => {}
                Err(e) => return Err(rce(e)),
            }
        }
        let ve = verify_statement(io, nd, stmt, pb)?;
        let ea = ve.target_theorem_ast_blake3();
        let ec = ve.base_closure_blake3();
        if let Err(e) = verify_export_manifest_arr(
            [m.target_theorem_ast_blake3(), m.semantics_closure_blake3()],
            [&ea, &ec],
        ) {
            ve.sealed_export().cleanup(io);
            return Err(rce(e));
        }
        let rv = match replay_option_b_export_triple_kernel(io, &ve, &self.tc, self.ms) {
            Ok(v) => v,
            Err(e) => {
                ve.sealed_export().cleanup(io);
                return Err(e);
            }
        };
        let out = self.certify_verified_option_b(&ve, &rv, &m);
        ve.sealed_export().cleanup(io);
        out
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ssa<P: HostIoPort>(
        &self,
        io: &P,
        src: Src<'_>,
        ctx: Ctx<'_>,
        spec: &ConsumerStoreWorldSpec<'_>,
        linked: Option<(&str, &ValidatedLinkedGraph)>,
    ) -> RRes<ReleaseReceipt> {
        let b = match linked {
            Some((c, g)) => build_consumer_linked_store_world_obligation(spec, c, g)?,
            None => build_consumer_store_world_obligation(spec)?,
        };
        self.pipe(io, src, ctx, Statement::Consumer(&b))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify_verified_option_b(
        &self,
        e: &VerifiedOptionBExport,
        v: &OptionBReplayVerdict,
        m: &VerifiedSpecProfileManifest,
    ) -> RRes<ReleaseReceipt> {
        self.certify_verified_option_b_with_bound(e, v, m, None)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify_verified_option_b_with_bound(
        &self,
        e: &VerifiedOptionBExport,
        v: &OptionBReplayVerdict,
        m: &VerifiedSpecProfileManifest,
        b: Option<&ProvenBound>,
    ) -> RRes<ReleaseReceipt> {
        self.nc()?;
        let bound_obl = BoundObligation::for_option_b_export(e, v, m)?;
        let ev = self.certify(bound_obl)?;
        if let Some(x) = b {
            return ReleaseReceipt::from_evidence_with_proven_bound(&ev, x);
        }
        if matches!(ev.sa, Some(OptionBStatementAuthority::ConsumerGenerated))
            && !matches!(ev.vd, VerificationDepth::StatementChecked)
        {
            if let Some(ms) = ev.ms {
                if !ev.vt.is_empty() {
                    let thm = ev.vt[0].as_str();
                    match verify_release_stack_bound_mint_gate(true, false, true, true) {
                        Ok(()) => {}
                        Err(err) => return Err(rce(err)),
                    }
                    let dom = match InputDomain::new("store_world_entry", BTreeMap::new()) {
                        Ok(d) => d,
                        Err(err) => return Err(dn(err.code, err.message)),
                    };
                    let pb = match ProvenBound::new(
                        ResourceUnit::StackBytes,
                        dom,
                        BoundExpr::Const(ms),
                        Em::X86_64StoreWorld,
                        AccountingRule::StaticPeakStackBytes,
                        thm,
                    ) {
                        Ok(x) => x,
                        Err(err) => return Err(dn(err.code, err.message)),
                    };
                    return ReleaseReceipt::from_evidence_with_proven_bound(&ev, &pb);
                }
            }
        }
        ReleaseReceipt::from_evidence(&ev)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn certify(&self, bound: BoundObligation<'_>) -> RRes<ReleaseEvidence> {
        let BoundObligation(s, ve, rv, m) = bound;
        let sa = ve.statement_authority();
        let vd = ve.verification_depth();
        let w = admit_optb(
            ve,
            rv,
            m,
            self.tc.nanoda_stack_bytes(),
            s.artifact_blake3(),
            Some(self.warm.is_some()),
        )?;
        let bc = w.base_closure_blake3();
        let mut ax: Vec<String> = Vec::new();
        let src_ax = ve.axioms();
        let mut i: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= src_ax@.len(), decreases src_ax@.len() - i))]
        while i < src_ax.len() {
            ax.push(src_ax[i].clone());
            i = i + 1;
        }
        let mut vt: Vec<String> = Vec::new();
        vt.push(ve.binding().theorem_name.clone());
        let ms = if matches!(sa, OptionBStatementAuthority::ConsumerGenerated) {
            Some(m.max_stack_bytes())
        } else {
            None
        };
        Ok(ReleaseEvidence {
            a: w.artifact_blake3(),
            c: s.claim_id(&bc),
            s,
            bc,
            export_blake3: w.export_blake3(),
            tc: self.tc.clone(),
            ns: w.nanoda_stack_bytes(),
            nd: w.nanoda_decls_checked(),
            cd: w.con_ron_decls_checked(),
            ax,
            vt,
            ms,
            vd,
            sa: Some(sa),
        })
    }
}
