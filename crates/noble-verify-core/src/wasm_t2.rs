#![forbid(unsafe_code)]
use crate::{npkg_v3_core::DEV_CI_LMS_PUBKEY_BLAKE3, pqc_lms::*, recipe::*};
use alloc::{
    collections::BTreeSet,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use noble_pcc_elf_core::tcb_parsers::{
    wasm_interp_core::*,
    wasm_t2_admit_core::{
        verify_wasm_t2_admission, verify_wasm_t2_custody, verify_wasm_t2_disclosures,
        verify_wasm_t2_header, RESIDUAL_BROWSER_WASM_JIT, RESIDUAL_PHYSICAL_CPU_SILICON,
        RESIDUAL_PINNED_VERIFIER_BINARIES, WASM_T2_TIER_HOST_JIT, WASM_T2_TIER_VERIFIED_INTERP,
    },
};
macro_rules! wstrs {
    ($($a:ident : $n:ident = $v:literal),* $(,)?) => {
        $(pub const $n: &str = $v; const $a: &str = $n;)*
    };
}
wstrs!(
    TIER: WASM_T2_TIER_CANONICAL = "T2_PORTABLE_BYTECODE",
    SEM: WASM_T2_SEMANTICS_MODULE = "NobleCoreWasmModuleSem",
    VFN: WASM_T2_VALIDATOR_FN = "NobleCoreWasmModuleSem.validateWasmModule",
    THM: WASM_T2_SOUNDNESS_THEOREM = "NobleCoreWasmModuleSem.validateWasmModule_sound",
    BND: WASM_T2_BOUNDARY_CONST = "NobleCoreWasmModuleSem.canonicalWasmT2Boundary",
    D_ART: WASM_T2_ARTIFACT_DOMAIN = "noble-wasm-module-artifact/v1",
    D_STM: WASM_T2_STATEMENT_DOMAIN = "noble-wasm-t2-statement/v1",
    D_RCP: WASM_T2_RECEIPT_DOMAIN = "noble-wasm-t2-receipt/v1",
    SCH: WASM_T2_RECEIPT_SCHEMA = "noble-wasm-t2-receipt/v1",
    M_STR: WASM_T2_STRUCTURAL_ONLY_MODE = "structural_only_unverified",
    M_LIV: WASM_T2_LIVE_REPLAYED_MODE = "triple_kernel_live_replayed",
);
pub const WASM_T2_LMS_SIGN_DOMAIN: &[u8] = b"noble-wasm-t2-lms-auth/v1\0";
pub const WASM_T2_NANODA_STACK_BYTES: u64 = 8_388_608;
pub const WASM_T2_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
macro_rules! wcodes {
    ($($a:ident = $c:ident),* $(,)?) => {
        $(pub const $c: &str = stringify!($c); const $a: &str = $c;)*
    };
}
wcodes!(
    E_TF = E_WASM_T2_TIER_FORBIDDEN,
    E_MHJ = E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
    E_MVI = E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL,
    E_MB = E_WASM_T2_MISSING_BASELINE_RESIDUAL,
    E_RM = E_WASM_T2_RESIDUAL_MISMATCH,
    E_RI = E_WASM_T2_ROGUE_IMPORT,
    E_UL = E_WASM_T2_ULEB128_OVERFLOW,
    E_UW = E_WASM_T2_UNGUARDED_WRAP,
    E_IM = E_WASM_T2_INVALID_MODULE,
    E_ENF = E_WASM_T2_EXPORT_NOT_FOUND,
    E_IEN = E_WASM_T2_INVALID_EXPORT_NAME,
    E_SM = E_WASM_T2_SEMANTICS_MISMATCH,
    E_BM = E_WASM_T2_BINDING_MISMATCH,
    E_FA = E_WASM_T2_FORBIDDEN_AXIOM,
    E_KG = E_WASM_T2_KERNEL_GATE_FAILED,
    E_RD = E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
    E_LA = E_WASM_T2_LMS_AUTH_FAILED,
    E_UX = E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN,
    E_UM = E_WASM_T2_UNSUPPORTED_EXEC_MODE,
    E_EX = E_WASM_T2_EXECUTION_FAILED,
);
define_coded_error!(WasmT2AdmissionError, fn werr);
type R<T> = Result<T, WasmT2AdmissionError>;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type B3 = [u8; 32];
type Stmt = ConsumerWasmT2Statement;
type Rcpt = AdmittedWasmT2Receipt;
type Spec<'a> = ConsumerWasmT2Spec<'a>;
type Untr<'a> = UntrustedWasmT2ReceiptInput<'a>;
type Tok = VerifiedWasmT2LiveReplayToken;
type Dig = WasmT2Digests;
use ResidualAssumption as Ra;
use WasmImportAllowlistPolicy as Pol;
use WasmInterpError as Ie;
use WasmT2ExecutionMode as Em;
const N_STK: u64 = WASM_T2_NANODA_STACK_BYTES;
macro_rules! wr {
    ($c:expr, $k:expr) => {
        ensure!($c, werr($k, ""))
    };
}
fn wm<T, E: core::fmt::Debug>(r: Result<T, E>, c: &'static str) -> R<T> {
    r.map_err(|e| werr(c, format!("{e:?}")))
}
fn pk_flags(pk: &str) -> (bool, bool) {
    (!pk.is_empty(), pk == encode_hex(&DEV_CI_LMS_PUBKEY_BLAKE3))
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ResidualAssumption {
    PhysicalCpuSilicon,
    MicroarchitecturalSideChannels,
    PinnedExternalVerifierBinaries,
    WasmHostJit,
    WasmVerifiedInterpreter,
}
impl_str_enum!(ResidualAssumption, canonical_str {
    PhysicalCpuSilicon => "physical_cpu_silicon",
    MicroarchitecturalSideChannels => "microarchitectural_side_channels",
    PinnedExternalVerifierBinaries => "pinned_external_verifier_binaries",
    WasmHostJit => "host_wasm_jit_outside_lean_tcb",
    WasmVerifiedInterpreter => "wasm_verified_interpreter",
});
impl Ra {
    const BASE: [Self; 3] = [
        Self::PhysicalCpuSilicon,
        Self::MicroarchitecturalSideChannels,
        Self::PinnedExternalVerifierBinaries,
    ];
    const fn with(x: Self) -> [Self; 4] {
        let [a, b, c] = Self::BASE;
        [a, b, c, x]
    }
    pub fn mandatory_for_host_jit() -> [Self; 4] {
        Self::with(Self::WasmHostJit)
    }
    pub fn mandatory_for_verified_interp() -> [Self; 4] {
        Self::with(Self::WasmVerifiedInterpreter)
    }
}
const fn v_tier(m: Em) -> u8 {
    match m {
        Em::HostWasmJit => WASM_T2_TIER_HOST_JIT,
        Em::VerifiedWasmInterpCore => WASM_T2_TIER_VERIFIED_INTERP,
    }
}
fn dmask(d: &[Ra]) -> u32 {
    d.iter().fold(0u32, |m, &r| {
        m | match r {
            Ra::PhysicalCpuSilicon => RESIDUAL_PHYSICAL_CPU_SILICON,
            Ra::PinnedExternalVerifierBinaries => RESIDUAL_PINNED_VERIFIER_BINARIES,
            Ra::WasmHostJit => RESIDUAL_BROWSER_WASM_JIT,
            Ra::MicroarchitecturalSideChannels | Ra::WasmVerifiedInterpreter => 0,
        }
    })
}
str_enum!(pub enum WasmT2ExecutionMode {
    HostWasmJit => "host_wasm_jit",
    VerifiedWasmInterpCore => "verified_wasm_interp_core",
});
impl Em {
    pub const fn host_wasm_jit_outside_lean_tcb(self) -> bool {
        matches!(self, Self::HostWasmJit)
    }
}
macro_rules! def_digests {
    ([$($f:ident),+] => $a:ident, $b:ident) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        struct WasmT2Digests { $($f: B3,)+ }
        impl Dig {
            fn tup(&self) -> [&B3; 7] { [$(&self.$f,)+] }
        }
        delegate_getters!($a => d { $(cref $f: B3,)+ });
        delegate_getters!($b => d { $(cref $f: B3,)+ });
    };
}
def_digests!(
    [spec_id, contract_id, abi_id, ssa_blake3, wasm_raw_blake3, artifact_blake3, statement_blake3]
    => ConsumerWasmT2Statement, AdmittedWasmT2Receipt
);
#[derive(Clone, Debug)]
pub struct ConsumerWasmT2Spec<'a> {
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub ssa_blake3: B3,
    pub export_name: &'a str,
    pub wasm_bytes: &'a [u8],
    pub import_policy: Pol,
    pub execution_mode: Em,
    pub declared_residuals: &'a [Ra],
}
sealed_record! {
    pub struct ConsumerWasmT2Statement {
        raw d: Dig,
        ref export_name: String => str,
        copy import_policy: Pol,
        copy execution_mode: Em,
        ref residual_assumptions: V<Ra> => [Ra],
        copy module_summary: WasmModuleSummary,
        ref lean_statement_signature: String => str,
    }
}
#[derive(Clone, Debug)]
pub struct UntrustedWasmT2ReceiptInput<'a> {
    pub schema: &'a str,
    pub verification_tier: &'a str,
    pub semantics_module: &'a str,
    pub soundness_theorem: &'a str,
    pub spec_id: B3,
    pub contract_id: B3,
    pub abi_id: B3,
    pub ssa_blake3: B3,
    pub wasm_raw_blake3: B3,
    pub artifact_blake3: B3,
    pub statement_blake3: B3,
    pub export_name: &'a str,
    pub residual_assumptions: &'a [Ra],
    pub axioms: &'a [&'a str],
    pub nanoda_passed: bool,
    pub nanoda_stack_size_bytes: u64,
    pub con_ron_passed: bool,
    pub leanchecker_paranoid_passed: bool,
    pub live_replayed: bool,
    pub receipt_blake3: O<B3>,
}
sealed_record! {
    pub struct VerifiedWasmT2LiveReplayToken {
        cref statement_blake3: B3,
        cref artifact_blake3: B3,
        cref wasm_raw_blake3: B3,
        ref lms_pubkey_blake3: String => str,
        ref lms_signature_blake3: String => str,
    }
}
impl Tok {
    pub fn verify_lms_signature(s: &Stmt, pk: &LmsPublicKey, sig: &LmsSignature) -> R<Self> {
        let v = verify_lms_signature(pk, sig, &wasm_t2_lms_signing_message(s))
            .map_err(|e| werr(E_LA, format!("LMS: {e}")))?;
        let (nz, dev) = pk_flags(v.pubkey_blake3());
        let _w = wm(
            verify_wasm_t2_custody(
                nz32(&s.d.wasm_raw_blake3),
                nz32(&s.d.spec_id),
                nz,
                dev,
                true,
            ),
            E_LA,
        )?;
        Ok(Self {
            statement_blake3: s.d.statement_blake3,
            artifact_blake3: s.d.artifact_blake3,
            wasm_raw_blake3: s.d.wasm_raw_blake3,
            lms_pubkey_blake3: v.pubkey_blake3().to_string(),
            lms_signature_blake3: v.signature_blake3().to_string(),
        })
    }
}
sealed_record! {
    pub struct AdmittedWasmT2Receipt {
        raw d: Dig,
        cref receipt_blake3: B3,
        ref export_name: String => str,
        copy import_policy: Pol,
        copy execution_mode: Em,
        ref residual_assumptions: V<Ra> => [Ra],
        copy live_replayed: bool,
        copy nanoda_stack_size_bytes: u64,
    }
}
macro_rules! rcpt_fns {
    ($s:ident; $($m:ident -> $t:ty = $e:expr),+ $(,)?) => {
        impl Rcpt { $(pub const fn $m(&$s) -> $t { $e })+ }
    };
}
rcpt_fns!(
    self;
    schema -> &'static str = SCH,
    verification_tier -> &'static str = TIER,
    semantics_module -> &'static str = SEM,
    soundness_theorem -> &'static str = THM,
    verification_mode -> &'static str = if self.live_replayed { M_LIV } else { M_STR },
    host_wasm_jit_outside_lean_tcb -> bool = self.execution_mode.host_wasm_jit_outside_lean_tcb(),
    admitted -> bool = self.live_replayed,
    independent_kernel_verified -> bool = self.live_replayed,
);
fn mi<T>(res: Result<T, Ie>) -> R<T> {
    res.map_err(|e| {
        werr(
            match e {
                Ie::UnauthorizedImport => E_RI,
                Ie::Uleb128Overflow | Ie::Sleb128Overflow => E_UL,
                Ie::UnguardedI32WrapI64 => E_UW,
                Ie::ExportNotFound => E_ENF,
                _ => E_IM,
            },
            format!("{e:?}"),
        )
    })
}
pub fn compute_wasm_t2_artifact_blake3(ssa: &B3, wb: &[u8]) -> B3 {
    H::dom(D_ART)
        .cs(TIER)
        .cs(&encode_hex(ssa))
        .u64(wb.len() as u64)
        .u(wb)
        .fin()
}
const fn ptag(p: Pol) -> &'static str {
    match p {
        Pol::DenyAll => "pureNoImportPolicy",
        Pol::EnvMemoryOnly => "envMemoryOnlyPolicy",
    }
}
fn chk_res(m: Em, dec: &[Ra]) -> R<V<Ra>> {
    let set: BTreeSet<_> = dec.iter().copied().collect();
    wr!(Ra::BASE.iter().all(|b| set.contains(b)), E_MB);
    let (req, code) = match m {
        Em::HostWasmJit => (Ra::WasmHostJit, E_MHJ),
        Em::VerifiedWasmInterpCore => (Ra::WasmVerifiedInterpreter, E_MVI),
    };
    wr!(set.contains(&req), code);
    let _w = wm(verify_wasm_t2_disclosures(v_tier(m), dmask(dec)), code)?;
    Ok(set.into_iter().collect())
}
pub fn compute_wasm_t2_receipt_blake3(s: &Stmt, live: bool) -> B3 {
    let mut h = H::dom(D_RCP);
    for x in [SCH, TIER, SEM, THM] {
        h.cs(x);
    }
    for d in s.d.tup() {
        h.u(d);
    }
    h.ls(&s.export_name).b(0).b(u8::from(live)).u64(N_STK).fin()
}
pub fn wasm_t2_lms_signing_message(s: &Stmt) -> V<u8> {
    let mut m = V::with_capacity(280);
    m.extend_from_slice(WASM_T2_LMS_SIGN_DOMAIN);
    for x in [TIER, SEM] {
        m.extend_from_slice(x.as_bytes());
        m.push(0);
    }
    for d in s.d.tup() {
        m.extend_from_slice(d);
    }
    m
}
pub fn validate_wasm_export_name_ident(en: &str) -> R<()> {
    wr!(!en.is_empty(), E_ENF);
    wr!(en.len() <= 128 && is_ascii_alnum_us(en), E_IEN);
    Ok(())
}
fn dec_guard(expr: &[u8]) -> R<(V<WasmCoreOp>, V<WasmCtrlTarget>, usize)> {
    let cap = expr.len().saturating_add(16);
    let (mut ops, mut ts) = (
        vec![WasmCoreOp::Nop; cap],
        vec![
            WasmCtrlTarget {
                has_else: false,
                else_pc: 0,
                end_pc: 0
            };
            cap
        ],
    );
    let n = mi(decode_wasm_body_ops(expr, &mut ops, &mut ts))?;
    mi(check_guarded_i32_wrap_i64_ops(&ops, n))?;
    Ok((ops, ts, n))
}
pub fn validate_wasm_binary_for_t2(wb: &[u8], pol: Pol, en: &str) -> R<WasmModuleSummary> {
    validate_wasm_export_name_ident(en)?;
    let _w = wm(verify_wasm_t2_header(wb), E_IM)?;
    let sum = mi(validate_wasm_module_core(wb, pol))?;
    for i in 0..sum.code_count as usize {
        let (cs, ce) = mi(lookup_code_body_span_core(wb, pol, i))?;
        let body = &wb[cs..ce];
        dec_guard(&body[mi(skip_code_body_locals_prefix(body))?..])?;
    }
    mi(find_exported_func_core(wb, pol, en.as_bytes()))?;
    Ok(sum)
}
pub fn build_consumer_wasm_t2_statement(spec: &Spec<'_>) -> R<Stmt> {
    let Spec {
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        ssa_blake3: ss,
        export_name: en,
        wasm_bytes: wb,
        import_policy: pol,
        execution_mode: mode,
        declared_residuals: dr,
    } = *spec;
    let (ras, sum) = (
        chk_res(mode, dr)?,
        validate_wasm_binary_for_t2(wb, pol, en)?,
    );
    let (raw, art) = (blake3_bytes(wb), compute_wasm_t2_artifact_blake3(&ss, wb));
    let mut h = H::dom(D_STM);
    for x in [TIER, SEM, THM, BND] {
        h.cs(x);
    }
    h.bs(&[&sp, &ct, &ab, &ss, &raw, &art])
        .ls(en)
        .b(0)
        .cs(ptag(pol))
        .cs(mode.as_str())
        .list(&ras, |h, r| {
            h.ls(r.canonical_str()).b(0);
        });
    let sig = format!(
        "theorem wasm_t2_{en}_certified : {BND}.tier = .T2_WASM_BYTECODE \
         /\\ {BND}.hostWasmJitOutsideLeanTcb = {} \
         /\\ {VFN} {SEM}.{} artifactBytes \"{en}\" coreExpr = true",
        mode.host_wasm_jit_outside_lean_tcb(),
        ptag(pol)
    );
    Ok(Stmt {
        d: Dig {
            spec_id: sp,
            contract_id: ct,
            abi_id: ab,
            ssa_blake3: ss,
            wasm_raw_blake3: raw,
            artifact_blake3: art,
            statement_blake3: h.fin(),
        },
        export_name: en.to_string(),
        import_policy: pol,
        execution_mode: mode,
        residual_assumptions: ras,
        module_summary: sum,
        lean_statement_signature: sig,
    })
}
fn recheck(s: &Stmt, wb: &[u8]) -> R<(B3, B3)> {
    validate_wasm_binary_for_t2(wb, s.import_policy, &s.export_name)?;
    Ok((
        blake3_bytes(wb),
        compute_wasm_t2_artifact_blake3(&s.d.ssa_blake3, wb),
    ))
}
fn mk_rcpt(s: &Stmt, live: bool, ras: V<Ra>, nstk: u64) -> Rcpt {
    Rcpt {
        d: s.d,
        receipt_blake3: compute_wasm_t2_receipt_blake3(s, live),
        export_name: s.export_name.clone(),
        import_policy: s.import_policy,
        execution_mode: s.execution_mode,
        residual_assumptions: ras,
        live_replayed: live,
        nanoda_stack_size_bytes: nstk,
    }
}
pub fn admit_wasm_t2_receipt(s: &Stmt, wb: &[u8], u: &Untr<'_>) -> R<Rcpt> {
    let Untr {
        schema: sc,
        verification_tier: vt,
        semantics_module: sm,
        soundness_theorem: st,
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        ssa_blake3: ss,
        wasm_raw_blake3: w0,
        artifact_blake3: ar,
        statement_blake3: sb,
        export_name: en,
        residual_assumptions: ra,
        axioms: ax,
        nanoda_passed: np,
        nanoda_stack_size_bytes: ns,
        con_ron_passed: cp,
        leanchecker_paranoid_passed: lp,
        live_replayed: lr,
        receipt_blake3: rb,
    } = *u;
    wr!(sc == SCH, E_BM);
    wr!(vt == TIER, E_TF);
    wr!(sm == SEM && st == THM, E_SM);
    let (rr, ra3) = recheck(s, wb)?;
    wr!(
        [&sp, &ct, &ab, &ss, &w0, &ar, &sb] == s.d.tup()
            && w0 == rr
            && ar == ra3
            && en == s.export_name,
        E_BM
    );
    let ras = chk_res(s.execution_mode, ra)?;
    wr!(ras == s.residual_assumptions, E_RM);
    wr!(
        ax.iter().all(|a| WASM_T2_PERMITTED_AXIOMS.contains(a)),
        E_FA
    );
    wr!(ns == N_STK && np && cp && lp, E_KG);
    wr!(
        rb.is_none_or(|c| c == compute_wasm_t2_receipt_blake3(s, lr)),
        E_RD
    );
    Ok(mk_rcpt(s, false, ras, ns))
}
pub fn admit_wasm_t2_with_token(s: &Stmt, wb: &[u8], tok: &Tok) -> R<Rcpt> {
    let ((rr, ra), d, e) = (recheck(s, wb)?, &s.d, ct_root_eq);
    wr!(
        e(&rr, &d.wasm_raw_blake3)
            && e(&ra, &d.artifact_blake3)
            && e(&tok.statement_blake3, &d.statement_blake3)
            && e(&tok.artifact_blake3, &d.artifact_blake3)
            && e(&tok.wasm_raw_blake3, &d.wasm_raw_blake3),
        E_BM
    );
    let (nz, dev) = pk_flags(&tok.lms_pubkey_blake3);
    let _w = wm(
        verify_wasm_t2_admission(
            wb,
            v_tier(s.execution_mode),
            dmask(&s.residual_assumptions),
            nz32(&rr),
            nz32(&d.spec_id),
            nz,
            dev,
            true,
        ),
        E_BM,
    )?;
    Ok(mk_rcpt(s, true, s.residual_assumptions.clone(), N_STK))
}
pub fn execute_admitted_wasm_t2_verified(
    adm: &Rcpt,
    wb: &[u8],
    args: &[WasmCoreVal],
    mem: &mut [u8],
    pages: u32,
    fuel: u64,
) -> R<WasmExecOutcome> {
    wr!(adm.live_replayed, E_UX);
    wr!(adm.execution_mode == Em::VerifiedWasmInterpCore, E_UM);
    wr!(blake3_bytes(wb) == adm.d.wasm_raw_blake3, E_BM);
    wr!(
        (pages as u64).checked_mul(WASM_CORE_PAGE_SIZE) == Some(mem.len() as u64),
        E_EX
    );
    let meta = mi(find_exported_func_core(
        wb,
        adm.import_policy,
        adm.export_name.as_bytes(),
    ))?;
    let (body, z) = (
        &wb[meta.code_body_start..meta.code_body_end],
        WasmCoreVal::I64(0),
    );
    let mut locs = vec![z; 2048];
    let (nloc, off) = wm(
        init_func_locals_from_body(&meta, body, args, &mut locs),
        E_EX,
    )?;
    let ((ops, ts, n), mut vs, mut cs) = (
        dec_guard(&body[off..])?,
        vec![z; 256],
        vec![
            WasmCtrlFrame {
                kind: WasmCtrlKind::Block,
                start_pc: 0,
                end_pc: 0,
                stack_height: 0,
                has_result: false,
                result_is_i64: false,
            };
            128
        ],
    );
    wm(
        exec_wasm_ops_bounded(
            &ops,
            &ts,
            n,
            &mut locs,
            nloc,
            &mut vs,
            &mut cs,
            mem,
            pages,
            fuel,
            matches!(meta.result_type, WasmCoreValType::I64),
        ),
        E_EX,
    )
}
