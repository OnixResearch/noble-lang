#![forbid(unsafe_code)]
use crate::{npkg_v3_core::DEV_CI_LMS_PUBKEY_BLAKE3, pqc_lms::*, recipe::*};
use noble_pcc_elf_core::tcb_parsers::{ssa_ast_recipe_core as sar, wasm_interp_core::*};
pub use sar::{
    compute_wasm_t2_artifact_digest_core as compute_wasm_t2_artifact_blake3, wasm_t2_exports::*,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
define_coded_error!(@v WasmT2AdmissionError, k);
use {
    AdmittedWasmT2Receipt as Rc, ConsumerWasmT2Statement as St, ResidualAssumption as Ra,
    WasmImportAllowlistPolicy as Pol, WasmInterpError as Ie, WasmT2AdmissionError as E,
    WasmT2ExecutionMode as Em,
};
type R<T = ()> = Result<T, E>;
type Dig = [B3; 7];
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn se(e: sar::SsaAstRecipeError) -> E {
    E::ke(e.error_code())
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_se<T>(r: Result<T, sar::SsaAstRecipeError>) -> R<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(se(e)),
    }
}
macro_rules! dg {
    ($($t:ident),+) => {
        $(#[cfg_attr(verus_keep_ghost, verus_verify)]
        impl $t {
            cim! {
                @v s;
                pub spec_id() -> &B3 => &s.0[0];
                pub contract_id() -> &B3 => &s.0[1];
                pub abi_id() -> &B3 => &s.0[2];
                pub ssa_blake3() -> &B3 => &s.0[3];
                pub wasm_raw_blake3() -> &B3 => &s.0[4];
                pub artifact_blake3() -> &B3 => &s.0[5];
                pub statement_blake3() -> &B3 => &s.0[6];
            }
        })+
    };
}
dg!(St, Rc);
sealed_record! {
    @v
    pub struct ConsumerWasmT2Statement(
        0 raw d: Dig,
        1 ref export_name: String => str,
        2 copy import_policy: Pol,
        3 copy execution_mode: Em,
        4 ref residual_assumptions: V<Ra> => [Ra],
        5 copy module_summary: WasmModuleSummary,
        6 ref lean_statement_signature: String => str,
    )
}
sealed_record! {
    @v
    pub struct VerifiedWasmT2LiveReplayToken(
        0 cref statement_blake3: B3,
        1 cref artifact_blake3: B3,
        2 cref wasm_raw_blake3: B3,
        3 ref lms_pubkey_blake3: String => str,
        4 ref lms_signature_blake3: String => str,
    )
}
sealed_record! {
    @v
    pub struct AdmittedWasmT2Receipt(
        0 raw d: Dig,
        1 cref receipt_blake3: B3,
        2 ref export_name: String => str,
        3 copy import_policy: Pol,
        4 copy execution_mode: Em,
        5 ref residual_assumptions: V<Ra> => [Ra],
        6 copy live_replayed: B,
        7 copy nanoda_stack_size_bytes: u64,
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn vo<'a>(d: &'a Dig, x: &'a str, p: Pol, m: Em, r: &'a [Ra]) -> sar::CoreWasmT2StmtView<'a> {
    sar::CoreWasmT2StmtView {
        digs: d,
        export: x.as_bytes(),
        pol: p,
        mode: m,
        residuals: r,
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedWasmT2LiveReplayToken {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_lms_signature(s: &St, pk: &LmsPublicKey, sig: &LmsSignature) -> R<Self> {
        let msg = wasm_t2_lms_signing_message(s);
        let v = verify_lms_signature(pk, sig, msg.as_slice()).k(E_WASM_T2_LMS_AUTH_FAILED)?;
        let p = v.pubkey_blake3();
        let g = v.signature_blake3();
        map_se(sar::verify_wasm_t2_pubkey_custody_core(
            &s.0[4],
            &s.0[0],
            p.as_bytes(),
            &DEV_CI_LMS_PUBKEY_BLAKE3,
        ))?;
        Ok(Self(s.0[6], s.0[5], s.0[4], p.to_string(), g.to_string()))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Rc {
    cim! {
        @v _s;
        pub schema() -> &'static str => WASM_T2_RECEIPT_SCHEMA;
        pub verification_tier() -> &'static str => WASM_T2_TIER_CANONICAL;
        pub semantics_module() -> &'static str => WASM_T2_SEMANTICS_MODULE;
        pub soundness_theorem() -> &'static str => WASM_T2_SOUNDNESS_THEOREM;
        pub verification_mode() -> &'static str => if _s.6 { WASM_T2_LIVE_REPLAYED_MODE } else { WASM_T2_STRUCTURAL_ONLY_MODE };
        pub host_wasm_jit_outside_lean_tcb() -> B => _s.4.host_wasm_jit_outside_lean_tcb();
        pub admitted() -> B => _s.6;
        pub independent_kernel_verified() -> B => _s.6;
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<Ie> for E {
    open spec fn obeys_from_spec() -> bool {
        false
    }

    closed spec fn from_spec(v: Ie) -> Self {
        arbitrary()
    }
}
} // verus!
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<Ie> for E {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: Ie) -> Self {
        Self::ke(sar::map_wasm_interp_err_code(e))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_wasm_t2_receipt_blake3(s: &St, live: B) -> B3 {
    sar::compute_wasm_t2_receipt_digest_core(&s.0, s.1.as_str().as_bytes(), live)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wasm_t2_lms_signing_message(s: &St) -> V<u8> {
    let m = sar::encode_wasm_t2_lms_signing_msg_core(&s.0);
    bytes_to_vec(&m)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_wasm_export_name_ident(en: &str) -> R {
    map_se(sar::validate_wasm_t2_export_ident_core(en.as_bytes()))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sc(n: U) -> (V<WasmCoreOp>, V<WasmCtrlTarget>) {
    let c = n.saturating_add(16);
    (
        vec![WasmCoreOp::Nop; c],
        vec![sar::wasm_t2_default_ctrl_target(); c],
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_wasm_binary_for_t2(wb: &[u8], pol: Pol, en: &str) -> R<WasmModuleSummary> {
    let (mut o, mut t) = sc(wb.len());
    map_se(sar::validate_wasm_t2_module_and_guards_core(
        wb,
        pol,
        en.as_bytes(),
        o.as_mut_slice(),
        t.as_mut_slice(),
    ))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_consumer_wasm_t2_statement(sp: &ConsumerWasmT2Spec<'_>) -> R<St> {
    let (e, p, m) = (sp.export_name, sp.import_policy, sp.execution_mode);
    let (mut o, mut t) = sc(sp.wasm_bytes.len());
    let b = map_se(sar::build_wasm_t2_stmt_from_spec(
        sp,
        o.as_mut_slice(),
        t.as_mut_slice(),
    ))?;
    let mut sb: V<u8> = vec![0u8; sar::wasm_t2_sig_cap(e.len())];
    let n = map_se(sar::format_wasm_t2_sig_into_core(
        e.as_bytes(),
        m,
        p,
        sb.as_mut_slice(),
    ))?;
    sb.truncate(n);
    let rarr = b.residuals.to_residuals();
    let rlen = if b.residuals.len <= 5 {
        b.residuals.len
    } else {
        5
    };
    let mut rv: V<Ra> = V::new();
    rv.extend_from_slice(&rarr[0..rlen]);
    Ok(St(
        b.digests,
        e.to_string(),
        p,
        m,
        rv,
        b.summary,
        astr(sb.as_slice()),
    ))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn mr(s: &St, w: sar::VerifiedRecipePlanWitness, ns: u64) -> Rc {
    Rc(
        s.0,
        w.receipt_digest(),
        s.1.clone(),
        s.2,
        s.3,
        s.4.clone(),
        w.wasm_t2_live(),
        ns,
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn admit_wasm_t2_receipt(s: &St, wb: &[u8], u: &UntrustedWasmT2ReceiptInput<'_>) -> R<Rc> {
    let (mut o, mut t) = sc(wb.len());
    let sv = vo(&s.0, s.1.as_str(), s.2, s.3, s.4.as_slice());
    let w = map_se(sar::verify_wasm_t2_receipt_view_core(
        &sv,
        wb,
        u,
        o.as_mut_slice(),
        t.as_mut_slice(),
    ))?;
    Ok(mr(s, w, u.nanoda_stack_size_bytes))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn admit_wasm_t2_with_token(s: &St, wb: &[u8], tok: &VerifiedWasmT2LiveReplayToken) -> R<Rc> {
    let (mut o, mut t) = sc(wb.len());
    let sv = vo(&s.0, s.1.as_str(), s.2, s.3, s.4.as_slice());
    let toks = [tok.0, tok.1, tok.2];
    let w = map_se(sar::verify_wasm_t2_token_view_core(
        &sv,
        wb,
        &toks,
        tok.3.as_str().as_bytes(),
        &DEV_CI_LMS_PUBKEY_BLAKE3,
        o.as_mut_slice(),
        t.as_mut_slice(),
    ))?;
    Ok(mr(s, w, WASM_T2_NANODA_STACK_BYTES))
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn execute_admitted_wasm_t2_verified(
    a: &Rc,
    wb: &[u8],
    args: &[WasmCoreVal],
    mem: &mut [u8],
    pages: u32,
    fuel: u64,
) -> R<WasmExecOutcome> {
    let z = WasmCoreVal::I64(0);
    let (mut o, mut t) = sc(wb.len());
    let mut l: V<WasmCoreVal> = vec![z; 2048];
    let mut v: V<WasmCoreVal> = vec![z; 256];
    let mut c: V<WasmCtrlFrame> = vec![sar::wasm_t2_default_ctrl_frame(); 128];
    let sv = vo(&a.0, a.2.as_str(), a.3, a.4, a.5.as_slice());
    map_se(sar::decode_and_exec_wasm_t2_view_core(
        &sv,
        a.6,
        wb,
        args,
        mem,
        pages,
        fuel,
        l.as_mut_slice(),
        o.as_mut_slice(),
        t.as_mut_slice(),
        v.as_mut_slice(),
        c.as_mut_slice(),
    ))
}
