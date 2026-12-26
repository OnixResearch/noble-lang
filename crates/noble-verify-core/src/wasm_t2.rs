#![forbid(unsafe_code)]
use crate::{npkg_v3_core::DEV_CI_LMS_PUBKEY_BLAKE3, option_b_dag::t::*, pqc_lms::*, recipe::*};
use alloc::format;
use noble_pcc_elf_core::tcb_parsers::{wasm_interp_core::*, wasm_t2_admit_core::*};
pub_strs!(
    WASM_T2_TIER_CANONICAL => TIER = "T2_PORTABLE_BYTECODE",
    WASM_T2_SEMANTICS_MODULE => SEM = "NobleCoreWasmModuleSem",
    WASM_T2_VALIDATOR_FN => VFN = "NobleCoreWasmModuleSem.validateWasmModule",
    WASM_T2_SOUNDNESS_THEOREM => THM = "NobleCoreWasmModuleSem.validateWasmModule_sound",
    WASM_T2_BOUNDARY_CONST => BND = "NobleCoreWasmModuleSem.canonicalWasmT2Boundary",
    WASM_T2_ARTIFACT_DOMAIN => D_ART = "noble-wasm-module-artifact/v1",
    WASM_T2_STATEMENT_DOMAIN => D_STM = "noble-wasm-t2-statement/v1",
    WASM_T2_RECEIPT_DOMAIN => D_RCP = "noble-wasm-t2-receipt/v1",
    WASM_T2_RECEIPT_SCHEMA => SCH = D_RCP,
    WASM_T2_STRUCTURAL_ONLY_MODE => M_STR = "structural_only_unverified",
    WASM_T2_LIVE_REPLAYED_MODE => M_LIV = "triple_kernel_live_replayed",
);
pub const WASM_T2_LMS_SIGN_DOMAIN: &[u8] = b"noble-wasm-t2-lms-auth/v1\0";
pub const WASM_T2_NANODA_STACK_BYTES: u64 = 8_388_608;
pub const WASM_T2_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
pub_codes!(
    E_WASM_T2_TIER_FORBIDDEN => TF,
    E_WASM_T2_MISSING_HOST_JIT_RESIDUAL => MH,
    E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL => MV,
    E_WASM_T2_MISSING_BASELINE_RESIDUAL => MB,
    E_WASM_T2_RESIDUAL_MISMATCH => RM,
    E_WASM_T2_ROGUE_IMPORT => RI,
    E_WASM_T2_ULEB128_OVERFLOW => UL,
    E_WASM_T2_UNGUARDED_WRAP => UW,
    E_WASM_T2_INVALID_MODULE => IM,
    E_WASM_T2_EXPORT_NOT_FOUND => NF,
    E_WASM_T2_INVALID_EXPORT_NAME => IN,
    E_WASM_T2_SEMANTICS_MISMATCH => SM,
    E_WASM_T2_BINDING_MISMATCH => BM,
    E_WASM_T2_FORBIDDEN_AXIOM => FA,
    E_WASM_T2_KERNEL_GATE_FAILED => KG,
    E_WASM_T2_RECEIPT_DIGEST_MISMATCH => RD,
    E_WASM_T2_LMS_AUTH_FAILED => LA,
    E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN => UX,
    E_WASM_T2_UNSUPPORTED_EXEC_MODE => UM,
    E_WASM_T2_EXECUTION_FAILED => EX,
);
define_coded_error!(WasmT2AdmissionError);
use {
    self::compute_wasm_t2_artifact_blake3 as art3, self::compute_wasm_t2_receipt_blake3 as rcp3,
    self::validate_wasm_binary_for_t2 as val_w, AdmittedWasmT2Receipt as Rc,
    ConsumerWasmT2Statement as St, ResidualAssumption as Ra, WasmImportAllowlistPolicy as Pol,
    WasmInterpError as Ie, WasmT2AdmissionError as E, WasmT2ExecutionMode as Em,
};
type R<T = ()> = Result<T, E>;
type Dig = [B3; 7];
const NS: u64 = WASM_T2_NANODA_STACK_BYTES;
fn pkf(pk: &str) -> (B, B) {
    (!pk.is_empty(), pk == encode_hex(&DEV_CI_LMS_PUBKEY_BLAKE3))
}
str_enum!(pub enum ResidualAssumption, canonical_str {
    PhysicalCpuSilicon => "physical_cpu_silicon",
    MicroarchitecturalSideChannels => "microarchitectural_side_channels",
    PinnedExternalVerifierBinaries => "pinned_external_verifier_binaries",
    WasmHostJit => "host_wasm_jit_outside_lean_tcb",
    WasmVerifiedInterpreter => "wasm_verified_interpreter",
});
impl Ra {
    const BASE: [Self; 3] = {
        use Ra::*;
        [
            PhysicalCpuSilicon,
            MicroarchitecturalSideChannels,
            PinnedExternalVerifierBinaries,
        ]
    };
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
const fn vt(m: Em) -> u8 {
    [WASM_T2_TIER_HOST_JIT, WASM_T2_TIER_VERIFIED_INTERP][m as U]
}
fn dmask(d: &[Ra]) -> u32 {
    const M: [u32; 5] = [
        RESIDUAL_PHYSICAL_CPU_SILICON,
        0,
        RESIDUAL_PINNED_VERIFIER_BINARIES,
        RESIDUAL_BROWSER_WASM_JIT,
        0,
    ];
    d.iter().fold(0, |a, &r| a | M[r as U])
}
str_enum!(pub enum WasmT2ExecutionMode {
    HostWasmJit => "host_wasm_jit",
    VerifiedWasmInterpCore => "verified_wasm_interp_core",
});
impl Em {
    cim! {
        val s;
        jit() -> B => matches!(s, Self::HostWasmJit);
        pub host_wasm_jit_outside_lean_tcb() -> B => s.jit();
    }
}
macro_rules! dig_getters {
    ($($ty:ident),+) => {
        $(impl $ty {
            cim! {
                s;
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
dig_getters!(ConsumerWasmT2Statement, AdmittedWasmT2Receipt);
pub_tup! {
    pub struct ConsumerWasmT2Spec<'a> {
        spec_id: B3,
        contract_id: B3,
        abi_id: B3,
        ssa_blake3: B3,
        export_name: &'a str,
        wasm_bytes: &'a [u8],
        import_policy: Pol,
        execution_mode: Em,
        declared_residuals: &'a [Ra],
    }
    pub struct UntrustedWasmT2ReceiptInput<'a> {
        schema: &'a str,
        verification_tier: &'a str,
        semantics_module: &'a str,
        soundness_theorem: &'a str,
        spec_id: B3,
        contract_id: B3,
        abi_id: B3,
        ssa_blake3: B3,
        wasm_raw_blake3: B3,
        artifact_blake3: B3,
        statement_blake3: B3,
        export_name: &'a str,
        residual_assumptions: &'a [Ra],
        axioms: &'a [&'a str],
        nanoda_passed: B,
        nanoda_stack_size_bytes: u64,
        con_ron_passed: B,
        leanchecker_paranoid_passed: B,
        live_replayed: B,
        receipt_blake3: O<B3>,
    }
}
sealed_record! {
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
    pub struct VerifiedWasmT2LiveReplayToken(
        0 cref statement_blake3: B3,
        1 cref artifact_blake3: B3,
        2 cref wasm_raw_blake3: B3,
        3 ref lms_pubkey_blake3: String => str,
        4 ref lms_signature_blake3: String => str,
    )
}
impl VerifiedWasmT2LiveReplayToken {
    pub fn verify_lms_signature(s: &St, pk: &LmsPublicKey, sig: &LmsSignature) -> R<Self> {
        let v = verify_lms_signature(pk, sig, &wasm_t2_lms_signing_message(s)).ek(LA)?;
        let (nz, dev) = pkf(v.pubkey_blake3());
        let _w = verify_wasm_t2_custody(nz32(&s.0[4]), nz32(&s.0[0]), nz, dev, true).ek(LA)?;
        Ok(Self(
            s.0[6],
            s.0[5],
            s.0[4],
            v.pubkey_blake3().into(),
            v.signature_blake3().into(),
        ))
    }
}
sealed_record! {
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
impl Rc {
    cim! {
        _s;
        pub schema() -> &'static str => SCH;
        pub verification_tier() -> &'static str => TIER;
        pub semantics_module() -> &'static str => SEM;
        pub soundness_theorem() -> &'static str => THM;
        pub verification_mode() -> &'static str => if _s.6 { M_LIV } else { M_STR };
        pub host_wasm_jit_outside_lean_tcb() -> B => _s.4.jit();
        pub admitted() -> B => _s.6;
        pub independent_kernel_verified() -> B => _s.6;
    }
}
fn mi<T>(res: Result<T, Ie>) -> R<T> {
    res.map_err(|e| {
        E::ke(match e {
            Ie::UnauthorizedImport => RI,
            Ie::Uleb128Overflow | Ie::Sleb128Overflow => UL,
            Ie::UnguardedI32WrapI64 => UW,
            Ie::ExportNotFound => NF,
            _ => IM,
        })
    })
}
pub fn compute_wasm_t2_artifact_blake3(ssa: &B3, wb: &[u8]) -> B3 {
    H::dom(D_ART)
        .css(&[TIER, &encode_hex(ssa)])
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
    let set: S<_> = dec.iter().copied().collect();
    ck!(Ra::BASE.iter().all(|b| set.contains(b)), MB);
    let (req, c) = if m.jit() {
        (Ra::WasmHostJit, MH)
    } else {
        (Ra::WasmVerifiedInterpreter, MV)
    };
    ck!(set.contains(&req), c);
    let _w = verify_wasm_t2_disclosures(vt(m), dmask(dec)).ek(c)?;
    Ok(set.into_iter().collect())
}
pub fn compute_wasm_t2_receipt_blake3(s: &St, live: B) -> B3 {
    let mut h = H::dom(D_RCP);
    h.css(&[SCH, TIER, SEM, THM]);
    for d in &s.0 {
        h.u(d);
    }
    h.ls(&s.1).b(0).fl(live).u64(NS).fin()
}
pub fn wasm_t2_lms_signing_message(s: &St) -> V<u8> {
    let mut m = WASM_T2_LMS_SIGN_DOMAIN.to_vec();
    for x in [TIER, SEM] {
        m.extend(x.bytes());
        m.push(0);
    }
    for d in &s.0 {
        m.extend_from_slice(d);
    }
    m
}
pub fn validate_wasm_export_name_ident(en: &str) -> R {
    ck!(!en.is_empty(), NF);
    ck!(en.len() <= 128 && is_ascii_alnum_us(en), IN);
    Ok(())
}
fn dec_guard(expr: &[u8]) -> R<(V<WasmCoreOp>, V<WasmCtrlTarget>, U)> {
    let c = expr.len().saturating_add(16);
    let (mut ops, mut ts) = (
        vec![WasmCoreOp::Nop; c],
        vec![
            WasmCtrlTarget {
                has_else: false,
                else_pc: 0,
                end_pc: 0
            };
            c
        ],
    );
    let n = mi(decode_wasm_body_ops(expr, &mut ops, &mut ts))?;
    mi(check_guarded_i32_wrap_i64_ops(&ops, n))?;
    Ok((ops, ts, n))
}
pub fn validate_wasm_binary_for_t2(wb: &[u8], pol: Pol, en: &str) -> R<WasmModuleSummary> {
    validate_wasm_export_name_ident(en)?;
    let _w = verify_wasm_t2_header(wb).ek(IM)?;
    let sum = mi(validate_wasm_module_core(wb, pol))?;
    for i in 0..sum.code_count as U {
        let (cs, ce) = mi(lookup_code_body_span_core(wb, pol, i))?;
        let b = &wb[cs..ce];
        dec_guard(&b[mi(skip_code_body_locals_prefix(b))?..])?;
    }
    mi(find_exported_func_core(wb, pol, en.as_bytes()))?;
    Ok(sum)
}
pub fn build_consumer_wasm_t2_statement(spec: &ConsumerWasmT2Spec<'_>) -> R<St> {
    let (&sp, &ct, &ab, &ss, &en, &wb, &pol, &mode, &dr) = spec.tup();
    let (ras, sum) = (chk_res(mode, dr)?, val_w(wb, pol, en)?);
    let mut ds = [sp, ct, ab, ss, blake3_bytes(wb), art3(&ss, wb), [0; 32]];
    let mut h = H::dom(D_STM);
    h.css(&[TIER, SEM, THM, BND]);
    for d in &ds[..6] {
        h.u(d);
    }
    h.ls(en)
        .b(0)
        .css(&[ptag(pol), mode.as_str()])
        .list(&ras, |h, r| {
            h.ls(r.canonical_str()).b(0);
        });
    ds[6] = h.fin();
    let sig = format!(
        "theorem wasm_t2_{en}_certified : {BND}.tier = .T2_WASM_BYTECODE \
         /\\ {BND}.hostWasmJitOutsideLeanTcb = {} \
         /\\ {VFN} {SEM}.{} artifactBytes \"{en}\" coreExpr = true",
        mode.jit(),
        ptag(pol)
    );
    Ok(St(ds, en.into(), pol, mode, ras, sum, sig))
}
fn recheck(s: &St, wb: &[u8]) -> R<(B3, B3)> {
    val_w(wb, s.2, &s.1)?;
    Ok((blake3_bytes(wb), art3(&s.0[3], wb)))
}
fn mk_rcpt(s: &St, live: B, ras: V<Ra>, nstk: u64) -> Rc {
    Rc(s.0, rcp3(s, live), s.1.clone(), s.2, s.3, ras, live, nstk)
}
pub fn admit_wasm_t2_receipt(s: &St, wb: &[u8], u: &UntrustedWasmT2ReceiptInput<'_>) -> R<Rc> {
    let (
        &sc,
        &v,
        &sm,
        &st,
        &sp,
        &ct,
        &ab,
        &ss,
        &w0,
        &ar,
        &sb,
        &en,
        &ra,
        &ax,
        &np,
        &ns,
        &cp,
        &lp,
        &lr,
        &rb,
    ) = u.tup();
    ck!(sc == SCH, BM);
    ck!(v == TIER, TF);
    ck!(sm == SEM && st == THM, SM);
    let (rr, ra3) = recheck(s, wb)?;
    ck!(
        [sp, ct, ab, ss, w0, ar, sb] == s.0 && w0 == rr && ar == ra3 && en == s.1,
        BM
    );
    let ras = chk_res(s.3, ra)?;
    ck!(ras == s.4, RM);
    ck!(ax.iter().all(|a| WASM_T2_PERMITTED_AXIOMS.contains(a)), FA);
    ck!(ns == NS && np && cp && lp, KG);
    ck!(rb.is_none_or(|c| c == rcp3(s, lr)), RD);
    Ok(mk_rcpt(s, false, ras, ns))
}
pub fn admit_wasm_t2_with_token(s: &St, wb: &[u8], tok: &VerifiedWasmT2LiveReplayToken) -> R<Rc> {
    let ((rr, ra), e) = (recheck(s, wb)?, ct_root_eq);
    ck!(
        e(&rr, &s.0[4])
            && e(&ra, &s.0[5])
            && e(&tok.0, &s.0[6])
            && e(&tok.1, &s.0[5])
            && e(&tok.2, &s.0[4]),
        BM
    );
    let (nz, dev) = pkf(&tok.3);
    let _w = verify_wasm_t2_admission(
        wb,
        vt(s.3),
        dmask(&s.4),
        nz32(&rr),
        nz32(&s.0[0]),
        nz,
        dev,
        true,
    )
    .ek(BM)?;
    Ok(mk_rcpt(s, true, s.4.clone(), NS))
}
pub fn execute_admitted_wasm_t2_verified(
    adm: &Rc,
    wb: &[u8],
    args: &[WasmCoreVal],
    mem: &mut [u8],
    pages: u32,
    fuel: u64,
) -> R<WasmExecOutcome> {
    ck!(adm.6, UX);
    ck!(adm.4 == Em::VerifiedWasmInterpCore, UM);
    ck!(blake3_bytes(wb) == adm.0[4], BM);
    ck!(
        (pages as u64).checked_mul(WASM_CORE_PAGE_SIZE) == Some(mem.len() as u64),
        EX
    );
    let meta = mi(find_exported_func_core(wb, adm.3, adm.2.as_bytes()))?;
    let (body, z) = (
        &wb[meta.code_body_start..meta.code_body_end],
        WasmCoreVal::I64(0),
    );
    let mut locs = vec![z; 2048];
    let (nloc, off) = init_func_locals_from_body(&meta, body, args, &mut locs).ek(EX)?;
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
        meta.result_type == WasmCoreValType::I64,
    )
    .ek(EX)
}
