#![forbid(unsafe_code)]
use crate::{
    binary_delta_export::*,
    lean_kernel_nostd::*,
    npkg_core::*,
    option_b_dag::OptionBNoStdExprAst as Ast,
    ports::*,
    pqc_lms::{ct_root_eq as ceq, *},
    recipe::*,
};
use alloc::{borrow::Cow, collections::BTreeMap};
pub use noble_pcc_elf_core::tcb_parsers::npkg_v3_parse_core::*;
use noble_pcc_elf_core::{
    elf64_loader::ELF_MAGIC, nld1_nfat_core::parse_nfat_header, npkg_header_core::*,
    ouroboros_binding_core::*, wx_hotswap_core::*,
};
define_kind_error!(NpkgV3Error, NpkgV3ErrorKind);
use {
    self::canonical_npkg_lms_signing_message_v3 as lms_msg, GenesisCodeBoundWitness as Gw,
    NpkgAuthVerdict as Vd, NpkgCoreIsaProfile as Isa, NpkgElfKind as Ek, NpkgExecArch as Arch,
    NpkgFatLayoutMode as Lay, NpkgV3AdmissionPolicy as P, NpkgV3Auth as A, NpkgV3CodeBound as Cb,
    NpkgV3Error as E, NpkgV3ErrorKind as K, NpkgV3PolicyMode as Pm, NpkgV3ProofEntry as Pe,
    NpkgV3ReplayPolicy as RP, NpkgV3ReplayedSymbolReceipt as Rep, NpkgV3SpecVerifiedView as Vw,
    NpkgV3StructuralView as SV, ReleaseKeyCustodyProfile as Rk, SealPermit as Sp,
    SealPermitProvenance as Pv, NPKG_V3_PROOF_ENTRY_GEOM_ZERO as GZ,
};
type R<T = ()> = Result<T, E>;
type SymMap<X> = M<(String, String), X>;
macro_rules! from_v3 {
    ($($t:ty => $f:expr),* $(,)?) => {
        $(impl From<$t> for E { fn from(x: $t) -> Self { Self::ke($f(x)) } })*
    };
}
from_v3!(
    K => |k| k,
    NpkgV3CoreError => map_npkg_v3_core_error,
    OuroborosBindingError => map_ouroboros_binding_error,
);
fn es() -> E {
    E::ke(K::StructuralInvalid)
}
pub use crate::pqc_lms::{is_dev_ci_hss_pubkey_bytes, is_dev_ci_lms_pubkey_bytes};
pub fn is_dev_ci_lms_pubkey(pk: &LmsPublicKey) -> B {
    is_dev_ci_lms_pubkey_bytes(&pk.to_bytes())
}
pub fn is_dev_ci_hss_pubkey(pk: &HssPublicKey) -> B {
    is_dev_ci_hss_pubkey_bytes(&pk.to_bytes())
}
pub fn enforce_release_lms_key_custody(pk: &LmsPublicKey, p: Rk) -> R {
    Ok(verify_npkg_v3_custody(p, is_dev_ci_lms_pubkey(pk))?)
}
pub fn enforce_release_hss_key_custody(pk: &HssPublicKey, p: Rk) -> R {
    enforce_release_lms_key_custody(pk.top_pk(), p)
}
pub fn enforce_single_executable_container_magic(b: &[u8]) -> R {
    validate_single_executable_container_magic(b)
        .map_err(|_| E::new(K::StructuralInvalid, "E_SECONDARY_CONTAINER_FORBIDDEN"))
}
pub fn reject_legacy_v1_v2_container(b: &[u8]) -> R {
    Ok(reject_legacy_v1_v2_npkg(b)?)
}
pub fn enforce_default_spec_verified_mode(m: ReleaseAdmissionMode) -> R {
    Ok(verify_default_spec_verified_mode(m)?)
}
lms_base!(d NpkgLmsSigningInputsV3 {
    approval_blake3: B3,
    proof_table_blake3: B3,
    layout: Lay,
    elf_kind: Ek,
    version: u32,
    verification_depth: u32,
});
pub fn canonical_npkg_lms_signing_message_v3(i: &NpkgLmsSigningInputsV3) -> V<u8> {
    lms_base!(
        m i,
        NpkgLmsSigningInputsV3,
        NPKG_LMS_SIGNING_DOMAIN_V3,
        [approval_blake3, proof_table_blake3],
        [layout, elf_kind, version, verification_depth],
        &[
            &[layout.wire_byte(), elf_kind.wire_byte()],
            &version.to_le_bytes(),
            &verification_depth.to_le_bytes()
        ]
    )
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgV3Auth<'a> {
    ProofReplayWithOptionalPins {
        expected_spec_id: O<B3>,
        expected_exec_text_blake3: O<B3>,
        expected_artifact_blake3: O<B3>,
    },
    PinnedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: Rk,
    },
    PinnedEmbeddedLmsSignatureV3 {
        pubkey: &'a LmsPublicKey,
        signature: &'a LmsSignature,
        custody: Rk,
    },
    PinnedHssSignatureV3 {
        pubkey: &'a HssPublicKey,
        signature: &'a HssSignature,
        custody: Rk,
    },
}
sealed_record! {
    pub struct NpkgV3ProofEntry<'a>(
        0 copy symbol_index: U,
        1 ref symbol_name: String => str,
        2 copy isa_profile: Isa,
        3 cref spec_id: B3,
        4 cref contract_id: B3,
        5 cref abi_id: B3,
        6 cref artifact_blake3: B3,
        7 cref nld1_blake3: B3,
        8 copy stack_bound_bytes: u32,
        9 copy verification_depth: u32,
        10 ref target_root: String => str,
        11 copy nld1_slice: &'a [u8],
        12 copy rx_bytes: &'a [u8],
    )
}
impl Pe<'_> {
    im!(s; key() -> (String, String) => (s.2.as_str().into(), s.1.clone()));
}
sealed_record! {
    pub struct NpkgV3StructuralView<'a>(
        0 copy layout: Lay,
        1 copy elf_kind: Ek,
        2 copy verification_depth: u32,
        3 copy proof_table_off: u64,
        4 copy proof_table_len: u64,
        5 cref proof_table_blake3: B3,
        6 raw h: RawNpkgBaseHeader,
        7 raw s: CommonNpkgSlices<'a>,
        8 ref symbols: V<NpkgFlatSymbolEntry> => [NpkgFlatSymbolEntry],
        9 ref fat_slices: V<NpkgFatSliceRecord<'a>> => [NpkgFatSliceRecord<'a>],
        10 ref proof_entries: V<Pe<'a>> => [Pe<'a>],
        11 raw spn: V<NpkgV3SymExecSpan>,
    )
}
delegate_npkg_common!(NpkgV3StructuralView<'a> 6 7);
impl<'a> SV<'a> {
    cim! {
        s;
        pub proof_table_slice() -> &'a [u8] => s.7.0[6];
        pub is_fat_multi_isa() -> B => matches!(s.0, Lay::FatMultiIsa);
    }
    im! {
        s;
        pub canonical_lms_signing_message_v3() -> V<u8> => lms_msg(&s.lms_signing_inputs_v3());
        pub canonical_embedded_lms_signing_message_v3() -> V<u8> => {
            let mut i = s.lms_signing_inputs_v3();
            i.approval_blake3 = blake3_bytes(b"");
            lms_msg(&i)
        };
        pub native_exec_image() -> R<Cow<'a, [u8]>> => s.exec_image_for_arch(Arch::native().k(K::ExecArchAbsent)?);
        pub lms_signing_inputs_v3() -> NpkgLmsSigningInputsV3 => lms_base!(h NpkgLmsSigningInputsV3, s.6, {
            approval_blake3: s.6.approval_blake3, proof_table_blake3: s.5, layout: s.0,
            elf_kind: s.1, version: s.6.version, verification_depth: s.2,
        });
        pub exec_image_for_arch(arch: Arch) -> R<Cow<'a, [u8]>> => {
            let (et, id) = (s.7.0[2], arch.id());
            if check_npkg_v3_arch_presence(&s.11, id).map_err(|_| E::new(K::ExecArchAbsent, arch.as_str()))? {
                return Ok(Cow::Borrowed(et));
            }
            let mut img = vec![0; et.len()];
            copy_npkg_v3_arch_exec_image(et, &s.11, id, arch.trap_fill_byte(), &mut img)?;
            Ok(Cow::Owned(img))
        };
    }
}
str_enum!(pub enum NpkgExecArch { X86_64 => "x86_64", Aarch64 => "aarch64", Riscv64 => "riscv64" });
impl Arch {
    const fn of_id(id: O<u8>) -> O<Self> {
        match id {
            Some(1) => Some(Self::X86_64),
            Some(2) => Some(Self::Aarch64),
            Some(3) => Some(Self::Riscv64),
            _ => None,
        }
    }
    pub const fn native() -> O<Self> {
        Self::of_id(npkg_v3_host_arch_id())
    }
    pub const fn of_profile(p: Isa) -> O<Self> {
        Self::of_id(npkg_v3_arch_id_of_isa_wire(p.wire_id()))
    }
    cim! {
        val s;
        id() -> u8 => s as u8 + 1;
        pub trap_fill_byte() -> u8 => npkg_v3_arch_machine_and_trap(s.id()).1;
    }
}
#[derive(Clone)]
pub struct NpkgV3ReplayPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: O<&'a SymMap<Ast>>,
    pub symbol_bindings: O<&'a SymMap<DeltaCodeBinding>>,
    pub limits: KernelCheckLimits,
}
/// ```compile_fail,E0063
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: todo!(), expected_symbol_spec_ids: None,
///     expected_statements: todo!(), limits: todo!(),
/// };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3AdmissionPolicy {
///     base_checkpoint: todo!(), expected_symbol_spec_ids: None,
///     expected_statements: todo!(), symbol_bindings: None, limits: todo!(),
/// };
/// ```
#[derive(Clone, Copy)]
pub struct NpkgV3AdmissionPolicy<'a> {
    pub base_checkpoint: &'a BaseEnvCheckpoint,
    pub expected_symbol_spec_ids: O<&'a SymMap<B3>>,
    pub expected_statements: &'a BTreeMap<(String, String), Ast>,
    pub symbol_bindings: &'a BTreeMap<(String, String), DeltaCodeBinding>,
    pub limits: KernelCheckLimits,
}
impl<'a> P<'a> {
    cim!(s; pub replay_policy() -> RP<'a> => {
        let Self { base_checkpoint, expected_symbol_spec_ids, expected_statements, symbol_bindings, limits } = *s;
        RP { base_checkpoint, expected_symbol_spec_ids, expected_statements: Some(expected_statements), symbol_bindings: Some(symbol_bindings), limits }
    });
}
sealed_record! {
    pub struct NpkgV3ReplayedSymbolReceipt(
        0 ref symbol_name: String => str,
        1 copy isa_profile: Isa,
        2 ref target_root: String => str,
        3 cref spec_id: B3,
        4 cref artifact_blake3: B3,
        5 cref nld1_blake3: B3,
        6 cref kernel_report: BinaryDeltaKernelReport,
    )
}
sealed_record! {
    pub struct NpkgV3SpecVerifiedView<'a>(
        0 cref structure: SV<'a>,
        1 cref auth_verdict: Vd,
        2 ref replayed_symbols: V<Rep> => [Rep],
        3 copy statement_bound: B,
        4 copy code_bound: B,
        5 raw custody: (Rk, B),
    )
}
impl<'a> Vw<'a> {
    cim! {
        _s;
        pub authenticated() -> B => !matches!(_s.1, Vd::Unauthenticated);
        pub spec_verified() -> B => _s.3 && _s.4;
        pub admitted() -> B => _s.spec_verified() && _s.authenticated();
        pub live_replayed() -> B => true;
        pub independent_kernel_verified() -> B => false;
    }
    im!(s; pub replayed_symbol_count() -> U => s.2.len());
}
fn isa_code(b: &[u8], ek: Ek, isa: Isa) -> R<&[u8]> {
    if b.starts_with(&ELF_MAGIC) {
        let sp = verify_npkg_v3_elf64_carrier(b, ek == Ek::Exec, isa.wire_id())?;
        Ok(&b[sp.off..sp.off + sp.len])
    } else {
        Ok(b)
    }
}
pub fn verify_npkg_v3_structural_bytes<'a>(raw: &'a [u8]) -> R<SV<'a>> {
    use K::*;
    let hw = verify_npkg_v3_header_and_sections_from_bytes(raw)?;
    let sl = hw.section_spans().map(|sp| &raw[sp.off..sp.off + sp.len]);
    let (h, e, l) = (
        parse_npkg_base_header(raw, es)?,
        if hw.elf_kind_wire() == 0 {
            Ek::Exec
        } else {
            Ek::Dyn
        },
        Lay::from_is_fat_flag(hw.flags()),
    );
    let (y, ps) = decode_npkg_symtab(sl[0], &h, NPKG_V3_HEADER_SIZE, l, true, |_| es())?;
    let (et, pay, pt) = (sl[2], sl[3], sl[6]);
    let (mut spn, mut sb, mut isas) = (vec![], vec![], vec![]);
    for (s, &p) in y.iter().zip(&ps) {
        let (o, w) = (s.exec_offset() as U, p.wire_id());
        spn.push(NpkgV3SymExecSpan {
            exec_off: o,
            exec_end: o + s.size_bytes() as U,
            isa_wire_id: w,
        });
        sb.push(s.stack_bound_bytes());
        isas.push(w);
    }
    spn.sort_by_key(|x| (x.exec_off, x.exec_end));
    let (f, ar) = if hw.is_fat_multi_isa() {
        let hdr = parse_nfat_header(pay).k(StructuralInvalid)?;
        let rs = decode_nfat_entries_with_hdr(
            pay,
            hdr.slice_count,
            hdr.dir_end,
            |_| es(),
            |c| {
                E::ke(if c < 2 {
                    StructuralInvalid
                } else {
                    ProofTampered
                })
            },
        )?;
        let ar = rs
            .iter()
            .map(|r| {
                let isa = r.isa_profile();
                let bnd = isa_code(r.payload_slice(), e, isa)?;
                let sp = verify_npkg_v3_nfat_slice_span(isa.wire_id(), bnd.len(), et.len(), &spn)?;
                ck!(bnd == &et[sp.off..sp.off + sp.len], ArtifactBindingMismatch);
                Ok(isa.wire_id())
            })
            .collect::<R<V<_>>>()?;
        (rs, ar)
    } else {
        ck!(isa_code(pay, e, ps[0])? == et, ArtifactBindingMismatch);
        (vec![], vec![ps[0].wire_id()])
    };
    verify_npkg_v3_symtab_dep_and_arch_dir(et, &spn, 0, &ar, true)?;
    let (mut gs, mut trl) = (vec![GZ; y.len()], vec![0; y.len()]);
    parse_and_verify_npkg_v3_proof_table_dir(pt, &sb, &isas, &mut gs, &mut trl)?;
    let p = gs
        .into_iter()
        .zip(trl)
        .zip(y.iter().zip(&ps))
        .enumerate()
        .map(|(i, ((g, tl), (s, &pr)))| {
            let ent = &pt[16 + i * 256..][..256];
            let tr = core::str::from_utf8(&ent[192..192 + tl]).k(StructuralInvalid)?;
            let (rx, ns) = (
                &et[s.exec_offset() as U..][..s.size_bytes() as U],
                &pt[g.nld1_off as U..][..g.nld1_len as U],
            );
            let (es_, er, en) =
                verify_npkg_v3_proof_entry_hashes(ent, &h.contract_id, &h.abi_id, rx, ns)?;
            decode_binary_delta_export_with_limit(ns, MAX_DELTA_WIRE_BYTES).k(ProofTampered)?;
            Ok(Pe(
                i,
                s.name().into(),
                pr,
                es_,
                h.contract_id,
                h.abi_id,
                er,
                en,
                g.stack_bound_bytes,
                g.verification_depth,
                tr.into(),
                ns,
                rx,
            ))
        })
        .collect::<R<_>>()?;
    Ok(SV(
        l,
        e,
        hw.verification_depth(),
        hw.proof_table_off(),
        hw.proof_table_len(),
        hw.proof_table_blake3(),
        h,
        CommonNpkgSlices(sl),
        y,
        f,
        p,
        spn,
    ))
}
fn auth_verify(st: &SV<'_>, auth: &A<'_>) -> R<(Vd, Rk, B)> {
    use {A::*, K::LmsSignatureInvalid as KL};
    let lms = |pk, sig, c, m: &[u8]| -> R<(Vd, Rk, B)> {
        let dev = is_dev_ci_lms_pubkey(pk);
        verify_npkg_v3_custody(c, dev)?;
        Ok((
            verify_lms_signature(pk, sig, m)
                .map(Vd::LmsVerified)
                .k(KL)?,
            c,
            dev,
        ))
    };
    match *auth {
        ProofReplayWithOptionalPins {
            expected_spec_id: s,
            expected_exec_text_blake3: x,
            expected_artifact_blake3: a,
        } => Ok((
            if verify_npkg_v3_auth_pins(
                st.spec_id(),
                st.exec_text_blake3(),
                st.artifact_blake3(),
                s.as_ref(),
                x.as_ref(),
                a.as_ref(),
            )? {
                Vd::KeylessBlake3Pin
            } else {
                Vd::Unauthenticated
            },
            Rk::ProductionRelease,
            false,
        )),
        PinnedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => lms(
            pubkey,
            signature,
            custody,
            &st.canonical_lms_signing_message_v3(),
        ),
        PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            ck!(!st.approval_slice().is_empty(), KL);
            lms(
                pubkey,
                signature,
                custody,
                &st.canonical_embedded_lms_signing_message_v3(),
            )
        }
        PinnedHssSignatureV3 {
            pubkey,
            signature,
            custody,
        } => {
            let dev = is_dev_ci_hss_pubkey(pubkey);
            verify_npkg_v3_custody(custody, dev)?;
            Ok((
                verify_hss_signature(pubkey, &st.canonical_lms_signing_message_v3(), signature)
                    .map(Vd::HssVerified)
                    .k(KL)?,
                custody,
                dev,
            ))
        }
    }
}
pub fn verify_npkg_v3_auth(st: &SV<'_>, auth: &A<'_>) -> R<Vd> {
    Ok(auth_verify(st, auth)?.0)
}
pub fn verify_npkg_v3_and_replay_nld1<'a>(b: &'a [u8], auth: &A<'_>, rp: &RP<'_>) -> R<Vw<'a>> {
    use K::*;
    let RP {
        base_checkpoint: cp,
        expected_symbol_spec_ids: sp,
        expected_statements: st,
        symbol_bindings: bd,
        limits,
    } = *rp;
    let (v, kn) = (verify_npkg_v3_structural_bytes(b)?, NoStdLeanKernel::new());
    let ((av, cust, dev), mut reps) = (auth_verify(&v, auth)?, vec![]);
    for e in &v.10 {
        let (k, tr) = (e.key(), &e.10);
        ck!(
            sp.is_none_or(|m| m.get(&k).is_some_and(|x| ceq(&e.3, x))),
            SpecIdMismatch
        );
        ck!(
            !cp.base_decl_names().contains(tr.as_str()),
            MissingEmbeddedNld1
        );
        let es = st
            .map(|m| m.get(&k).cloned().k(UnboundStatement))
            .transpose()?;
        let bi = bd.map(|m| m.get(&k).k(BindingRequired)).transpose()?;
        ck!(bi.is_none() || es.is_some(), UnboundStatement);
        let pol = DeltaVerifyPolicy {
            target_root: Some(tr.clone()),
            expected_statement: es,
            max_wire_bytes: MAX_DELTA_WIRE_BYTES,
            limits,
        };
        let rep = match bi {
            Some(cb) => kn.verify_binary_delta_export_with_code_binding(cp, e.11, &pol, cb, e.12),
            None => kn.verify_binary_delta_export(cp, e.11, &pol),
        }
        .map_err(|err| E::ke(map_delta_replay_error_code(err.code.as_bytes())))?;
        verify_npkg_v3_replay_receipt_counts(
            bi.is_some(),
            rep.meaning_closure_blake3().is_some(),
            rep.delta_checked_decls(),
            rep.delta_checked_theorems(),
        )?;
        reps.push(Rep(e.1.clone(), e.2, tr.clone(), e.3, e.6, e.7, rep));
    }
    ck!(
        reps.len() == v.8.len() && !reps.is_empty(),
        MissingEmbeddedNld1
    );
    Ok(Vw(v, av, reps, st.is_some(), bd.is_some(), (cust, dev)))
}
pub const fn npkg_v3_auth_is_unauthenticated(auth: &A<'_>) -> B {
    match auth {
        A::ProofReplayWithOptionalPins {
            expected_spec_id: _,
            expected_exec_text_blake3: x,
            expected_artifact_blake3: a,
        } => x.is_none() || a.is_none(),
        _ => false,
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3CodeBound { view: todo!(), verus_genesis_witnesses: vec![] };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let v: &NpkgV3SpecVerifiedView<'_> = todo!();
/// let _: &NpkgV3CodeBound<'_> = v;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3CodeBound<'a> {
    view: NpkgV3SpecVerifiedView<'a>,
    verus_genesis_witnesses: V<Gw>,
}
impl_getters!(NpkgV3CodeBound<'a> { cref view: Vw<'a>, ref verus_genesis_witnesses: [Gw] });
impl<'a> Cb<'a> {
    im!(s; pub verus_genesis_witness_count() -> U => s.verus_genesis_witnesses.len());
    pub fn mint_code_bound_seal_permit(&self) -> R<Sp> {
        let img = self.view.0.native_exec_image()?;
        Ok(Sp {
            exec_len: img.len(),
            exec_image_blake3: blake3_bytes(img.as_ref()),
            provenance: Pv::CodeBoundOnly,
        })
    }
}
fn upgrade_permit(cb: &Cb<'_>, prov: Pv) -> R<Sp> {
    let mut p = cb.mint_code_bound_seal_permit()?;
    p.provenance = prov;
    Ok(p)
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3Admitted { code_bound: todo!() };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _: &NpkgV3Admitted<'_> = c;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3Admitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3Admitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(NpkgV3Admitted<'a> => code_bound {
    const view: &Vw<'a>,
    fn verus_genesis_witness_count: U,
    fn verus_genesis_witnesses: &[Gw],
});
impl<'a> NpkgV3Admitted<'a> {
    pub fn mint_seal_permit(&self) -> R<Sp> {
        upgrade_permit(&self.code_bound, Pv::Admitted)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = NpkgV3IntegrityAdmitted { code_bound: todo!() };
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let a: &NpkgV3IntegrityAdmitted<'_> = todo!();
/// let _: &NpkgV3Admitted<'_> = a;
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct NpkgV3IntegrityAdmitted<'a> {
    code_bound: NpkgV3CodeBound<'a>,
}
impl_getters!(NpkgV3IntegrityAdmitted<'a> { cref code_bound: Cb<'a> });
delegate_getters!(NpkgV3IntegrityAdmitted<'a> => code_bound {
    const view: &Vw<'a>,
    fn verus_genesis_witness_count: U,
});
impl<'a> NpkgV3IntegrityAdmitted<'a> {
    cim!(_s; pub semantics_class() -> ProofSemanticsClass => ProofSemanticsClass::IntegrityByteBindingOnly);
    pub fn mint_integrity_seal_permit(&self) -> R<Sp> {
        upgrade_permit(&self.code_bound, Pv::IntegrityBindingOnly)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = SealPermit { exec_len: 4, exec_image_blake3: [0; 32], provenance: SealPermitProvenance::Admitted };
/// ```
/// ```compile_fail,E0599
/// use noble_verify_core::*;
/// let p: SealPermit = todo!();
/// let _ = p.clone();
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct SealPermit {
    exec_len: usize,
    exec_image_blake3: [u8; 32],
    provenance: SealPermitProvenance,
}
impl_getters!(Sp { copy exec_len: U, cref exec_image_blake3: B3, copy provenance: Pv });
impl Sp {
    cim! {
        s;
        pub is_admitted() -> B => matches!(s.provenance, Pv::Admitted);
        pub is_integrity_admitted() -> B => matches!(s.provenance, Pv::IntegrityBindingOnly);
    }
    im!(s; pub matches_staged_bytes(code: &[u8]) -> B => {
        let Self { exec_len: l, exec_image_blake3: h, provenance: _ } = s;
        code.len() == *l && ceq(&blake3_bytes(code), h)
    });
}
fn check_policy_witness(v: &Vw<'_>, p: &P<'_>, m: Pm) -> R<VerifiedNpkgV3PolicyBindingWitness> {
    Ok(verify_npkg_v3_policy_mode(
        v.0.version(),
        v.5 .0,
        v.5 .1,
        if matches!(m, Pm::CodeBound) {
            v.authenticated()
        } else {
            v.admitted()
        },
        m,
        false,
        v.0.native_exec_image().is_ok(),
        v.0 .8.len(),
        p.expected_statements.len(),
        p.symbol_bindings.len(),
        v.2.len(),
    )?)
}
pub fn verify_npkg_v3_and_replay_code_bound<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3CodeBound<'a>, NpkgV3Error> {
    use K::*;
    let view = verify_npkg_v3_and_replay_nld1(b, auth, &policy.replay_policy())?;
    let pw = check_policy_witness(&view, policy, Pm::CodeBound)?;
    let wits: V<_> = view
        .0
         .10
        .iter()
        .zip(&view.2)
        .map(|(e, r)| {
            let bind = policy.symbol_bindings.get(&e.key()).k(BindingRequired)?;
            let obs = r.6.meaning_closure_blake3().k(CodeBindingMismatch)?;
            Ok(verify_genesis_delta_code_binding(
                b,
                e.12,
                e.12,
                true,
                &obs,
                &bind.meaning_closure_blake3,
                pw.dev_key_allowed(),
            )?)
        })
        .collect::<R<_>>()?;
    ck!(
        wits.len() == view.0 .8.len() && !wits.is_empty(),
        CodeBindingMismatch
    );
    Ok(Cb {
        view,
        verus_genesis_witnesses: wits,
    })
}
pub fn verify_npkg_v3_and_admit<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<NpkgV3Admitted<'a>, NpkgV3Error> {
    let hi = policy.expected_statements.values().any(|s| {
        s.visit_consts(
            U::MAX,
            || (),
            |n, pr| Ok(!pr && n.ends_with("CodeNonEmpty")),
        )
        .unwrap_or(false)
    });
    verify_npkg_v3_pre_admit_flags(npkg_v3_auth_is_unauthenticated(auth), hi, true)?;
    let code_bound = verify_npkg_v3_and_replay_code_bound(b, auth, policy)?;
    check_policy_witness(&code_bound.view, policy, Pm::FullIsaAdmit)?;
    Ok(NpkgV3Admitted { code_bound })
}
pub fn verify_npkg_v3_and_admit_integrity_only<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    policy: &P<'_>,
) -> R<NpkgV3IntegrityAdmitted<'a>> {
    verify_npkg_v3_pre_admit_flags(npkg_v3_auth_is_unauthenticated(auth), false, false)?;
    let code_bound = verify_npkg_v3_and_replay_code_bound(b, auth, policy)?;
    check_policy_witness(&code_bound.view, policy, Pm::IntegrityOnlyAdmit)?;
    Ok(NpkgV3IntegrityAdmitted { code_bound })
}
fn seal_slot_with_verified_permit(
    s: WxPageSlot,
    p: &Sp,
    c: &[u8],
    a: Pv,
) -> Result<WxPageSlot, WxHotswapError> {
    wx_seal_rx_after_verify(
        s,
        verify_seal_permit_provenance(p.provenance, a),
        p.matches_staged_bytes(c),
    )
}
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let _ = wx_seal_rx_with_permit(todo!(), &b""[..], &[]);
/// ```
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _ = wx_seal_rx_with_permit(todo!(), c, &[]);
/// ```
pub fn wx_seal_rx_with_permit(
    s: WxPageSlot,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    seal_slot_with_verified_permit(s, permit, staged_code, Pv::Admitted)
}
macro_rules! def_wx_seal {
    ($($f:ident => $p:ident),* $(,)?) => {
        $(pub fn $f(s: WxPageSlot, p: &Sp, c: &[u8]) -> Result<WxPageSlot, WxHotswapError> {
            seal_slot_with_verified_permit(s, p, c, Pv::$p)
        })*
    };
}
def_wx_seal!(
    wx_seal_rx_with_code_bound_permit => CodeBoundOnly,
    wx_seal_rx_with_integrity_permit => IntegrityBindingOnly,
);
/// ```compile_fail,E0308
/// use noble_verify_core::npkg_v3_core::*;
/// let c: &NpkgV3CodeBound<'_> = todo!();
/// let _ = wx_seal_rx_for_admitted(todo!(), c, &[]);
/// ```
pub fn wx_seal_rx_for_admitted(
    s: WxPageSlot,
    admitted: &NpkgV3Admitted<'_>,
    staged_code: &[u8],
) -> Result<WxPageSlot, WxHotswapError> {
    wx_seal_rx_with_permit(
        s,
        &admitted
            .mint_seal_permit()
            .map_err(|_| WxHotswapError::BytesHashMismatch)?,
        staged_code,
    )
}
/// ```compile_fail,E0308
/// use noble_verify_core::{npkg_v3_core::*, ports::*};
/// let m: &mut SimulatedWxMemoryPort = todo!();
/// let _ = stage_and_seal_exec_port_with_permit(m, &b""[..], &[]);
/// ```
pub fn stage_and_seal_exec_port_with_permit<M: ExecMemoryPort>(
    m: &mut M,
    permit: &SealPermit,
    staged_code: &[u8],
) -> Result<SealedExecRegion, ExecMemoryError> {
    let ea = K::Unauthenticated.code();
    let w = verify_npkg_v3_host_staged_seal_plan(
        permit.exec_len,
        &permit.exec_image_blake3,
        staged_code,
    )
    .ek(ea)?;
    let r = m.alloc_rw_pages(w.exec_len())?;
    m.write_code(r, 0, staged_code)?;
    let se = m.seal_rx_and_flush(r)?;
    verify_sealed_rx_len_and_digest(&w, se.byte_len(), &se.code_blake3()).ek(ea)?;
    Ok(se)
}
pub fn verify_npkg_v3_structural_only_unadmitted<'a>(
    b: &'a [u8],
    auth: &A<'_>,
    cp: &BaseEnvCheckpoint,
    limits: KernelCheckLimits,
) -> R<Vw<'a>> {
    verify_npkg_v3_and_replay_nld1(
        b,
        auth,
        &RP {
            base_checkpoint: cp,
            expected_symbol_spec_ids: None,
            expected_statements: None,
            symbol_bindings: None,
            limits,
        },
    )
}
