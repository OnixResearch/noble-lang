#![forbid(unsafe_code)]
//! NSSA-2A: trusted consumer-owned `StoreWorld` linked-ELF PCC binder (`noble-pcc`).
//! Legacy CLI runner and witness/receipt types live in `noble-pcc-legacy::pcc_store_world_cli`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{Blake3Hex, BuiltinCalleeKind};
pub use noble_ssa::nssa_store_world_ir::CodeBodySubrange;
use noble_ssa::nssa_store_world_ir::{
    canonical_sw_program_kind, resolve_and_validate_builtin_callee, validate_code_body_subranges,
    ResolvedStoreWorldCallee, StoreWorldCalleeOrigin, StoreWorldCalleeRecord,
    StoreWorldCalleeStore, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    UnifiedStoreWorldCallee,
};
use noble_ssa::pcc_ssa::PccElfError;

use noble_pcc::pcc_elf::LeanTrustOptions;
use crate::pcc_linked_core::VerifiedOleanBytes;
use crate::release::custody::{LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_TRUST_MODEL};

pub use noble_pcc::pcc_store_world::PCC_STORE_WORLD_RECEIPT_SCHEMA;
pub const PCC_STORE_WORLD_STMT_DOMAIN: &str = "noble-pcc-store-world-stmt/v1";
pub const PCC_SW_CONTRACT_DIGEST_DOMAIN: &str = "noble-sw-callee-contract/v1";
pub const SW_OLEAN_BINDING_SCHEMA: &str = "noble-pcc-sw-olean-binding/v1";
pub const PCC_SW_OLEAN_BINDING_DOMAIN: &str = "noble-sw-olean-binding/v1";
pub const PINNED_STORE_WORLD_SEMANTICS_BLAKE3: &str =
    "7d4e6e4466bd8966890bb418b91b68c75f655f058b105be1ed4f6b86836e136c";
const PCC_SW_MODULE_ID_DOMAIN: &str = "noble-sw-module/v1";
const PCC_SW_CONTRACT_CORE_DOMAIN: &str = "noble-sw-contract-core/v1";
const STORE_WORLD_LEAN_CHUNK_BYTES: usize = 32;
pub use noble_pcc::pcc_store_world::DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS;
pub const STORE_WORLD_LEAN_MODULES: &[&str] = &[
    "NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem", "X86_64Fnv1aSem",
    "X86_64MemEqSem", "X86_64CksumSem", "X86_64RespIndexSem", "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
];

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StoreWorldProgram { WireEchoBe, KvWireTx }

impl StoreWorldProgram {
    pub fn parse_cli(raw: &str) -> Result<Self, PccElfError> {
        match raw.trim() {
            "wire_echo_be" | "wire-echo-be" | "wireEchoBE" => Ok(Self::WireEchoBe),
            "kv_wire_tx" | "kv-wire-tx" | "kvWireTx" => Ok(Self::KvWireTx),
            other => Err(PccElfError::new(
                "E_PCC_STORE_WORLD_UNKNOWN_PROGRAM",
                format!("unknown StoreWorld program `{other}` (expected `wire_echo_be` or `kv_wire_tx`)"),
            )),
        }
    }
    pub const fn canonical_name(self) -> &'static str { match self { Self::WireEchoBe => "wire_echo_be", Self::KvWireTx => "kv_wire_tx" } }
    pub const fn expected_frame_bytes(self) -> usize { match self { Self::WireEchoBe => 96, Self::KvWireTx => 352 } }
    pub const fn expected_static_stack_bound_bytes(self) -> usize { match self { Self::WireEchoBe => 104, Self::KvWireTx => 368 } }
    pub const fn lean_prog_ident(self) -> &'static str { match self { Self::WireEchoBe => "wireEchoBEProg", Self::KvWireTx => "kvWireTxProg" } }
    pub const fn lean_entry_pre_ident(self) -> &'static str { match self { Self::WireEchoBe => "wireEchoBEEntryPre", Self::KvWireTx => "kvWireTxEntryPre" } }
    pub const fn expected_callee_names(self) -> &'static [&'static str] {
        match self { Self::WireEchoBe => &[], Self::KvWireTx => &["fnv1a_hash_u8", "bytes_eq_avx512"] }
    }
    pub const fn expected_call_site_callee_indices(self) -> &'static [usize] {
        match self { Self::WireEchoBe => &[], Self::KvWireTx => &[0, 1] }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedStoreWorldCalleeInfo {
    pub callee_idx: usize, pub name: String,
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub builtin_kind: Option<BuiltinCalleeKind>,
    pub ssa_blake3: String, pub raw_text_blake3: String, pub text_blake3: String,
    pub target_offset: usize, pub byte_len: usize, pub arity: usize, pub static_stack_bytes: usize,
    #[serde(default = "crate::serde_default_vec", skip_serializing_if = "Vec::is_empty")]
    pub isa_required: Vec<String>,
    pub body_subranges: Vec<CodeBodySubrange>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum StoreWorldExtractionMode {
    #[serde(rename = "static_pvh_vaddr")] StaticPvhVaddr,
    #[serde(rename = "symbol")] DynamicSymbol,
}

impl StoreWorldExtractionMode {
    pub const fn as_str(self) -> &'static str { match self { Self::StaticPvhVaddr => "static_pvh_vaddr", Self::DynamicSymbol => "symbol" } }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalStoreWorldCalleeIds {
    lean_module: String, lean_callee_fn: String, lean_contract_theorem: String,
    lean_frame_theorem: String, lean_resource_theorem: String,
}

pub struct DeriveValidateSwCalleeIdsInput<'a> {
    pub contract_core_digest: &'a str, pub linked_text_blake3: &'a str, pub semantics_blake3: &'a str,
    pub record_module: &'a str, pub record_callee_fn: &'a str, pub record_contract_theorem: &'a str,
    pub record_frame_theorem: &'a str, pub record_resource_theorem: &'a str,
}

macro_rules! sw_err { ($code:expr, $($arg:tt)+) => { PccElfError::new($code, format!($($arg)+)) }; }
macro_rules! ensure_sw { ($cond:expr, $code:expr, $($arg:tt)+) => { if !($cond) { return Err(sw_err!($code, $($arg)+)); } }; }

impl CanonicalStoreWorldCalleeIds {
    pub fn from_identity_hashes(contract_core_digest: &str, linked_text_blake3: &str, semantics_blake3: &str) -> Result<Self, PccElfError> {
        let mut buf = Vec::with_capacity(200);
        for (label, h) in [("contract_core_digest", contract_core_digest), ("linked_text_blake3", linked_text_blake3), ("semantics_blake3", semantics_blake3)] {
            ensure_sw!(h.len() == 64 && h.bytes().all(|b| b.is_ascii_hexdigit()), "E_PCC_SW_CALLEE_BINDING_MISMATCH", "invalid {label} `{h}` (expected 64 hex chars)");
            buf.extend_from_slice(h.as_bytes()); buf.push(0);
        }
        let id = blake3_domain(PCC_SW_MODULE_ID_DOMAIN, &buf);
        let lean_module = format!("NoblePccSW_{}", &id[..16]);
        Ok(Self {
            lean_callee_fn: format!("{lean_module}_as_sw_callee"),
            lean_contract_theorem: format!("{lean_module}_lifted_contract"),
            lean_frame_theorem: format!("{lean_module}_lifted_frame_preserving"),
            lean_resource_theorem: format!("{lean_module}_lifted_resource_sound"),
            lean_module,
        })
    }

    pub fn derive_and_validate(input: DeriveValidateSwCalleeIdsInput<'_>) -> Result<Self, PccElfError> {
        let DeriveValidateSwCalleeIdsInput {
            contract_core_digest, linked_text_blake3, semantics_blake3, record_module,
            record_callee_fn, record_contract_theorem, record_frame_theorem, record_resource_theorem,
        } = input;
        let canon = Self::from_identity_hashes(contract_core_digest, linked_text_blake3, semantics_blake3)?;
        ensure_sw!(
            record_module == canon.lean_module && record_callee_fn == canon.lean_callee_fn
                && record_contract_theorem == canon.lean_contract_theorem
                && record_frame_theorem == canon.lean_frame_theorem
                && record_resource_theorem == canon.lean_resource_theorem,
            "E_PCC_SW_CALLEE_BINDING_MISMATCH",
            "StoreWorld callee Lean identifiers disagree with canonical identity `{}` (got module=`{record_module}`, fn=`{record_callee_fn}`, contract=`{record_contract_theorem}`, frame=`{record_frame_theorem}`, resource=`{record_resource_theorem}`)", canon.lean_module
        );
        Ok(canon)
    }

    pub fn lean_module(&self) -> &str { &self.lean_module }
    pub fn lean_callee_fn(&self) -> &str { &self.lean_callee_fn }
    pub fn lean_contract_theorem(&self) -> &str { &self.lean_contract_theorem }
    pub fn lean_frame_theorem(&self) -> &str { &self.lean_frame_theorem }
    pub fn lean_resource_theorem(&self) -> &str { &self.lean_resource_theorem }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedStoreWorldCalleeOlean { canon_ids: CanonicalStoreWorldCalleeIds, olean: VerifiedOleanBytes }

impl AdmittedStoreWorldCalleeOlean {
    pub(crate) fn from_verified(canon_ids: CanonicalStoreWorldCalleeIds, olean: VerifiedOleanBytes) -> Self { Self { canon_ids, olean } }
    pub fn canon_ids(&self) -> &CanonicalStoreWorldCalleeIds { &self.canon_ids }
    pub fn lean_module(&self) -> &str { self.canon_ids.lean_module() }
    pub fn olean(&self) -> &VerifiedOleanBytes { &self.olean }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StoreWorldOleanBinding {
    pub schema: String, pub lean_module: String, pub olean_blake3: String, pub ssa_blake3: String,
    pub text_blake3: String, pub raw_text_blake3: String, pub contract_digest: String,
    pub semantics_closure_blake3: String, pub independent_kernel_verified: bool,
    pub trust_model: String, pub binding_blake3: String,
}

pub struct SwOleanBindingDigestInput<'a> {
    pub olean_blake3: &'a str, pub ssa_blake3: &'a str, pub text_blake3: &'a str,
    pub raw_text_blake3: &'a str, pub contract_digest: &'a str, pub semantics_closure_blake3: &'a str,
    pub lean_module: &'a str, pub independent_kernel_verified: bool, pub trust_model: &'a str,
}

pub fn compute_store_world_callee_contract_digest(rec: &StoreWorldCalleeRecord) -> Result<String, PccElfError> {
    let StoreWorldCalleeRecord {
        origin, program, canonical_name, depth, arity, frame_bytes, static_stack_bytes, isa_required,
        ssa_blake3, stmt_blake3, raw_text_blake3, text_blake3, text_bytes, text_hex, body_subranges,
        entry_pre, independent_kernel_verified, trust_model, export_blake3, semantics_closure_blake3,
        dependency_sw_hashes,
    } = rec;
    let _ = (canonical_name, text_hex);
    let mut buf = Vec::with_capacity(512);
    let push_s = |b: &mut Vec<u8>, s: &str| { b.extend_from_slice(s.as_bytes()); b.push(0); };
    let push_u = |b: &mut Vec<u8>, v: u64| b.extend_from_slice(&v.to_le_bytes());
    push_s(&mut buf, canonical_sw_program_kind(program));
    for v in [*depth, *arity, *frame_bytes, *static_stack_bytes] { push_u(&mut buf, v as u64); }
    for s in [isa_required.as_str(), ssa_blake3.as_str(), stmt_blake3.as_str(), raw_text_blake3.as_str(), text_blake3.as_str()] { push_s(&mut buf, s); }
    push_u(&mut buf, text_bytes.len() as u64);
    push_u(&mut buf, body_subranges.len() as u64);
    for &CodeBodySubrange { start_offset, end_offset } in body_subranges { push_u(&mut buf, start_offset); push_u(&mut buf, end_offset); }
    encode_sw_entry_pre_for_digest(entry_pre, &mut buf);
    buf.push(u8::from(*independent_kernel_verified));
    push_s(&mut buf, trust_model);
    match export_blake3 {
        Some(exp) => { buf.push(1); buf.extend_from_slice(exp.as_bytes()); }
        None => buf.push(0),
    }
    buf.push(0);
    push_s(&mut buf, semantics_closure_blake3);
    push_u(&mut buf, dependency_sw_hashes.len() as u64);
    for h in dependency_sw_hashes { push_s(&mut buf, h); }
    match origin {
        StoreWorldCalleeOrigin::Builtin { name } => return Err(PccElfError::new("E_SW_STORE_BUILTIN_FORBIDDEN", format!("cannot compute contract digest for forbidden Builtin `{name}`"))),
        StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: origin_depth, lean_module, lean_callee_fn, lean_contract_theorem, lean_frame_theorem,
            lean_resource_theorem, olean_dir, olean_blake3, callee_target_offsets, parsed_prog,
        } => {
            let _ = (olean_dir, olean_blake3);
            buf.push(1);
            push_u(&mut buf, *origin_depth as u64);
            for s in [lean_module, lean_callee_fn, lean_contract_theorem, lean_frame_theorem, lean_resource_theorem] { push_s(&mut buf, s); }
            push_u(&mut buf, callee_target_offsets.len() as u64);
            for &(cidx, off) in callee_target_offsets { push_u(&mut buf, cidx as u64); push_u(&mut buf, off as u64); }
            for v in [parsed_prog.arity(), parsed_prog.num_slots(), parsed_prog.ret_slot()] { push_u(&mut buf, v as u64); }
            push_s(&mut buf, parsed_prog.ssa_blake3());
        }
    }
    Ok(blake3_domain(PCC_SW_CONTRACT_DIGEST_DOMAIN, &buf))
}

pub fn compute_sw_olean_binding_blake3(input: SwOleanBindingDigestInput<'_>) -> String {
    let SwOleanBindingDigestInput {
        olean_blake3, ssa_blake3, text_blake3, raw_text_blake3, contract_digest,
        semantics_closure_blake3, lean_module, independent_kernel_verified, trust_model,
    } = input;
    let ind_flag = if independent_kernel_verified { "1" } else { "0" };
    let mut buf = Vec::with_capacity(512);
    for part in [
        SW_OLEAN_BINDING_SCHEMA, olean_blake3, ssa_blake3, text_blake3, raw_text_blake3,
        contract_digest, semantics_closure_blake3, lean_module, ind_flag, trust_model,
    ] { buf.extend_from_slice(part.as_bytes()); buf.push(0); }
    blake3_domain(PCC_SW_OLEAN_BINDING_DOMAIN, &buf)
}

fn read_regular_sw_store_file(path: &Path, label: &str) -> Result<Vec<u8>, PccElfError> {
    let err = |msg: String| PccElfError::new("E_PCC_SW_OLEAN_HASH_MISMATCH", msg);
    let meta = fs::symlink_metadata(path).map_err(|e| err(format!("missing {label} {}: {e}", path.display())))?;
    if meta.file_type().is_symlink() || !meta.is_file() { return Err(err(format!("{label} {} must be a regular non-symlink file", path.display()))); }
    fs::read(path).map_err(|e| err(format!("failed reading {label} {}: {e}", path.display())))
}

pub fn verify_and_read_sw_callee_olean_binding_with_trust(
    rec: &StoreWorldCalleeRecord, expected_semantics_blake3: &str, trust: &LeanTrustOptions,
) -> Result<AdmittedStoreWorldCalleeOlean, PccElfError> {
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        depth: _, lean_module, lean_callee_fn, lean_contract_theorem, lean_frame_theorem,
        lean_resource_theorem, olean_dir, olean_blake3, callee_target_offsets: _, parsed_prog,
    } = &rec.origin else {
        return Err(sw_err!("E_SW_STORE_BUILTIN_FORBIDDEN", "StoreWorld callee `{}` has forbidden non-CertifiedStoreWorld origin", rec.canonical_name));
    };
    ensure_sw!(!rec.body_subranges.is_empty(), "E_PCC_SW_MISSING_BODY_SUBRANGES", "StoreWorld callee `{}` has empty body_subranges", rec.canonical_name);
    validate_code_body_subranges(&rec.body_subranges, rec.text_bytes.len() as u64, &format!("StoreWorld callee `{}`", rec.canonical_name))
        .map_err(|e| PccElfError::new("E_PCC_SW_MISSING_BODY_SUBRANGES", e.message))?;
    StoreWorldCalleeStore::verify_record_integrity(rec)
        .map_err(|e| sw_err!("E_PCC_SW_OLEAN_HASH_MISMATCH", "StoreWorld callee `{}` integrity check failed: {}", rec.canonical_name, e.message))?;
    ensure_sw!(rec.independent_kernel_verified, "E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL", "StoreWorld callee `{}` lacks independent_kernel_verified=true", rec.canonical_name);
    ensure_sw!(trust.allow_unpinned_semantics || trust.allow_unpinned_lean || rec.trust_model == RELEASE_TRUST_MODEL || rec.trust_model == LEGACY_DUAL_KERNEL_TRUST_MODEL, "E_PCC_UNPINNED_CALLEE_STORE_ENTRY", "StoreWorld callee `{}` has non-pinned trust_model `{}`", rec.canonical_name, rec.trust_model);
    ensure_sw!(rec.semantics_closure_blake3 == expected_semantics_blake3, "E_PCC_SW_OLEAN_HASH_MISMATCH", "StoreWorld callee `{}` semantics_closure_blake3 ({}) disagrees with current closure ({expected_semantics_blake3})", rec.canonical_name, rec.semantics_closure_blake3);
    let core_digest = compute_store_world_contract_core_digest(parsed_prog, rec.raw_text_blake3.as_str(), rec.text_blake3.as_str());
    let canon_ids = CanonicalStoreWorldCalleeIds::derive_and_validate(DeriveValidateSwCalleeIdsInput {
        contract_core_digest: &core_digest, linked_text_blake3: rec.text_blake3.as_str(),
        semantics_blake3: expected_semantics_blake3, record_module: lean_module,
        record_callee_fn: lean_callee_fn, record_contract_theorem: lean_contract_theorem,
        record_frame_theorem: lean_frame_theorem, record_resource_theorem: lean_resource_theorem,
    })?;
    let (Some(dir), Some(expected_olean_hash)) = (olean_dir.as_deref(), olean_blake3.as_deref()) else {
        return Err(sw_err!("E_PCC_SW_OLEAN_HASH_MISMATCH", "StoreWorld callee `{}` missing required olean_dir or olean_blake3 pin", rec.canonical_name));
    };
    let olean_bytes = read_regular_sw_store_file(&Path::new(dir).join(format!("{}.olean", canon_ids.lean_module())), "StoreWorld callee olean")?;
    let verified_olean = VerifiedOleanBytes::from_authenticated_bytes(
        olean_bytes, expected_olean_hash, "E_PCC_SW_OLEAN_HASH_MISMATCH",
        &format!("tampered StoreWorld callee olean `{}.olean`", canon_ids.lean_module()),
    )?;
    let binding_path = Path::new(dir).join(format!("{}.olean.binding.json", canon_ids.lean_module()));
    let binding_raw = String::from_utf8(read_regular_sw_store_file(&binding_path, "StoreWorld callee binding sidecar")?)
        .map_err(|e| sw_err!("E_PCC_SW_OLEAN_HASH_MISMATCH", "non-UTF8 StoreWorld callee binding sidecar {}: {e}", binding_path.display()))?;
    let binding: StoreWorldOleanBinding = serde_json::from_str(&binding_raw)
        .map_err(|e| sw_err!("E_PCC_SW_OLEAN_HASH_MISMATCH", "malformed StoreWorld callee binding sidecar {}: {e}", binding_path.display()))?;
    let expected_contract_digest = compute_store_world_callee_contract_digest(rec)?;
    let expected_binding_b3 = compute_sw_olean_binding_blake3(SwOleanBindingDigestInput {
        olean_blake3: verified_olean.blake3(), ssa_blake3: rec.ssa_blake3.as_str(),
        text_blake3: rec.text_blake3.as_str(), raw_text_blake3: rec.raw_text_blake3.as_str(),
        contract_digest: &expected_contract_digest, semantics_closure_blake3: expected_semantics_blake3,
        lean_module: canon_ids.lean_module(), independent_kernel_verified: rec.independent_kernel_verified,
        trust_model: &rec.trust_model,
    });
    let StoreWorldOleanBinding {
        schema, lean_module: b_mod, olean_blake3: b_olean, ssa_blake3: b_ssa, text_blake3: b_text,
        raw_text_blake3: b_raw, contract_digest: b_cd, semantics_closure_blake3: b_sem,
        independent_kernel_verified: b_ind, trust_model: b_tm, binding_blake3: b_b3,
    } = binding;
    ensure_sw!(
        schema == SW_OLEAN_BINDING_SCHEMA && b_mod == canon_ids.lean_module() && b_olean == verified_olean.blake3()
            && b_ssa == rec.ssa_blake3.as_str() && b_text == rec.text_blake3.as_str() && b_raw == rec.raw_text_blake3.as_str()
            && b_cd == expected_contract_digest && b_sem == expected_semantics_blake3 && b_ind
            && b_tm == rec.trust_model && b_b3 == expected_binding_b3,
        "E_PCC_SW_OLEAN_HASH_MISMATCH", "StoreWorld callee `{}` cryptographic binding sidecar mismatch", canon_ids.lean_module()
    );
    Ok(AdmittedStoreWorldCalleeOlean::from_verified(canon_ids, verified_olean))
}

pub fn encode_sw_entry_pre_for_digest(pre: &StoreWorldEntryPre, buf: &mut Vec<u8>) {
    let StoreWorldEntryPre {
        readable_const, writable_const, readable_slices, writable_tables, arg_bounds, has_world_token,
    } = pre;
    let push_u64 = |b: &mut Vec<u8>, v: u64| b.extend_from_slice(&v.to_le_bytes());
    buf.push(u8::from(*has_world_token));
    for pairs in [readable_const, writable_const] {
        push_u64(buf, pairs.len() as u64);
        for &(a, n) in pairs { push_u64(buf, a as u64); push_u64(buf, n); }
    }
    push_u64(buf, readable_slices.len() as u64);
    for &(p, l, m) in readable_slices { push_u64(buf, p as u64); push_u64(buf, l as u64); push_u64(buf, m); }
    push_u64(buf, writable_tables.len() as u64);
    for &noble_ssa::nssa_store_world_ir::WritableTableExtent { ptr_arg, cap_arg, elem_stride, max_cap } in writable_tables {
        push_u64(buf, ptr_arg as u64); push_u64(buf, cap_arg as u64); push_u64(buf, elem_stride); push_u64(buf, max_cap);
    }
    push_u64(buf, arg_bounds.len() as u64);
    for &(a, lo, hi) in arg_bounds { push_u64(buf, a as u64); push_u64(buf, lo); push_u64(buf, hi); }
}

pub fn compute_store_world_contract_core_digest(
    parsed: &StoreWorldSsaProgram, raw_text_blake3: &str, text_blake3: &str,
) -> String {
    let mut buf = Vec::with_capacity(512);
    for v in [parsed.arity(), parsed.frame_bytes(), parsed.static_stack_bound_bytes(), parsed.depth()] {
        buf.extend_from_slice(&(v as u64).to_le_bytes());
    }
    for s in [parsed.derived_isa_required().as_str(), parsed.ssa_blake3(), raw_text_blake3, text_blake3] {
        buf.extend_from_slice(s.as_bytes());
        buf.push(0);
    }
    encode_sw_entry_pre_for_digest(parsed.entry_pre(), &mut buf);
    buf.extend_from_slice(&(parsed.sw_callees().len() as u64).to_le_bytes());
    for c in parsed.sw_callees() {
        buf.extend_from_slice(c.ssa_blake3.as_bytes()); buf.push(0);
        buf.extend_from_slice(c.raw_text_blake3.as_bytes()); buf.push(0);
    }
    blake3_domain(PCC_SW_CONTRACT_CORE_DOMAIN, &buf)
}

pub fn validate_callee_store_pin(
    actual_store_blake3: Option<&str>, expected_pin: Option<&str>,
    require_pinned_store: bool, allow_unpinned_callee_store: bool,
) -> Result<(), PccElfError> {
    if let Some(raw_pin) = expected_pin {
        let pin = raw_pin.trim().to_ascii_lowercase();
        if pin.len() != 64 || !pin.bytes().all(|b| b.is_ascii_hexdigit()) {
            return Err(PccElfError::new("E_PCC_CALLEE_STORE_PIN_MISMATCH", format!("invalid --expected-callee-store-blake3 `{raw_pin}` (expected 64 hex chars)")));
        }
        let Some(actual) = actual_store_blake3 else {
            return Err(PccElfError::new("E_PCC_CALLEE_STORE_PIN_MISMATCH", "--expected-callee-store-blake3 was supplied without --callee-store"));
        };
        if actual != pin {
            return Err(PccElfError::new("E_PCC_CALLEE_STORE_PIN_MISMATCH", format!("callee store index BLAKE3 ({actual}) disagrees with --expected-callee-store-blake3 ({pin})")));
        }
    } else if actual_store_blake3.is_some() && (require_pinned_store || !allow_unpinned_callee_store) {
        return Err(PccElfError::new(
            "E_PCC_CALLEE_STORE_PIN_REQUIRED",
            "--callee-store requires --expected-callee-store-blake3 <HEX> before importing any .olean (pass --allow-unpinned-callee-store only for downgraded unpinned-dev diagnostics)",
        ));
    }
    Ok(())
}

#[derive(Clone, Debug)]
pub struct AuthenticatedSwCalleeBinding {
    pub canon_ids: CanonicalStoreWorldCalleeIds,
    pub record: StoreWorldCalleeRecord,
}

fn format_lean_byte_chunk_slice(chunks: &[&[u8]]) -> String {
    if chunks.is_empty() { return "[]".to_string(); }
    if chunks.len() > 128 {
        let mid = chunks.len() / 2;
        return format!("({} ++\n{})", format_lean_byte_chunk_slice(&chunks[..mid]), format_lean_byte_chunk_slice(&chunks[mid..]));
    }
    let rows: Vec<String> = chunks.iter().map(|c| {
        format!("  [{}]", c.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", "))
    }).collect();
    format!("[\n{}\n]", rows.join(",\n"))
}

pub(crate) fn format_lean_byte_chunks(bytes: &[u8]) -> String {
    if bytes.is_empty() { return "[]".to_string(); }
    let chunks: Vec<&[u8]> = bytes.chunks(STORE_WORLD_LEAN_CHUNK_BYTES).collect();
    format_lean_byte_chunk_slice(&chunks)
}

pub(crate) fn fmt_lean_sw_stmt(stmt: &StoreWorldStmt, out: &mut String, indent: usize) {
    let join_args = |args: &[usize]| args.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
    let pad = || " ".repeat(indent);
    match stmt {
        StoreWorldStmt::Nop => out.push_str(".nop"),
        StoreWorldStmt::SetConst { dst, imm } => out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)")),
        StoreWorldStmt::Copy { dst, src } => out.push_str(&format!(".copy {dst} {src}")),
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor())),
        StoreWorldStmt::Load { rc, width, dst, base, idx } => out.push_str(&format!(".load {} {} {dst} {base} {idx}", rc.lean_ctor(), width.lean_ctor())),
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => out.push_str(&format!(".loadBE {} {} {dst} {base} {idx}", rc.lean_ctor(), width.lean_ctor())),
        StoreWorldStmt::Store { rc, width, base, idx, val } => out.push_str(&format!(".store {} {} {base} {idx} {val}", rc.lean_ctor(), width.lean_ctor())),
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => out.push_str(&format!(".storeBE {} {} {base} {idx} {val}", rc.lean_ctor(), width.lean_ctor())),
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => out.push_str(&format!(".call {dst} {callee_idx} \"{callee_hash}\" [{}]", join_args(args))),
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => out.push_str(&format!(".callSW {dst} {callee_idx} \"{callee_hash}\" [{}]", join_args(args))),
        StoreWorldStmt::IfNz { cond, then_body, else_body } => {
            let p = pad();
            out.push_str(&format!(".ifNz {cond}\n{p}(")); fmt_lean_sw_stmt(then_body, out, indent.saturating_add(2));
            out.push_str(&format!(")\n{p}(")); fmt_lean_sw_stmt(else_body, out, indent.saturating_add(2)); out.push(')');
        }
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{}(", pad()));
            fmt_lean_sw_stmt(body, out, indent.saturating_add(2)); out.push(')');
        }
        StoreWorldStmt::BreakIf { cond_slot } => out.push_str(&format!(".breakIf {cond_slot}")),
        StoreWorldStmt::Pair(a, b) => {
            let p = pad();
            out.push_str(&format!(".pair\n{p}(")); fmt_lean_sw_stmt(a, out, indent.saturating_add(2));
            out.push_str(&format!(")\n{p}(")); fmt_lean_sw_stmt(b, out, indent.saturating_add(2)); out.push(')');
        }
    }
}

pub(crate) fn fmt_lean_sw_entry_pre(pre: &StoreWorldEntryPre, out: &mut String) -> Result<(), PccElfError> {
    let StoreWorldEntryPre { readable_const, writable_const, readable_slices, writable_tables, arg_bounds, has_world_token } = pre;
    let join_pairs = |xs: &[(usize, u64)]| xs.iter().map(|(a, n)| format!("({a}, {n})")).collect::<Vec<_>>().join(", ");
    let slices = readable_slices.iter().map(|(p, l, m)| format!("({p}, {l}, {m})")).collect::<Vec<_>>().join(", ");
    let mut tables = Vec::with_capacity(writable_tables.len());
    for t in writable_tables {
        let shift = t.stride_shift().map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_INVALID_PRE", e.message))?;
        tables.push(format!("{{ baseArgIdx := {}, maskArgIdx := {}, strideShift := {shift}, maxMask := {} }}", t.ptr_arg, t.cap_arg, t.max_cap));
    }
    let bounds = arg_bounds.iter().map(|(a, lo, hi)| format!("({a}, {lo}, {hi})")).collect::<Vec<_>>().join(", ");
    out.push_str(&format!(
        "  readableConst := [{}]\n  writableConst := [{}]\n  readableSlices := [{slices}]\n  writableTables := [{}]\n  argBounds := [{bounds}]\n  hasWorldToken := {}\n",
        join_pairs(readable_const), join_pairs(writable_const), tables.join(", "),
        if *has_world_token { "true" } else { "false" }
    ));
    Ok(())
}

pub(crate) fn emit_lean_list_mem_proof(
    out: &mut String, binder: &str, hyp: &str, simp_items: &str,
    proofs: &[String], indent: &str, trailing_blank: bool,
) {
    if proofs.is_empty() {
        out.push_str(&format!("{indent}intro {binder} {hyp}\n{indent}cases {hyp}\n"));
    } else if proofs.len() == 1 {
        out.push_str(&format!(
            "{indent}intro {binder} {hyp}\n{indent}simp only [{simp_items}, List.mem_cons, List.not_mem_nil, or_false] at {hyp}\n{indent}subst {hyp}\n{indent}exact {}\n",
            proofs[0]
        ));
    } else {
        let disj = vec!["rfl"; proofs.len()].join(" | ");
        out.push_str(&format!(
            "{indent}intro {binder} {hyp}\n{indent}simp only [{simp_items}, List.mem_cons, List.not_mem_nil, or_false] at {hyp}\n{indent}rcases {hyp} with {disj}\n"
        ));
        for p in proofs { out.push_str(&format!("{indent}· exact {p}\n")); }
    }
    if trailing_blank { out.push('\n'); }
}

pub(crate) fn emit_sw_pre_map_sound_body(out: &mut String, pre_map_ident: &str, proofs: &[(usize, String)]) {
    if proofs.is_empty() {
        out.push_str("  exact SWPreMapSound.nil _\n\n");
    } else {
        out.push_str(&format!("  unfold {pre_map_ident}\n"));
        for (cidx, pre_prf) in proofs {
            out.push_str(&format!("  refine SWPreMapSound.cons (idx := {cidx}) (hget := rfl) (hpre := {pre_prf}) ?_\n"));
        }
        out.push_str("  exact SWPreMapSound.nil _\n\n");
    }
}

pub(crate) fn emit_builtin_linked_callee_entry(
    out: &mut String, kind: BuiltinCalleeKind, off: usize, raw_hex: &Blake3Hex, comma: &str, err_ctx: &str,
) -> Result<(String, String), PccElfError> {
    let (contract, bytes, exec, peak, sound, frame, res) = match kind {
        BuiltinCalleeKind::Fnv1aHashU8 => (
            format!("fnv1aHashU8Contract (fnHash := \"{raw_hex}\")"), "X86_64Fnv1aSem.fnv1aHashU8Bytes",
            "execFnv1aCallee", "execFnv1aPeakStack",
            format!("fnv1a_hash_u8_callee_sound (fnHash := \"{raw_hex}\")"),
            format!("fnv1a_frame_preserving \"{raw_hex}\""), format!("fnv1a_hash_u8_resource_sound \"{raw_hex}\""),
        ),
        BuiltinCalleeKind::BytesEqAvx512 => (
            format!("bytesEqAvx512Contract (fnHash := \"{raw_hex}\")"), "X86_64MemEqSem.bytesEqAvx512Bytes",
            "execBytesEqCalleeWithVec ymmInit zmmHiInit kInit", "execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit",
            format!("bytes_eq_avx512_callee_sound_any_vec \"{raw_hex}\" ymmInit zmmHiInit kInit"),
            format!("bytesEq_frame_preserving \"{raw_hex}\""), format!("bytes_eq_avx512_resource_sound_any_vec \"{raw_hex}\" ymmInit zmmHiInit kInit"),
        ),
        BuiltinCalleeKind::Rfc1071CksumU8 => (
            format!("rfc1071CksumU8Contract (fnHash := \"{raw_hex}\")"), "X86_64CksumSem.rfc1071CksumBytes",
            "execCksumCallee", "execCksumPeakStack",
            format!("rfc1071_cksum_u8_callee_sound (fnHash := \"{raw_hex}\")"),
            format!("rfc1071_frame_preserving \"{raw_hex}\""), format!("rfc1071_cksum_u8_resource_sound \"{raw_hex}\""),
        ),
        BuiltinCalleeKind::RespIndexLfAvx512 | BuiltinCalleeKind::K1BaseScalar
        | BuiltinCalleeKind::K1FastBitmask | BuiltinCalleeKind::K1Avx2Lut => {
            return Err(PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", format!("unsupported StoreWorld builtin callee kind `{kind:?}`{err_ctx}")));
        }
    };
    out.push_str(&format!(
        "  {{ targetOff := {off},\n    contract := {contract},\n    calleeBytes := {bytes},\n    execFn := {exec},\n    peakStackFn := {peak},\n    sound := {sound} }}{comma}\n"
    ));
    Ok((frame, res))
}

pub(crate) fn resolve_sw_grandchild<'a>(
    parent_rec: &StoreWorldCalleeRecord, gc: &ResolvedStoreWorldCallee,
    offset_map: &BTreeMap<usize, usize>, sw_store: Option<&'a StoreWorldCalleeStore>,
) -> Result<(&'a StoreWorldCalleeRecord, usize, CanonicalStoreWorldCalleeIds), PccElfError> {
    let store = sw_store.ok_or_else(|| PccElfError::new("E_PCC_SW_CALLEE_BINDING_MISMATCH", format!("transitive StoreWorld callee `{}` requires --callee-store for binding", gc.canonical_name)))?;
    let gc_rec = store.find_by_ssa_and_raw_hash(gc.ssa_blake3.as_str(), gc.raw_text_blake3.as_str())
        .ok_or_else(|| PccElfError::new("E_PCC_SW_CALLEE_BINDING_MISMATCH", format!("transitive StoreWorld callee `{}` missing from --callee-store", gc.canonical_name)))?;
    let gc_target_off = offset_map.get(&gc.callee_idx).copied()
        .ok_or_else(|| PccElfError::new("E_PCC_SW_CALLEE_BINDING_MISMATCH", format!("StoreWorld callee `{}` missing callee_target_offsets for grandchild idx {}", parent_rec.canonical_name, gc.callee_idx)))?;
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        depth: _, lean_module, lean_callee_fn, lean_contract_theorem, lean_frame_theorem,
        lean_resource_theorem, olean_dir: _, olean_blake3: _, callee_target_offsets: _, parsed_prog: gc_prog,
    } = &gc_rec.origin else {
        return Err(PccElfError::new("E_SW_STORE_BUILTIN_FORBIDDEN", format!("grandchild `{}` has forbidden Builtin origin", gc.canonical_name)));
    };
    let gc_core = compute_store_world_contract_core_digest(gc_prog, gc_rec.raw_text_blake3.as_str(), gc_rec.text_blake3.as_str());
    let gc_ids = CanonicalStoreWorldCalleeIds::derive_and_validate(DeriveValidateSwCalleeIdsInput {
        contract_core_digest: &gc_core, linked_text_blake3: gc_rec.text_blake3.as_str(),
        semantics_blake3: &gc_rec.semantics_closure_blake3, record_module: lean_module,
        record_callee_fn: lean_callee_fn, record_contract_theorem: lean_contract_theorem,
        record_frame_theorem: lean_frame_theorem, record_resource_theorem: lean_resource_theorem,
    })?;
    Ok((gc_rec, gc_target_off, gc_ids))
}

pub(crate) fn emit_sw_child_prog_pre_bytes(
    out: &mut String, comment: &str, prefix: &str, tag: &str,
    parsed_prog: &StoreWorldSsaProgram, text_bytes: &[u8], has_child_sw: bool,
) -> Result<(), PccElfError> {
    out.push_str(comment);
    out.push_str(&format!(
        "def {prefix}ChildProg_{tag} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
        parsed_prog.num_slots(), parsed_prog.frame_bytes(), parsed_prog.ret_slot()
    ));
    fmt_lean_sw_stmt(parsed_prog.body(), out, 6);
    out.push_str(&format!("\n\ndef {prefix}ChildEntryPre_{tag} : StoreWorldEntryPre where\n"));
    fmt_lean_sw_entry_pre(parsed_prog.entry_pre(), out)?;
    out.push_str(&format!("\ndef {prefix}ChildBytesChunks_{tag} : List (List UInt8) :=\n"));
    out.push_str(&format_lean_byte_chunks(text_bytes));
    let child_nc = if has_child_sw { "noncomputable " } else { "" };
    out.push_str(&format!(
        "\n\n{child_nc}def {prefix}ChildLinkedCallees_{tag}\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  List LinkedCallee := [\n"
    ));
    Ok(())
}

pub(crate) fn emit_sw_child_res_and_binding(
    out: &mut String, labels: (&str, &str, &str), target_offset: usize,
    canon_ids: &CanonicalStoreWorldCalleeIds, rec: &StoreWorldCalleeRecord, child_res_proofs: &[String],
) {
    let (prefix, binding_thm, tag) = labels;
    out.push_str(&format!(
        "theorem {prefix}ChildCalleesResSound_{tag}\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  ∀ lc ∈ {prefix}ChildLinkedCallees_{tag} ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n"
    ));
    emit_lean_list_mem_proof(out, "lc", "hlc", &format!("{prefix}ChildLinkedCallees_{tag}"), child_res_proofs, "  ", true);
    out.push_str(&format!(
        "theorem {binding_thm}\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  let swc := {} {target_offset} ymmInit zmmHiInit kInit\n  let childCallees := {prefix}ChildLinkedCallees_{tag} ymmInit zmmHiInit kInit\n  let childLinkTable := childCallees.map LinkedCallee.toLinkEntry\n  let childStackLim := swStaticStackBound {prefix}ChildProg_{tag} childLinkTable\n  swc.swEntryPre = {prefix}ChildEntryPre_{tag} ∧\n  swc.linked.targetOff = {target_offset} ∧\n  swc.linked.calleeBytes = {prefix}ChildBytesChunks_{tag}.flatten ∧\n  swc.linked.contract = storeWorldToCalleeContract \"{}\" {} {prefix}ChildProg_{tag} childLinkTable {prefix}ChildEntryPre_{tag} rfl ∧\n  swc.linked.execFn = execSWLinkedCalleeInclusiveFn childCallees ({prefix}ChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim ∧\n  swc.linked.peakStackFn = peakStackSWLinkedCalleeInclusiveFn childCallees ({prefix}ChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim :=\n  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩\n\n",
        canon_ids.lean_callee_fn(), rec.raw_text_blake3, rec.arity,
    ));
}

fn fmt_sw_post_tail(spec_ret: &str, spec_mem: &str, max_stack: &str) -> String {
    format!(
        "      post.halted = true ∧\n      post.rax = {spec_ret} ∧\n      (∀ addr : BitVec 64, post.mem addr = {spec_mem}) ∧\n      memFramePreserved init.mem0 post.mem writable ∧\n      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n      post.maxStackUsed ≤ {max_stack}"
    )
}

fn fmt_sw_universal_contract_body(
    contract: &str, bytes_expr: &str, callees_expr: &str, prog_expr: &str, link_table_expr: &str,
) -> String {
    let tail = fmt_sw_post_tail(
        &format!("{contract}.specRet init.rdi init.rsi init.rdx init.rcx init.mem0"),
        &format!("{contract}.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr"),
        &format!("{contract}.calleeStackBytes"),
    );
    format!(
        "  (∀ (init : MemAbiInitState) (writable : List MemRange) (stackMem0 : Mem),\n    init.rsp0.toNat % 16 = 8 →\n    StackMemDisjoint init.rsp0 {contract}.calleeStackBytes init.readable writable →\n    {contract}.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →\n    ∀ (havoc : Nat → CallerSavedHavoc),\n    ∃ (steps totalSteps : Nat) (post : CallLinkState),\n      ExecStoreWorldLinkedWithRes {bytes_expr} {callees_expr} havoc steps totalSteps\n        (initCallLinkState init writable {contract}.calleeStackBytes stackMem0) post ∧\n      steps ≤ swStepBound {prog_expr} {link_table_expr} init ∧\n      totalSteps ≤ {contract}.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧\n{tail})"
    )
}

fn emit_sw_top_sound_theorem(
    out: &mut String, prog_ident: &str, entry_pre_ident: &str, static_stack: usize,
    hsafe_discharge: &str, inclusive: bool,
) {
    let (name, quant, exec, steps, val_thm, extra) = if inclusive {
        (
            "sw_inclusive_resource_sound",
            "∃ (steps totalSteps : Nat) (post : CallLinkState),",
            "ExecStoreWorldLinkedWithRes swLinkedImageChunks.flatten (swLinkedCallees ymmInit zmmHiInit kInit) havoc steps totalSteps",
            format!("steps ≤ swStepBound {prog_ident} linkTable init ∧\n      totalSteps ≤ swInclusiveStepBound {prog_ident} linkTable init ∧"),
            "validateStoreWorldLinked_inclusive_sound",
            " (sw_callees_resource_sound ymmInit zmmHiInit kInit)",
        )
    } else {
        (
            "sw_store_world_pcc_sound",
            "∃ (steps : Nat) (post : CallLinkState),",
            "ExecStoreWorldLinked swLinkedImageChunks.flatten (swLinkedCallees ymmInit zmmHiInit kInit) havoc steps",
            format!("steps ≤ swStepBound {prog_ident} linkTable init ∧"),
            "validateStoreWorldLinked_sound",
            "",
        )
    };
    let tail = fmt_sw_post_tail("spec.1", "spec.2 addr", &static_stack.to_string());
    out.push_str(&format!(
        "theorem {name}\n  (ymmInit : YmmReg → Ymm)\n  (zmmHiInit : YmmReg → BitVec 256)\n  (kInit : KReg → BitVec 64)\n  (init : MemAbiInitState)\n  (writable : List MemRange)\n  (stackLimit : Nat)\n  (stackMem0 : Mem)\n  (halign : init.rsp0.toNat % 16 = 8)\n  (hstack : {static_stack} ≤ stackLimit)\n  (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n  (hpre : SWEntryPreSat {entry_pre_ident} init writable) :\n  let linkTable := (swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n  let spec := evalStoreWorldProg {prog_ident} linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n  ∀ (havoc : Nat → CallerSavedHavoc),\n    {quant}\n      {exec}\n        (initCallLinkState init writable stackLimit stackMem0) post ∧\n      {steps}\n{tail} := by\n  have hstack' : swStaticStackBound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n    rw [sw_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n  have hsafe := {hsafe_discharge}\n  have hres := {val_thm} {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) swCallerChunks swLinkedImageChunks\n    (sw_validate_linked ymmInit zmmHiInit kInit) (sw_callees_frame_preserving ymmInit zmmHiInit kInit){extra} init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n  dsimp only at hres\n  rw [sw_static_stack_bound ymmInit zmmHiInit kInit] at hres\n  exact hres\n\n"
    ));
}

struct EmitSwCalleeBindingInput<'a> {
    tag: &'a str,
    target_offset: usize,
    canon_ids: &'a CanonicalStoreWorldCalleeIds,
    rec: &'a StoreWorldCalleeRecord,
    sw_store: Option<&'a StoreWorldCalleeStore>,
}

fn emit_consumer_owned_sw_callee_binding(
    input: EmitSwCalleeBindingInput<'_>, out: &mut String,
    imported_sw_mods: &mut BTreeSet<String>, binding_theorems: &mut Vec<String>,
) -> Result<(), PccElfError> {
    let EmitSwCalleeBindingInput { tag, target_offset, canon_ids, rec, sw_store } = input;
    let StoreWorldCalleeOrigin::CertifiedStoreWorld {
        depth: _, lean_module: _, lean_callee_fn: _, lean_contract_theorem: _, lean_frame_theorem: _,
        lean_resource_theorem: _, olean_dir: _, olean_blake3: _, callee_target_offsets, parsed_prog,
    } = &rec.origin else {
        return Err(PccElfError::new("E_SW_STORE_BUILTIN_FORBIDDEN", format!("cannot bind non-CertifiedStoreWorld callee `{}`", rec.canonical_name)));
    };
    let unified = parsed_prog.unified_link_callees();
    let offset_map: BTreeMap<usize, usize> = callee_target_offsets.iter().copied().collect();
    let mut child_sw_vec = Vec::with_capacity(unified.len());
    for u in &unified {
        if let UnifiedStoreWorldCallee::StoreWorld(gc) = u {
            let (gc_rec, gc_target_off, gc_ids) = resolve_sw_grandchild(rec, gc, &offset_map, sw_store)?;
            imported_sw_mods.insert(gc_ids.lean_module().to_string());
            let gc_tag = format!("{tag}_{}", gc.callee_idx);
            emit_consumer_owned_sw_callee_binding(
                EmitSwCalleeBindingInput { tag: &gc_tag, target_offset: gc_target_off, canon_ids: &gc_ids, rec: gc_rec, sw_store },
                out, imported_sw_mods, binding_theorems,
            )?;
            child_sw_vec.push((gc.callee_idx, (gc_ids.lean_callee_fn().to_string(), gc_target_off, gc_ids.lean_resource_theorem().to_string())));
        }
    }
    let child_sw_entries: BTreeMap<usize, (String, usize, String)> = child_sw_vec.into_iter().collect();
    emit_sw_child_prog_pre_bytes(
        out, &format!("-- Consumer-owned child binding for `{}` (R8 P0 hostile-store closure)\n", canon_ids.lean_module()),
        "sw", tag, parsed_prog, &rec.text_bytes, !child_sw_entries.is_empty(),
    )?;
    let mut child_res_proofs = Vec::with_capacity(unified.len());
    for (i, u) in unified.iter().enumerate() {
        let comma = if i.saturating_add(1) < unified.len() { "," } else { "" };
        match u {
            UnifiedStoreWorldCallee::StoreWorld(gc) => {
                let (fn_ident, off, res_thm) = &child_sw_entries[&gc.callee_idx];
                out.push_str(&format!("  ({fn_ident} {off} ymmInit zmmHiInit kInit).linked{comma}\n"));
                child_res_proofs.push(format!("{res_thm} {off} ymmInit zmmHiInit kInit"));
            }
            UnifiedStoreWorldCallee::Builtin(b) => {
                let off = offset_map.get(&b.callee_idx).copied().ok_or_else(|| {
                    PccElfError::new("E_PCC_SW_CALLEE_BINDING_MISMATCH", format!("StoreWorld callee `{}` missing callee_target_offsets for builtin `{}` (idx {})", rec.canonical_name, b.canonical_name, b.callee_idx))
                })?;
                let (kind, canon_rec) = resolve_and_validate_builtin_callee(b)
                    .map_err(|e| PccElfError::new("E_SW_BUILTIN_METADATA_MISMATCH", e.message))?;
                let raw_hex = Blake3Hex::parse(&canon_rec.raw_text_blake3)
                    .map_err(|e| PccElfError::new("E_SW_BUILTIN_METADATA_MISMATCH", e.message))?;
                let (_, res_prf) = emit_builtin_linked_callee_entry(out, kind, off, &raw_hex, comma, " inside StoreWorld child")?;
                child_res_proofs.push(res_prf);
            }
        }
    }
    out.push_str("]\n\n");
    let binding_thm = format!("sw_callee_binding_{tag}");
    emit_sw_child_res_and_binding(out, ("sw", &binding_thm, tag), target_offset, canon_ids, rec, &child_res_proofs);
    binding_theorems.push(binding_thm);

    let universal_res_thm = format!("sw_callee_universal_res_{tag}");
    let body = fmt_sw_universal_contract_body("childContract", &format!("swChildBytesChunks_{tag}.flatten"), "childCallees", &format!("swChildProg_{tag}"), "childLinkTable");
    out.push_str(&format!(
        "theorem {universal_res_thm}\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  let childCallees := swChildLinkedCallees_{tag} ymmInit zmmHiInit kInit\n  let childLinkTable := childCallees.map LinkedCallee.toLinkEntry\n  let childContract := storeWorldToCalleeContract \"{}\" {} swChildProg_{tag} childLinkTable swChildEntryPre_{tag} rfl\n  let childStackLim := swStaticStackBound swChildProg_{tag} childLinkTable\n  let childExec := execSWLinkedCalleeInclusiveFn childCallees (swChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim\n  let childPeak := peakStackSWLinkedCalleeInclusiveFn childCallees (swChildCalleesResSound_{tag} ymmInit zmmHiInit kInit) childStackLim\n  CalleeResourceSound childExec childPeak swChildBytesChunks_{tag}.flatten childContract ∧\n{body} := by\n  have hb := sw_callee_binding_{tag} ymmInit zmmHiInit kInit\n  have hraw := {} {target_offset} ymmInit zmmHiInit kInit\n  have hprog : {}.swParsedProg = swChildProg_{tag} := rfl\n  have hcal : {}.swLinkedCallees ymmInit zmmHiInit kInit = swChildLinkedCallees_{tag} ymmInit zmmHiInit kInit := rfl\n  dsimp only at hb hraw ⊢\n  rw [hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2, hprog, hcal] at hraw\n  exact hraw\n\n",
        rec.raw_text_blake3, rec.arity, canon_ids.lean_contract_theorem(), canon_ids.lean_module(), canon_ids.lean_module(),
    ));
    binding_theorems.push(universal_res_thm);
    Ok(())
}

struct RenderStoreWorldLeanInnerParams<'a> {
    parsed_defs: Option<&'a StoreWorldSsaProgram>,
    prog_ident: &'a str,
    entry_pre_ident: &'a str,
    static_stack: usize,
    caller_bytes: &'a [u8],
    linked_image_bytes: &'a [u8],
    callees: &'a [VerifiedStoreWorldCalleeInfo],
    sw_callee_bindings: &'a BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&'a StoreWorldCalleeStore>,
    export_lifted: Option<(&'a CanonicalStoreWorldCalleeIds, &'a Blake3Hex, usize)>,
}

fn render_store_world_pcc_lean_module_inner(params: RenderStoreWorldLeanInnerParams<'_>) -> Result<(String, Vec<String>), PccElfError> {
    let RenderStoreWorldLeanInnerParams {
        parsed_defs, prog_ident, entry_pre_ident, static_stack, caller_bytes, linked_image_bytes,
        callees, sw_callee_bindings, sw_store, export_lifted,
    } = params;
    let mut imported_sw_mods: BTreeSet<String> = sw_callee_bindings.values().map(|b| b.canon_ids.lean_module().to_string()).collect();
    let mut child_bindings_src = String::new();
    let mut binding_theorems = Vec::new();
    for (idx, c) in callees.iter().enumerate() {
        if let Some(binding) = sw_callee_bindings.get(&idx) {
            let tag = idx.to_string();
            emit_consumer_owned_sw_callee_binding(
                EmitSwCalleeBindingInput { tag: &tag, target_offset: c.target_offset, canon_ids: &binding.canon_ids, rec: &binding.record, sw_store },
                &mut child_bindings_src, &mut imported_sw_mods, &mut binding_theorems,
            )?;
        }
    }

    let mut out = String::with_capacity((((linked_image_bytes.len()).saturating_mul(6)).saturating_add(child_bindings_src.len())).saturating_add(4096));
    out.push_str("/- Consumer-owned hash-pinned Noble PCC verification module (`verify-store-world-pcc`). -/\nimport X86_64StoreWorldSem\n");
    for mod_name in &imported_sw_mods { out.push_str(&format!("import {mod_name}\n")); }
    out.push_str("\nopen NobleMemSem\nopen X86_64MemSem\nopen X86_64Avx2Sem\nopen X86_64CallLinkSem\nopen X86_64StoreWorldSem\n\nset_option maxRecDepth 65536\nset_option maxHeartbeats 16000000\n\n");

    let internal_ns = export_lifted.map(|(ids, _, _)| ids.lean_module());
    if let Some(ns) = internal_ns { out.push_str(&format!("namespace {ns}\n\n")); }
    out.push_str(&child_bindings_src);

    if let Some(parsed) = parsed_defs {
        out.push_str(&format!(
            "def {prog_ident} : StoreWorldProg where\n  numSlots := {}\n  frameBytes := {}\n  retSlot := {}\n  body :=\n    ",
            parsed.num_slots(), parsed.frame_bytes(), parsed.ret_slot()
        ));
        fmt_lean_sw_stmt(parsed.body(), &mut out, 6);
        out.push_str(&format!("\n\ndef {entry_pre_ident} : StoreWorldEntryPre where\n"));
        fmt_lean_sw_entry_pre(parsed.entry_pre(), &mut out)?;
        out.push('\n');
    }

    out.push_str(&format!(
        "def swCallerChunks : List (List UInt8) :=\n{}\n\ndef swLinkedImageChunks : List (List UInt8) :=\n{}\n\n",
        format_lean_byte_chunks(caller_bytes), format_lean_byte_chunks(linked_image_bytes),
    ));

    let nc_prefix = if sw_callee_bindings.is_empty() { "" } else { "noncomputable " };
    out.push_str(&format!(
        "{nc_prefix}def swLinkedCallees\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  List LinkedCallee := [\n"
    ));
    let (mut frame_proofs, mut resource_proofs) = (Vec::with_capacity(callees.len()), Vec::with_capacity(callees.len()));
    let (mut sw_pre_map_entries, mut sw_pre_sound_proofs) = (Vec::new(), Vec::new());
    for (idx, c) in callees.iter().enumerate() {
        let comma = if idx.saturating_add(1) < callees.len() { "," } else { "" };
        if let Some(binding) = sw_callee_bindings.get(&idx) {
            let canon = &binding.canon_ids;
            let swc_expr = format!("({} {} ymmInit zmmHiInit kInit)", canon.lean_callee_fn(), c.target_offset);
            let swc_zero = format!("({} {} (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64))", canon.lean_callee_fn(), c.target_offset);
            out.push_str(&format!("  {swc_expr}.linked{comma}\n"));
            frame_proofs.push(format!("{} {} ymmInit zmmHiInit kInit", canon.lean_frame_theorem(), c.target_offset));
            resource_proofs.push(format!("{} {} ymmInit zmmHiInit kInit", canon.lean_resource_theorem(), c.target_offset));
            sw_pre_map_entries.push((idx, format!("{swc_zero}.swEntryPre")));
            sw_pre_sound_proofs.push((idx, format!("{swc_expr}.pre_sound")));
            continue;
        }
        let raw_hex = Blake3Hex::parse(&c.raw_text_blake3)
            .map_err(|e| PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", e.message))?;
        let Some(kind) = c.builtin_kind else {
            return Err(PccElfError::new("E_PCC_STORE_WORLD_CALLEE_HASH_MISMATCH", format!("StoreWorld callee `{}` missing typed BuiltinCalleeKind", c.name)));
        };
        let (fp, rp) = emit_builtin_linked_callee_entry(&mut out, kind, c.target_offset, &raw_hex, comma, "")?;
        frame_proofs.push(fp);
        resource_proofs.push(rp);
    }
    out.push_str("]\n\n");

    let use_sw_pre_map = !sw_pre_map_entries.is_empty() || export_lifted.is_some();
    if use_sw_pre_map {
        out.push_str(&format!("{nc_prefix}def swPreMap : List (Nat × StoreWorldEntryPre) := [\n"));
        for (i, (cidx, pre_expr)) in sw_pre_map_entries.iter().enumerate() {
            let comma = if i.saturating_add(1) < sw_pre_map_entries.len() { "," } else { "" };
            out.push_str(&format!("  ({cidx}, {pre_expr}){comma}\n"));
        }
        out.push_str("]\n\ntheorem sw_pre_map_sound\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  SWPreMapSound ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) swPreMap := by\n");
        emit_sw_pre_map_sound_body(&mut out, "swPreMap", &sw_pre_sound_proofs);
    }

    let check_safe_call = if use_sw_pre_map {
        format!("checkStoreWorldSafeWithCallees {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} swPreMap = true")
    } else {
        format!("checkStoreWorldSafe {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} = true")
    };
    out.push_str(&format!(
        "theorem sw_link_table_eq\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  (swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry =\n  (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)).map LinkedCallee.toLinkEntry := rfl\n\n\
         theorem sw_callees_stream_eq\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n  (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n  validateCalleesStream (swLinkedCallees ymmInit zmmHiInit kInit) cur rest pc =\n  validateCalleesStream (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) cur rest pc := rfl\n\n\
         theorem sw_validate_linked_closed :\n  validateStoreWorldLinked {prog_ident} (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) swCallerChunks swLinkedImageChunks = true := rfl\n\n\
         private theorem sw_validate_congr\n  (prog : StoreWorldProg) (c1 c2 : List LinkedCallee)\n  (callerChunks linkedImageChunks : List (List UInt8))\n  (hmap : c1.map LinkedCallee.toLinkEntry = c2.map LinkedCallee.toLinkEntry)\n  (hstream : ∀ cur rest pc, validateCalleesStream c1 cur rest pc = validateCalleesStream c2 cur rest pc) :\n  validateStoreWorldLinked prog c1 callerChunks linkedImageChunks =\n  validateStoreWorldLinked prog c2 callerChunks linkedImageChunks := by\n  unfold validateStoreWorldLinked\n  dsimp only\n  rw [hmap]\n  cases validateStoreWorldProg prog (c2.map LinkedCallee.toLinkEntry) callerChunks with\n  | false => rfl\n  | true =>\n    cases validateStoreWorldCallerPrefix prog (c2.map LinkedCallee.toLinkEntry) linkedImageChunks with\n    | err => rfl\n    | ok cur3 rest3 pc3 => exact hstream cur3 rest3 pc3\n\n\
         theorem sw_validate_linked\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  validateStoreWorldLinked {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) swCallerChunks swLinkedImageChunks = true :=\n  (sw_validate_congr {prog_ident} (swLinkedCallees ymmInit zmmHiInit kInit) (swLinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) swCallerChunks swLinkedImageChunks (sw_link_table_eq ymmInit zmmHiInit kInit) (sw_callees_stream_eq ymmInit zmmHiInit kInit)).trans sw_validate_linked_closed\n\n\
         theorem sw_check_safe\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  {check_safe_call} := by\n  rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n  rfl\n\n\
         theorem sw_static_stack_bound\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  swStaticStackBound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) = {static_stack} := by\n  rw [sw_link_table_eq ymmInit zmmHiInit kInit]\n  rfl\n\n\
         theorem sw_callees_frame_preserving\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  ∀ lc ∈ swLinkedCallees ymmInit zmmHiInit kInit, CalleeFramePreserving lc.contract := by\n"
    ));
    emit_lean_list_mem_proof(&mut out, "lc", "hlc", "swLinkedCallees", &frame_proofs, "  ", true);

    let hsafe_discharge = if use_sw_pre_map {
        format!("checkStoreWorldSafeWithCallees_sound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident} swPreMap\n    (sw_check_safe ymmInit zmmHiInit kInit) (sw_pre_map_sound ymmInit zmmHiInit kInit) init writable hpre")
    } else {
        format!("checkStoreWorldSafe_sound {prog_ident} ((swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {entry_pre_ident}\n    (sw_check_safe ymmInit zmmHiInit kInit) init writable hpre")
    };
    emit_sw_top_sound_theorem(&mut out, prog_ident, entry_pre_ident, static_stack, &hsafe_discharge, false);

    out.push_str("theorem sw_callees_resource_sound\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  ∀ lc ∈ swLinkedCallees ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n");
    emit_lean_list_mem_proof(&mut out, "lc", "hlc", "swLinkedCallees", &resource_proofs, "  ", true);
    emit_sw_top_sound_theorem(&mut out, prog_ident, entry_pre_ident, static_stack, &hsafe_discharge, true);

    out.push_str(&format!(
        "theorem sw_entry_pre_nonvacuous :\n  ∃ (init : MemAbiInitState) (writable : List MemRange),\n    init.rsp0.toNat % 16 = 8 ∧\n    StackMemDisjoint init.rsp0 {static_stack} init.readable writable ∧\n    SWEntryPreSat {entry_pre_ident} init writable :=\n  checkSWEntryPreSat_sound_full {entry_pre_ident} {static_stack} (by decide) rfl\n\n"
    ));

    if let Some((canon_ids, raw_linked_hash, arity)) = export_lifted {
        let ns = canon_ids.lean_module();
        out.push_str(&format!("end {ns}\n\n"));
        let (prog_ref, entry_pre_ref) = if parsed_defs.is_some() {
            (format!("{ns}.{prog_ident}"), format!("{ns}.{entry_pre_ident}"))
        } else {
            (prog_ident.to_string(), entry_pre_ident.to_string())
        };
        let (fn_ident, contract_thm, frame_thm, res_thm) = (
            canon_ids.lean_callee_fn(), canon_ids.lean_contract_theorem(),
            canon_ids.lean_frame_theorem(), canon_ids.lean_resource_theorem(),
        );
        let lift_args = format!(
            "    \"{raw_linked_hash}\"\n    {arity}\n    targetOff\n    {prog_ref}\n    ({ns}.swLinkedCallees ymmInit zmmHiInit kInit)\n    {ns}.swCallerChunks\n    {ns}.swLinkedImageChunks\n    {entry_pre_ref}\n    {ns}.swPreMap\n    rfl\n    ({ns}.sw_validate_linked ymmInit zmmHiInit kInit)\n    ({ns}.sw_check_safe ymmInit zmmHiInit kInit)\n    ({ns}.sw_pre_map_sound ymmInit zmmHiInit kInit)\n    ({ns}.sw_callees_frame_preserving ymmInit zmmHiInit kInit)\n    ({ns}.sw_callees_resource_sound ymmInit zmmHiInit kInit)\n    rfl\n    (by rw [{ns}.sw_static_stack_bound ymmInit zmmHiInit kInit]; decide)"
        );
        let contract_body = fmt_sw_universal_contract_body(
            "swc.linked.contract", "swc.linked.calleeBytes",
            &format!("({ns}.swLinkedCallees ymmInit zmmHiInit kInit)"), &prog_ref,
            &format!("(({ns}.swLinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry)"),
        );
        out.push_str(&format!(
            "noncomputable def {fn_ident}\n  (targetOff : Nat)\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  StoreWorldCallee :=\n  store_world_to_callee_contract\n{lift_args}\n\n\
             theorem {frame_thm}\n  (targetOff : Nat)\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  CalleeFramePreserving ({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.contract :=\n  ({fn_ident} targetOff ymmInit zmmHiInit kInit).frame_sound\n\n\
             theorem {res_thm}\n  (targetOff : Nat)\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  CalleeResourceSound\n    ({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.execFn\n    ({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.peakStackFn\n    ({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.calleeBytes\n    ({fn_ident} targetOff ymmInit zmmHiInit kInit).linked.contract :=\n  ({fn_ident} targetOff ymmInit zmmHiInit kInit).res_sound\n\n\
             theorem {contract_thm}\n  (targetOff : Nat)\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  let swc := {fn_ident} targetOff ymmInit zmmHiInit kInit\n  CalleeResourceSound swc.linked.execFn swc.linked.peakStackFn swc.linked.calleeBytes swc.linked.contract ∧\n{contract_body} :=\n  store_world_to_callee_resource_sound\n{lift_args}\n\n\
             #print axioms {ns}.sw_store_world_pcc_sound\n#print axioms {ns}.sw_inclusive_resource_sound\n#print axioms {ns}.sw_entry_pre_nonvacuous\n"
        ));
        for bthm in &binding_theorems { out.push_str(&format!("#print axioms {ns}.{bthm}\n")); }
        out.push_str(&format!("#print axioms {frame_thm}\n#print axioms {res_thm}\n#print axioms {contract_thm}\n"));
    } else {
        out.push_str("#print axioms sw_store_world_pcc_sound\n#print axioms sw_inclusive_resource_sound\n#print axioms sw_entry_pre_nonvacuous\n");
        for bthm in &binding_theorems { out.push_str(&format!("#print axioms {bthm}\n")); }
    }
    let qualified = binding_theorems.into_iter().map(|b| internal_ns.map_or(b.clone(), |ns| format!("{ns}.{b}"))).collect();
    Ok((out, qualified))
}

pub fn render_store_world_pcc_lean_module(
    program: StoreWorldProgram, caller_bytes: &[u8], linked_image_bytes: &[u8], callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<String, PccElfError> {
    render_store_world_pcc_lean_module_inner(RenderStoreWorldLeanInnerParams {
        parsed_defs: None, prog_ident: program.lean_prog_ident(), entry_pre_ident: program.lean_entry_pre_ident(),
        static_stack: program.expected_static_stack_bound_bytes(), caller_bytes, linked_image_bytes,
        callees, sw_callee_bindings: &BTreeMap::new(), sw_store: None, export_lifted: None,
    }).map(|(src, _)| src)
}

pub fn render_store_world_ssa_pcc_lean_module_with_callees(
    parsed: &StoreWorldSsaProgram, caller_bytes: &[u8], linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo], sw_callee_bindings: &BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&StoreWorldCalleeStore>, export_lifted: Option<(&CanonicalStoreWorldCalleeIds, &Blake3Hex)>,
) -> Result<(String, Vec<String>), PccElfError> {
    render_store_world_pcc_lean_module_inner(RenderStoreWorldLeanInnerParams {
        parsed_defs: Some(parsed), prog_ident: "swParsedProg", entry_pre_ident: "swParsedEntryPre",
        static_stack: parsed.static_stack_bound_bytes(), caller_bytes, linked_image_bytes,
        callees, sw_callee_bindings, sw_store, export_lifted: export_lifted.map(|(ids, h)| (ids, h, parsed.arity())),
    })
}

pub fn render_store_world_ssa_pcc_lean_and_canonical_stmt(
    parsed: &StoreWorldSsaProgram, caller_bytes: &[u8], linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo], sw_callee_bindings: &BTreeMap<usize, AuthenticatedSwCalleeBinding>,
    sw_store: Option<&StoreWorldCalleeStore>, export_lifted: Option<(&CanonicalStoreWorldCalleeIds, &Blake3Hex)>,
) -> Result<(String, String, Vec<String>), PccElfError> {
    let (base_lean_src, base_binding_theorems) = render_store_world_ssa_pcc_lean_module_with_callees(
        parsed, caller_bytes, linked_image_bytes, callees, sw_callee_bindings, sw_store, None,
    )?;
    let stmt_blake3 = blake3_domain(PCC_STORE_WORLD_STMT_DOMAIN, base_lean_src.as_bytes());
    let (lean_src, binding_theorems) = if let Some(lifted) = export_lifted {
        render_store_world_ssa_pcc_lean_module_with_callees(
            parsed, caller_bytes, linked_image_bytes, callees, sw_callee_bindings, sw_store, Some(lifted),
        )?
    } else {
        (base_lean_src, base_binding_theorems)
    };
    Ok((lean_src, stmt_blake3, binding_theorems))
}

pub fn canonicalize_store_world_proof_dir(proof_dir: &Path) -> Result<PathBuf, PccElfError> {
    fs::canonicalize(proof_dir).map_err(|e| PccElfError::new(
        "E_PCC_MISSING_PROOF_DIR",
        format!("cannot canonicalize --proof-dir `{}`: {e}", proof_dir.display()),
    ))
}

#[cfg(test)]
pub fn render_store_world_ssa_pcc_lean_module(
    parsed: &StoreWorldSsaProgram, caller_bytes: &[u8], linked_image_bytes: &[u8],
    callees: &[VerifiedStoreWorldCalleeInfo],
) -> Result<String, PccElfError> {
    render_store_world_ssa_pcc_lean_module_with_callees(
        parsed, caller_bytes, linked_image_bytes, callees, &BTreeMap::new(), None, None,
    ).map(|(src, _)| src)
}

#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct StoreWorldIndependentKernelReport {
    pub nanoda_passed: bool,
    pub nanoda_ms: u64,
    pub nanoda_declarations_checked: usize,
    pub nanoda_stack_size_bytes: u64,
    pub leanexport_ms: u64,
    pub exported_bytes: usize,
    pub export_blake3: String,
    pub export_format_version: String,
    pub axioms: Vec<String>,
    pub leanexport_sha256: String,
    pub nanoda_sha256: String,
    pub leanchecker_paranoid_passed: bool,
    pub leanchecker_paranoid_ms: u64,
    pub leanchecker_paranoid_sha256: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub exported_theorem_roots: Vec<String>,
}

#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifyStoreWorldPccReceipt {
    pub schema: String,
    pub status: String,
    pub verified: bool,
    pub trust_model: String,
    pub program: String,
    pub fn_name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ssa_blake3: Option<String>,
    pub stmt_blake3: String,
    pub semantics_blake3: String,
    #[serde(default)]
    pub elf_blake3: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub extraction_mode: Option<StoreWorldExtractionMode>,
    pub caller_len: usize,
    pub linked_text_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub linked_text_blake3: String,
    pub raw_linked_text_blake3: String,
    pub verified_linked_text_hex: String,
    pub vaddr_start: u64,
    pub vaddr_end: u64,
    pub callees: Vec<VerifiedStoreWorldCalleeInfo>,
    #[serde(default)]
    pub call_sites: Vec<crate::pcc_linked_core::VerifiedCallSiteInfo>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub transitive_isa_required: Vec<String>,
    pub lean_binary_sha256: String,
    pub lean_ms: u64,
    pub axioms: Vec<String>,
    #[serde(default)]
    pub inclusive_resource_verified: bool,
    #[serde(default)]
    pub entry_pre_nonvacuous_verified: bool,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub base_olean_pins: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub authenticated_base_olean_pins: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub independent_kernel_recheck: Option<StoreWorldIndependentKernelReport>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub builtin_manifest_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_cert_blake3: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub release_receipt_blake3: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none", skip_deserializing)]
    pub release_receipt: Option<crate::release::receipt::ReleaseReceipt>,
}
