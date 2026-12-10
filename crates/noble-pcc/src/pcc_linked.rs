#![forbid(unsafe_code)]
//! NSSA-1.5B core linked-ELF primitives (`noble-pcc`).
//! Legacy `verify-linked-pcc` / `list-contracts` CLI runner lives in `noble-pcc-legacy::pcc_linked`.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{
    Blake3Hex, BuiltinCalleeKind, CalleeMemoryEffect, CalleeOrigin, CalleeRecord, CalleeRegistry,
    CodeBodySubrange, EntryExtentPre, IsaRequirement, ParsedScalarCallFn, ResolvedCallee,
    ScalarCallStmt,
};
use noble_ssa::nssa_store_world_ir::validate_code_body_subranges;
use noble_ssa::pcc_ssa::PccElfError;

use crate::pcc_elf::{validate_carrier_fn_name, LeanTrustOptions};
use crate::release::custody::{LEGACY_DUAL_KERNEL_TRUST_MODEL, RELEASE_TRUST_MODEL};

pub const PCC_LINKED_RECEIPT_SCHEMA: &str = "noble-pcc-linked-verify/v1";
pub const CALLEE_OLEAN_BINDING_SCHEMA: &str = "noble-pcc-callee-olean-binding/v1";
const PCC_LINKED_STMT_DOMAIN: &str = "noble-pcc-linked-stmt/v1";
pub const PINNED_CALL_LINK_SEMANTICS_BLAKE3: &str =
    "9033c506efb2a2a2a736514f16280397f973ae221ac722a5d9d9fbed31b53497";
const PCC_CALLEE_CONTRACT_DOMAIN: &str = "noble-pcc-callee-contract/v1";
const PCC_CALLEE_OLEAN_BINDING_DOMAIN: &str = "noble-pcc-linked-olean-binding/v1";
const LEAN_CODE_CHUNK_BYTES: usize = 32;
pub const CALL_LINK_LEAN_MODULES: &[&str] = &[
    "NobleMemSem", "X86_64MemSem", "X86_64LoopInv", "X86_64Avx2Sem", "X86_64Fnv1aSem",
    "X86_64MemEqSem", "X86_64CksumSem", "X86_64RespIndexSem", "X86_64CallLinkSem",
    "X86_64ContractSwapSem",
];

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct VerifiedCallSiteInfo {
    pub site_id: String,
    pub callee_index: usize,
    pub callee_fn: String,
    pub callee_code_blake3: String,
    pub callee_ssa_blake3: String,
    #[serde(default = "crate::serde_default_none", skip_serializing_if = "Option::is_none")]
    pub callee_contract_blake3: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOleanBytes { bytes: Vec<u8>, blake3: String }

impl VerifiedOleanBytes {
    pub(crate) fn from_private_sandbox_build(path: &Path) -> Result<Self, PccElfError> {
        let bytes = fs::read(path).map_err(|e| {
            PccElfError::new("E_PCC_TEMP_IO", format!("failed reading private sandbox olean `{}`: {e}", path.display()))
        })?;
        let blake3 = blake3::hash(&bytes).to_hex().to_string();
        Ok(Self { bytes, blake3 })
    }

    pub(crate) fn from_authenticated_bytes(
        bytes: Vec<u8>, expected_blake3: &str, err_code: &'static str, context: &str,
    ) -> Result<Self, PccElfError> {
        let actual = blake3::hash(&bytes).to_hex().to_string();
        if actual != expected_blake3 {
            return Err(PccElfError::new(
                err_code,
                format!("{context}: expected BLAKE3 {expected_blake3}, actual BLAKE3 is {actual}"),
            ));
        }
        Ok(Self { bytes, blake3: actual })
    }

    pub fn as_bytes(&self) -> &[u8] { &self.bytes }
    pub fn blake3(&self) -> &str { &self.blake3 }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalCalleeIdentifiers {
    lean_module: String,
    lean_linked_callee_fn: String,
    lean_frame_theorem: String,
    lean_resource_theorem: String,
}

impl CanonicalCalleeIdentifiers {
    pub fn from_validated_module(lean_module: &str) -> Result<Self, PccElfError> {
        validate_carrier_fn_name(lean_module)?;
        Ok(Self {
            lean_module: lean_module.to_string(),
            lean_linked_callee_fn: format!("{lean_module}_as_linked_callee"),
            lean_frame_theorem: format!("{lean_module}_lifted_frame_preserving"),
            lean_resource_theorem: format!("{lean_module}_lifted_resource_sound"),
        })
    }

    pub fn derive_and_validate(
        lean_module: &str,
        record_linked_callee_fn: &str,
        record_frame_theorem: &str,
        record_resource_theorem: Option<&str>,
    ) -> Result<Self, PccElfError> {
        let canon = Self::from_validated_module(lean_module).map_err(|e| {
            PccElfError::new("E_PCC_CALLEE_BINDING_MISMATCH", format!("invalid certified callee lean_module `{lean_module}`: {}", e.message))
        })?;
        let check = |field: &str, actual: &str, expected: &str| {
            if actual != expected {
                Err(PccElfError::new(
                    "E_PCC_CALLEE_BINDING_MISMATCH",
                    format!("certified callee `{lean_module}` {field} `{actual}` disagrees with canonical `{expected}`"),
                ))
            } else {
                Ok(())
            }
        };
        check("lean_linked_callee_fn", record_linked_callee_fn, &canon.lean_linked_callee_fn)?;
        check("lean_frame_theorem", record_frame_theorem, &canon.lean_frame_theorem)?;
        match record_resource_theorem {
            Some(res) => { check("lean_resource_theorem", res, &canon.lean_resource_theorem)?; Ok(canon) }
            None => Err(PccElfError::new(
                "E_PCC_CALLEE_BINDING_MISMATCH",
                format!("certified callee `{lean_module}` missing required lean_resource_theorem `{}`", canon.lean_resource_theorem),
            )),
        }
    }

    pub fn lean_module(&self) -> &str { &self.lean_module }
    pub fn lean_linked_callee_fn(&self) -> &str { &self.lean_linked_callee_fn }
    pub fn lean_frame_theorem(&self) -> &str { &self.lean_frame_theorem }
    pub fn lean_resource_theorem(&self) -> &str { &self.lean_resource_theorem }
}

const PCC_LINKED_MODULE_IDENTITY_DOMAIN: &str = "noble-linked-module/v1";

fn push_zstr(buf: &mut Vec<u8>, s: &str) { buf.extend_from_slice(s.as_bytes()); buf.push(0); }

pub fn append_parsed_scalar_call_fn_canonical(
    buf: &mut Vec<u8>, parsed_fn: &ParsedScalarCallFn,
) -> Result<(), PccElfError> {
    let ParsedScalarCallFn { fn_name, params, entry_pre, prog, callees, depth, canonical_ssa_blake3 } = parsed_fn;
    push_zstr(buf, fn_name);
    buf.extend_from_slice(&(*depth as u64).to_le_bytes());
    push_zstr(buf, canonical_ssa_blake3);
    let ser = |label: &str, res: Result<Vec<u8>, serde_json::Error>, desc: &str| -> Result<(String, Vec<u8>), PccElfError> {
        Ok((label.to_string(), res.map_err(|e| linked_hash_err(format!("failed serializing callee {desc} for contract digest: {e}")))?))
    };
    for (label, bytes) in [
        ser("params", serde_json::to_vec(params), "params")?,
        ser("entry_pre", serde_json::to_vec(entry_pre), "entry_pre")?,
        ser("prog", serde_json::to_vec(prog), "prog")?,
        ser("callees", serde_json::to_vec(callees), "dependency graph")?,
    ] {
        push_zstr(buf, &label);
        buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        buf.extend_from_slice(&bytes);
        buf.push(0);
    }
    Ok(())
}

pub fn compute_linked_module_name(
    parsed_fn: &ParsedScalarCallFn, arity: usize, static_stack_bytes: usize,
    memory_effect: CalleeMemoryEffect, isa_required: IsaRequirement,
    linked_text_blake3: &str, semantics_blake3: &str,
) -> Result<String, PccElfError> {
    let mut sem_buf = Vec::new();
    sem_buf.extend_from_slice(&(arity as u64).to_le_bytes());
    sem_buf.extend_from_slice(&(static_stack_bytes as u64).to_le_bytes());
    sem_buf.push(memory_effect.canonical_tag());
    sem_buf.push(0);
    push_zstr(&mut sem_buf, isa_required.as_str());
    append_parsed_scalar_call_fn_canonical(&mut sem_buf, parsed_fn)?;
    let semantic_contract_digest = blake3_domain(PCC_CALLEE_CONTRACT_DOMAIN, &sem_buf);

    let mut mod_buf = Vec::new();
    push_zstr(&mut mod_buf, &semantic_contract_digest);
    push_zstr(&mut mod_buf, linked_text_blake3);
    mod_buf.extend_from_slice(semantics_blake3.as_bytes());
    let mod_hash = blake3_domain(PCC_LINKED_MODULE_IDENTITY_DOMAIN, &mod_buf);
    Ok(format!("NoblePccLinked_{}", &mod_hash[..16]))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdmittedCalleeOlean { lean_module: String, olean: VerifiedOleanBytes }

impl AdmittedCalleeOlean {
    pub(crate) fn from_verified(canon_ids: &CanonicalCalleeIdentifiers, olean: VerifiedOleanBytes) -> Self {
        Self { lean_module: canon_ids.lean_module().to_string(), olean }
    }
    pub fn lean_module(&self) -> &str { &self.lean_module }
    pub fn olean(&self) -> &VerifiedOleanBytes { &self.olean }
    pub fn olean_blake3(&self) -> &str { self.olean.blake3() }
    pub fn olean_bytes(&self) -> &[u8] { self.olean.as_bytes() }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CalleeOleanBinding {
    pub schema: String,
    pub lean_module: String,
    pub olean_blake3: String,
    pub ssa_blake3: String,
    pub text_blake3: String,
    pub raw_text_blake3: String,
    pub contract_digest: String,
    pub semantics_closure_blake3: String,
    #[serde(default)]
    pub independent_kernel_verified: bool,
    #[serde(default = "crate::serde_default_string")]
    pub trust_model: String,
    pub binding_blake3: String,
}

pub fn combine_callee_memory_effects(a: CalleeMemoryEffect, b: CalleeMemoryEffect) -> CalleeMemoryEffect {
    match (a, b) {
        (CalleeMemoryEffect::ReadOnly, other) | (other, CalleeMemoryEffect::ReadOnly) => other,
        (CalleeMemoryEffect::WritesOutOffsetsU64, _) | (_, CalleeMemoryEffect::WritesOutOffsetsU64) => CalleeMemoryEffect::WritesOutOffsetsU64,
        (CalleeMemoryEffect::WritesOutStatsU64, CalleeMemoryEffect::WritesOutStatsU64) => CalleeMemoryEffect::WritesOutStatsU64,
    }
}

fn derive_resolved_callee_memory_effect_opt(callee: &ResolvedCallee, registry: Option<&CalleeRegistry>) -> CalleeMemoryEffect {
    if let Some(rec) = registry.and_then(|reg| reg.all().iter().find(|r| r.ssa_blake3 == callee.ssa_blake3 && r.raw_text_blake3 == callee.raw_text_blake3)) {
        return rec.memory_effect;
    }
    match &callee.origin {
        CalleeOrigin::Builtin { kind } => match kind {
            BuiltinCalleeKind::Fnv1aHashU8 | BuiltinCalleeKind::BytesEqAvx512 | BuiltinCalleeKind::Rfc1071CksumU8 => CalleeMemoryEffect::ReadOnly,
            BuiltinCalleeKind::RespIndexLfAvx512 => CalleeMemoryEffect::WritesOutOffsetsU64,
            BuiltinCalleeKind::K1BaseScalar | BuiltinCalleeKind::K1FastBitmask | BuiltinCalleeKind::K1Avx2Lut => CalleeMemoryEffect::WritesOutStatsU64,
        },
        CalleeOrigin::CertifiedCaller {
            depth: _, lean_module: _, lean_linked_callee_fn: _, lean_frame_theorem: _,
            lean_resource_theorem: _, olean_dir: _, olean_blake3: _, parsed_fn,
        } => derive_caller_memory_effect_opt(parsed_fn, registry),
    }
}

pub fn derive_caller_memory_effect_opt(parsed: &ParsedScalarCallFn, registry: Option<&CalleeRegistry>) -> CalleeMemoryEffect {
    parsed.callees.iter().fold(CalleeMemoryEffect::ReadOnly, |acc, c| {
        combine_callee_memory_effects(acc, derive_resolved_callee_memory_effect_opt(c, registry))
    })
}

pub fn compute_linked_module_name_for_record(rec: &CalleeRecord, semantics_blake3: &str) -> Result<String, PccElfError> {
    let CalleeOrigin::CertifiedCaller {
        depth: _, lean_module: _, lean_linked_callee_fn: _, lean_frame_theorem: _,
        lean_resource_theorem: _, olean_dir: _, olean_blake3: _, parsed_fn,
    } = &rec.origin else {
        return Err(linked_hash_err("compute_linked_module_name_for_record called on non-CertifiedCaller"));
    };
    compute_linked_module_name(parsed_fn, rec.arity, rec.static_stack_bytes, rec.memory_effect, rec.isa_required, &rec.text_blake3, semantics_blake3)
}

pub fn compute_callee_contract_digest(rec: &CalleeRecord) -> Result<String, PccElfError> {
    let CalleeRecord {
        origin, canonical_name, depth, ssa_blake3, stmt_blake3, semantics_blake3, raw_text_blake3,
        lean_contract_ident, lean_theorem, canonical_ssa_source, text_bytes, text_hex, text_blake3,
        body_subranges, arity, static_stack_bytes, memory_effect, precond_summary, isa_required,
        independent_kernel_verified, trust_model, export_blake3,
    } = rec;
    let _ = (canonical_ssa_source, text_bytes, text_hex, precond_summary);

    let mut buf = Vec::new();
    push_zstr(&mut buf, canonical_name);
    for v in [*depth, *arity, *static_stack_bytes] { buf.extend_from_slice(&(v as u64).to_le_bytes()); }
    buf.push(memory_effect.canonical_tag());
    buf.push(0);
    for s in [isa_required.as_str(), ssa_blake3, stmt_blake3, semantics_blake3, raw_text_blake3, text_blake3] {
        push_zstr(&mut buf, s);
    }
    buf.extend_from_slice(&(body_subranges.len() as u64).to_le_bytes());
    for &CodeBodySubrange { start_offset, end_offset } in body_subranges {
        buf.extend_from_slice(&start_offset.to_le_bytes());
        buf.extend_from_slice(&end_offset.to_le_bytes());
    }
    push_zstr(&mut buf, lean_contract_ident);
    push_zstr(&mut buf, lean_theorem);
    buf.push(u8::from(*independent_kernel_verified));
    push_zstr(&mut buf, trust_model);
    match export_blake3 { Some(exp) => { buf.push(1); buf.extend_from_slice(exp.as_bytes()); } None => buf.push(0) }
    buf.push(0);
    match origin {
        CalleeOrigin::Builtin { kind } => { buf.push(0); buf.extend_from_slice(format!("{kind:?}").as_bytes()); }
        CalleeOrigin::CertifiedCaller {
            depth: origin_depth, lean_module, lean_linked_callee_fn, lean_frame_theorem,
            lean_resource_theorem, olean_dir, olean_blake3, parsed_fn,
        } => {
            buf.push(1);
            buf.extend_from_slice(&(*origin_depth as u64).to_le_bytes());
            for s in [lean_module.as_str(), lean_linked_callee_fn.as_str(), lean_frame_theorem.as_str()] { push_zstr(&mut buf, s); }
            match lean_resource_theorem { Some(r) => { buf.push(1); buf.extend_from_slice(r.as_bytes()); } None => buf.push(0) }
            buf.push(0);
            let _ = (olean_dir, olean_blake3);
            append_parsed_scalar_call_fn_canonical(&mut buf, parsed_fn)?;
        }
    }
    Ok(blake3_domain(PCC_CALLEE_CONTRACT_DOMAIN, &buf))
}

pub struct CalleeOleanBindingDigestInput<'a> {
    pub olean_blake3: &'a str,
    pub ssa_blake3: &'a str,
    pub text_blake3: &'a str,
    pub contract_digest: &'a str,
    pub semantics_closure_blake3: &'a str,
    pub lean_module: &'a str,
    pub independent_kernel_verified: bool,
    pub trust_model: &'a str,
}

pub fn compute_callee_olean_binding_blake3(input: CalleeOleanBindingDigestInput<'_>) -> String {
    let CalleeOleanBindingDigestInput {
        olean_blake3, ssa_blake3, text_blake3, contract_digest,
        semantics_closure_blake3, lean_module, independent_kernel_verified, trust_model,
    } = input;
    let mut buf = Vec::new();
    for part in [
        olean_blake3, ssa_blake3, text_blake3, contract_digest, semantics_closure_blake3,
        lean_module, if independent_kernel_verified { "1" } else { "0" }, trust_model,
    ] {
        push_zstr(&mut buf, part);
    }
    blake3_domain(PCC_CALLEE_OLEAN_BINDING_DOMAIN, &buf)
}

fn linked_hash_err(msg: impl Into<String>) -> PccElfError { PccElfError::new("E_PCC_LINKED_OLEAN_HASH_MISMATCH", msg) }

fn read_regular_callee_file(path: &Path, label: &str) -> Result<Vec<u8>, PccElfError> {
    let meta = fs::symlink_metadata(path).map_err(|e| linked_hash_err(format!("missing {label} {}: {e}", path.display())))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(linked_hash_err(format!("{label} {} must be a regular non-symlink file", path.display())));
    }
    fs::read(path).map_err(|e| linked_hash_err(format!("failed reading {label} {}: {e}", path.display())))
}

pub fn verify_and_read_certified_callee_olean_binding_with_trust(
    rec: &CalleeRecord, expected_semantics_blake3: &str, trust: &LeanTrustOptions,
) -> Result<(PathBuf, AdmittedCalleeOlean), PccElfError> {
    let CalleeOrigin::CertifiedCaller {
        depth: _, lean_module, lean_linked_callee_fn, lean_frame_theorem,
        lean_resource_theorem, olean_dir, olean_blake3, parsed_fn,
    } = &rec.origin else {
        return Err(linked_hash_err("verify_certified_callee_olean_binding called on non-CertifiedCaller"));
    };
    let canon_ids = CanonicalCalleeIdentifiers::derive_and_validate(
        lean_module, lean_linked_callee_fn, lean_frame_theorem, lean_resource_theorem.as_deref(),
    )?;
    if rec.body_subranges.is_empty() {
        return Err(PccElfError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", format!("certified callee `{}` has empty body_subranges", rec.canonical_name)));
    }
    validate_code_body_subranges(&rec.body_subranges, rec.text_bytes.len() as u64, &format!("certified callee `{}`", rec.canonical_name))
        .map_err(|e| PccElfError::new("E_PCC_LINKED_MISSING_BODY_SUBRANGES", e.message))?;
    CalleeRegistry::verify_record_integrity(rec)
        .map_err(|e| linked_hash_err(format!("certified callee `{}` record integrity failed: {e}", rec.canonical_name)))?;
    let expected_isa = parsed_fn.callees.iter().map(|c| c.isa_required).max().unwrap_or(IsaRequirement::BaselineX86_64);
    for (bad, msg) in [
        (rec.semantics_blake3 != expected_semantics_blake3, "semantics_blake3 disagrees with expected"),
        (parsed_fn.canonical_ssa_blake3 != rec.ssa_blake3, "parsed_fn SSA hash disagrees with record"),
        (rec.isa_required != expected_isa, "isa_required disagrees with derived"),
        (rec.memory_effect != derive_caller_memory_effect_opt(parsed_fn, None), "memory_effect disagrees with derived"),
        (rec.raw_text_blake3.len() < 16 || canon_ids.lean_module() != compute_linked_module_name_for_record(rec, expected_semantics_blake3)?, "lean_module disagrees with hash-bound module"),
    ] {
        if bad { return Err(linked_hash_err(format!("certified callee `{}` {msg}", rec.canonical_name))); }
    }
    let (Some(dir), Some(expected_olean_hash)) = (olean_dir.as_deref(), olean_blake3.as_deref()) else {
        return Err(linked_hash_err(format!("certified callee `{}` missing required olean_dir or olean_blake3 pin", rec.canonical_name)));
    };
    let expected_norm = crate::pcc_elf::normalize_hash_64_hex(expected_olean_hash, "certified callee olean_blake3")
        .map_err(|e| linked_hash_err(e.message))?;
    let olean_path = Path::new(dir).join(format!("{}.olean", canon_ids.lean_module()));
    let verified_olean = VerifiedOleanBytes::from_authenticated_bytes(
        read_regular_callee_file(&olean_path, "certified callee olean")?, &expected_norm,
        "E_PCC_LINKED_OLEAN_HASH_MISMATCH", &format!("certified callee `{}` olean", rec.canonical_name),
    )?;
    if trust.expected_olean_blake3.get(canon_ids.lean_module()).is_some_and(|p| p != verified_olean.blake3()) {
        return Err(linked_hash_err(format!("certified callee `{}` olean hash disagrees with --expected-olean-blake3", canon_ids.lean_module())));
    }
    let binding_path = Path::new(dir).join(format!("{}.olean.binding.json", canon_ids.lean_module()));
    let binding_raw = String::from_utf8(read_regular_callee_file(&binding_path, "callee olean binding sidecar")?)
        .map_err(|e| linked_hash_err(format!("non-UTF8 sidecar {}: {e}", binding_path.display())))?;
    let binding: CalleeOleanBinding = serde_json::from_str(&binding_raw)
        .map_err(|e| linked_hash_err(format!("malformed sidecar {}: {e}", binding_path.display())))?;
    if !rec.independent_kernel_verified || !binding.independent_kernel_verified {
        return Err(PccElfError::new("E_PCC_REGISTER_REQUIRES_INDEPENDENT_KERNEL", format!("certified callee `{}` lacks independent_kernel_verified=true provenance", rec.canonical_name)));
    }
    if rec.trust_model.is_empty() || binding.trust_model != rec.trust_model {
        return Err(linked_hash_err(format!("certified callee `{}` trust_model mismatch", rec.canonical_name)));
    }
    if !(trust.allow_unpinned_semantics || trust.allow_unpinned_lean)
        && rec.trust_model != RELEASE_TRUST_MODEL && rec.trust_model != LEGACY_DUAL_KERNEL_TRUST_MODEL
    {
        return Err(PccElfError::new("E_PCC_UNPINNED_CALLEE_STORE_ENTRY", format!("certified callee `{}` has non-pinned trust_model `{}`", rec.canonical_name, rec.trust_model)));
    }
    let expected_contract_digest = compute_callee_contract_digest(rec)?;
    let expected_binding_blake3 = compute_callee_olean_binding_blake3(CalleeOleanBindingDigestInput {
        olean_blake3: verified_olean.blake3(), ssa_blake3: &rec.ssa_blake3, text_blake3: &rec.text_blake3,
        contract_digest: &expected_contract_digest, semantics_closure_blake3: expected_semantics_blake3,
        lean_module: canon_ids.lean_module(), independent_kernel_verified: rec.independent_kernel_verified, trust_model: &rec.trust_model,
    });
    if binding.schema != CALLEE_OLEAN_BINDING_SCHEMA || binding.lean_module != canon_ids.lean_module()
        || binding.olean_blake3 != verified_olean.blake3() || binding.ssa_blake3 != rec.ssa_blake3
        || binding.text_blake3 != rec.text_blake3 || binding.raw_text_blake3 != rec.raw_text_blake3
        || binding.contract_digest != expected_contract_digest || binding.semantics_closure_blake3 != expected_semantics_blake3
        || !binding.independent_kernel_verified || binding.trust_model != rec.trust_model
        || binding.binding_blake3 != expected_binding_blake3
    {
        return Err(linked_hash_err(format!("callee olean `{}.olean` cryptographic binding mismatch", canon_ids.lean_module())));
    }
    if let Some(rest) = rec.precond_summary.split("binding=").nth(1) {
        if rest.split([')', ';', ' ']).next().unwrap_or("") != expected_binding_blake3 {
            return Err(linked_hash_err(format!("callee `{}` precond_summary binding pin mismatch", rec.canonical_name)));
        }
    }
    Ok((PathBuf::from(dir), AdmittedCalleeOlean::from_verified(&canon_ids, verified_olean)))
}

fn fmt_lean_stmt(stmt: &ScalarCallStmt, out: &mut String, indent: usize) {
    let pad = || " ".repeat(indent);
    match stmt {
        ScalarCallStmt::Nop => out.push_str(".nop"),
        ScalarCallStmt::SetConst { dst, imm } => out.push_str(&format!(".setConst {dst} (0x{imm:016x}#64)")),
        ScalarCallStmt::Copy { dst, src } => out.push_str(&format!(".copy {dst} {src}")),
        ScalarCallStmt::BinOp { op, dst, lhs, rhs } => out.push_str(&format!(".binOp {} {dst} {lhs} {rhs}", op.lean_ctor())),
        ScalarCallStmt::Load { width, dst, base, idx } => out.push_str(&format!(".load {} {dst} {base} {idx}", width.lean_ctor())),
        ScalarCallStmt::Call { dst, callee_idx, callee_hash, args } => {
            let joined = args.iter().map(usize::to_string).collect::<Vec<_>>().join(", ");
            out.push_str(&format!(".call {dst} {callee_idx} \"{callee_hash}\" [{joined}]"));
        }
        ScalarCallStmt::IfNz { cond, then_body, else_body } => {
            let p = pad();
            out.push_str(&format!(".ifNz {cond}\n{p}(")); fmt_lean_stmt(then_body, out, indent.saturating_add(2));
            out.push_str(&format!(")\n{p}(")); fmt_lean_stmt(else_body, out, indent.saturating_add(2)); out.push(')');
        }
        ScalarCallStmt::ForLoop { count_slot, iter_slot, body } => {
            out.push_str(&format!(".forLoop {count_slot} {iter_slot}\n{}(", pad()));
            fmt_lean_stmt(body, out, indent.saturating_add(2)); out.push(')');
        }
        ScalarCallStmt::Pair(a, b) => {
            let p = pad();
            out.push_str(&format!(".pair\n{p}(")); fmt_lean_stmt(a, out, indent.saturating_add(2));
            out.push_str(&format!(")\n{p}(")); fmt_lean_stmt(b, out, indent.saturating_add(2)); out.push(')');
        }
    }
}

fn fmt_lean_entry_pre(pre: &EntryExtentPre, out: &mut String) {
    let join_pairs = |xs: &[(usize, u64)]| xs.iter().map(|(a, n)| format!("({a}, {n})")).collect::<Vec<_>>().join(", ");
    let slices = pre.readable_slices.iter().map(|(p, l, m)| format!("({p}, {l}, {m})")).collect::<Vec<_>>().join(", ");
    let opt = |v: Option<u64>| v.map_or_else(|| "none".to_string(), |x| format!("some {x}"));
    let tables = pre.readable_tables.iter().map(|t| format!(
        "{{ baseArgIdx := {}, maskArgIdx := {}, strideShift := {}, maxMask := {}, indirPtrOff := {}, indirLenOff := {} }}",
        t.base_arg_idx, t.mask_arg_idx, t.stride_shift, t.max_mask, opt(t.indir_ptr_off), opt(t.indir_len_off)
    )).collect::<Vec<_>>().join(", ");
    let bounds = pre.arg_bounds.iter().map(|(a, lo, hi)| format!("({a}, {lo}, {hi})")).collect::<Vec<_>>().join(", ");
    out.push_str(&format!(
        "  {{ readableConst := [{}],\n    writableConst := [{}],\n    readableSlices := [{slices}],\n    readableTables := [{tables}],\n    argBounds := [{bounds}] }}\n",
        join_pairs(&pre.readable_const), join_pairs(&pre.writable_const),
    ));
}

fn fmt_lean_chunks(def_name: &str, bytes: &[u8], out: &mut String) {
    out.push_str(&format!("def {def_name} : List (List UInt8) := [\n"));
    let chunks: Vec<&[u8]> = bytes.chunks(LEAN_CODE_CHUNK_BYTES).collect();
    for (ci, chunk) in chunks.iter().enumerate() {
        let vals = chunk.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ");
        let comma = if ci.saturating_add(1) < chunks.len() { "," } else { "" };
        out.push_str(&format!("  [{vals}]{comma}\n"));
    }
    out.push_str("]\n\n");
}

pub fn all_callees_support_inclusive_resource_sound(parsed: &ParsedScalarCallFn) -> bool {
    parsed.callees.iter().all(|c| matches!(
        &c.origin,
        CalleeOrigin::Builtin {
            kind: BuiltinCalleeKind::Fnv1aHashU8 | BuiltinCalleeKind::BytesEqAvx512
                | BuiltinCalleeKind::Rfc1071CksumU8 | BuiltinCalleeKind::K1BaseScalar
                | BuiltinCalleeKind::K1FastBitmask | BuiltinCalleeKind::K1Avx2Lut
        } | CalleeOrigin::CertifiedCaller { lean_resource_theorem: Some(_), .. }
    ))
}

fn emit_linked_sound_theorem(out: &mut String, mod_prefix: &str, static_stack: usize, inclusive: bool) {
    let (thm_name, quant, exec_line, step_lines, val_thm, extra_arg) = if inclusive {
        (
            format!("{mod_prefix}_inclusive_resource_sound"),
            "∃ (steps totalSteps : Nat) (post : CallLinkState),",
            format!("ExecLinkedBinaryResource {mod_prefix}LinkedImageChunks.flatten ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) havoc steps totalSteps"),
            format!("steps ≤ callerStepBound {mod_prefix}Prog linkTable init ∧\n      totalSteps ≤ inclusiveStepBound {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) init ∧"),
            "validateLinkedBinary_inclusive_sound",
            format!(" ({mod_prefix}_callees_resource_sound ymmInit zmmHiInit kInit)"),
        )
    } else {
        (
            format!("{mod_prefix}_linked_binary_sound"),
            "∃ (steps : Nat) (post : CallLinkState),",
            format!("ExecLinkedBinary {mod_prefix}LinkedImageChunks.flatten ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) havoc steps"),
            format!("steps ≤ stepBound {mod_prefix}Prog linkTable init ∧"),
            "validateLinkedBinary_sound",
            String::new(),
        )
    };
    out.push_str(&format!(
        "theorem {thm_name}\n  (ymmInit : YmmReg → Ymm)\n  (zmmHiInit : YmmReg → BitVec 256)\n  (kInit : KReg → BitVec 64)\n  (init : MemAbiInitState)\n  (writable : List MemRange)\n  (stackLimit : Nat)\n  (stackMem0 : Mem)\n  (halign : init.rsp0.toNat % 16 = 8)\n  (hstack : {static_stack} ≤ stackLimit)\n  (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n  (hpre : EntryPreSat {mod_prefix}EntryPre init writable) :\n  let linkTable := ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry\n  let spec := evalScalarCallProg {mod_prefix}Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0\n  ∀ (havoc : Nat → CallerSavedHavoc),\n    {quant}\n      {exec_line}\n        (initCallLinkState init writable stackLimit stackMem0) post ∧\n      {step_lines}\n      post.halted = true ∧\n      post.rax = spec.1 ∧\n      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n      memFramePreserved init.mem0 post.mem writable ∧\n      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n      post.maxStackUsed ≤ {static_stack} := by\n  have hstack' : staticStackBound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) ≤ stackLimit := by\n    rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit]; exact hstack\n  have hsafe := checkProgSafe_sound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre\n    ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) init writable hpre\n  have hres := {val_thm} {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks\n    ({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit){extra_arg} init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n  dsimp only at hres\n  rw [{mod_prefix}_static_stack_bound ymmInit zmmHiInit kInit] at hres\n  exact hres\n\n"
    ));
}

pub fn render_consumer_linked_pcc_lean(
    mod_prefix: &str, parsed: &ParsedScalarCallFn, resolved_offsets: &[usize],
    caller_bytes: &[u8], linked_image_bytes: &[u8], raw_linked_blake3: &str,
    export_lifted_callee: bool,
) -> Result<(String, usize), PccElfError> {
    validate_carrier_fn_name(mod_prefix)?;
    if parsed.callees.len() != resolved_offsets.len() {
        return Err(PccElfError::new(
            "E_PCC_LINKED_WITNESS_MISMATCH",
            format!("callee count mismatch: parsed {} vs witness offsets {}", parsed.callees.len(), resolved_offsets.len()),
        ));
    }
    let mut extra_imports: BTreeSet<String> = BTreeSet::new();
    for c in &parsed.callees {
        match &c.origin {
            CalleeOrigin::Builtin { kind: BuiltinCalleeKind::K1BaseScalar | BuiltinCalleeKind::K1FastBitmask | BuiltinCalleeKind::K1Avx2Lut } => {
                extra_imports.insert("X86_64ContractSwapSem".to_string());
            }
            CalleeOrigin::Builtin { .. } => {}
            CalleeOrigin::CertifiedCaller { lean_module, .. } => {
                validate_carrier_fn_name(lean_module)?;
                extra_imports.insert(lean_module.clone());
            }
        }
    }

    let mut out = String::with_capacity(((linked_image_bytes.len()).saturating_mul(6)).saturating_add(4096));
    out.push_str("import X86_64CallLinkSem\n");
    for imp in &extra_imports { out.push_str(&format!("import {imp}\n")); }
    out.push_str(&format!(
        "\n/-!\n  Consumer-owned hash-pinned NSSA-1.5 PCC verification module `{mod_prefix}`.\n\
         \x20\x20Generated EXCLUSIVELY by trusted `crates/noble-pcc` from:\n\
         \x20\x20- Consumer-parsed `.nssa` AST + `EntryExtentPre`\n\
         \x20\x20- Loader-view ELF64 `PT_LOAD` executable bytes\n\
         \x20\x20- Trusted BLAKE3 callee contracts (leaf or lifted depth>=2 `.olean`s)\n-/\n\n\
         open NobleMemSem X86_64MemSem X86_64Avx2Sem X86_64CallLinkSem\n\nset_option maxRecDepth 4096\n\n\
         def {mod_prefix}Prog : ScalarCallProg :=\n  {{ numSlots := {},\n    frameBytes := {},\n    retSlot := {},\n    body := ",
        parsed.prog.num_slots, parsed.prog.frame_bytes, parsed.prog.ret_slot
    ));
    fmt_lean_stmt(&parsed.prog.body, &mut out, 6);
    out.push_str(&format!(" }}\n\ndef {mod_prefix}EntryPre : EntryExtentPre :=\n"));
    fmt_lean_entry_pre(&parsed.entry_pre, &mut out);
    out.push('\n');
    fmt_lean_chunks(&format!("{mod_prefix}CallerChunks"), caller_bytes, &mut out);
    fmt_lean_chunks(&format!("{mod_prefix}LinkedImageChunks"), linked_image_bytes, &mut out);

    let mut frame_proofs = Vec::with_capacity(parsed.callees.len());
    let mut resource_proofs = Vec::with_capacity(parsed.callees.len());
    out.push_str(&format!(
        "noncomputable def {mod_prefix}LinkedCallees\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  List LinkedCallee := [\n"
    ));
    for (idx, (callee, &target_off)) in parsed.callees.iter().zip(resolved_offsets.iter()).enumerate() {
        let comma = if idx.saturating_add(1) < parsed.callees.len() { "," } else { "" };
        match &callee.origin {
            CalleeOrigin::Builtin { kind } => {
                let link_hash = callee.expected_call_hash();
                match kind {
                    BuiltinCalleeKind::K1BaseScalar | BuiltinCalleeKind::K1FastBitmask | BuiltinCalleeKind::K1Avx2Lut => {
                        let (entry, res) = match kind {
                            BuiltinCalleeKind::K1BaseScalar => (format!("X86_64ContractSwapSem.k1BaseLinkedCallee {target_off} \"{link_hash}\""), format!("X86_64ContractSwapSem.k1_base_resource_sound \"{link_hash}\"")),
                            BuiltinCalleeKind::K1FastBitmask => (format!("X86_64ContractSwapSem.k1FastLinkedCallee {target_off} \"{link_hash}\""), format!("X86_64ContractSwapSem.k1_fast_resource_sound \"{link_hash}\"")),
                            BuiltinCalleeKind::K1Avx2Lut => (format!("X86_64ContractSwapSem.k1Avx2LinkedCallee {target_off} \"{link_hash}\" ymmInit zmmHiInit kInit"), format!("X86_64ContractSwapSem.k1_avx2_resource_sound \"{link_hash}\" ymmInit zmmHiInit kInit")),
                            BuiltinCalleeKind::RespIndexLfAvx512 | BuiltinCalleeKind::Fnv1aHashU8 | BuiltinCalleeKind::BytesEqAvx512 | BuiltinCalleeKind::Rfc1071CksumU8 => continue,
                        };
                        out.push_str(&format!("  {entry}{comma}\n"));
                        frame_proofs.push(format!("X86_64ContractSwapSem.byteClassScanner_frame_preserving \"{link_hash}\""));
                        resource_proofs.push(res);
                    }
                    BuiltinCalleeKind::RespIndexLfAvx512 => {
                        return Err(PccElfError::new("E_PCC_LINKED_UNSUPPORTED_CALLEE", "resp_index_lf_avx512 writes memory and requires explicit writable-frame lifting"));
                    }
                    BuiltinCalleeKind::Fnv1aHashU8 | BuiltinCalleeKind::BytesEqAvx512 | BuiltinCalleeKind::Rfc1071CksumU8 => {
                        let raw_hex = Blake3Hex::parse(&link_hash).map_err(|e| linked_hash_err(e.message))?;
                        let (fp, rp) = crate::pcc_store_world::emit_builtin_linked_callee_entry(&mut out, *kind, target_off, &raw_hex, comma, "")?;
                        frame_proofs.push(fp);
                        resource_proofs.push(rp);
                    }
                }
            }
            CalleeOrigin::CertifiedCaller {
                depth: _, lean_module, lean_linked_callee_fn, lean_frame_theorem,
                lean_resource_theorem, olean_dir: _, olean_blake3: _, parsed_fn: _,
            } => {
                let canon = CanonicalCalleeIdentifiers::derive_and_validate(
                    lean_module, lean_linked_callee_fn, lean_frame_theorem, lean_resource_theorem.as_deref(),
                )?;
                out.push_str(&format!("  {} {target_off} ymmInit zmmHiInit kInit{comma}\n", canon.lean_linked_callee_fn()));
                frame_proofs.push(format!("{} ymmInit zmmHiInit kInit", canon.lean_frame_theorem()));
                resource_proofs.push(format!("{} {target_off} ymmInit zmmHiInit kInit", canon.lean_resource_theorem()));
            }
        }
    }
    out.push_str("]\n\n");

    let max_callee_stack = parsed.callees.iter().map(|c| usize::saturating_add(8, c.effective_stack_bytes())).max().unwrap_or(0);
    let static_stack = (usize::saturating_add(8, parsed.prog.frame_bytes)).saturating_add(max_callee_stack);
    out.push_str(&format!(
        "theorem {mod_prefix}_link_table_eq\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry =\n  ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)).map LinkedCallee.toLinkEntry := rfl\n\n\
         theorem {mod_prefix}_callees_stream_eq\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)\n  (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) :\n  validateCalleesStream ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) cur rest pc =\n  validateCalleesStream ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) cur rest pc := rfl\n\n\
         theorem {mod_prefix}_linked_validated_closed :\n  validateLinkedBinary {mod_prefix}Prog ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks = true := rfl\n\n\
         private theorem {mod_prefix}_validate_congr\n  (prog : ScalarCallProg) (c1 c2 : List LinkedCallee)\n  (callerChunks linkedImageChunks : List (List UInt8))\n  (hmap : c1.map LinkedCallee.toLinkEntry = c2.map LinkedCallee.toLinkEntry)\n  (hstream : ∀ cur rest pc, validateCalleesStream c1 cur rest pc = validateCalleesStream c2 cur rest pc) :\n  validateLinkedBinary prog c1 callerChunks linkedImageChunks =\n  validateLinkedBinary prog c2 callerChunks linkedImageChunks := by\n  unfold validateLinkedBinary\n  dsimp only\n  rw [hmap]\n  cases validateScalarCallProg prog (c2.map LinkedCallee.toLinkEntry) callerChunks with\n  | false => rfl\n  | true =>\n    cases validateCallerPrefix prog (c2.map LinkedCallee.toLinkEntry) linkedImageChunks with\n    | err => rfl\n    | ok cur3 rest3 pc3 => exact hstream cur3 rest3 pc3\n\n\
         theorem {mod_prefix}_linked_validated\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  validateLinkedBinary {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks = true :=\n  ({mod_prefix}_validate_congr {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) ({mod_prefix}LinkedCallees (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks ({mod_prefix}_link_table_eq ymmInit zmmHiInit kInit) ({mod_prefix}_callees_stream_eq ymmInit zmmHiInit kInit)).trans {mod_prefix}_linked_validated_closed\n\n\
         theorem {mod_prefix}_prog_safe\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  checkProgSafe {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre = true := by\n  rw [{mod_prefix}_link_table_eq ymmInit zmmHiInit kInit]\n  rfl\n\n\
         theorem {mod_prefix}_static_stack_bound\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  staticStackBound {mod_prefix}Prog (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) = {static_stack} := by\n  rw [{mod_prefix}_link_table_eq ymmInit zmmHiInit kInit]\n  rfl\n\n\
         theorem {mod_prefix}_callees_frame_preserving\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  ∀ lc ∈ {mod_prefix}LinkedCallees ymmInit zmmHiInit kInit, CalleeFramePreserving lc.contract := by\n"
    ));
    crate::pcc_store_world::emit_lean_list_mem_proof(&mut out, "lc", "hlc", &format!("{mod_prefix}LinkedCallees"), &frame_proofs, "  ", true);
    emit_linked_sound_theorem(&mut out, mod_prefix, static_stack, false);

    out.push_str(&format!(
        "theorem {mod_prefix}_callees_resource_sound\n  (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :\n  ∀ lc ∈ {mod_prefix}LinkedCallees ymmInit zmmHiInit kInit, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by\n"
    ));
    crate::pcc_store_world::emit_lean_list_mem_proof(&mut out, "lc", "hlc", &format!("{mod_prefix}LinkedCallees"), &resource_proofs, "  ", true);
    emit_linked_sound_theorem(&mut out, mod_prefix, static_stack, true);

    if export_lifted_callee {
        let arity = parsed.params.len();
        let lifted_args = format!(
            "\"{raw_linked_blake3}\" {arity} targetOff\n    {mod_prefix}Prog ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}CallerChunks {mod_prefix}LinkedImageChunks {mod_prefix}EntryPre\n    {mod_prefix}_arity_ok ({mod_prefix}_linked_validated ymmInit zmmHiInit kInit) ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit) ({mod_prefix}_callees_resource_sound ymmInit zmmHiInit kInit)"
        );
        out.push_str(&format!(
            "theorem {mod_prefix}_arity_ok :\n  arityOkB {arity} {mod_prefix}Prog {mod_prefix}EntryPre = true := rfl\n\n\
             theorem {mod_prefix}_lifted_frame_preserving\n  (ymmInit : YmmReg → Ymm := fun _ => 0#256)\n  (zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n  (kInit : KReg → BitVec 64 := fun _ => 0#64) :\n  CalleeFramePreserving\n    (callerToCalleeContract \"{raw_linked_blake3}\" {arity} {mod_prefix}Prog\n      (({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit).map LinkedCallee.toLinkEntry) {mod_prefix}EntryPre {mod_prefix}_arity_ok) :=\n  callerToCalleeContract_frame_preserving \"{raw_linked_blake3}\" {arity} {mod_prefix}Prog\n    ({mod_prefix}LinkedCallees ymmInit zmmHiInit kInit) {mod_prefix}EntryPre {mod_prefix}_arity_ok ({mod_prefix}_prog_safe ymmInit zmmHiInit kInit) ({mod_prefix}_callees_frame_preserving ymmInit zmmHiInit kInit)\n\n\
             noncomputable def {mod_prefix}_as_linked_callee (targetOff : Nat)\n  (ymmInit : YmmReg → Ymm := fun _ => 0#256)\n  (zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n  (kInit : KReg → BitVec 64 := fun _ => 0#64) : LinkedCallee :=\n  caller_to_callee_inclusive_contract {lifted_args}\n\n\
             theorem {mod_prefix}_lifted_resource_sound (targetOff : Nat)\n  (ymmInit : YmmReg → Ymm := fun _ => 0#256)\n  (zmmHiInit : YmmReg → BitVec 256 := fun _ => 0#256)\n  (kInit : KReg → BitVec 64 := fun _ => 0#64) :\n  CalleeResourceSound\n    (({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).execFn)\n    (({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).peakStackFn)\n    (({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).calleeBytes)\n    (({mod_prefix}_as_linked_callee targetOff ymmInit zmmHiInit kInit).contract) :=\n  caller_to_callee_inclusive_contract_resource_sound {lifted_args}\n\n"
        ));
    }

    out.push_str(&format!(
        "theorem {mod_prefix}_entry_pre_nonvacuous :\n  ∃ (init : MemAbiInitState) (writable : List MemRange),\n    init.rsp0.toNat % 16 = 8 ∧\n    StackMemDisjoint init.rsp0 {static_stack} init.readable writable ∧\n    EntryPreSat {mod_prefix}EntryPre init writable :=\n  checkEntryExtentPreSat_sound_full {mod_prefix}EntryPre {static_stack} (by decide) rfl\n\n\
         #print axioms {mod_prefix}_linked_binary_sound\n#print axioms {mod_prefix}_entry_pre_nonvacuous\n#print axioms {mod_prefix}_inclusive_resource_sound\n"
    ));
    if export_lifted_callee {
        out.push_str(&format!("#print axioms {mod_prefix}_lifted_frame_preserving\n#print axioms {mod_prefix}_lifted_resource_sound\n"));
    }
    Ok((out, static_stack))
}

pub fn render_linked_pcc_lean_and_canonical_stmt(
    mod_prefix: &str, parsed: &ParsedScalarCallFn, callee_offsets: &[usize],
    caller_bytes: &[u8], linked_image_bytes: &[u8], raw_linked_blake3: &str,
    export_lifted_callee: bool,
) -> Result<(String, String, usize), PccElfError> {
    let (base_stmt, base_stack) = render_consumer_linked_pcc_lean(
        mod_prefix, parsed, callee_offsets, caller_bytes, linked_image_bytes, raw_linked_blake3, false,
    )?;
    let stmt_blake3 = blake3_domain(PCC_LINKED_STMT_DOMAIN, base_stmt.as_bytes());
    let (lean_stmt, static_stack) = if export_lifted_callee {
        render_consumer_linked_pcc_lean(mod_prefix, parsed, callee_offsets, caller_bytes, linked_image_bytes, raw_linked_blake3, true)?
    } else {
        (base_stmt, base_stack)
    };
    Ok((lean_stmt, stmt_blake3, static_stack))
}

// ============================================================================
// Subprocess Sandbox, Olean Cache, Axiom Audit & Strict 8 MB `nanoda_bin` Runner
// ============================================================================

#[cfg(test)]
mod p1_1_tests {
    use super::*;
    use noble_ssa::nssa_call_ir::parse_nssa_call_fn;
    use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

    #[test]
    fn w5_p1_1_sealed_callee_olean_authenticator_enforces_module_name_sidecar_and_trust() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = "\
@pre readable_const 0 16
@pre readable_slice 0 1 1024
fn sealed_callee_p1_1(buf.u8 %buf, %n: i64, %salt: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %n)
  %b0 = buf.load.u8 %buf, 0
  %x = i64.xor %h, %salt
  %y = i64.add %x, %b0
  ret %y
}
";
        let parsed = parse_nssa_call_fn(src, &reg).expect("parse callee");
        let text_bytes = vec![0x90u8; 64];
        let raw_text_blake3 = blake3::hash(&text_bytes).to_hex().to_string();
        let text_blake3 = hash_pcc_text_bytes(&text_bytes);
        let sem_hash = "22".repeat(32);
        let mod_name = compute_linked_module_name(
            &parsed,
            parsed.params.len(),
            8 + parsed.prog.frame_bytes + 8,
            CalleeMemoryEffect::ReadOnly,
            IsaRequirement::BaselineX86_64,
            &text_blake3,
            &sem_hash,
        )
        .expect("compute mod name");

        let tmp = std::env::temp_dir().join(format!("noble-pcc-p1-1-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).expect("mkdir tmp");
        let olean_bytes = b"SEALED_CALLEE_OLEAN_V1";
        let olean_hash = blake3::hash(olean_bytes).to_hex().to_string();
        fs::write(tmp.join(format!("{mod_name}.olean")), olean_bytes).expect("write olean");

        let mut rec = CalleeRecord {
            origin: CalleeOrigin::CertifiedCaller {
                depth: parsed.depth,
                lean_module: mod_name.clone(),
                lean_linked_callee_fn: format!("{mod_name}_as_linked_callee"),
                lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
                lean_resource_theorem: Some(format!("{mod_name}_lifted_resource_sound")),
                olean_dir: Some(tmp.display().to_string()),
                olean_blake3: Some(olean_hash.clone()),
                parsed_fn: Box::new(parsed.clone()),
            },
            canonical_name: parsed.fn_name.clone(),
            depth: parsed.depth,
            ssa_blake3: parsed.canonical_ssa_blake3.clone(),
            stmt_blake3: blake3::hash(b"p1-1-stmt").to_hex().to_string(),
            semantics_blake3: sem_hash.clone(),
            raw_text_blake3: raw_text_blake3.clone(),
            lean_contract_ident: format!("{mod_name}.{mod_name}_as_linked_callee"),
            lean_theorem: format!("{mod_name}.{mod_name}_linked_binary_sound"),
            canonical_ssa_source: src.to_string(),
            body_subranges: vec![CodeBodySubrange { start_offset: 0, end_offset: 64 }],
            text_hex: bytes_to_hex(&text_bytes),
            text_bytes,
            text_blake3: text_blake3.clone(),
            arity: parsed.params.len(),
            static_stack_bytes: 8 + parsed.prog.frame_bytes + 8,
            memory_effect: CalleeMemoryEffect::ReadOnly,
            precond_summary: format!("EntryExtentPre(depth={})", parsed.depth),
            isa_required: IsaRequirement::BaselineX86_64,
            independent_kernel_verified: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            export_blake3: Some(blake3::hash(b"p1-1-exp").to_hex().to_string()),
        };
        let contract_digest = compute_callee_contract_digest(&rec).expect("contract digest");
        let binding_b3 = compute_callee_olean_binding_blake3(CalleeOleanBindingDigestInput {
            olean_blake3: &olean_hash,
            ssa_blake3: &rec.ssa_blake3,
            text_blake3: &text_blake3,
            contract_digest: &contract_digest,
            semantics_closure_blake3: &sem_hash,
            lean_module: &mod_name,
            independent_kernel_verified: true,
            trust_model: RELEASE_TRUST_MODEL,
        });
        let sidecar = CalleeOleanBinding {
            schema: CALLEE_OLEAN_BINDING_SCHEMA.to_string(),
            lean_module: mod_name.clone(),
            olean_blake3: olean_hash,
            ssa_blake3: rec.ssa_blake3.clone(),
            text_blake3,
            raw_text_blake3,
            contract_digest,
            semantics_closure_blake3: sem_hash.clone(),
            independent_kernel_verified: true,
            trust_model: RELEASE_TRUST_MODEL.to_string(),
            binding_blake3: binding_b3.clone(),
        };
        fs::write(
            tmp.join(format!("{mod_name}.olean.binding.json")),
            serde_json::to_string_pretty(&sidecar).unwrap(),
        )
        .expect("write sidecar");
        rec.precond_summary = format!("EntryExtentPre(depth={};binding={binding_b3})", parsed.depth);

        // 1. Valid sealed authentication returns AdmittedCalleeOlean with read-only lean_module() getter
        let (_dir, admitted) = verify_and_read_certified_callee_olean_binding_with_trust(
            &rec,
            &sem_hash,
            &LeanTrustOptions::default(),
        )
        .expect("valid callee must authenticate");
        assert_eq!(admitted.lean_module(), mod_name);
        assert_eq!(admitted.olean_bytes(), olean_bytes);

        // 2. Path-traversal lean_module fails closed via validate_carrier_fn_name
        let mut bad_mod = rec.clone();
        if let CalleeOrigin::CertifiedCaller {
            depth: _,
            ref mut lean_module,
            lean_linked_callee_fn: _,
            lean_frame_theorem: _,
            lean_resource_theorem: _,
            olean_dir: _,
            olean_blake3: _,
            parsed_fn: _,
        } = bad_mod.origin
        {
            *lean_module = "../evil".to_string();
        }
        let err_mod = verify_and_read_certified_callee_olean_binding_with_trust(
            &bad_mod,
            &sem_hash,
            &LeanTrustOptions::default(),
        )
        .expect_err("path-traversal lean_module must fail closed");
        assert_eq!(err_mod.code, "E_PCC_CALLEE_BINDING_MISMATCH");

        // 3. Tampered sidecar fails closed
        let mut bad_sidecar = sidecar;
        bad_sidecar.binding_blake3 = "00".repeat(32);
        fs::write(
            tmp.join(format!("{mod_name}.olean.binding.json")),
            serde_json::to_string_pretty(&bad_sidecar).unwrap(),
        )
        .expect("write tampered sidecar");
        let err_sc = verify_and_read_certified_callee_olean_binding_with_trust(
            &rec,
            &sem_hash,
            &LeanTrustOptions::default(),
        )
        .expect_err("tampered sidecar must fail closed");
        assert_eq!(err_sc.code, "E_PCC_LINKED_OLEAN_HASH_MISMATCH");

        let _ = fs::remove_dir_all(&tmp);
    }
}


