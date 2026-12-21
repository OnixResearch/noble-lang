#![forbid(unsafe_code)]
//! Standalone Out-of-Tree Option B NDJSON Export Checker (`verify-option-b-export`).
//!
//! Verifies an SP 800-208 LMS-signed `SpecProfileManifest` against a caller-pinned
//! `&LmsPublicKey`, checks `OptionBExportDag` against
//! `OptionBPinnedBaseClosure::compiled_in_store_world()` via `noble-pcc`, enforces exact
//! cryptographic binding of `target_theorem_ast_blake3` and `semantics_closure_blake3`,
//! and optionally replays live across all 3 independent kernels (`nanoda_bin` strict 8 MiB
//! + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh --from-export`).

use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead as _, BufReader};
use std::path::PathBuf;

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey};
use noble_pcc::release::custody::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL};
use noble_pcc::release::option_b_sandbox::{replay_option_b_export_triple_kernel, verify_option_b_export, OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBTargetBinding, E_OPTB_SPEC_VERIFICATION_REQUIRED};
use noble_pcc::release::option_b_stmt_builder::{store_world_entry_pre_to_optb_ast, store_world_prog_to_optb_ast};
use noble_pcc::release::receipt::VerificationDepth;
use noble_pcc::release::spec_manifest::{verify_spec_profile_manifest_json, BoundObligationSexp};
use noble_pcc::strict_json::parse_strict_json_object;
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver, SwImportId};
use serde::Serialize;

use crate::{CertifiedExecutionBound, decode_strict_hex_32, werr, WitnessCheckError, EXPORT_DAG_UNREPLAYED_MODE, OFFLINE_FORMAT_VALIDATED_STATUS, TRIPLE_KERNEL_LIVE_REPLAYED_MODE};

mod certification; mod export; mod release_bundle;
mod witness; pub mod wasm_t2;
pub use certification::{certify_npkg_store_world, certify_store_world_export, CertifiedStoreWorldSymbols, StoreWorldSymbolRequest};
pub use export::{export_store_world_option_b_ssa, run_export_option_b_ssa_cli, run_verify_option_b_export_cli, OptionBExportSsaRequest, OptionBExportSsaSummary};
pub use release_bundle::{certify_npkg_store_world_release_bundle, certify_release_bundle_slices, CertifiedReleaseBundle, CertifiedReleaseSlice, ClaimEvidenceTier, ReleaseBundleSymbolRequest, ReleaseSymbolSliceSpec, SymbolSliceEvidence, SymbolSliceKey, E_RELEASE_CROSS_SLICE_CREDIT_FORBIDDEN, E_RELEASE_MISSING_SPEC_VERIFIED, E_RELEASE_NON_UNIVERSAL_EVIDENCE, RELEASE_BUNDLE_ADMISSION_DOMAIN, RELEASE_BUNDLE_ADMISSION_SCHEMA};
pub use witness::certify_option_b_export_witness;

const MAX_AST_MATERIALIZE_DEPTH: usize = 512;

/// Configuration for optional live triple-kernel replay (`--live-replay`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveReplayConfig {
    pub lean_bin: PathBuf,
    pub timeout_ms: u64,
}

impl LiveReplayConfig {
    pub fn pinned_default(timeout_ms: u64) -> Self {
        Self { lean_bin: PathBuf::from(DEFAULT_LEAN_BIN), timeout_ms }
    }
}

/// Standalone request for [`verify_option_b_export_standalone`].
///
/// All artifact, SSA, and theorem-def expectations are required consumer-pinned inputs;
/// `verify_option_b_export_standalone` never infers or defaults them from untrusted NDJSON.
#[derive(Clone, Debug)]
pub struct OptionBStandaloneRequest<'a> {
    pub raw_ndjson: &'a [u8],
    pub manifest_json: &'a str,
    pub pubkey: &'a LmsPublicKey,
    pub resolved_sw_imports: &'a [SwImportId],
    pub target_theorem: &'a str,
    pub artifact_def_name: &'a str,
    pub artifact_len: usize,
    pub artifact_chunked: bool,
    pub expected_candidate_ssa_blake3: &'a str,
    pub expected_artifact_blake3: &'a str,
    pub expected_prop_merkle_blake3: Option<&'a str>,
    pub obligation_sexp: Option<&'a str>,
    /// Consumer-supplied `.nssa` source (`--ssa <FILE.nssa>`); parsed independently to derive
    /// canonical `StoreWorldProg` and `StoreWorldEntryPre` value bindings (Soundness Audit C1).
    pub ssa_source: Option<&'a str>,
    /// Optional explicit `StoreWorldProg` def name (auto-detected from target theorem if omitted).
    pub prog_def_name: Option<&'a str>,
    /// Optional explicit `StoreWorldEntryPre` def name (auto-detected from target theorem if omitted).
    pub entry_pre_def_name: Option<&'a str>,
    /// Optional behavioral spec declaration name (`--spec-def <NAME>`) paired with `spec_ast_blake3`.
    pub spec_def_name: Option<&'a str>,
    /// Optional frozen behavioral spec AST digest (`--spec-ast-blake3 <HEX>`).
    pub spec_ast_blake3: Option<&'a str>,
    /// When true (`--require-spec-verified`), fail closed unless `VerificationDepth::SpecVerified`.
    pub require_spec_verified: bool,
    pub live_replay: Option<&'a LiveReplayConfig>,
}

/// Sealed Option B export verification verdict (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedOptionBExportWitness {
    status: &'static str,
    admitted: bool,
    verified: bool,
    verification_mode: &'static str,
    verification_depth: VerificationDepth,
    live_replayed: bool,
    independent_kernel_verified: bool,
    trust_model: Option<&'static str>,
    target_theorem: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    candidate_ssa_blake3: String,
    artifact_blake3: String,
    manifest_blake3: String,
    export_blake3: String,
    base_closure_id: &'static str,
    base_closure_blake3: String,
    target_theorem_ast_blake3: String,
    export_format_version: String,
    dag_decl_count: usize,
    dag_top_level_decl_count: usize,
    axioms: Vec<String>,
    lms_leaf_index_q: u32,
    nanoda_stack_size_bytes: Option<u64>,
    nanoda_declarations_checked: Option<usize>,
    con_ron_declarations_checked: Option<usize>,
    leanchecker_paranoid_passed: Option<bool>,
    proven_execution_bound: Option<CertifiedExecutionBound>,
}

impl VerifiedOptionBExportWitness {
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verification_mode(&self) -> &'static str { self.verification_mode }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub fn target_theorem(&self) -> &str { &self.target_theorem }
    pub fn export_blake3(&self) -> &str { &self.export_blake3 }
    pub fn target_theorem_ast_blake3(&self) -> &str { &self.target_theorem_ast_blake3 }
    pub fn proven_execution_bound(&self) -> Option<&CertifiedExecutionBound> { self.proven_execution_bound.as_ref() }
}

fn collect_ast_const_names(expr: &OptionBExprAst) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut stack = vec![expr];
    while let Some(cur) = stack.pop() {
        match cur {
            OptionBExprAst::Const(name) => {
                out.insert(name.clone());
            }
            OptionBExprAst::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            OptionBExprAst::Lam { ty, body } | OptionBExprAst::ForallE { ty, body } => {
                stack.push(ty);
                stack.push(body);
            }
            OptionBExprAst::LetE { ty, val, body } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            OptionBExprAst::Proj { type_name, idx: _, struct_expr } => {
                out.insert(type_name.clone());
                stack.push(struct_expr);
            }
            OptionBExprAst::BVar(_)
            | OptionBExprAst::Sort(_)
            | OptionBExprAst::NatVal(_)
            | OptionBExprAst::StrVal(_) => {}
        }
    }
    out
}

fn expr_references_const(expr: &OptionBExprAst, target_const: &str) -> bool {
    collect_ast_const_names(expr).contains(target_const)
}

/// Replay a signed statement. Only `certify_store_world_export` can issue a consumer receipt.
pub fn verify_option_b_export_with_binding(
    raw_ndjson: &[u8],
    manifest_json: &str,
    pubkey: &LmsPublicKey,
    resolved_sw_imports: &[SwImportId],
    binding: &OptionBTargetBinding,
    expected_prop: &OptionBExprAst,
    live_replay: Option<&LiveReplayConfig>,
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let manifest = verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports)
        .map_err(WitnessCheckError::from_denial)?;
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let closure_b3 = pinned_base.closure_blake3();
    let OptionBTargetBinding {
        spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3,
        ref theorem_name, ref expected_defs,
    } = *binding;

    if manifest.spec_id() != &spec_id || manifest.contract_id() != &contract_id || manifest.abi_id() != &abi_id || manifest.semantics_closure_blake3() != &closure_b3 {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "LMS manifest identity or semantics_closure_blake3 disagrees with compiled_in_store_world() / binding"));
    }
    let mut matched_referenced_artifact = false;
    for OptionBExpectedDef { name, expected } in expected_defs {
        if let OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list: _,
            expected_blake3,
            expected_len: _,
        } = *expected
        {
            if !expr_references_const(expected_prop, name) {
                return Err(werr(
                    "E_OPTB_ARTIFACT_DEF_UNREFERENCED",
                    format!("target theorem `{theorem_name}` type AST does not reference artifact byte-list def `{name}`"),
                ));
            }
            if expected_blake3 == artifact_blake3 {
                matched_referenced_artifact = true;
            }
        }
    }
    if !matched_referenced_artifact {
        return Err(werr(
            "E_OPTB_MISSING_ARTIFACT_BYTE_DEF",
            "OptionBTargetBinding must include a referenced ByteListMatchingBlake3 expected_def matching artifact_blake3",
        ));
    }
    // Even a signed theorem supplied by the caller is not a consumer-generated obligation.
    let verified_export = verify_option_b_export(
        raw_ndjson,
        binding,
        expected_prop,
        &pinned_base,
    )
    .map_err(WitnessCheckError::from_denial)?;
    if manifest.target_theorem_ast_blake3() != &verified_export.target_theorem_ast_blake3() || manifest.semantics_closure_blake3() != &verified_export.base_closure_blake3() {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "LMS manifest target_theorem_ast_blake3 disagrees with exported DAG"));
    }
    let replay_verdict = match live_replay {
        Some(cfg) => {
            let LiveReplayConfig { ref lean_bin, timeout_ms } = *cfg;
            let strict_trust = LeanTrustOptions { expected_lean_blake3: None, expected_libleanshared_blake3: None, expected_lean_sha256: None, expected_libleanshared_sha256: None, allow_unpinned_lean: false, allow_unpinned_semantics: false, expected_source_closure: None, expected_olean_blake3: BTreeMap::new(), require_pinned_oleans: false, allow_unpinned_base_cache: false };
            let toolchain = PinnedToolchain::verify(lean_bin, &strict_trust).map_err(WitnessCheckError::from_denial)?;
            let verdict = replay_option_b_export_triple_kernel(&verified_export, &toolchain, timeout_ms).map_err(WitnessCheckError::from_denial)?;
            if verdict.trust_model() != RELEASE_TRUST_MODEL || verdict.nanoda_stack_size_bytes() != RELEASE_NANODA_STACK_BYTES || !verdict.leanchecker_paranoid_passed() {
                return Err(werr("E_OPTB_REPLAY_POLICY", "triple-kernel replay verdict violated pinned policy"));
            }
            Some(verdict)
        }
        None => None,
    };

    let (status, admitted, verified, verification_mode, live_replayed, independent_kernel_verified, trust_model, nan_stack, nan_decls, con_decls, par_ok) = match replay_verdict {
        Some(v) => ("statement_replayed", false, false, TRIPLE_KERNEL_LIVE_REPLAYED_MODE, true, true, Some(v.trust_model()), Some(v.nanoda_stack_size_bytes()), Some(v.nanoda_declarations_checked()), Some(v.con_ron_declarations_checked()), Some(v.leanchecker_paranoid_passed())),
        None => (OFFLINE_FORMAT_VALIDATED_STATUS, false, false, EXPORT_DAG_UNREPLAYED_MODE, false, false, None, None, None, None, None),
    };

    Ok(VerifiedOptionBExportWitness {
        status,
        admitted,
        verified,
        verification_mode,
        verification_depth: verified_export.verification_depth(),
        live_replayed,
        independent_kernel_verified,
        trust_model,
        target_theorem: theorem_name.clone(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        candidate_ssa_blake3: encode_hex(&candidate_ssa_blake3),
        artifact_blake3: encode_hex(&artifact_blake3),
        manifest_blake3: manifest.manifest_blake3_hex().to_string(),
        export_blake3: encode_hex(&verified_export.export_blake3()),
        base_closure_id: pinned_base.closure_id(),
        base_closure_blake3: encode_hex(&verified_export.base_closure_blake3()),
        target_theorem_ast_blake3: encode_hex(&verified_export.target_theorem_ast_blake3()),
        export_format_version: verified_export.format_version().to_string(),
        dag_decl_count: verified_export.dag_decl_count(),
        dag_top_level_decl_count: verified_export.dag_top_level_decl_count(),
        axioms: verified_export.axioms().to_vec(),
        lms_leaf_index_q: manifest.lms_signature().leaf_index_q(),
        nanoda_stack_size_bytes: nan_stack,
        nanoda_declarations_checked: nan_decls,
        con_ron_declarations_checked: con_decls,
        leanchecker_paranoid_passed: par_ok,
        proven_execution_bound: None,
    })
}

#[derive(Clone, Debug)]
enum LiteLevel { Zero, Succ(u64), Other }

#[derive(Clone, Debug)]
enum LiteExpr {
    BVar(u64), Sort(u64), Const(u64), App(u64, u64), Lam(u64, u64), ForallE(u64, u64),
    LetE(u64, u64, u64), Proj(u64, u64, u64), NatVal(String), StrVal(String), MData(u64),
}

struct LiteNdjsonIndex {
    names: BTreeMap<u64, String>,
    levels: BTreeMap<u64, LiteLevel>,
    exprs: BTreeMap<u64, LiteExpr>,
    theorems: BTreeMap<String, u64>,
    defs: BTreeMap<String, u64>,
}

impl LiteNdjsonIndex {
    fn scan(raw_bytes: &[u8]) -> Result<Self, WitnessCheckError> {
        let mut names = BTreeMap::from([(0u64, String::new())]);
        let mut levels = BTreeMap::from([(0u64, LiteLevel::Zero)]);
        let (mut exprs, mut theorems, mut defs) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        for (idx, line_res) in BufReader::new(raw_bytes).lines().enumerate() {
            let line_no = idx.saturating_add(1);
            let line = line_res.map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("NDJSON read line {line_no}: {e}")))?;
            let trimmed = line.trim();
            if trimmed.is_empty() { continue; }
            let item = parse_strict_json_object(trimmed)
                .map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("strict NDJSON line {line_no}: {e:?}")))?;
            if let Some(id) = item.get("in").and_then(serde_json::Value::as_u64) {
                let next = item.get("str").and_then(|p| {
                    let pre = names.get(&p.get("pre")?.as_u64()?)?;
                    let seg = p.get("str")?.as_str()?;
                    Some(if pre.is_empty() { seg.to_string() } else { format!("{pre}.{seg}") })
                }).or_else(|| item.get("num").and_then(|p| {
                    let pre = names.get(&p.get("pre")?.as_u64()?)?;
                    let n = p.get("i")?.as_u64()?;
                    Some(if pre.is_empty() { format!("#{n}") } else { format!("{pre}.#{n}") })
                }));
                if let Some(full) = next { names.insert(id, full); }
            } else if let Some(il) = item.get("il").and_then(serde_json::Value::as_u64) {
                levels.insert(il, item.get("succ").and_then(serde_json::Value::as_u64).map_or(LiteLevel::Other, LiteLevel::Succ));
            } else if let Some(ie) = item.get("ie").and_then(serde_json::Value::as_u64) {
                if let Some(e) = parse_lite_expr(&item) { exprs.insert(ie, e); }
            } else if let Some(thm) = item.get("thm") {
                if let (Some(nid), Some(ty)) = (thm.get("name").and_then(serde_json::Value::as_u64), thm.get("type").and_then(serde_json::Value::as_u64)) {
                    if let Some(name) = names.get(&nid) {
                        if theorems.insert(name.clone(), ty).is_some() {
                            return Err(werr("E_OPTB_EXPORT_INVALID", format!("duplicate theorem `{name}` in NDJSON")));
                        }
                    }
                }
            } else if let Some(def) = item.get("def") {
                if let (Some(nid), Some(ty)) = (def.get("name").and_then(serde_json::Value::as_u64), def.get("type").and_then(serde_json::Value::as_u64)) {
                    if let Some(name) = names.get(&nid) {
                        if defs.insert(name.clone(), ty).is_some() {
                            return Err(werr("E_OPTB_EXPORT_INVALID", format!("duplicate def `{name}` in NDJSON")));
                        }
                    }
                }
            }
        }
        Ok(Self { names, levels, exprs, theorems, defs })
    }

    fn expr_is_const(&self, id: u64, expected_name: &str) -> bool {
        let stripped = self.strip_mdata(id);
        if let Some(LiteExpr::Const(nid)) = self.exprs.get(&stripped) {
            self.names.get(nid).is_some_and(|n| n == expected_name)
        } else {
            false
        }
    }

    fn strip_mdata(&self, mut id: u64) -> u64 {
        for _ in 0..64 {
            if let Some(LiteExpr::MData(inner)) = self.exprs.get(&id) { id = *inner; } else { break; }
        }
        id
    }

    fn level_to_nat(&self, mut id: u64) -> Option<u64> {
        let mut depth = 0u64;
        for _ in 0..64 {
            match self.levels.get(&id)? {
                LiteLevel::Zero => return Some(depth),
                LiteLevel::Succ(inner) => { depth = depth.saturating_add(1); id = *inner; }
                LiteLevel::Other => return None,
            }
        }
        None
    }

    fn materialize_ast(&self, id: u64, depth: usize) -> Option<OptionBExprAst> {
        if depth > MAX_AST_MATERIALIZE_DEPTH {
            return None;
        }
        let next_d = depth.saturating_add(1);
        match self.exprs.get(&self.strip_mdata(id))? {
            LiteExpr::BVar(idx) => Some(OptionBExprAst::BVar(*idx)),
            LiteExpr::Sort(lvl) => Some(OptionBExprAst::Sort(self.level_to_nat(*lvl)?)),
            LiteExpr::Const(nid) => Some(OptionBExprAst::Const(self.names.get(nid)?.clone())),
            LiteExpr::App(f, a) => Some(OptionBExprAst::app(self.materialize_ast(*f, next_d)?, self.materialize_ast(*a, next_d)?)),
            LiteExpr::Lam(ty, body) => Some(OptionBExprAst::Lam { ty: Box::new(self.materialize_ast(*ty, next_d)?), body: Box::new(self.materialize_ast(*body, next_d)?) }),
            LiteExpr::ForallE(ty, body) => Some(OptionBExprAst::ForallE { ty: Box::new(self.materialize_ast(*ty, next_d)?), body: Box::new(self.materialize_ast(*body, next_d)?) }),
            LiteExpr::LetE(ty, val, body) => Some(OptionBExprAst::LetE { ty: Box::new(self.materialize_ast(*ty, next_d)?), val: Box::new(self.materialize_ast(*val, next_d)?), body: Box::new(self.materialize_ast(*body, next_d)?) }),
            LiteExpr::Proj(tn, idx, st) => Some(OptionBExprAst::Proj { type_name: self.names.get(tn)?.clone(), idx: *idx, struct_expr: Box::new(self.materialize_ast(*st, next_d)?) }),
            LiteExpr::NatVal(s) => Some(OptionBExprAst::NatVal(s.clone())),
            LiteExpr::StrVal(s) => Some(OptionBExprAst::StrVal(s.clone())),
            LiteExpr::MData(inner) => self.materialize_ast(*inner, next_d),
        }
    }
}

fn parse_lite_expr(item: &serde_json::Value) -> Option<LiteExpr> {
    if let Some(b) = item.get("bvar").and_then(serde_json::Value::as_u64) { return Some(LiteExpr::BVar(b)); }
    if let Some(s) = item.get("sort").and_then(serde_json::Value::as_u64) { return Some(LiteExpr::Sort(s)); }
    if let Some(c) = item.get("const") { return Some(LiteExpr::Const(c.get("name")?.as_u64()?)); }
    if let Some(a) = item.get("app") { return Some(LiteExpr::App(a.get("fn")?.as_u64()?, a.get("arg")?.as_u64()?)); }
    if let Some(l) = item.get("lam") { return Some(LiteExpr::Lam(l.get("type")?.as_u64()?, l.get("body")?.as_u64()?)); }
    if let Some(f) = item.get("forallE") { return Some(LiteExpr::ForallE(f.get("type")?.as_u64()?, f.get("body")?.as_u64()?)); }
    if let Some(l) = item.get("letE") { return Some(LiteExpr::LetE(l.get("type")?.as_u64()?, l.get("value")?.as_u64()?, l.get("body")?.as_u64()?)); }
    if let Some(p) = item.get("proj") { return Some(LiteExpr::Proj(p.get("typeName")?.as_u64()?, p.get("idx")?.as_u64()?, p.get("struct")?.as_u64()?)); }
    if let Some(n) = item.get("natVal").and_then(serde_json::Value::as_str) { return Some(LiteExpr::NatVal(n.to_string())); }
    if let Some(s) = item.get("strVal").and_then(serde_json::Value::as_str) { return Some(LiteExpr::StrVal(s.to_string())); }
    if let Some(m) = item.get("mdata") { return Some(LiteExpr::MData(m.get("expr")?.as_u64()?)); }
    None
}

/// Standalone CLI/library entrypoint verifying an Option B NDJSON export via LMS manifest +
/// `OptionBPinnedBaseClosure::compiled_in_store_world()` + explicit consumer-pinned artifact/SSA
/// expectations + optional `--live-replay`.
pub fn verify_option_b_export_standalone(
    req: &OptionBStandaloneRequest<'_>,
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let OptionBStandaloneRequest {
        raw_ndjson,
        manifest_json,
        pubkey,
        resolved_sw_imports,
        target_theorem,
        artifact_def_name,
        artifact_len,
        artifact_chunked,
        expected_candidate_ssa_blake3,
        expected_artifact_blake3,
        expected_prop_merkle_blake3,
        obligation_sexp,
        ssa_source,
        prog_def_name,
        entry_pre_def_name,
        spec_def_name,
        spec_ast_blake3,
        require_spec_verified,
        live_replay,
    } = *req;

    let manifest = verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports)
        .map_err(WitnessCheckError::from_denial)?;
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    if manifest.semantics_closure_blake3() != &pinned_base.closure_blake3() {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "manifest semantics_closure_blake3 disagrees with compiled_in_store_world()"));
    }
    if target_theorem.trim().is_empty() {
        return Err(werr("E_OPTB_BINDING_MISMATCH", "target_theorem must be non-empty"));
    }
    if artifact_def_name.trim().is_empty() {
        return Err(werr("E_OPTB_BINDING_MISMATCH", "artifact_def_name must be non-empty"));
    }

    let candidate_ssa_blake3 = decode_strict_hex_32(expected_candidate_ssa_blake3, "candidate_ssa_blake3")?;
    let artifact_blake3 = decode_strict_hex_32(expected_artifact_blake3, "artifact_blake3")?;
    if let Some(prop_merkle_hex) = expected_prop_merkle_blake3 {
        let expected_prop_merkle = decode_strict_hex_32(prop_merkle_hex, "expected_prop_merkle")?;
        if &expected_prop_merkle != manifest.target_theorem_ast_blake3() {
            return Err(werr(
                "E_RELEASE_OPTB_MANIFEST_MISMATCH",
                "expected_prop_merkle disagrees with LMS-signed manifest target_theorem_ast_blake3",
            ));
        }
    }
    if let Some(raw_sexp) = obligation_sexp {
        let ob = BoundObligationSexp::parse_and_verify_against_manifest(raw_sexp, &manifest)
            .map_err(|e| werr(e.code, e.message))?;
        if ob.artifact_blake3() != &artifact_blake3 {
            return Err(werr(
                "E_OPTB_BINDING_MISMATCH",
                "expected_artifact_blake3 disagrees with verified obligation-sexp artifact_blake3",
            ));
        }
        if ob.target_theorem_ast_blake3() != manifest.target_theorem_ast_blake3() {
            return Err(werr(
                "E_RELEASE_OPTB_MANIFEST_MISMATCH",
                "obligation-sexp target_theorem_ast_blake3 disagrees with LMS manifest",
            ));
        }
    }
    if (prog_def_name.is_some() || entry_pre_def_name.is_some()) && ssa_source.is_none() {
        return Err(werr(
            "E_OPTB_BINDING_MISMATCH",
            "--prog-def and --entry-pre-def require --ssa <FILE.nssa>",
        ));
    }
    let spec_binding = match (spec_def_name, spec_ast_blake3) {
        (Some(name), Some(hex)) => {
            if name.trim().is_empty() {
                return Err(werr("E_OPTB_BINDING_MISMATCH", "--spec-def must be non-empty"));
            }
            let digest = decode_strict_hex_32(hex, "spec_ast_blake3")?;
            Some((name.to_string(), digest))
        }
        (Some(_), None) | (None, Some(_)) => {
            return Err(werr(
                "E_OPTB_BINDING_MISMATCH",
                "--spec-def and --spec-ast-blake3 must be supplied together",
            ));
        }
        (None, None) => None,
    };
    if raw_ndjson.is_empty() {
        return Err(werr("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty"));
    }

    let index = LiteNdjsonIndex::scan(raw_ndjson)?;
    let thm_ty_id = *index.theorems.get(target_theorem).ok_or_else(|| {
        werr("E_OPTB_THEOREM_MISSING", format!("target theorem `{target_theorem}` missing from Option B export NDJSON"))
    })?;
    let expected_prop = index.materialize_ast(thm_ty_id, 0).ok_or_else(|| {
        werr("E_OPTB_EXPORT_INVALID", format!("failed to materialize type AST for target theorem `{target_theorem}`"))
    })?;
    let referenced_consts = collect_ast_const_names(&expected_prop);
    if !referenced_consts.contains(artifact_def_name) {
        return Err(werr(
            "E_OPTB_ARTIFACT_DEF_UNREFERENCED",
            format!("target theorem `{target_theorem}` type AST does not reference consumer-pinned artifact def `{artifact_def_name}`"),
        ));
    }

    let mut expected_defs = Vec::with_capacity(referenced_consts.len().saturating_add(4));
    expected_defs.push(OptionBExpectedDef {
        name: artifact_def_name.to_string(),
        expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list: artifact_chunked,
            expected_blake3: artifact_blake3,
            expected_len: artifact_len,
        },
    });

    // Soundness Audit C1: when `--ssa` is supplied, independently parse `.nssa` inside the
    // trusted consumer, enforce `parsed.ssa_blake3() == candidate_ssa_blake3`, and bind the
    // canonical `StoreWorldProg` and `StoreWorldEntryPre` value ASTs via `ExactDefValueAst`.
    if let Some(ssa_src) = ssa_source {
        let parsed = parse_store_world_ssa_with_resolver(ssa_src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
            .map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("failed parsing --ssa source: {e:?}")))?;
        let parsed_ssa_b3 = decode_strict_hex_32(parsed.ssa_blake3(), "parsed_ssa_blake3")?;
        if parsed_ssa_b3 != candidate_ssa_blake3 {
            return Err(werr(
                "E_OPTB_BINDING_MISMATCH",
                format!(
                    "parsed --ssa alpha-normalized BLAKE3 `{}` disagrees with expected candidate_ssa_blake3 `{expected_candidate_ssa_blake3}`",
                    parsed.ssa_blake3()
                ),
            ));
        }
        let prog_ast = store_world_prog_to_optb_ast(&parsed)
            .map_err(WitnessCheckError::from_denial)?;
        let entry_pre_ast = store_world_entry_pre_to_optb_ast(parsed.entry_pre())
            .map_err(WitnessCheckError::from_denial)?;

        if let Some(name) = prog_def_name {
            if !referenced_consts.contains(name) {
                return Err(werr(
                    "E_OPTB_BINDING_MISMATCH",
                    format!(
                        "target theorem `{target_theorem}` does not reference consumer-pinned --prog-def `{name}` (inlining StoreWorldProg to bypass --ssa binding is forbidden)"
                    ),
                ));
            }
            expected_defs.push(OptionBExpectedDef {
                name: name.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(prog_ast),
            });
        } else {
            let mut prog_matches = 0usize;
            for cname in &referenced_consts {
                if index.defs.get(cname).is_some_and(|&ty_id| {
                    index.expr_is_const(ty_id, "X86_64StoreWorldSem.StoreWorldProg")
                }) {
                    expected_defs.push(OptionBExpectedDef {
                        name: cname.clone(),
                        expected: OptionBExpectedDefValue::ExactDefValueAst(prog_ast.clone()),
                    });
                    prog_matches = prog_matches.saturating_add(1);
                }
            }
            if prog_matches == 0 {
                return Err(werr(
                    "E_OPTB_BINDING_MISMATCH",
                    format!(
                        "--ssa was supplied but target theorem `{target_theorem}` references zero X86_64StoreWorldSem.StoreWorldProg defs (inlining StoreWorldProg to bypass --ssa binding is forbidden)"
                    ),
                ));
            }
        }
        if let Some(name) = entry_pre_def_name {
            if !referenced_consts.contains(name) {
                return Err(werr(
                    "E_OPTB_BINDING_MISMATCH",
                    format!(
                        "target theorem `{target_theorem}` does not reference consumer-pinned --entry-pre-def `{name}` (inlining StoreWorldEntryPre to bypass --ssa binding is forbidden)"
                    ),
                ));
            }
            expected_defs.push(OptionBExpectedDef {
                name: name.to_string(),
                expected: OptionBExpectedDefValue::ExactDefValueAst(entry_pre_ast),
            });
        } else {
            let mut entry_pre_matches = 0usize;
            for cname in &referenced_consts {
                if index.defs.get(cname).is_some_and(|&ty_id| {
                    index.expr_is_const(ty_id, "X86_64StoreWorldSem.StoreWorldEntryPre")
                }) {
                    expected_defs.push(OptionBExpectedDef {
                        name: cname.clone(),
                        expected: OptionBExpectedDefValue::ExactDefValueAst(entry_pre_ast.clone()),
                    });
                    entry_pre_matches = entry_pre_matches.saturating_add(1);
                }
            }
            if entry_pre_matches == 0 {
                return Err(werr(
                    "E_OPTB_BINDING_MISMATCH",
                    format!(
                        "--ssa was supplied but target theorem `{target_theorem}` references zero X86_64StoreWorldSem.StoreWorldEntryPre defs (inlining StoreWorldEntryPre to bypass --ssa binding is forbidden)"
                    ),
                ));
            }
        }
    }

    if let Some((spec_name, expected_ast_blake3)) = spec_binding {
        expected_defs.push(OptionBExpectedDef {
            name: spec_name,
            expected: OptionBExpectedDefValue::BehavioralSpecAstDigest { expected_ast_blake3 },
        });
    }

    let binding = OptionBTargetBinding {
        spec_id: *manifest.spec_id(),
        contract_id: *manifest.contract_id(),
        abi_id: *manifest.abi_id(),
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: target_theorem.to_string(),
        expected_defs,
    };
    let witness = verify_option_b_export_with_binding(
        raw_ndjson,
        manifest_json,
        pubkey,
        resolved_sw_imports,
        &binding,
        &expected_prop,
        live_replay,
    )?;
    if require_spec_verified {
        return Err(werr(
            E_OPTB_SPEC_VERIFICATION_REQUIRED,
            "a signed statement or companion pin is not an execution proof; require a live consumer-built refinement",
        ));
    }
    Ok(witness)
}
