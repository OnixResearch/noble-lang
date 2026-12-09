#![forbid(unsafe_code)]
//! Standalone Out-of-Tree Option B NDJSON Export Checker (`verify-option-b-export`).
//!
//! Verifies an SP 800-208 LMS-signed `SpecProfileManifest` against a caller-pinned
//! `&LmsPublicKey`, checks `OptionBExportDag` against
//! `OptionBPinnedBaseClosure::compiled_in_store_world()` via `noble-pcc`, enforces exact
//! cryptographic binding of `target_theorem_ast_blake3` and `semantics_closure_blake3`,
//! and optionally replays live across all 3 independent kernels (`nanoda_bin` strict 8 MiB
//! + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh --from-export`).

use std::collections::BTreeMap;
use std::io::{BufRead as _, BufReader};
use std::path::PathBuf;

use noble_pcc::pcc_elf::{LeanTrustOptions, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey};
use noble_pcc::release::custody::{
    PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
};
use noble_pcc::release::option_b_sandbox::{
    replay_option_b_export_triple_kernel, verify_option_b_export, OptionBExpectedDef,
    OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBTargetBinding,
    OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA,
};
use noble_pcc::release::spec_manifest::verify_spec_profile_manifest_json;
use noble_ssa::nssa_call_ir::parse_strict_json_object;
use noble_ssa::os_roles::SwImportId;
use serde::Serialize;

use crate::{
    decode_strict_hex_32, werr, WitnessCheckError, EXPORT_DAG_UNREPLAYED_MODE,
    TRIPLE_KERNEL_LIVE_REPLAYED_MODE,
};

const MAX_AST_MATERIALIZE_DEPTH: usize = 512;
const MAX_LIST_COUNT_STEPS: usize = 2_000_000;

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
#[derive(Clone, Debug)]
pub struct OptionBStandaloneRequest<'a> {
    pub raw_ndjson: &'a [u8],
    pub manifest_json: &'a str,
    pub pubkey: &'a LmsPublicKey,
    pub resolved_sw_imports: &'a [SwImportId],
    pub target_theorem: &'a str,
    pub artifact_def_override: Option<&'a str>,
    pub artifact_len_override: Option<usize>,
    pub artifact_chunked_override: Option<bool>,
    pub candidate_ssa_override: Option<&'a str>,
    pub artifact_blake3_override: Option<&'a str>,
    pub live_replay: Option<&'a LiveReplayConfig>,
}

/// Sealed Option B export verification verdict (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedOptionBExportWitness {
    status: &'static str,
    verified: bool,
    verification_mode: &'static str,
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
}

impl VerifiedOptionBExportWitness {
    pub const fn verification_mode(&self) -> &'static str { self.verification_mode }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub fn target_theorem(&self) -> &str { &self.target_theorem }
    pub fn export_blake3(&self) -> &str { &self.export_blake3 }
    pub fn target_theorem_ast_blake3(&self) -> &str { &self.target_theorem_ast_blake3 }
}

/// Authoritative Option B NDJSON export verifier against LMS manifest + `compiled_in_store_world()`.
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
        ref theorem_name, expected_defs: _,
    } = *binding;

    if manifest.spec_id() != &spec_id || manifest.contract_id() != &contract_id || manifest.abi_id() != &abi_id || manifest.semantics_closure_blake3() != &closure_b3 {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "LMS manifest identity or semantics_closure_blake3 disagrees with compiled_in_store_world() / binding"));
    }
    let verified_export = verify_option_b_export(raw_ndjson, binding, expected_prop, &pinned_base).map_err(WitnessCheckError::from_denial)?;
    if manifest.target_theorem_ast_blake3() != &verified_export.target_theorem_ast_blake3() || manifest.semantics_closure_blake3() != &verified_export.base_closure_blake3() {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "LMS manifest target_theorem_ast_blake3 disagrees with exported DAG"));
    }
    let replay_verdict = match live_replay {
        Some(cfg) => {
            let LiveReplayConfig { ref lean_bin, timeout_ms } = *cfg;
            let toolchain = PinnedToolchain::verify(lean_bin, &LeanTrustOptions::default()).map_err(WitnessCheckError::from_denial)?;
            let verdict = replay_option_b_export_triple_kernel(&verified_export, &toolchain, timeout_ms).map_err(WitnessCheckError::from_denial)?;
            if verdict.trust_model() != RELEASE_TRUST_MODEL || verdict.nanoda_stack_size_bytes() != RELEASE_NANODA_STACK_BYTES || !verdict.leanchecker_paranoid_passed() {
                return Err(werr("E_OPTB_REPLAY_POLICY", "triple-kernel replay verdict violated pinned policy"));
            }
            Some(verdict)
        }
        None => None,
    };

    let (verification_mode, live_replayed, independent_kernel_verified, trust_model, nan_stack, nan_decls, con_decls, par_ok) =
        match replay_verdict {
            Some(v) => (
                TRIPLE_KERNEL_LIVE_REPLAYED_MODE, true, true, Some(v.trust_model()),
                Some(v.nanoda_stack_size_bytes()), Some(v.nanoda_declarations_checked()),
                Some(v.con_ron_declarations_checked()), Some(v.leanchecker_paranoid_passed()),
            ),
            None => (EXPORT_DAG_UNREPLAYED_MODE, false, false, None, None, None, None, None),
        };

    Ok(VerifiedOptionBExportWitness {
        status: "verified",
        verified: true,
        verification_mode,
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
    defs: BTreeMap<String, (u64, u64)>,
}

impl LiteNdjsonIndex {
    fn scan(raw_bytes: &[u8]) -> Result<Self, WitnessCheckError> {
        let mut names = BTreeMap::from([(0u64, String::new())]);
        let mut levels = BTreeMap::from([(0u64, LiteLevel::Zero)]);
        let (mut exprs, mut theorems, mut defs) = (BTreeMap::new(), BTreeMap::new(), BTreeMap::new());
        for (idx, line_res) in BufReader::new(raw_bytes).lines().enumerate() {
            let line = line_res.map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("NDJSON read line {}: {e}", idx + 1)))?;
            let trimmed = line.trim();
            if trimmed.is_empty() { continue; }
            let item = parse_strict_json_object(trimmed)
                .map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("strict NDJSON line {}: {e:?}", idx + 1)))?;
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
                    if let Some(name) = names.get(&nid) { theorems.insert(name.clone(), ty); }
                }
            } else if let Some(def) = item.get("def") {
                if let (Some(nid), Some(ty), Some(val)) = (
                    def.get("name").and_then(serde_json::Value::as_u64),
                    def.get("type").and_then(serde_json::Value::as_u64),
                    def.get("value").and_then(serde_json::Value::as_u64),
                ) {
                    if let Some(name) = names.get(&nid) { defs.insert(name.clone(), (ty, val)); }
                }
            }
        }
        Ok(Self { names, levels, exprs, theorems, defs })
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
                LiteLevel::Succ(inner) => { depth += 1; id = *inner; }
                LiteLevel::Other => return None,
            }
        }
        None
    }

    fn expr_as_str_val(&self, id: u64) -> Option<&str> {
        match self.exprs.get(&self.strip_mdata(id)) { Some(LiteExpr::StrVal(s)) => Some(s.as_str()), _ => None }
    }

    fn materialize_ast(&self, id: u64, depth: usize) -> Option<OptionBExprAst> {
        if depth > MAX_AST_MATERIALIZE_DEPTH {
            return None;
        }
        match self.exprs.get(&self.strip_mdata(id))? {
            LiteExpr::BVar(idx) => Some(OptionBExprAst::BVar(*idx)),
            LiteExpr::Sort(lvl) => Some(OptionBExprAst::Sort(self.level_to_nat(*lvl)?)),
            LiteExpr::Const(nid) => Some(OptionBExprAst::Const(self.names.get(nid)?.clone())),
            LiteExpr::App(f, a) => Some(OptionBExprAst::app(self.materialize_ast(*f, depth + 1)?, self.materialize_ast(*a, depth + 1)?)),
            LiteExpr::Lam(ty, body) => Some(OptionBExprAst::Lam { ty: Box::new(self.materialize_ast(*ty, depth + 1)?), body: Box::new(self.materialize_ast(*body, depth + 1)?) }),
            LiteExpr::ForallE(ty, body) => Some(OptionBExprAst::ForallE { ty: Box::new(self.materialize_ast(*ty, depth + 1)?), body: Box::new(self.materialize_ast(*body, depth + 1)?) }),
            LiteExpr::LetE(ty, val, body) => Some(OptionBExprAst::LetE { ty: Box::new(self.materialize_ast(*ty, depth + 1)?), val: Box::new(self.materialize_ast(*val, depth + 1)?), body: Box::new(self.materialize_ast(*body, depth + 1)?) }),
            LiteExpr::Proj(tn, idx, st) => Some(OptionBExprAst::Proj { type_name: self.names.get(tn)?.clone(), idx: *idx, struct_expr: Box::new(self.materialize_ast(*st, depth + 1)?) }),
            LiteExpr::NatVal(s) => Some(OptionBExprAst::NatVal(s.clone())),
            LiteExpr::StrVal(s) => Some(OptionBExprAst::StrVal(s.clone())),
            LiteExpr::MData(inner) => self.materialize_ast(*inner, depth + 1),
        }
    }

    fn is_const(&self, id: u64, expected: &str) -> bool {
        matches!(self.exprs.get(&self.strip_mdata(id)), Some(LiteExpr::Const(nid)) if self.names.get(nid).map(String::as_str) == Some(expected))
    }

    fn is_list_u8(&self, id: u64) -> bool {
        matches!(self.exprs.get(&self.strip_mdata(id)), Some(LiteExpr::App(f, a)) if self.is_const(*f, "List") && self.is_const(*a, "UInt8"))
    }

    fn is_chunked_list_u8(&self, id: u64) -> bool {
        matches!(self.exprs.get(&self.strip_mdata(id)), Some(LiteExpr::App(f, a)) if self.is_const(*f, "List") && self.is_list_u8(*a))
    }

    fn app_spine(&self, mut id: u64) -> (u64, Vec<u64>) {
        let mut args = Vec::new();
        for _ in 0..16 {
            let sid = self.strip_mdata(id);
            if let Some(LiteExpr::App(f, a)) = self.exprs.get(&sid) {
                args.push(*a);
                id = *f;
            } else {
                id = sid;
                break;
            }
        }
        args.reverse();
        (id, args)
    }

    fn count_list_elements(&self, root_val: u64, is_chunked: bool) -> Option<usize> {
        let mut total = 0usize;
        let mut queue = vec![(root_val, is_chunked)];
        let mut steps = 0usize;
        while let Some((mut cur, chunked)) = queue.pop() {
            loop {
                steps += 1;
                if steps > MAX_LIST_COUNT_STEPS { return None; }
                cur = self.strip_mdata(cur);
                if let Some(LiteExpr::Const(nid)) = self.exprs.get(&cur) {
                    if let Some(&(_, def_val)) = self.names.get(nid).and_then(|n| self.defs.get(n)) {
                        cur = def_val;
                        continue;
                    }
                }
                let (head, args) = self.app_spine(cur);
                if self.is_const(head, "List.nil") && args.len() == 1 { break; }
                if self.is_const(head, "List.cons") && args.len() == 3 {
                    if chunked { queue.push((args[1], false)); } else { total += 1; }
                    cur = args[2];
                } else {
                    return None;
                }
            }
        }
        Some(total)
    }

    fn discover_artifact_def(&self) -> Option<(String, bool, usize)> {
        for (name, &(ty, val)) in &self.defs {
            if self.is_list_u8(ty) {
                if let Some(len) = self.count_list_elements(val, false) { return Some((name.clone(), false, len)); }
            } else if self.is_chunked_list_u8(ty) {
                if let Some(len) = self.count_list_elements(val, true) { return Some((name.clone(), true, len)); }
            }
        }
        None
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
/// `OptionBPinnedBaseClosure::compiled_in_store_world()` + optional `--live-replay`.
pub fn verify_option_b_export_standalone(
    req: &OptionBStandaloneRequest<'_>,
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let OptionBStandaloneRequest {
        raw_ndjson, manifest_json, pubkey, resolved_sw_imports, target_theorem,
        artifact_def_override, artifact_len_override, artifact_chunked_override,
        candidate_ssa_override, artifact_blake3_override, live_replay,
    } = *req;

    let manifest = verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports)
        .map_err(WitnessCheckError::from_denial)?;
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    if manifest.semantics_closure_blake3() != &pinned_base.closure_blake3() {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "manifest semantics_closure_blake3 disagrees with compiled_in_store_world()"));
    }
    if raw_ndjson.is_empty() {
        return Err(werr("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty"));
    }

    let index = LiteNdjsonIndex::scan(raw_ndjson)?;
    let resolve_hash = |ov: Option<&str>, def_name: &str| -> Result<[u8; 32], WitnessCheckError> {
        match ov {
            Some(hex) => decode_strict_hex_32(hex, def_name),
            None => Ok(index.defs.get(def_name).and_then(|&(_, v)| index.expr_as_str_val(v))
                .and_then(|h| decode_strict_hex_32(h, def_name).ok()).unwrap_or([0u8; 32])),
        }
    };
    let candidate_ssa_blake3 = resolve_hash(candidate_ssa_override, OPTB_BINDING_DEF_CANDIDATE_SSA)?;
    let artifact_blake3 = resolve_hash(artifact_blake3_override, OPTB_BINDING_DEF_ARTIFACT)?;
    let expected_prop = index.theorems.get(target_theorem)
        .and_then(|&ty| index.materialize_ast(ty, 0))
        .unwrap_or(OptionBExprAst::Sort(0));

    let (art_def_name, is_chunked, art_len) = match artifact_def_override {
        Some(name) => {
            let found = index.defs.get(name).and_then(|&(ty, val)| {
                if index.is_list_u8(ty) { index.count_list_elements(val, false).map(|n| (false, n)) }
                else if index.is_chunked_list_u8(ty) { index.count_list_elements(val, true).map(|n| (true, n)) }
                else { None }
            });
            (name.to_string(), artifact_chunked_override.or_else(|| found.map(|(c, _)| c)).unwrap_or(false), artifact_len_override.or_else(|| found.map(|(_, n)| n)).unwrap_or(0))
        }
        None => match index.discover_artifact_def() {
            Some((n, c, l)) => (n, artifact_chunked_override.unwrap_or(c), artifact_len_override.unwrap_or(l)),
            None => ("__missing_artifact_byte_def__".to_string(), artifact_chunked_override.unwrap_or(false), artifact_len_override.unwrap_or(0)),
        },
    };

    let binding = OptionBTargetBinding {
        spec_id: *manifest.spec_id(),
        contract_id: *manifest.contract_id(),
        abi_id: *manifest.abi_id(),
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: target_theorem.to_string(),
        expected_defs: vec![OptionBExpectedDef {
            name: art_def_name,
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: is_chunked,
                expected_blake3: artifact_blake3,
                expected_len: art_len,
            },
        }],
    };
    verify_option_b_export_with_binding(raw_ndjson, manifest_json, pubkey, resolved_sw_imports, &binding, &expected_prop, live_replay)
}
