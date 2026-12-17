#![forbid(unsafe_code)]
//! Untrusted Invariant-Hint Synthesizer for Bounded & Nested `.nssa` Loops (`r[VCGN2-SYNTH-01]`).
//!
//! **Strict TCB & Honesty Invariants (`AGENTS.md §3`, Never-Regress #1, #15, #16):**
//! - This module lives strictly **OUTSIDE the TCB** (`trust_role == VCGEN_SYNTH_TRUST_ROLE`,
//!   `execution_admitted == false` on EVERY output).
//! - It emits **data-only** candidate `@inv` and `@decreases` annotation strings — NEVER
//!   authoritative Lean proof terms, tactics, theorem statements, or admission receipts.
//! - Every synthesized hint MUST be independently parsed, audited, and kernel-discharged by
//!   consumer-owned `noble_verify_core::vcgen_refine_pipeline` + Lean 4.35 / `NoStdLeanKernel`.
//! - Strictly `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`, ZERO `..` struct wildcards in
//!   digest/binding logic, ZERO `Deserialize` on witness/hint outputs.

use std::collections::{BTreeMap, BTreeSet};

use noble_pcc_elf_core::vc_cert_checker_core::{
    BvCongExpr, BvCongHyp, BvMaskFact, LiaVarDomain, LocalVcCheckReceipt, SliceWindow,
};
use noble_ssa::nssa_call_ir::{CalleeRegistry, LoadWidth, ScalarBinOp};
use noble_ssa::nssa_store_world_ir::{parse_store_world_ssa, MemRegionClass, StoreWorldStmt};
use noble_verify_core::vcgen_refine_pipeline::AnnotatedNssaSpec;
use serde::Serialize;

use crate::vc_cert_solver::{
    lift_fast_vc_bundle_to_lean4, solve_bv_congruence, solve_lia_farkas, solve_loop_inv_induct,
    solve_slice_disjoint_frame, BvCongruenceProblem, LiaFarkasProblem, LiftedLeanProof,
    LoopInvInductProblem, OwnedVcProofCert, SliceDisjointFrameProblem, SynthesizedFastVcBundle,
    VcSolveOutcome,
};

/// Schema identifier for untrusted synthesized loop-hint bundles.
pub const VCGEN_SYNTH_SCHEMA: &str = "noble-vcgen-synth-hints/v1";

/// Schema identifier for closed-loop Fast-VC proof-factory reports (strictly untrusted).
pub const VCGEN_FASTVC_FACTORY_SCHEMA: &str = "noble-fastvc-proof-factory/v2";

/// Fixed trust role recorded on every synthesizer output (strictly untrusted).
pub const VCGEN_SYNTH_TRUST_ROLE: &str = "untrusted_hint_synthesizer_zero_admission";

/// Domain separator for BLAKE3 digests over synthesized loop-hint bundles.
pub const VCGEN_SYNTH_DOMAIN: &str = "noble-vcgen-synth-hints/v1";

/// Fail-closed synthesis error (never silently emits bogus hints on malformed `.nssa`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VcGenSynthError {
    pub code: &'static str,
    pub message: String,
}

impl VcGenSynthError {
    fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

/// Candidate data-only `@inv` / `@decreases` hints synthesized for one bounded `.nssa` loop.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SynthesizedLoopHints {
    loop_idx: usize,
    parent_loop_idx: Option<usize>,
    nesting_depth: usize,
    iter_var: String,
    count_var: String,
    inv_clauses: Vec<String>,
    decreases_clause: String,
    is_lexicographic: bool,
    hint_blake3: String,
}

impl SynthesizedLoopHints {
    pub const fn loop_idx(&self) -> usize {
        self.loop_idx
    }
    pub const fn parent_loop_idx(&self) -> Option<usize> {
        self.parent_loop_idx
    }
    pub const fn nesting_depth(&self) -> usize {
        self.nesting_depth
    }
    pub fn iter_var(&self) -> &str {
        &self.iter_var
    }
    pub fn count_var(&self) -> &str {
        &self.count_var
    }
    pub fn inv_clauses(&self) -> &[String] {
        &self.inv_clauses
    }
    pub fn decreases_clause(&self) -> &str {
        &self.decreases_clause
    }
    pub const fn is_lexicographic(&self) -> bool {
        self.is_lexicographic
    }
    pub fn hint_blake3(&self) -> &str {
        &self.hint_blake3
    }
}

/// Complete untrusted invariant-hint synthesis output for one `.nssa` kernel.
/// ALWAYS carries `execution_admitted == false` and `trust_role == VCGEN_SYNTH_TRUST_ROLE`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SynthesizedKernelHints {
    schema: &'static str,
    trust_role: &'static str,
    execution_admitted: bool,
    fn_name: String,
    loop_hints: Vec<SynthesizedLoopHints>,
    annotated_nssa: String,
    bundle_blake3: String,
}

impl SynthesizedKernelHints {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn trust_role(&self) -> &'static str {
        self.trust_role
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub fn fn_name(&self) -> &str {
        &self.fn_name
    }
    pub fn loop_hints(&self) -> &[SynthesizedLoopHints] {
        &self.loop_hints
    }
    pub fn annotated_nssa(&self) -> &str {
        &self.annotated_nssa
    }
    pub fn bundle_blake3(&self) -> &str {
        &self.bundle_blake3
    }
}

#[derive(Clone, Debug)]
struct ParsedLoopNode {
    loop_idx: usize,
    parent_loop_idx: Option<usize>,
    nesting_depth: usize,
    ancestor_chain: Vec<usize>,
    header_line_idx: usize,
    indent: String,
    iter_var: String,
    count_var: String,
    has_child_loop: bool,
    direct_stores: Vec<(String, String, String)>,
    all_stores: Vec<(String, String, String)>,
    direct_loads: Vec<(String, String, String)>,
    in_loop_assignments: Vec<(String, String)>,
    mutated_vars: Vec<String>,
}

#[derive(Clone, Debug)]
enum PreDef {
    Const(u64),
    BitAndMask(u64),
    LoadU8,
    Other,
}

fn encode_hex_lower(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len().saturating_mul(2));
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

fn parse_u64_lit(raw: &str) -> Option<u64> {
    let t = raw.trim();
    if let Some(hex) = t.strip_prefix("0x").or_else(|| t.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).ok()
    } else {
        t.parse::<u64>().ok()
    }
}

fn hash_str_len_prefixed(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
    h.update(&[0u8]);
}

fn extract_fn_header_params(line: &str) -> Result<(String, Vec<(String, bool)>), VcGenSynthError> {
    let rest = line.strip_prefix("fn ").ok_or_else(|| {
        VcGenSynthError::new("E_SYNTH_PARSE", "expected `fn <name>(...) -> ... {`")
    })?;
    let open = rest
        .find('(')
        .ok_or_else(|| VcGenSynthError::new("E_SYNTH_PARSE", "fn header missing `(`"))?;
    let close = rest
        .find(')')
        .ok_or_else(|| VcGenSynthError::new("E_SYNTH_PARSE", "fn header missing `)`"))?;
    if close <= open {
        return Err(VcGenSynthError::new(
            "E_SYNTH_PARSE",
            "malformed parameter list in fn header",
        ));
    }
    let fn_name = rest[..open].trim().to_string();
    let params_raw = rest[open + 1..close].trim();
    let mut params = Vec::new();
    if !params_raw.is_empty() {
        for part in params_raw.split(',') {
            let p = part.trim();
            if let Some(buf_ident) = p.strip_prefix("buf.u8 ") {
                params.push((buf_ident.trim().to_string(), true));
            } else if let Some((ident, _ty)) = p.split_once(':') {
                params.push((ident.trim().to_string(), false));
            } else {
                params.push((p.to_string(), false));
            }
        }
    }
    Ok((fn_name, params))
}

fn rhs_const_or_mask(rhs: &str, defs: &BTreeMap<String, PreDef>) -> PreDef {
    let t = rhs.trim();
    if let Some(imm) = t.strip_prefix("const ") {
        return match parse_u64_lit(imm) {
            Some(c) => PreDef::Const(c),
            None => PreDef::Other,
        };
    }
    if t.starts_with("buf.load.u8 ") {
        return PreDef::LoadU8;
    }
    if let Some(ops_raw) = t.strip_prefix("i64.and ") {
        let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
        if ops.len() == 2 {
            if let Some(PreDef::Const(m)) = defs.get(ops[1]) {
                return PreDef::BitAndMask(*m);
            }
            if let Some(PreDef::Const(m)) = defs.get(ops[0]) {
                return PreDef::BitAndMask(*m);
            }
        }
    }
    PreDef::Other
}

fn infer_mask_closed_for_var(
    var: &str,
    in_loop_rhs: &[&str],
    defs: &BTreeMap<String, PreDef>,
) -> Option<u64> {
    if in_loop_rhs.is_empty() {
        return None;
    }
    // Candidate masks ordered from tightest to widest
    let mut candidates: Vec<u64> = vec![0xff, 0xffff, 0xffff_ffff];
    if let Some(PreDef::BitAndMask(m)) = defs.get(var) {
        if !candidates.contains(m) {
            candidates.insert(0, *m);
        }
    }
    for mask in candidates {
        let init_ok = match defs.get(var) {
            Some(PreDef::Const(c)) => (c & mask) == *c,
            Some(PreDef::BitAndMask(m)) => (m & mask) == *m,
            Some(PreDef::LoadU8) => (0xff & mask) == 0xff,
            _ => false,
        };
        if !init_ok {
            continue;
        }
        let all_steps_ok = in_loop_rhs.iter().all(|rhs| {
            let t = rhs.trim();
            if let Some(imm) = t.strip_prefix("const ") {
                return parse_u64_lit(imm).is_some_and(|c| (c & mask) == c);
            }
            if t.starts_with("buf.load.u8 ") {
                return (0xff & mask) == 0xff;
            }
            if let Some(ops_raw) = t.strip_prefix("i64.and ") {
                let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
                if ops.len() == 2 {
                    let l_ok = matches!(defs.get(ops[0]), Some(PreDef::Const(c)) if (c & mask) == *c)
                        || ops[0] == var;
                    let r_ok = matches!(defs.get(ops[1]), Some(PreDef::Const(c)) if (c & mask) == *c)
                        || ops[1] == var;
                    return l_ok || r_ok;
                }
            }
            if let Some(ops_raw) = t
                .strip_prefix("i64.xor ")
                .or_else(|| t.strip_prefix("i64.or "))
            {
                let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
                if ops.len() == 2 {
                    let closed = |op: &str| -> bool {
                        if op == var {
                            return true;
                        }
                        match defs.get(op) {
                            Some(PreDef::Const(c)) => (c & mask) == *c,
                            Some(PreDef::BitAndMask(m)) => (m & mask) == *m,
                            Some(PreDef::LoadU8) => (0xff & mask) == 0xff,
                            _ => false,
                        }
                    };
                    return closed(ops[0]) && closed(ops[1]);
                }
            }
            if let Some(ops_raw) = t.strip_prefix("i64.shr ") {
                let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
                if ops.len() == 2 {
                    if let Some(PreDef::Const(shift)) = defs.get(ops[1]) {
                        if *shift > 0 && *shift < 64 {
                            let max_bits = u64::MAX >> *shift;
                            return (max_bits & mask) == max_bits;
                        }
                    }
                }
            }
            false
        });
        if all_steps_ok {
            return Some(mask);
        }
    }
    None
}

fn compute_loop_hint_blake3(
    loop_idx: usize,
    parent_loop_idx: Option<usize>,
    nesting_depth: usize,
    iter_var: &str,
    count_var: &str,
    inv_clauses: &[String],
    decreases_clause: &str,
    is_lexicographic: bool,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(VCGEN_SYNTH_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(&(loop_idx as u64).to_le_bytes());
    match parent_loop_idx {
        Some(p) => {
            h.update(&[1u8]);
            h.update(&(p as u64).to_le_bytes());
        }
        None => {
            h.update(&[0u8]);
        }
    }
    h.update(&(nesting_depth as u64).to_le_bytes());
    hash_str_len_prefixed(&mut h, iter_var);
    hash_str_len_prefixed(&mut h, count_var);
    h.update(&(inv_clauses.len() as u64).to_le_bytes());
    for c in inv_clauses {
        hash_str_len_prefixed(&mut h, c);
    }
    hash_str_len_prefixed(&mut h, decreases_clause);
    h.update(&[u8::from(is_lexicographic)]);
    encode_hex_lower(h.finalize().as_bytes())
}

/// Synthesizes candidate data-only `@inv` and `@decreases` annotations for all bounded
/// (single, sequential multi-loop, and arbitrarily nested) `for` loops in `.nssa` source.
///
/// Any existing `@inv` / `@decreases` lines immediately preceding loops are replaced with the
/// freshly synthesized candidate clauses; `@pre`, `@post`, `@bound`, and the executable NSSA
/// body are preserved verbatim so `ssa_blake3` is invariant.
pub fn synthesize_loop_hints(nssa_source: &str) -> Result<SynthesizedKernelHints, VcGenSynthError> {
    // Strip existing `@inv` / `@decreases` directives so synthesis is idempotent on both
    // unannotated and partially annotated `.nssa` kernels.
    let mut clean_lines: Vec<String> = Vec::new();
    for raw_line in nssa_source.lines() {
        let trimmed = raw_line.split_once("//").map_or(raw_line, |(b, _)| b).trim();
        if trimmed == "@inv"
            || trimmed.starts_with("@inv ")
            || trimmed == "@decreases"
            || trimmed.starts_with("@decreases ")
        {
            continue;
        }
        clean_lines.push(raw_line.to_string());
    }

    let mut fn_name: Option<String> = None;
    let mut ro_buf: Option<String> = None;
    let mut out_buf: Option<String> = None;
    let mut loops: Vec<ParsedLoopNode> = Vec::new();
    let mut active_stack: Vec<(usize, usize)> = Vec::new();
    let mut brace_depth: usize = 0;
    let mut defs: BTreeMap<String, PreDef> = BTreeMap::new();
    let mut any_store_to_ro = false;

    for (line_idx, raw_line) in clean_lines.iter().enumerate() {
        let code = raw_line.split_once("//").map_or(raw_line.as_str(), |(b, _)| b);
        let trimmed = code.trim();
        if trimmed.is_empty() {
            continue;
        }
        if fn_name.is_none() {
            if trimmed.starts_with("fn ") {
                let (name, params) = extract_fn_header_params(trimmed)?;
                fn_name = Some(name);
                if let Some((p0, is_buf)) = params.first() {
                    if *is_buf {
                        ro_buf = Some(p0.clone());
                    }
                }
                if let Some((p1, is_buf)) = params.get(1) {
                    if *is_buf {
                        out_buf = Some(p1.clone());
                    }
                }
                brace_depth = 1;
            }
            continue;
        }

        let mut opened_loop: Option<usize> = None;
        if let Some(rest) = trimmed.strip_prefix("for ") {
            if let Some(header) = rest.strip_suffix('{') {
                let Some((iter_raw, range_raw)) = header.split_once(" in ") else {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_PARSE",
                        format!("malformed `for` header `{trimmed}`"),
                    ));
                };
                let iter_var = iter_raw.trim().to_string();
                let count_var = range_raw
                    .trim()
                    .strip_prefix("0..")
                    .ok_or_else(|| {
                        VcGenSynthError::new(
                            "E_SYNTH_PARSE",
                            format!("`for` range must start with `0..`: `{trimmed}`"),
                        )
                    })?
                    .trim()
                    .to_string();
                let parent_loop_idx = active_stack.last().map(|&(idx, _)| idx);
                let ancestor_chain: Vec<usize> = active_stack.iter().map(|&(idx, _)| idx).collect();
                for &anc in &ancestor_chain {
                    loops[anc].has_child_loop = true;
                }
                let nesting_depth = ancestor_chain.len();
                let indent: String = raw_line
                    .chars()
                    .take_while(|c| c.is_ascii_whitespace())
                    .collect();
                let loop_idx = loops.len();
                loops.push(ParsedLoopNode {
                    loop_idx,
                    parent_loop_idx,
                    nesting_depth,
                    ancestor_chain,
                    header_line_idx: line_idx,
                    indent,
                    iter_var,
                    count_var,
                    has_child_loop: false,
                    direct_stores: Vec::new(),
                    all_stores: Vec::new(),
                    direct_loads: Vec::new(),
                    in_loop_assignments: Vec::new(),
                    mutated_vars: Vec::new(),
                });
                opened_loop = Some(loop_idx);
            }
        }

        if let Some(rest) = trimmed.strip_prefix("buf.store.u8 ") {
            let ops: Vec<&str> = rest.split(',').map(str::trim).collect();
            if ops.len() == 3 {
                if ro_buf.as_deref() == Some(ops[0]) {
                    any_store_to_ro = true;
                }
                let tup = (ops[0].to_string(), ops[1].to_string(), ops[2].to_string());
                if let Some(&(inner_idx, _)) = active_stack.last() {
                    loops[inner_idx].direct_stores.push(tup.clone());
                    for &(anc_idx, _) in &active_stack {
                        loops[anc_idx].all_stores.push(tup.clone());
                    }
                }
            }
        }

        let assign_line = trimmed
            .strip_prefix("let mut ")
            .or_else(|| trimmed.strip_prefix("set "))
            .unwrap_or(trimmed);
        if let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') {
            let lhs = lhs_raw.trim();
            let rhs = rhs_raw.trim();
            if lhs.starts_with('%') {
                let def_kind = rhs_const_or_mask(rhs, &defs);
                if active_stack.is_empty() {
                    defs.insert(lhs.to_string(), def_kind);
                } else {
                    defs.entry(lhs.to_string()).or_insert(def_kind);
                    let inner_idx = active_stack[active_stack.len() - 1].0;
                    if let Some(load_rest) = rhs.strip_prefix("buf.load.u8 ") {
                        let ops: Vec<&str> = load_rest.split(',').map(str::trim).collect();
                        if ops.len() == 2 {
                            loops[inner_idx].direct_loads.push((
                                lhs.to_string(),
                                ops[0].to_string(),
                                ops[1].to_string(),
                            ));
                        }
                    }
                    for &(anc_idx, _) in &active_stack {
                        loops[anc_idx]
                            .in_loop_assignments
                            .push((lhs.to_string(), rhs.to_string()));
                        if !loops[anc_idx].mutated_vars.iter().any(|v| v == lhs) {
                            loops[anc_idx].mutated_vars.push(lhs.to_string());
                        }
                    }
                }
            }
        }

        for ch in trimmed.chars() {
            match ch {
                '{' => {
                    brace_depth = brace_depth.saturating_add(1);
                    if let Some(lidx) = opened_loop.take() {
                        active_stack.push((lidx, brace_depth));
                    }
                }
                '}' => {
                    if let Some(&(_, loop_depth)) = active_stack.last() {
                        if loop_depth == brace_depth {
                            active_stack.pop();
                        }
                    }
                    brace_depth = brace_depth.saturating_sub(1);
                }
                _ => {}
            }
        }
    }

    let fn_name = fn_name.ok_or_else(|| {
        VcGenSynthError::new("E_SYNTH_PARSE", "NSSA source missing `fn` declaration")
    })?;

    let mut loop_hints: Vec<SynthesizedLoopHints> = Vec::with_capacity(loops.len());
    let mut annotations_by_line: BTreeMap<usize, Vec<String>> = BTreeMap::new();

    for node in &loops {
        let mut invs: Vec<String> = Vec::new();
        // 1. Canonical induction-variable upper bound
        invs.push(format!("{} <= {}", node.iter_var, node.count_var));

        // 2. Lexicographic `@decreases` tuple for nested loops, scalar for top-level loops
        let mut lex_parts: Vec<String> = Vec::with_capacity(node.ancestor_chain.len() + 1);
        for &anc_idx in &node.ancestor_chain {
            let anc = &loops[anc_idx];
            lex_parts.push(format!("{} - {}", anc.count_var, anc.iter_var));
        }
        lex_parts.push(format!("{} - {}", node.count_var, node.iter_var));
        let is_lexicographic = lex_parts.len() > 1;
        let decreases_clause = if is_lexicographic {
            format!("({})", lex_parts.join(", "))
        } else {
            lex_parts[0].clone()
        };

        // 3. Bitwise mask-closed invariants for scalar accumulators updated inside the loop
        for var in &node.mutated_vars {
            if var == &node.iter_var || var == &node.count_var {
                continue;
            }
            let rhs_list: Vec<&str> = node
                .in_loop_assignments
                .iter()
                .filter(|(lhs, _)| lhs == var)
                .map(|(_, rhs)| rhs.as_str())
                .collect();
            if let Some(mask) = infer_mask_closed_for_var(var, &rhs_list, &defs) {
                invs.push(format!("({var} & {mask}) == {var}"));
            }
        }

        // 4. Slice, frame, and write-footprint invariants
        let is_slice_copy = node.direct_stores.len() == 1
            && !node.has_child_loop
            && ro_buf.is_some()
            && out_buf.is_some()
            && {
                let (sb, si, sv) = &node.direct_stores[0];
                sb == out_buf.as_deref().unwrap_or("")
                    && si == &node.iter_var
                    && node.direct_loads.iter().any(|(ld_dst, ld_buf, ld_idx)| {
                        ld_dst == sv
                            && ld_buf == ro_buf.as_deref().unwrap_or("")
                            && ld_idx == &node.iter_var
                    })
            };

        if is_slice_copy {
            let out_b = out_buf.as_deref().unwrap_or("%out");
            let ro_b = ro_buf.as_deref().unwrap_or("%ro");
            invs.push(format!(
                "disjoint {out_b}[0..{}), {ro_b}[0..{})",
                node.count_var, node.count_var
            ));
            invs.push(format!(
                "slice_eq {out_b}[0..{}), {ro_b}[0..{})",
                node.iter_var, node.iter_var
            ));
            invs.push(format!("writes_only {out_b}[0..{})", node.iter_var));
            if !any_store_to_ro {
                invs.push(format!("preserved {ro_b}[0..{})", node.count_var));
            }
        } else if let Some(ref out_b) = out_buf {
            let writes_out = node.all_stores.iter().any(|(b, _, _)| b == out_b);
            if node.nesting_depth > 0 {
                // Nested inner loop: constrain frame strictly to outermost enclosing loop's bound
                let outer_count = &loops[node.ancestor_chain[0]].count_var;
                invs.push(format!("writes_only_range {out_b}[0..{outer_count})"));
            } else if writes_out {
                let direct_fill = node.direct_stores.len() == 1
                    && !node.has_child_loop
                    && node.direct_loads.is_empty()
                    && node.direct_stores[0].0 == *out_b
                    && node.direct_stores[0].1 == node.iter_var
                    && !node.mutated_vars.iter().any(|m| m == &node.direct_stores[0].2);
                if direct_fill {
                    let stored_val = &node.direct_stores[0].2;
                    invs.push(format!(
                        "forall %j in 0..{}: mem.u8[{out_b} + %j] == {stored_val}",
                        node.iter_var
                    ));
                    invs.push(format!("writes_only {out_b}[0..{})", node.iter_var));
                } else if node.has_child_loop || !node.direct_loads.is_empty() {
                    invs.push(format!("writes_only_range {out_b}[0..{})", node.count_var));
                } else {
                    invs.push(format!("writes_only {out_b}[0..{})", node.iter_var));
                }
                if let Some(ref ro_b) = ro_buf {
                    if !any_store_to_ro {
                        invs.push(format!("preserved {ro_b}[0..{})", node.count_var));
                    }
                }
            }
        }

        let hint_blake3 = compute_loop_hint_blake3(
            node.loop_idx,
            node.parent_loop_idx,
            node.nesting_depth,
            &node.iter_var,
            &node.count_var,
            &invs,
            &decreases_clause,
            is_lexicographic,
        );

        let mut injected = Vec::with_capacity(invs.len() + 1);
        for clause in &invs {
            injected.push(format!("{}@inv {clause}", node.indent));
        }
        injected.push(format!("{}@decreases {decreases_clause}", node.indent));
        annotations_by_line.insert(node.header_line_idx, injected);

        loop_hints.push(SynthesizedLoopHints {
            loop_idx: node.loop_idx,
            parent_loop_idx: node.parent_loop_idx,
            nesting_depth: node.nesting_depth,
            iter_var: node.iter_var.clone(),
            count_var: node.count_var.clone(),
            inv_clauses: invs,
            decreases_clause,
            is_lexicographic,
            hint_blake3,
        });
    }

    let mut annotated_lines: Vec<String> = Vec::with_capacity(clean_lines.len() + loops.len() * 4);
    for (idx, line) in clean_lines.iter().enumerate() {
        if let Some(injected) = annotations_by_line.get(&idx) {
            annotated_lines.extend(injected.iter().cloned());
        }
        annotated_lines.push(line.clone());
    }
    let mut annotated_nssa = annotated_lines.join("\n");
    if !annotated_nssa.ends_with('\n') {
        annotated_nssa.push('\n');
    }

    let mut bundle_h = blake3::Hasher::new();
    bundle_h.update(VCGEN_SYNTH_DOMAIN.as_bytes());
    bundle_h.update(&[0u8]);
    hash_str_len_prefixed(&mut bundle_h, VCGEN_SYNTH_SCHEMA);
    hash_str_len_prefixed(&mut bundle_h, VCGEN_SYNTH_TRUST_ROLE);
    bundle_h.update(&[0u8]); // execution_admitted = false
    hash_str_len_prefixed(&mut bundle_h, &fn_name);
    bundle_h.update(&(loop_hints.len() as u64).to_le_bytes());
    for h in &loop_hints {
        hash_str_len_prefixed(&mut bundle_h, h.hint_blake3());
    }
    hash_str_len_prefixed(&mut bundle_h, &annotated_nssa);
    let bundle_blake3 = encode_hex_lower(bundle_h.finalize().as_bytes());

    Ok(SynthesizedKernelHints {
        schema: VCGEN_SYNTH_SCHEMA,
        trust_role: VCGEN_SYNTH_TRUST_ROLE,
        execution_admitted: false,
        fn_name,
        loop_hints,
        annotated_nssa,
        bundle_blake3,
    })
}

// ============================================================================
// Closed-Loop Zero-Human-Lean Fast-VC Proof Factory (`NSSA -> Verus Core -> Lean 4.35`)
// ============================================================================

/// Caller-supplied memory slice geometry for discharging `SliceDisjointFrame` witnesses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FastVcFactorySliceConfig {
    pub write_slice: SliceWindow,
    pub frame_slice: SliceWindow,
    pub sub_writes: Vec<SliceWindow>,
}

/// Complete closed-loop Fast-VC proof factory output for one `.nssa` function.
///
/// Strictly untrusted (`trust_role == VCGEN_SYNTH_TRUST_ROLE`, `execution_admitted == false`):
/// every certificate is independently checked by Verus-verified `vc_cert_checker_core`, and
/// `lifted_lean` MUST be independently replayed by Lean 4.35 + triple independent kernels
/// before any release admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SynthesizedFastVcProofFactory {
    schema: &'static str,
    trust_role: &'static str,
    execution_admitted: bool,
    hints: SynthesizedKernelHints,
    bundle: SynthesizedFastVcBundle,
    verus_receipts: Vec<LocalVcCheckReceipt>,
    lifted_lean: LiftedLeanProof,
}

impl SynthesizedFastVcProofFactory {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn trust_role(&self) -> &'static str {
        self.trust_role
    }
    pub const fn execution_admitted(&self) -> bool {
        self.execution_admitted
    }
    pub fn hints(&self) -> &SynthesizedKernelHints {
        &self.hints
    }
    pub fn bundle(&self) -> &SynthesizedFastVcBundle {
        &self.bundle
    }
    pub fn verus_receipts(&self) -> &[LocalVcCheckReceipt] {
        &self.verus_receipts
    }
    pub fn lifted_lean(&self) -> &LiftedLeanProof {
        &self.lifted_lean
    }
}

fn sanitize_lean_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for (idx, ch) in raw.chars().enumerate() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            if idx == 0 && ch.is_ascii_digit() {
                out.push('_');
            }
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        "nssa_fn".to_string()
    } else {
        out
    }
}

#[derive(Clone, Debug, Default)]
struct ParsedRequiresContract {
    slice_windows: BTreeMap<usize, SliceWindow>,
    explicit_sub_writes: Vec<SliceWindow>,
    param_bounds: BTreeMap<usize, (Option<u64>, Option<u64>)>,
}

fn intersect_param_bound(
    map: &mut BTreeMap<usize, (Option<u64>, Option<u64>)>,
    slot: usize,
    new_lo: Option<u64>,
    new_hi: Option<u64>,
) -> Result<(), VcGenSynthError> {
    let entry = map.entry(slot).or_insert((None, None));
    if let Some(lo) = new_lo {
        entry.0 = Some(entry.0.map_or(lo, |cur| cur.max(lo)));
    }
    if let Some(hi) = new_hi {
        entry.1 = Some(entry.1.map_or(hi, |cur| cur.min(hi)));
    }
    if let (Some(lo), Some(hi)) = (entry.0, entry.1) {
        if lo > hi {
            return Err(VcGenSynthError::new(
                "E_SYNTH_INCONSISTENT_REQUIRES",
                format!("contradictory bounds for parameter slot {slot}: lo={lo} > hi={hi}"),
            ));
        }
    }
    Ok(())
}

/// Parse `@requires` contracts and parameter slot metadata directly from `.nssa` source,
/// returning `(requires_contract, param_slots_by_name, buf_param_slots, source_without_requires)`.
///
/// Supported `@requires` directives (fail-closed on malformed or unknown syntax):
/// - `@requires slice <%buf> base=<u64> len=<u64>`
/// - `@requires sub_write base=<u64> len=<u64>`
/// - `@requires <%param> <= <u64>`
/// - `@requires <%param> >= <u64>`
/// - `@requires <%param> == <u64>`
fn parse_requires_and_params(
    nssa_source: &str,
) -> Result<
    (
        ParsedRequiresContract,
        BTreeMap<String, usize>,
        BTreeSet<usize>,
        String,
    ),
    VcGenSynthError,
> {
    let mut param_slots: BTreeMap<String, usize> = BTreeMap::new();
    let mut buf_param_slots: BTreeSet<usize> = BTreeSet::new();
    let mut raw_requires: Vec<(usize, String)> = Vec::new();
    let mut stripped_lines: Vec<&str> = Vec::new();
    let mut saw_fn = false;

    for (idx, raw_line) in nssa_source.lines().enumerate() {
        let line_no = idx.saturating_add(1);
        let code = raw_line.split_once("//").map_or(raw_line, |(b, _)| b);
        let trimmed = code.trim();
        if trimmed == "@requires" {
            return Err(VcGenSynthError::new(
                "E_SYNTH_PARSE_REQUIRES",
                format!("line {line_no}: empty `@requires` directive"),
            ));
        }
        if let Some(rest) = trimmed.strip_prefix("@requires ") {
            if saw_fn {
                return Err(VcGenSynthError::new(
                    "E_SYNTH_PARSE_REQUIRES",
                    format!("line {line_no}: `@requires` is only permitted before the `fn` header"),
                ));
            }
            raw_requires.push((line_no, rest.trim().to_string()));
            continue;
        }
        if !saw_fn && trimmed.starts_with("fn ") {
            let (_fn_name, params) = extract_fn_header_params(trimmed)?;
            for (slot_idx, (pname, is_buf)) in params.into_iter().enumerate() {
                param_slots.insert(pname, slot_idx);
                if is_buf {
                    buf_param_slots.insert(slot_idx);
                }
            }
            saw_fn = true;
        }
        stripped_lines.push(raw_line);
    }

    if !saw_fn {
        return Err(VcGenSynthError::new(
            "E_SYNTH_PARSE",
            "NSSA source missing `fn` declaration",
        ));
    }

    let mut contract = ParsedRequiresContract::default();
    for (line_no, clause) in raw_requires {
        let tokens: Vec<&str> = clause.split_whitespace().collect();
        if tokens.is_empty() {
            return Err(VcGenSynthError::new(
                "E_SYNTH_PARSE_REQUIRES",
                format!("line {line_no}: empty `@requires` clause"),
            ));
        }
        match tokens[0] {
            "slice" => {
                if tokens.len() != 4 {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!(
                            "line {line_no}: expected `@requires slice <%buf> base=<u64> len=<u64>`, got `{clause}`"
                        ),
                    ));
                }
                let &slot = param_slots.get(tokens[1]).ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: unknown slice parameter `{}`", tokens[1]),
                    )
                })?;
                if !buf_param_slots.contains(&slot) {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!(
                            "line {line_no}: `@requires slice` parameter `{}` is not a buffer parameter",
                            tokens[1]
                        ),
                    ));
                }
                let base_str = tokens[2].strip_prefix("base=").ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: expected `base=<u64>` in `{clause}`"),
                    )
                })?;
                let len_str = tokens[3].strip_prefix("len=").ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: expected `len=<u64>` in `{clause}`"),
                    )
                })?;
                let base = parse_u64_lit(base_str).ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: invalid u64 base `{base_str}`"),
                    )
                })?;
                let len = parse_u64_lit(len_str).ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: invalid u64 len `{len_str}`"),
                    )
                })?;
                if contract
                    .slice_windows
                    .insert(slot, SliceWindow { base, len })
                    .is_some()
                {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!(
                            "line {line_no}: duplicate `@requires slice` for `{}`",
                            tokens[1]
                        ),
                    ));
                }
            }
            "sub_write" => {
                if tokens.len() != 3 {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!(
                            "line {line_no}: expected `@requires sub_write base=<u64> len=<u64>`, got `{clause}`"
                        ),
                    ));
                }
                let base_str = tokens[1].strip_prefix("base=").ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: expected `base=<u64>` in `{clause}`"),
                    )
                })?;
                let len_str = tokens[2].strip_prefix("len=").ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: expected `len=<u64>` in `{clause}`"),
                    )
                })?;
                let base = parse_u64_lit(base_str).ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: invalid u64 base `{base_str}`"),
                    )
                })?;
                let len = parse_u64_lit(len_str).ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: invalid u64 len `{len_str}`"),
                    )
                })?;
                contract
                    .explicit_sub_writes
                    .push(SliceWindow { base, len });
            }
            var_tok if var_tok.starts_with('%') => {
                if tokens.len() != 3 {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!(
                            "line {line_no}: expected `@requires <%param> (<=|>=|==) <u64>`, got `{clause}`"
                        ),
                    ));
                }
                let &slot = param_slots.get(var_tok).ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: unknown parameter `{var_tok}` in `@requires`"),
                    )
                })?;
                if buf_param_slots.contains(&slot) {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!(
                            "line {line_no}: scalar bound on buffer parameter `{var_tok}` is invalid"
                        ),
                    ));
                }
                let bound_val = parse_u64_lit(tokens[2]).ok_or_else(|| {
                    VcGenSynthError::new(
                        "E_SYNTH_PARSE_REQUIRES",
                        format!("line {line_no}: invalid u64 bound `{}`", tokens[2]),
                    )
                })?;
                match tokens[1] {
                    "<=" => intersect_param_bound(
                        &mut contract.param_bounds,
                        slot,
                        None,
                        Some(bound_val),
                    )?,
                    ">=" => intersect_param_bound(
                        &mut contract.param_bounds,
                        slot,
                        Some(bound_val),
                        None,
                    )?,
                    "==" => intersect_param_bound(
                        &mut contract.param_bounds,
                        slot,
                        Some(bound_val),
                        Some(bound_val),
                    )?,
                    other => {
                        return Err(VcGenSynthError::new(
                            "E_SYNTH_PARSE_REQUIRES",
                            format!("line {line_no}: unsupported `@requires` operator `{other}`"),
                        ));
                    }
                }
            }
            other => {
                return Err(VcGenSynthError::new(
                    "E_SYNTH_PARSE_REQUIRES",
                    format!("line {line_no}: unsupported `@requires` clause `{other}`"),
                ));
            }
        }
    }

    let mut without_requires = stripped_lines.join("\n");
    if !without_requires.ends_with('\n') {
        without_requires.push('\n');
    }
    Ok((contract, param_slots, buf_param_slots, without_requires))
}

fn bv_fact_join(a: BvMaskFact, b: BvMaskFact) -> BvMaskFact {
    let mask = a.mask & b.mask & !(a.val ^ b.val);
    BvMaskFact {
        mask,
        val: a.val & mask,
    }
}

fn bv_fact_for_load(width: LoadWidth) -> BvMaskFact {
    match width {
        LoadWidth::U8 => BvMaskFact {
            mask: !0xffu64,
            val: 0,
        },
        LoadWidth::U16 => BvMaskFact {
            mask: !0xffffu64,
            val: 0,
        },
        LoadWidth::U32 => BvMaskFact {
            mask: !0xffff_ffffu64,
            val: 0,
        },
        LoadWidth::U64 => BvMaskFact { mask: 0, val: 0 },
    }
}

fn bv_transfer_binop(
    op: ScalarBinOp,
    fl: BvMaskFact,
    fr: BvMaskFact,
    rhs_const: Option<u64>,
) -> Option<BvMaskFact> {
    match op {
        ScalarBinOp::Band => {
            let mask = ((fl.mask & !fl.val) | (fr.mask & !fr.val)) | (fl.val & fr.val);
            let val = fl.val & fr.val;
            Some(BvMaskFact { mask, val })
        }
        ScalarBinOp::Bor => {
            let mask = ((fl.mask & !fl.val) & (fr.mask & !fr.val)) | (fl.val | fr.val);
            let val = fl.val | fr.val;
            Some(BvMaskFact { mask, val })
        }
        ScalarBinOp::Bxor => {
            let mask = fl.mask & fr.mask;
            let val = (fl.val ^ fr.val) & mask;
            Some(BvMaskFact { mask, val })
        }
        ScalarBinOp::Shl => {
            let sh = rhs_const?;
            if sh >= 64 {
                return None;
            }
            let lo_z = if sh == 0 {
                0u64
            } else {
                (1u64 << sh).wrapping_sub(1u64)
            };
            Some(BvMaskFact {
                mask: (fl.mask << sh) | lo_z,
                val: fl.val << sh,
            })
        }
        ScalarBinOp::Shr => {
            let sh = rhs_const?;
            if sh >= 64 {
                return None;
            }
            let hi_z = if sh == 0 {
                0u64
            } else {
                !(u64::MAX >> sh)
            };
            Some(BvMaskFact {
                mask: (fl.mask >> sh) | hi_z,
                val: fl.val >> sh,
            })
        }
        ScalarBinOp::Add => {
            let both = fl.mask & fr.mask;
            let low_bits = if both == u64::MAX {
                64u8
            } else {
                both.trailing_ones() as u8
            };
            let lm = if low_bits == 0 {
                0u64
            } else if low_bits >= 64 {
                u64::MAX
            } else {
                (1u64 << (low_bits as u64)).wrapping_sub(1u64)
            };
            Some(BvMaskFact {
                mask: lm,
                val: fl.val.wrapping_add(fr.val) & lm,
            })
        }
        ScalarBinOp::Sub
        | ScalarBinOp::Mul
        | ScalarBinOp::Eq
        | ScalarBinOp::Ne
        | ScalarBinOp::Ult
        | ScalarBinOp::Ule
        | ScalarBinOp::Slt
        | ScalarBinOp::Sle => None,
    }
}

fn collect_mutated_slots_ast(stmt: &StoreWorldStmt, out: &mut BTreeSet<usize>) {
    match stmt {
        StoreWorldStmt::Nop
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { .. } => {}
        StoreWorldStmt::SetConst { dst, .. }
        | StoreWorldStmt::Copy { dst, .. }
        | StoreWorldStmt::BinOp { dst, .. }
        | StoreWorldStmt::Load { dst, .. }
        | StoreWorldStmt::LoadBE { dst, .. }
        | StoreWorldStmt::Call { dst, .. }
        | StoreWorldStmt::CallSW { dst, .. } => {
            out.insert(*dst);
        }
        StoreWorldStmt::IfNz {
            then_body,
            else_body,
            ..
        } => {
            collect_mutated_slots_ast(then_body, out);
            collect_mutated_slots_ast(else_body, out);
        }
        StoreWorldStmt::ForLoop {
            iter_slot, body, ..
        } => {
            out.insert(*iter_slot);
            collect_mutated_slots_ast(body, out);
        }
        StoreWorldStmt::Pair(a, b) => {
            collect_mutated_slots_ast(a, out);
            collect_mutated_slots_ast(b, out);
        }
    }
}

/// Abstractly evaluate `BvMaskFact` over a parsed `StoreWorldStmt` (recursively using
/// Kleene fixed-point join for nested `ForLoop`s — NEVER unrolling a loop once!).
fn abstract_eval_bv_stmt(
    stmt: &StoreWorldStmt,
    facts: &mut BTreeMap<usize, BvMaskFact>,
    consts: &mut BTreeMap<usize, u64>,
) {
    match stmt {
        StoreWorldStmt::Nop | StoreWorldStmt::Store { .. } | StoreWorldStmt::StoreBE { .. } => {}
        StoreWorldStmt::SetConst { dst, imm } => {
            facts.insert(
                *dst,
                BvMaskFact {
                    mask: u64::MAX,
                    val: *imm,
                },
            );
            consts.insert(*dst, *imm);
        }
        StoreWorldStmt::Copy { dst, src } => {
            let f = facts
                .get(src)
                .copied()
                .unwrap_or(BvMaskFact { mask: 0, val: 0 });
            facts.insert(*dst, f);
            if let Some(&c) = consts.get(src) {
                consts.insert(*dst, c);
            } else {
                consts.remove(dst);
            }
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let fl = facts
                .get(lhs)
                .copied()
                .unwrap_or(BvMaskFact { mask: 0, val: 0 });
            let fr = facts
                .get(rhs)
                .copied()
                .unwrap_or(BvMaskFact { mask: 0, val: 0 });
            let rhs_c = consts.get(rhs).copied();
            let f = bv_transfer_binop(*op, fl, fr, rhs_c)
                .unwrap_or(BvMaskFact { mask: 0, val: 0 });
            facts.insert(*dst, f);
            if f.mask == u64::MAX {
                consts.insert(*dst, f.val);
            } else {
                consts.remove(dst);
            }
        }
        StoreWorldStmt::Load { width, dst, .. } => {
            facts.insert(*dst, bv_fact_for_load(*width));
            consts.remove(dst);
        }
        StoreWorldStmt::LoadBE { dst, .. }
        | StoreWorldStmt::Call { dst, .. }
        | StoreWorldStmt::CallSW { dst, .. } => {
            facts.insert(*dst, BvMaskFact { mask: 0, val: 0 });
            consts.remove(dst);
        }
        StoreWorldStmt::ForLoop {
            iter_slot, body, ..
        } => {
            let inv = compute_loop_bv_fixed_point(*iter_slot, body, facts, consts);
            for (slot, fact) in inv {
                facts.insert(slot, fact);
                if fact.mask == u64::MAX {
                    consts.insert(slot, fact.val);
                } else {
                    consts.remove(&slot);
                }
            }
        }
        StoreWorldStmt::IfNz {
            then_body,
            else_body,
            ..
        } => {
            let mut f_then = facts.clone();
            let mut c_then = consts.clone();
            abstract_eval_bv_stmt(then_body, &mut f_then, &mut c_then);
            let mut f_else = facts.clone();
            let mut c_else = consts.clone();
            abstract_eval_bv_stmt(else_body, &mut f_else, &mut c_else);
            let mut keys: BTreeSet<usize> = BTreeSet::new();
            keys.extend(f_then.keys().copied());
            keys.extend(f_else.keys().copied());
            for k in keys {
                let ft = f_then
                    .get(&k)
                    .copied()
                    .unwrap_or(BvMaskFact { mask: 0, val: 0 });
                let fe = f_else
                    .get(&k)
                    .copied()
                    .unwrap_or(BvMaskFact { mask: 0, val: 0 });
                let joined = bv_fact_join(ft, fe);
                facts.insert(k, joined);
                if joined.mask == u64::MAX {
                    consts.insert(k, joined.val);
                } else {
                    consts.remove(&k);
                }
            }
        }
        StoreWorldStmt::BreakIf { .. } => {}
        StoreWorldStmt::Pair(a, b) => {
            abstract_eval_bv_stmt(a, facts, consts);
            abstract_eval_bv_stmt(b, facts, consts);
        }
    }
}

/// Compute the greatest sound loop-invariant `BvMaskFact` fixed point over all slots mutated
/// inside a `ForLoop` body (`inv[s] <= entry[s]` and `inv[s] <= body_exit[s]`).
/// Monotone descending chain on 64-bit masks; terminates in `<= 65` iterations.
fn compute_loop_bv_fixed_point(
    iter_slot: usize,
    body: &StoreWorldStmt,
    entry_facts: &BTreeMap<usize, BvMaskFact>,
    entry_consts: &BTreeMap<usize, u64>,
) -> BTreeMap<usize, BvMaskFact> {
    let mut mutated: BTreeSet<usize> = BTreeSet::new();
    mutated.insert(iter_slot);
    collect_mutated_slots_ast(body, &mut mutated);

    let mut inv: BTreeMap<usize, BvMaskFact> = BTreeMap::new();
    for &s in &mutated {
        if s == iter_slot {
            inv.insert(s, BvMaskFact { mask: 0, val: 0 });
        } else {
            inv.insert(
                s,
                entry_facts
                    .get(&s)
                    .copied()
                    .unwrap_or(BvMaskFact { mask: 0, val: 0 }),
            );
        }
    }

    for _round in 0..66 {
        let mut cur_facts = entry_facts.clone();
        let mut cur_consts = entry_consts.clone();
        for (&s, &f) in &inv {
            cur_facts.insert(s, f);
            if f.mask == u64::MAX {
                cur_consts.insert(s, f.val);
            } else {
                cur_consts.remove(&s);
            }
        }
        abstract_eval_bv_stmt(body, &mut cur_facts, &mut cur_consts);

        let mut changed = false;
        for &s in &mutated {
            let prev = inv[&s];
            let next = if s == iter_slot {
                BvMaskFact { mask: 0, val: 0 }
            } else {
                let exit_f = cur_facts
                    .get(&s)
                    .copied()
                    .unwrap_or(BvMaskFact { mask: 0, val: 0 });
                bv_fact_join(prev, exit_f)
            };
            if next != prev {
                inv.insert(s, next);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    inv
}

struct AstBvDagBuilder {
    exprs: Vec<BvCongExpr>,
    facts: Vec<BvMaskFact>,
    hyps: Vec<BvCongHyp>,
    slot_to_expr: BTreeMap<usize, u16>,
    const_vals: BTreeMap<usize, u64>,
    next_var_idx: u16,
}

impl AstBvDagBuilder {
    fn new() -> Self {
        Self {
            exprs: Vec::new(),
            facts: Vec::new(),
            hyps: Vec::new(),
            slot_to_expr: BTreeMap::new(),
            const_vals: BTreeMap::new(),
            next_var_idx: 0,
        }
    }

    fn push_expr(&mut self, expr: BvCongExpr, fact: BvMaskFact) -> Result<u16, VcGenSynthError> {
        let id = u16::try_from(self.exprs.len()).map_err(|_| {
            VcGenSynthError::new("E_SYNTH_BV_DAG_OVERFLOW", "BV DAG exceeded u16 node limit")
        })?;
        self.exprs.push(expr);
        self.facts.push(fact);
        Ok(id)
    }

    fn alloc_slot_var(
        &mut self,
        slot: usize,
        fact: BvMaskFact,
    ) -> Result<u16, VcGenSynthError> {
        let var_idx = self.next_var_idx;
        self.next_var_idx = self.next_var_idx.checked_add(1).ok_or_else(|| {
            VcGenSynthError::new("E_SYNTH_BV_DAG_OVERFLOW", "BV DAG exceeded u16 var limit")
        })?;
        self.hyps.push(BvCongHyp { var_idx, fact });
        let id = self.push_expr(BvCongExpr::Var { var_idx }, fact)?;
        self.slot_to_expr.insert(slot, id);
        if fact.mask == u64::MAX {
            self.const_vals.insert(slot, fact.val);
        } else {
            self.const_vals.remove(&slot);
        }
        Ok(id)
    }

    fn resolve_slot(&mut self, slot: usize) -> Result<u16, VcGenSynthError> {
        if let Some(&id) = self.slot_to_expr.get(&slot) {
            return Ok(id);
        }
        self.alloc_slot_var(slot, BvMaskFact { mask: 0, val: 0 })
    }

    fn current_facts(&self) -> BTreeMap<usize, BvMaskFact> {
        let mut out = BTreeMap::new();
        for (&slot, &eid) in &self.slot_to_expr {
            out.insert(slot, self.facts[eid as usize]);
        }
        out
    }

    fn record_set_const(&mut self, dst: usize, imm: u64) -> Result<u16, VcGenSynthError> {
        let fact = BvMaskFact {
            mask: u64::MAX,
            val: imm,
        };
        let id = self.push_expr(BvCongExpr::Const { value: imm }, fact)?;
        self.slot_to_expr.insert(dst, id);
        self.const_vals.insert(dst, imm);
        Ok(id)
    }

    fn record_copy(&mut self, dst: usize, src: usize) -> Result<u16, VcGenSynthError> {
        let id = self.resolve_slot(src)?;
        self.slot_to_expr.insert(dst, id);
        if let Some(&c) = self.const_vals.get(&src) {
            self.const_vals.insert(dst, c);
        } else {
            self.const_vals.remove(&dst);
        }
        Ok(id)
    }

    fn record_load(&mut self, dst: usize, width: LoadWidth) -> Result<u16, VcGenSynthError> {
        self.alloc_slot_var(dst, bv_fact_for_load(width))
    }

    fn record_binop(
        &mut self,
        op: ScalarBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    ) -> Result<(u16, BvMaskFact), VcGenSynthError> {
        let l = self.resolve_slot(lhs)?;
        let r = self.resolve_slot(rhs)?;
        let fl = self.facts[l as usize];
        let fr = self.facts[r as usize];
        let rhs_const = self.const_vals.get(&rhs).copied();
        let Some(fact) = bv_transfer_binop(op, fl, fr, rhs_const) else {
            let id = self.alloc_slot_var(dst, BvMaskFact { mask: 0, val: 0 })?;
            return Ok((id, BvMaskFact { mask: 0, val: 0 }));
        };
        let expr = match op {
            ScalarBinOp::Band => BvCongExpr::BitAnd { lhs: l, rhs: r },
            ScalarBinOp::Bor => BvCongExpr::BitOr { lhs: l, rhs: r },
            ScalarBinOp::Bxor => BvCongExpr::BitXor { lhs: l, rhs: r },
            ScalarBinOp::Shl => BvCongExpr::ShlConst {
                arg: l,
                shift: rhs_const.unwrap_or(0) as u8,
            },
            ScalarBinOp::Shr => BvCongExpr::ShrConst {
                arg: l,
                shift: rhs_const.unwrap_or(0) as u8,
            },
            ScalarBinOp::Add => BvCongExpr::AddWrap { lhs: l, rhs: r },
            ScalarBinOp::Sub
            | ScalarBinOp::Mul
            | ScalarBinOp::Eq
            | ScalarBinOp::Ne
            | ScalarBinOp::Ult
            | ScalarBinOp::Ule
            | ScalarBinOp::Slt
            | ScalarBinOp::Sle => {
                let id = self.alloc_slot_var(dst, BvMaskFact { mask: 0, val: 0 })?;
                return Ok((id, BvMaskFact { mask: 0, val: 0 }));
            }
        };
        let id = self.push_expr(expr, fact)?;
        self.slot_to_expr.insert(dst, id);
        if fact.mask == u64::MAX {
            self.const_vals.insert(dst, fact.val);
        } else {
            self.const_vals.remove(&dst);
        }
        Ok((id, fact))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LoopCountBound {
    ExactConst(u64),
    ParamBounds { lo: Option<u64>, hi: Option<u64> },
    Symbolic,
}

impl LoopCountBound {
    fn concrete_upper(self) -> Option<u64> {
        match self {
            Self::ExactConst(n) => Some(n),
            Self::ParamBounds { hi, .. } => hi,
            Self::Symbolic => None,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct ActiveLoopCtx {
    loop_idx: usize,
    count_bound: LoopCountBound,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SlotAffine {
    Const(i128),
    LoopIterPlusConst {
        loop_depth: usize,
        offset: i128,
    },
}

fn push_bound_constraints(
    coeffs: &mut Vec<i64>,
    rhs: &mut Vec<i128>,
    num_vars: usize,
    var_col: usize,
    bound: LoopCountBound,
) -> Result<(), VcGenSynthError> {
    let add_row = |coeffs: &mut Vec<i64>, rhs: &mut Vec<i128>, sign: i64, bound_rhs: i128| {
        for c in 0..num_vars {
            coeffs.push(if c == var_col { sign } else { 0 });
        }
        rhs.push(bound_rhs);
    };
    match bound {
        LoopCountBound::ExactConst(n) => {
            let n_i128 = i128::from(n);
            if n > i64::MAX as u64 {
                return Err(VcGenSynthError::new(
                    "E_SYNTH_LOOP_BOUND_OVERFLOW",
                    format!("loop constant bound {n} exceeds i64::MAX"),
                ));
            }
            add_row(coeffs, rhs, 1, n_i128);
            add_row(coeffs, rhs, -1, -n_i128);
        }
        LoopCountBound::ParamBounds { lo, hi } => {
            if let Some(hi_v) = hi {
                if hi_v > i64::MAX as u64 {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_LOOP_BOUND_OVERFLOW",
                        format!("loop parameter upper bound {hi_v} exceeds i64::MAX"),
                    ));
                }
                add_row(coeffs, rhs, 1, i128::from(hi_v));
            }
            if let Some(lo_v) = lo {
                if lo_v > i64::MAX as u64 {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_LOOP_BOUND_OVERFLOW",
                        format!("loop parameter lower bound {lo_v} exceeds i64::MAX"),
                    ));
                }
                add_row(coeffs, rhs, -1, -i128::from(lo_v));
            }
        }
        LoopCountBound::Symbolic => {}
    }
    Ok(())
}

fn build_ast_loop_induct_problem(
    fn_name: &str,
    loop_idx: usize,
    parent: Option<ActiveLoopCtx>,
    count_bound: LoopCountBound,
) -> Result<LoopInvInductProblem, VcGenSynthError> {
    match parent {
        None => {
            // Top-level AST `ForLoop`: vars [i, count] (NonNegativeU64)
            let mut pre_coeffs = vec![1, 0];
            let mut pre_rhs = vec![0];
            push_bound_constraints(&mut pre_coeffs, &mut pre_rhs, 2, 1, count_bound)?;

            let mut inv_coeffs = vec![1, -1];
            let mut inv_rhs = vec![0];
            push_bound_constraints(&mut inv_coeffs, &mut inv_rhs, 2, 1, count_bound)?;

            Ok(LoopInvInductProblem {
                name: format!("{fn_name}_loop{loop_idx}_induct"),
                num_vars: 2,
                domain: LiaVarDomain::NonNegativeU64,
                pre_coeffs,
                pre_rhs,
                inv_coeffs,
                inv_rhs,
                guard_coeffs: vec![1, -1],
                guard_rhs: vec![-1],
                not_guard_coeffs: vec![-1, 1],
                not_guard_rhs: vec![0],
                step_coeffs: vec![
                    -1, 0, 1, 0, // i' - i <= 1
                    1, 0, -1, 0, // i - i' <= -1
                    0, -1, 0, 1, // count' - count <= 0
                    0, 1, 0, -1, // count - count' <= 0
                ],
                step_rhs: vec![1, -1, 0, 0],
                variant_coeffs: vec![-1, 1],
                variant_const: 0,
                post_coeffs: vec![-1, 1],
                post_rhs: 0,
            })
        }
        Some(parent_ctx) => {
            // Nested AST `ForLoop`: vars [outer_i, outer_count, inner_i, inner_count]
            let mut pre_coeffs = vec![
                1, -1, 0, 0, // outer_i - outer_count <= -1
                0, 0, 1, 0, // inner_i <= 0
            ];
            let mut pre_rhs = vec![-1, 0];
            push_bound_constraints(&mut pre_coeffs, &mut pre_rhs, 4, 1, parent_ctx.count_bound)?;
            push_bound_constraints(&mut pre_coeffs, &mut pre_rhs, 4, 3, count_bound)?;

            let mut inv_coeffs = vec![
                1, -1, 0, 0, // outer_i - outer_count <= -1
                0, 0, 1, -1, // inner_i - inner_count <= 0
            ];
            let mut inv_rhs = vec![-1, 0];
            push_bound_constraints(&mut inv_coeffs, &mut inv_rhs, 4, 1, parent_ctx.count_bound)?;
            push_bound_constraints(&mut inv_coeffs, &mut inv_rhs, 4, 3, count_bound)?;

            Ok(LoopInvInductProblem {
                name: format!("{fn_name}_nested_loop{loop_idx}_induct"),
                num_vars: 4,
                domain: LiaVarDomain::NonNegativeU64,
                pre_coeffs,
                pre_rhs,
                inv_coeffs,
                inv_rhs,
                guard_coeffs: vec![0, 0, 1, -1],
                guard_rhs: vec![-1],
                not_guard_coeffs: vec![0, 0, -1, 1],
                not_guard_rhs: vec![0],
                step_coeffs: vec![
                    -1, 0, 0, 0, 1, 0, 0, 0, // outer_i' - outer_i <= 0
                    1, 0, 0, 0, -1, 0, 0, 0, // outer_i - outer_i' <= 0
                    0, -1, 0, 0, 0, 1, 0, 0, // outer_count' - outer_count <= 0
                    0, 1, 0, 0, 0, -1, 0, 0, // outer_count - outer_count' <= 0
                    0, 0, -1, 0, 0, 0, 1, 0, // inner_i' - inner_i <= 1
                    0, 0, 1, 0, 0, 0, -1, 0, // inner_i - inner_i' <= -1
                    0, 0, 0, -1, 0, 0, 0, 1, // inner_count' - inner_count <= 0
                    0, 0, 0, 1, 0, 0, 0, -1, // inner_count - inner_count' <= 0
                ],
                step_rhs: vec![0, 0, 0, 0, 1, -1, 0, 0],
                variant_coeffs: vec![0, 0, -1, 1],
                variant_const: 0,
                post_coeffs: vec![1, -1, 0, 0],
                post_rhs: -1,
            })
        }
    }
}

struct AstFastVcExtractor<'a> {
    fn_name: &'a str,
    buf_param_slots: &'a BTreeSet<usize>,
    param_bounds: BTreeMap<usize, (Option<u64>, Option<u64>)>,
    requires_slices: &'a BTreeMap<usize, SliceWindow>,
    readable_const_caps: BTreeMap<usize, u64>,
    writable_const_caps: BTreeMap<usize, u64>,
    slice_cfg: Option<&'a FastVcFactorySliceConfig>,
    bv_dag: AstBvDagBuilder,
    affine_vals: BTreeMap<usize, SlotAffine>,
    active_loops: Vec<ActiveLoopCtx>,
    next_loop_idx: usize,
    mem_vc_seq: usize,
    bv_vc_seq: usize,
    entries: Vec<(String, OwnedVcProofCert)>,
    written_buf_slots: BTreeSet<usize>,
    derived_sub_writes_by_buf: BTreeMap<usize, Vec<(u64, u64)>>,
}

impl<'a> AstFastVcExtractor<'a> {
    fn concrete_buf_cap(&self, base_slot: usize, is_store: bool) -> Option<u64> {
        if let Some(sw) = self.requires_slices.get(&base_slot) {
            return Some(sw.len);
        }
        if let Some(cfg) = self.slice_cfg {
            if is_store {
                return Some(cfg.write_slice.len);
            }
            if !self.written_buf_slots.contains(&base_slot) {
                return Some(cfg.frame_slice.len);
            }
        }
        if is_store {
            self.writable_const_caps.get(&base_slot).copied()
        } else {
            self.readable_const_caps.get(&base_slot).copied()
        }
    }

    fn resolve_loop_count_bound(&self, count_slot: usize) -> LoopCountBound {
        if let Some(&c) = self.bv_dag.const_vals.get(&count_slot) {
            return LoopCountBound::ExactConst(c);
        }
        if let Some(&(lo, hi)) = self.param_bounds.get(&count_slot) {
            if lo.is_some() || hi.is_some() {
                return LoopCountBound::ParamBounds { lo, hi };
            }
        }
        LoopCountBound::Symbolic
    }

    fn discharge_mem_access_bound(
        &mut self,
        is_store: bool,
        base_slot: usize,
        idx_slot: usize,
        width_bytes: usize,
    ) -> Result<(), VcGenSynthError> {
        if !self.buf_param_slots.contains(&base_slot) {
            return Err(VcGenSynthError::new(
                "E_SYNTH_INVALID_BUFFER_BASE",
                format!("memory access base slot {base_slot} is not a declared buffer parameter"),
            ));
        }
        let width_i128 = i128::try_from(width_bytes).map_err(|_| {
            VcGenSynthError::new("E_SYNTH_ARITH_OVERFLOW", "width conversion overflow")
        })?;
        let access_kind = if is_store { "store" } else { "load" };
        let seq = self.mem_vc_seq;
        self.mem_vc_seq = self.mem_vc_seq.saturating_add(1);

        let Some(aff) = self.affine_vals.get(&idx_slot).copied() else {
            return Err(VcGenSynthError::new(
                "E_SYNTH_UNBOUNDED_MEM_INDEX",
                format!(
                    "{access_kind} on buffer slot {base_slot} uses index slot {idx_slot} with no provable loop/constant affine bound"
                ),
            ));
        };

        let bounds_prob = match aff {
            SlotAffine::LoopIterPlusConst { loop_depth, offset } => {
                if offset < 0 {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_NEGATIVE_SLICE_OFFSET",
                        format!("{access_kind} uses negative affine offset {offset}"),
                    ));
                }
                let ctx = self.active_loops[loop_depth];
                let total_end_offset = offset.checked_add(width_i128).ok_or_else(|| {
                    VcGenSynthError::new("E_SYNTH_ARITH_OVERFLOW", "offset + width overflow")
                })?;
                let concrete_count = ctx.count_bound.concrete_upper();
                let concrete_cap = self.concrete_buf_cap(base_slot, is_store);

                if is_store {
                    if let (Some(n), Ok(off_u64)) = (concrete_count, u64::try_from(offset)) {
                        if n > 0 {
                            let span = n
                                .saturating_sub(1)
                                .checked_add(width_bytes as u64)
                                .ok_or_else(|| {
                                    VcGenSynthError::new(
                                        "E_SYNTH_ARITH_OVERFLOW",
                                        "concrete sub-write span overflow",
                                    )
                                })?;
                            self.derived_sub_writes_by_buf
                                .entry(base_slot)
                                .or_default()
                                .push((off_u64, span));
                        }
                    }
                }

                if let (Some(n), Some(cap)) = (concrete_count, concrete_cap) {
                    if n > i64::MAX as u64 || cap > i64::MAX as u64 {
                        return Err(VcGenSynthError::new(
                            "E_SYNTH_LOOP_BOUND_OVERFLOW",
                            "concrete bound or buffer cap exceeds i64::MAX",
                        ));
                    }
                    // Concrete AST-extracted bounds VC:
                    // vars [i, count, cap]: i < count ∧ count <= n ∧ cap == CAP ==> i + offset + width <= cap
                    LiaFarkasProblem {
                        name: format!(
                            "{}_loop{}_{access_kind}{seq}_concrete_bounds",
                            self.fn_name, ctx.loop_idx
                        ),
                        num_vars: 3,
                        domain: LiaVarDomain::NonNegativeU64,
                        hyp_coeffs: vec![
                            1, -1, 0, // i - count <= -1
                            0, 1, 0, // count <= n
                            0, 0, 1, // cap <= CAP
                            0, 0, -1, // -cap <= -CAP
                        ],
                        hyp_rhs: vec![-1, i128::from(n), i128::from(cap), -i128::from(cap)],
                        goal_coeffs: vec![1, 0, -1],
                        goal_rhs: -total_end_offset,
                    }
                } else {
                    // Symbolic slice contract bounds VC:
                    // vars [i, count, cap]: i < count ∧ count <= cap ==> i + offset + width <= cap
                    LiaFarkasProblem {
                        name: format!(
                            "{}_loop{}_{access_kind}{seq}_slice_bounds",
                            self.fn_name, ctx.loop_idx
                        ),
                        num_vars: 3,
                        domain: LiaVarDomain::NonNegativeU64,
                        hyp_coeffs: vec![
                            1, -1, 0, // i - count <= -1
                            0, 1, -1, // count - cap <= 0
                        ],
                        hyp_rhs: vec![-1, 0],
                        goal_coeffs: vec![1, 0, -1],
                        goal_rhs: -total_end_offset,
                    }
                }
            }
            SlotAffine::Const(c) => {
                if c < 0 {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_NEGATIVE_SLICE_OFFSET",
                        format!("{access_kind} uses negative constant index {c}"),
                    ));
                }
                let Some(cap) = self.concrete_buf_cap(base_slot, is_store) else {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_UNBOUNDED_MEM_INDEX",
                        format!(
                            "constant-index {access_kind} at {c} on buffer slot {base_slot} requires a concrete buffer capacity (`@pre`/`@requires slice`/`slice_cfg`)"
                        ),
                    ));
                };
                if cap > i64::MAX as u64 {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_LOOP_BOUND_OVERFLOW",
                        "buffer capacity exceeds i64::MAX",
                    ));
                }
                if is_store {
                    if let Ok(c_u64) = u64::try_from(c) {
                        self.derived_sub_writes_by_buf
                            .entry(base_slot)
                            .or_default()
                            .push((c_u64, width_bytes as u64));
                    }
                }
                // Concrete constant-index VC: vars [idx, cap]: idx == c ∧ cap == CAP ==> idx + width <= cap
                LiaFarkasProblem {
                    name: format!("{}_{access_kind}{seq}_const_bounds", self.fn_name),
                    num_vars: 2,
                    domain: LiaVarDomain::NonNegativeU64,
                    hyp_coeffs: vec![
                        1, 0, // idx <= c
                        -1, 0, // -idx <= -c
                        0, 1, // cap <= CAP
                        0, -1, // -cap <= -CAP
                    ],
                    hyp_rhs: vec![c, -c, i128::from(cap), -i128::from(cap)],
                    goal_coeffs: vec![1, -1],
                    goal_rhs: -width_i128,
                }
            }
        };

        match solve_lia_farkas(&bounds_prob) {
            VcSolveOutcome::Certified { cert, .. } => {
                self.entries.push((bounds_prob.name, cert));
                Ok(())
            }
            VcSolveOutcome::Counterexample { detail, .. } => Err(VcGenSynthError::new(
                "E_SYNTH_LIA_COUNTEREXAMPLE",
                format!("{}: {detail}", bounds_prob.name),
            )),
            VcSolveOutcome::Unknown { reason, .. } => Err(VcGenSynthError::new(
                "E_SYNTH_LIA_UNKNOWN",
                format!("{}: {reason}", bounds_prob.name),
            )),
        }
    }

    fn emit_bv_congruence_vc(
        &mut self,
        label_suffix: &str,
        goal_expr_id: u16,
        goal_fact: BvMaskFact,
    ) -> Result<(), VcGenSynthError> {
        let seq = self.bv_vc_seq;
        self.bv_vc_seq = self.bv_vc_seq.saturating_add(1);
        let bv_prob = BvCongruenceProblem {
            name: format!(
                "{}_bv_cong_{seq}_{}",
                self.fn_name,
                sanitize_lean_ident(label_suffix)
            ),
            num_vars: self.bv_dag.next_var_idx,
            exprs: self.bv_dag.exprs[..=(goal_expr_id as usize)].to_vec(),
            hyps: self.bv_dag.hyps.clone(),
            goal_expr_id,
            goal_fact,
        };
        match solve_bv_congruence(&bv_prob) {
            VcSolveOutcome::Certified { cert, .. } => {
                self.entries.push((bv_prob.name, cert));
                Ok(())
            }
            VcSolveOutcome::Counterexample { detail, .. } => {
                Err(VcGenSynthError::new("E_SYNTH_BV_COUNTEREXAMPLE", detail))
            }
            VcSolveOutcome::Unknown { reason, .. } => {
                Err(VcGenSynthError::new("E_SYNTH_BV_UNKNOWN", reason))
            }
        }
    }

    fn walk_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<(), VcGenSynthError> {
        match stmt {
            StoreWorldStmt::Nop => Ok(()),
            StoreWorldStmt::SetConst { dst, imm } => {
                let _ = self.bv_dag.record_set_const(*dst, *imm)?;
                self.affine_vals.insert(*dst, SlotAffine::Const(i128::from(*imm)));
                Ok(())
            }
            StoreWorldStmt::Copy { dst, src } => {
                let _ = self.bv_dag.record_copy(*dst, *src)?;
                if let Some(&aff) = self.affine_vals.get(src) {
                    self.affine_vals.insert(*dst, aff);
                } else {
                    self.affine_vals.remove(dst);
                }
                Ok(())
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                let _ = self.bv_dag.record_binop(*op, *dst, *lhs, *rhs)?;
                let next_aff = match (op, self.affine_vals.get(lhs).copied(), self.affine_vals.get(rhs).copied()) {
                    (ScalarBinOp::Add, Some(SlotAffine::Const(a)), Some(SlotAffine::Const(b))) => {
                        a.checked_add(b).map(SlotAffine::Const)
                    }
                    (
                        ScalarBinOp::Add,
                        Some(SlotAffine::LoopIterPlusConst { loop_depth, offset }),
                        Some(SlotAffine::Const(c)),
                    )
                    | (
                        ScalarBinOp::Add,
                        Some(SlotAffine::Const(c)),
                        Some(SlotAffine::LoopIterPlusConst { loop_depth, offset }),
                    ) => offset
                        .checked_add(c)
                        .map(|off| SlotAffine::LoopIterPlusConst {
                            loop_depth,
                            offset: off,
                        }),
                    (ScalarBinOp::Sub, Some(SlotAffine::Const(a)), Some(SlotAffine::Const(b))) => {
                        a.checked_sub(b).map(SlotAffine::Const)
                    }
                    (
                        ScalarBinOp::Sub,
                        Some(SlotAffine::LoopIterPlusConst { loop_depth, offset }),
                        Some(SlotAffine::Const(c)),
                    ) => offset
                        .checked_sub(c)
                        .map(|off| SlotAffine::LoopIterPlusConst {
                            loop_depth,
                            offset: off,
                        }),
                    _ => None,
                };
                if let Some(aff) = next_aff {
                    self.affine_vals.insert(*dst, aff);
                } else {
                    self.affine_vals.remove(dst);
                }
                Ok(())
            }
            StoreWorldStmt::Load {
                rc,
                width,
                dst,
                base,
                idx,
            } => {
                match rc {
                    MemRegionClass::Ram => {}
                    MemRegionClass::MmioVolatile => {
                        return Err(VcGenSynthError::new(
                            "E_SYNTH_UNSUPPORTED_MMIO",
                            "volatile MMIO loads are not supported by Fast-VC synthesis",
                        ));
                    }
                }
                self.discharge_mem_access_bound(false, *base, *idx, width.byte_len())?;
                let _ = self.bv_dag.record_load(*dst, *width)?;
                self.affine_vals.remove(dst);
                Ok(())
            }
            StoreWorldStmt::Store {
                rc,
                width,
                base,
                idx,
                val,
            } => {
                match rc {
                    MemRegionClass::Ram => {}
                    MemRegionClass::MmioVolatile => {
                        return Err(VcGenSynthError::new(
                            "E_SYNTH_UNSUPPORTED_MMIO",
                            "volatile MMIO stores are not supported by Fast-VC synthesis",
                        ));
                    }
                }
                self.written_buf_slots.insert(*base);
                self.discharge_mem_access_bound(true, *base, *idx, width.byte_len())?;
                if let Some(&eid) = self.bv_dag.slot_to_expr.get(val) {
                    let fact = self.bv_dag.facts[eid as usize];
                    if fact.mask != 0
                        && !matches!(
                            self.bv_dag.exprs[eid as usize],
                            BvCongExpr::Const { .. } | BvCongExpr::Var { .. }
                        )
                    {
                        self.emit_bv_congruence_vc(&format!("store_slot{val}"), eid, fact)?;
                    }
                }
                Ok(())
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body,
            } => {
                let mut mutated: BTreeSet<usize> = BTreeSet::new();
                collect_mutated_slots_ast(body, &mut mutated);
                if mutated.contains(iter_slot) || mutated.contains(count_slot) {
                    return Err(VcGenSynthError::new(
                        "E_SYNTH_LOOP_MUTATES_BOUND_OR_ITER",
                        format!(
                            "loop body mutates iterator slot {iter_slot} or count slot {count_slot}"
                        ),
                    ));
                }

                let loop_idx = self.next_loop_idx;
                self.next_loop_idx = self.next_loop_idx.saturating_add(1);
                let count_bound = self.resolve_loop_count_bound(*count_slot);
                let parent_ctx = self.active_loops.last().copied();
                let loop_prob = build_ast_loop_induct_problem(
                    self.fn_name,
                    loop_idx,
                    parent_ctx,
                    count_bound,
                )?;
                match solve_loop_inv_induct(&loop_prob) {
                    VcSolveOutcome::Certified { cert, .. } => {
                        self.entries.push((loop_prob.name, cert));
                    }
                    VcSolveOutcome::Counterexample { detail, .. } => {
                        return Err(VcGenSynthError::new(
                            "E_SYNTH_LOOP_INDUCT_COUNTEREXAMPLE",
                            detail,
                        ));
                    }
                    VcSolveOutcome::Unknown { reason, .. } => {
                        return Err(VcGenSynthError::new("E_SYNTH_LOOP_INDUCT_UNKNOWN", reason));
                    }
                }

                // Compute sound Kleene fixed-point BvMaskFact loop invariants across all mutated
                // slots (NEVER unrolling the loop body once as straight-line code!).
                let entry_facts = self.bv_dag.current_facts();
                let inv_facts = compute_loop_bv_fixed_point(
                    *iter_slot,
                    body,
                    &entry_facts,
                    &self.bv_dag.const_vals,
                );

                // Enter loop body strictly under loop-invariant hypotheses for mutated slots.
                for (&s, &inv_f) in &inv_facts {
                    let _ = self.bv_dag.alloc_slot_var(s, inv_f)?;
                    self.affine_vals.remove(&s);
                }
                let loop_depth = self.active_loops.len();
                self.active_loops.push(ActiveLoopCtx {
                    loop_idx,
                    count_bound,
                });
                self.affine_vals.insert(
                    *iter_slot,
                    SlotAffine::LoopIterPlusConst {
                        loop_depth,
                        offset: 0,
                    },
                );

                // Walk loop body strictly relative to loop-invariant state.
                self.walk_stmt(body)?;

                // Discharge inductive BV-invariant preservation for every mutated slot with
                // a non-trivial invariant updated by bitwise/shift/add operations inside body.
                for (&s, &inv_f) in &inv_facts {
                    if s == *iter_slot || inv_f.mask == 0 {
                        continue;
                    }
                    if let Some(&exit_eid) = self.bv_dag.slot_to_expr.get(&s) {
                        if !matches!(
                            self.bv_dag.exprs[exit_eid as usize],
                            BvCongExpr::Const { .. } | BvCongExpr::Var { .. }
                        ) {
                            self.emit_bv_congruence_vc(
                                &format!("loop{loop_idx}_inv_slot{s}"),
                                exit_eid,
                                inv_f,
                            )?;
                        }
                    }
                }

                self.active_loops.pop();

                // On loop exit: rebind EVERY mutated slot (and iterator) to fresh loop-invariant
                // Var nodes so post-loop blocks NEVER see 1-iteration unrolled body expressions!
                for (&s, &inv_f) in &inv_facts {
                    let _ = self.bv_dag.alloc_slot_var(s, inv_f)?;
                    self.affine_vals.remove(&s);
                }
                Ok(())
            }
            StoreWorldStmt::Pair(a, b) => {
                self.walk_stmt(a)?;
                self.walk_stmt(b)
            }
            StoreWorldStmt::IfNz { .. }
            | StoreWorldStmt::BreakIf { .. }
            | StoreWorldStmt::Call { .. }
            | StoreWorldStmt::CallSW { .. }
            | StoreWorldStmt::LoadBE { .. }
            | StoreWorldStmt::StoreBE { .. } => Err(VcGenSynthError::new(
                "E_SYNTH_UNSUPPORTED_STMT",
                "unsupported StoreWorld statement construct (branch/break_if/call/big-endian) in Fast-VC AST extractor",
            )),
        }
    }
}

/// Closed-loop Zero-Human-Lean Proof Factory for `.nssa` functions.
///
/// Parses `.nssa` through the canonical `StoreWorldSsaProgram` AST parser (`parse_store_world_ssa`)
/// plus `@pre`/`@requires` contracts, extracts genuine AST-driven loop invariants (`LoopInvInduct`),
/// exact affine/concrete memory-access bounds (`LiaFarkas`), loop-invariant fixed-point bitwise
/// congruences (`BvCongruence`, ZERO 1-iteration loop unrolling), and declared disjoint memory
/// slice frames (`SliceDisjointFrame`, ZERO fabricated dummy addresses), verifies EVERY certificate
/// through Verus-verified `noble_pcc_elf_core::vc_cert_checker_core`, binds the bundle with
/// full-content BLAKE3, and lifts to a pure Lean 4.35 theorem referencing
/// `NobleFastVcSound.checkFastVcBundle_sound`.
pub fn synthesize_and_prove_nssa_fastvc_bundle(
    nssa_source: &str,
    slice_cfg: Option<&FastVcFactorySliceConfig>,
) -> Result<SynthesizedFastVcProofFactory, VcGenSynthError> {
    // 1. Parse `@requires` contracts + parameter layout and canonical `StoreWorldSsaProgram` AST
    let (requires_contract, _param_slots, buf_param_slots, source_without_requires) =
        parse_requires_and_params(nssa_source)?;
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(&source_without_requires);
    let registry = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(&exec_nssa, &registry)
        .map_err(|e| VcGenSynthError::new("E_SYNTH_AST_PARSE", format!("{}: {}", e.code, e.message)))?;
    let hints = synthesize_loop_hints(&source_without_requires)?;
    let fn_name = prog.fn_name().to_string();

    // 2. Collect real parameter scalar bounds and buffer capacities from `@pre` + `@requires`
    let mut param_bounds = requires_contract.param_bounds.clone();
    let entry_pre = prog.entry_pre();
    for &(arg_idx, lo, hi) in &entry_pre.arg_bounds {
        intersect_param_bound(&mut param_bounds, arg_idx, Some(lo), Some(hi))?;
    }
    for &(_ptr_arg, len_arg, max_len) in &entry_pre.readable_slices {
        intersect_param_bound(&mut param_bounds, len_arg, None, Some(max_len))?;
    }
    for t in &entry_pre.writable_tables {
        intersect_param_bound(&mut param_bounds, t.cap_arg, None, Some(t.max_cap))?;
    }

    let mut readable_const_caps: BTreeMap<usize, u64> = BTreeMap::new();
    for &(arg_idx, bytes) in &entry_pre.readable_const {
        readable_const_caps.insert(arg_idx, bytes);
    }
    let mut writable_const_caps: BTreeMap<usize, u64> = BTreeMap::new();
    for &(arg_idx, bytes) in &entry_pre.writable_const {
        writable_const_caps.insert(arg_idx, bytes);
    }

    // 3. Walk the real `StoreWorldStmt` AST to extract & discharge LoopInvInduct, LiaFarkas, BvCongruence
    let mut extractor = AstFastVcExtractor {
        fn_name: &fn_name,
        buf_param_slots: &buf_param_slots,
        param_bounds,
        requires_slices: &requires_contract.slice_windows,
        readable_const_caps,
        writable_const_caps,
        slice_cfg,
        bv_dag: AstBvDagBuilder::new(),
        affine_vals: BTreeMap::new(),
        active_loops: Vec::new(),
        next_loop_idx: 0,
        mem_vc_seq: 0,
        bv_vc_seq: 0,
        entries: Vec::new(),
        written_buf_slots: BTreeSet::new(),
        derived_sub_writes_by_buf: BTreeMap::new(),
    };
    extractor.walk_stmt(prog.body())?;

    let mut entries = extractor.entries;
    let written_buf_slots = extractor.written_buf_slots;
    let derived_sub_writes_by_buf = extractor.derived_sub_writes_by_buf;

    // 4. Discharge `SliceDisjointFrame` strictly from explicit `slice_cfg` OR `@requires slice`
    //    contracts (NEVER fabricate dummy hardcoded addresses!).
    if let Some(cfg) = slice_cfg {
        let sub_writes = if cfg.sub_writes.is_empty() {
            let mut derived = Vec::new();
            for (&w_slot, spans) in &derived_sub_writes_by_buf {
                if written_buf_slots.contains(&w_slot) {
                    for &(off, len) in spans {
                        let base = cfg.write_slice.base.checked_add(off).ok_or_else(|| {
                            VcGenSynthError::new(
                                "E_SYNTH_SLICE_FRAME_FAILED",
                                "sub-write base + offset overflow",
                            )
                        })?;
                        derived.push(SliceWindow { base, len });
                    }
                }
            }
            if derived.is_empty() {
                vec![cfg.write_slice]
            } else {
                derived
            }
        } else {
            cfg.sub_writes.clone()
        };
        let frame_prob = SliceDisjointFrameProblem {
            name: format!("{fn_name}_slice_disjoint_frame"),
            write_slice: cfg.write_slice,
            frame_slice: cfg.frame_slice,
            sub_writes,
        };
        match solve_slice_disjoint_frame(&frame_prob) {
            VcSolveOutcome::Certified { cert, .. } => {
                entries.push((frame_prob.name, cert));
            }
            VcSolveOutcome::Counterexample { detail, .. } => {
                return Err(VcGenSynthError::new("E_SYNTH_SLICE_FRAME_FAILED", detail));
            }
            VcSolveOutcome::Unknown { reason, .. } => {
                return Err(VcGenSynthError::new("E_SYNTH_SLICE_FRAME_UNKNOWN", reason));
            }
        }
    } else if !requires_contract.slice_windows.is_empty() {
        let mut frame_idx = 0usize;
        for (&write_slot, &write_slice) in &requires_contract.slice_windows {
            if !written_buf_slots.contains(&write_slot) {
                continue;
            }
            let sub_writes = if !requires_contract.explicit_sub_writes.is_empty() {
                requires_contract.explicit_sub_writes.clone()
            } else if let Some(spans) = derived_sub_writes_by_buf.get(&write_slot) {
                let mut subs = Vec::with_capacity(spans.len());
                for &(off, len) in spans {
                    let base = write_slice.base.checked_add(off).ok_or_else(|| {
                        VcGenSynthError::new(
                            "E_SYNTH_SLICE_FRAME_FAILED",
                            "derived sub-write base + offset overflow",
                        )
                    })?;
                    subs.push(SliceWindow { base, len });
                }
                if subs.is_empty() {
                    vec![write_slice]
                } else {
                    subs
                }
            } else {
                vec![write_slice]
            };
            for (&frame_slot, &frame_slice) in &requires_contract.slice_windows {
                if frame_slot == write_slot || written_buf_slots.contains(&frame_slot) {
                    continue;
                }
                let frame_prob = SliceDisjointFrameProblem {
                    name: format!("{fn_name}_requires_slice_frame_{frame_idx}"),
                    write_slice,
                    frame_slice,
                    sub_writes: sub_writes.clone(),
                };
                frame_idx = frame_idx.saturating_add(1);
                match solve_slice_disjoint_frame(&frame_prob) {
                    VcSolveOutcome::Certified { cert, .. } => {
                        entries.push((frame_prob.name, cert));
                    }
                    VcSolveOutcome::Counterexample { detail, .. } => {
                        return Err(VcGenSynthError::new("E_SYNTH_SLICE_FRAME_FAILED", detail));
                    }
                    VcSolveOutcome::Unknown { reason, .. } => {
                        return Err(VcGenSynthError::new("E_SYNTH_SLICE_FRAME_UNKNOWN", reason));
                    }
                }
            }
        }
    }

    if entries.is_empty() {
        return Err(VcGenSynthError::new(
            "E_SYNTH_NO_VC_OBLIGATIONS",
            "parsed .nssa AST produced zero Fast-VC obligations (refusing empty bundle)",
        ));
    }

    // 5. Assemble Verus-checked digest-bound bundle + lift to live Lean 4.35 (`NobleFastVcSound`)
    let (bundle, verus_receipts) = SynthesizedFastVcBundle::build_verified(fn_name.clone(), entries)
        .map_err(|e| {
            VcGenSynthError::new(
                "E_SYNTH_VERUS_CORE_REJECTED",
                format!("Verus checker rejected synthesized bundle: {e:?}"),
            )
        })?;
    let _ = bundle
        .verify_integrity_and_verus()
        .map_err(|code| VcGenSynthError::new(code, "bundle integrity check failed"))?;

    let theorem_name = format!("{}_fastvc_bundle_sound", sanitize_lean_ident(&fn_name));
    let lifted_lean = lift_fast_vc_bundle_to_lean4(&theorem_name, &bundle).map_err(|code| {
        VcGenSynthError::new(code, "failed to lift Fast-VC bundle to Lean 4.35")
    })?;

    Ok(SynthesizedFastVcProofFactory {
        schema: VCGEN_FASTVC_FACTORY_SCHEMA,
        trust_role: VCGEN_SYNTH_TRUST_ROLE,
        execution_admitted: false,
        hints,
        bundle,
        verus_receipts,
        lifted_lean,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_verify_core::vcgen_refine_pipeline::{
        AnnotatedNssaSpec, LinearInsnBound, CALLEE_SAVED_VALID_MASK,
    };

    fn check_consumer_preflight(annotated: &str) -> AnnotatedNssaSpec {
        let bound = LinearInsnBound::new(40, 16, 1024).expect("valid bound");
        AnnotatedNssaSpec::parse(annotated, bound, 0, CALLEE_SAVED_VALID_MASK)
            .expect("consumer vcgen_refine_pipeline must accept synthesized annotations")
    }

    #[test]
    fn synthesizes_single_loop_mem_fill_and_passes_consumer_preflight() {
        let unannotated = r#"
@pre readable_const 0 8
@post ret == %len
@post forall %j in 0..%len: mem.u8[%out + %j] == (%val & 255)
@post writes_only %out[0..%len)
fn noble_mem_fill(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %byte = i64.and %val, %c255
  for %i in 0..%len {
    buf.store.u8 %out, %i, %byte
  }
  ret %len
}
"#;
        let synth = synthesize_loop_hints(unannotated).expect("synth mem_fill");
        assert_eq!(synth.schema(), VCGEN_SYNTH_SCHEMA);
        assert_eq!(synth.trust_role(), VCGEN_SYNTH_TRUST_ROLE);
        assert!(!synth.execution_admitted());
        assert_eq!(synth.loop_hints().len(), 1);
        assert!(!synth.loop_hints()[0].is_lexicographic());
        assert_eq!(synth.loop_hints()[0].decreases_clause(), "%len - %i");

        let spec = check_consumer_preflight(synth.annotated_nssa());
        assert_eq!(spec.loop_vc_plans().len(), 1);
        assert!(!spec.preflight_summary().execution_admitted());
    }

    #[test]
    fn synthesizes_nested_bitwise_loop_with_lexicographic_decreases() {
        let unannotated = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn nested_bitwise_mix(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 4
  %c5a = const 90
  for %i in 0..%len {
    %acc = i64.and %val, %c255
    for %r in 0..%rounds {
      %acc = i64.xor %acc, %c5a
    }
    buf.store.u8 %out, %i, %acc
  }
  ret %len
}
"#;
        let synth = synthesize_loop_hints(unannotated).expect("synth nested loop");
        assert!(!synth.execution_admitted());
        assert_eq!(synth.loop_hints().len(), 2);
        assert_eq!(synth.loop_hints()[1].parent_loop_idx(), Some(0));
        assert_eq!(synth.loop_hints()[1].nesting_depth(), 1);
        assert!(synth.loop_hints()[1].is_lexicographic());
        assert_eq!(
            synth.loop_hints()[1].decreases_clause(),
            "(%len - %i, %rounds - %r)"
        );
        assert!(synth.loop_hints()[1]
            .inv_clauses()
            .iter()
            .any(|c| c == "(%acc & 255) == %acc"));

        let spec = check_consumer_preflight(synth.annotated_nssa());
        assert_eq!(spec.preflight_summary().nested_loop_count(), 1);
        assert_eq!(spec.preflight_summary().max_nesting_depth(), 1);
        assert!(spec.preflight_summary().inner_frame_subsets_verified());
    }

    #[test]
    fn synthesizes_slice_copy_disjoint_and_slice_eq_invariants() {
        let unannotated = r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn slice_copy(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  for %i in 0..%len {
    %b = buf.load.u8 %ro, %i
    buf.store.u8 %out, %i, %b
  }
  ret %len
}
"#;
        let synth = synthesize_loop_hints(unannotated).expect("synth slice_copy");
        assert!(synth.loop_hints()[0]
            .inv_clauses()
            .iter()
            .any(|c| c.starts_with("disjoint ")));
        assert!(synth.loop_hints()[0]
            .inv_clauses()
            .iter()
            .any(|c| c.starts_with("slice_eq ")));

        let spec = check_consumer_preflight(synth.annotated_nssa());
        assert_eq!(spec.loop_vc_plans().len(), 1);
    }

    #[test]
    fn compiles_and_synthesizes_four_multi_loop_bitwise_corpus_kernels() {
        use crate::native_refine_bridge::build_untrusted_location_hints;
        use crate::store_world_regalloc::compile_store_world_regalloc;
        use noble_ssa::nssa_call_ir::CalleeRegistry;
        use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
        use noble_verify_core::option_b_dag::decode_hex32_strict;
        use noble_verify_core::vcgen_refine_pipeline::{
            AnnotatedSpecConfig, ConsumerNativeRefineStatement, UntrustedLocationHints,
        };

        let kernels: &[(&str, &str)] = &[
            (
                "dual_pass_xor_mask",
                r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn dual_pass_xor_mask(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %c5a = const 90
  for %i in 0..%len {
    %b0 = i64.and %val, %c255
    buf.store.u8 %out, %i, %b0
  }
  for %j in 0..%len {
    %cur = buf.load.u8 %out, %j
    %x1 = i64.xor %cur, %c5a
    %x2 = i64.and %x1, %c255
    buf.store.u8 %out, %j, %x2
  }
  ret %len
}
"#,
            ),
            (
                "triple_round_fnv_mix",
                r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn triple_round_fnv_mix(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %c37 = const 55
  %c19 = const 19
  %c2 = const 2
  for %i in 0..%len {
    %b0 = i64.and %val, %c255
    buf.store.u8 %out, %i, %b0
  }
  for %j in 0..%len {
    %cur = buf.load.u8 %out, %j
    %t1 = i64.xor %cur, %c37
    %t2 = i64.add %t1, %c19
    %t3 = i64.and %t2, %c255
    buf.store.u8 %out, %j, %t3
  }
  for %k in 0..%len {
    %cur2 = buf.load.u8 %out, %k
    %s1 = i64.shr %cur2, %c2
    %s2 = i64.xor %cur2, %s1
    %s3 = i64.and %s2, %c255
    buf.store.u8 %out, %k, %s3
  }
  ret %len
}
"#,
            ),
            (
                "dual_pass_bitmask_scrub",
                r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn dual_pass_bitmask_scrub(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c15 = const 15
  %c48 = const 48
  %c127 = const 127
  %c21 = const 21
  for %i in 0..%len {
    %lo = i64.and %val, %c15
    %hi = i64.or %lo, %c48
    buf.store.u8 %out, %i, %hi
  }
  for %j in 0..%len {
    %cur = buf.load.u8 %out, %j
    %m1 = i64.and %cur, %c127
    %m2 = i64.xor %m1, %c21
    buf.store.u8 %out, %j, %m2
  }
  ret %len
}
"#,
            ),
            (
                "nested_2d_round_mix",
                r#"
@pre readable_const 0 8
@post ret == %len
@post writes_only %out[0..%len)
fn nested_2d_round_mix(buf.u8 %ro, buf.u8 %out, %len: i64, %val: i64) -> i64 {
  %c255 = const 255
  %rounds = const 4
  %c5a = const 90
  for %i in 0..%len {
    %acc = i64.and %val, %c255
    for %r in 0..%rounds {
      %acc = i64.xor %acc, %c5a
    }
    %outb = i64.and %acc, %c255
    buf.store.u8 %out, %i, %outb
  }
  ret %len
}
"#,
            ),
        ];

        for &(name, unannotated) in kernels {
            let synth = synthesize_loop_hints(unannotated).expect("synth kernel");
            assert!(!synth.execution_admitted());
            let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(synth.annotated_nssa());
            let empty_reg = CalleeRegistry::with_builtin_proved_kernels();
            let prog = parse_store_world_ssa(&exec_nssa, &empty_reg).expect("parse_store_world_ssa");
            let compiled = compile_store_world_regalloc(&prog).expect("compile_store_world_regalloc");
            let loc_hints = build_untrusted_location_hints(&compiled.locations, &compiled.text_bytes)
                .expect("build_untrusted_location_hints");

            let auth_ssa = decode_hex32_strict(prog.ssa_blake3()).expect("decode ssa_blake3");
            let bound = LinearInsnBound::new(64, 32, 1024).expect("valid bound");
            let spec = AnnotatedNssaSpec::parse_with_config(
                synth.annotated_nssa(),
                &AnnotatedSpecConfig {
                    linear_bound: bound,
                    target_abi: "x86_64-sysv",
                    max_stack_bytes: 256,
                    callee_saved_mask: CALLEE_SAVED_VALID_MASK,
                    authoritative_ssa_blake3: Some(auth_ssa),
                },
            )
            .expect("parse AnnotatedNssaSpec");

            let frags_json: Vec<serde_json::Value> = loc_hints
                .fragments
                .iter()
                .map(|f| {
                    serde_json::json!({
                        "offset": f.offset,
                        "len": f.len,
                        "bytes_hex": encode_hex_lower(&f.bytes),
                        "jump_targets": f.jump_targets,
                    })
                })
                .collect();
            let hints_json = serde_json::json!({
                "schema": "noble-store-world-locations/v2",
                "trust_role": "untrusted_compiler_zero_lean_emission",
                "fn_name": name,
                "ssa_blake3": prog.ssa_blake3(),
                "raw_text_blake3": encode_hex_lower(blake3::hash(&compiled.text_bytes).as_bytes()),
                "text_bytes": compiled.text_bytes.len(),
                "epilogue_offset": compiled.locations.epilogue_offset,
                "spill_frame_bytes": compiled.locations.frame_bytes,
                "saved_callee_regs": compiled.locations.saved_callee_regs,
                "fragment_offsets": frags_json,
            })
            .to_string();
            let parsed_hints = UntrustedLocationHints::parse_strict_json(&hints_json)
                .expect("UntrustedLocationHints::parse_strict_json");
            let stmt = ConsumerNativeRefineStatement::build(spec, &parsed_hints, &compiled.text_bytes)
                .expect("ConsumerNativeRefineStatement::build");
            assert_eq!(stmt.spec().fn_name(), name);
            assert!(compiled.text_bytes.len() >= 40);
            println!("=== KERNEL {name} ===");
            println!("BYTES({}): {:?}", compiled.text_bytes.len(), compiled.text_bytes);
            println!("SAVED: {:?}, FRAME: {}, EPI: {}", compiled.locations.saved_callee_regs, compiled.locations.frame_bytes, compiled.locations.epilogue_offset);
            println!("SLOTS: {:?}", compiled.locations.slots);
            println!("LOOPS: {:?}", compiled.locations.loops);
            println!("FRAGS: {}", serde_json::to_string(&frags_json).unwrap());
            println!("ANNOTATED:\n{}", synth.annotated_nssa());
        }
    }
}
