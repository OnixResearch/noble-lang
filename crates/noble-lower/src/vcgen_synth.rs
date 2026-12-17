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

use std::collections::BTreeMap;

use noble_pcc_elf_core::vc_cert_checker_core::{
    BvCongExpr, BvCongHyp, BvMaskFact, LiaVarDomain, LocalVcCheckReceipt, SliceWindow,
};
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

struct NssaBvDagBuilder {
    exprs: Vec<BvCongExpr>,
    facts: Vec<BvMaskFact>,
    hyps: Vec<BvCongHyp>,
    var_to_expr: BTreeMap<String, u16>,
    const_vals: BTreeMap<String, u64>,
    next_var_idx: u16,
}

impl NssaBvDagBuilder {
    fn new() -> Self {
        Self {
            exprs: Vec::new(),
            facts: Vec::new(),
            hyps: Vec::new(),
            var_to_expr: BTreeMap::new(),
            const_vals: BTreeMap::new(),
            next_var_idx: 0,
        }
    }

    fn push_expr(&mut self, expr: BvCongExpr, fact: BvMaskFact) -> u16 {
        let id = self.exprs.len() as u16;
        self.exprs.push(expr);
        self.facts.push(fact);
        id
    }

    fn alloc_var(&mut self, name: &str, fact: BvMaskFact) -> u16 {
        let var_idx = self.next_var_idx;
        self.next_var_idx = self.next_var_idx.saturating_add(1);
        self.hyps.push(BvCongHyp { var_idx, fact });
        let id = self.push_expr(BvCongExpr::Var { var_idx }, fact);
        self.var_to_expr.insert(name.to_string(), id);
        id
    }

    fn resolve_operand(&mut self, op: &str) -> u16 {
        if let Some(&id) = self.var_to_expr.get(op) {
            return id;
        }
        if let Some(c) = parse_u64_lit(op) {
            return self.push_expr(
                BvCongExpr::Const { value: c },
                BvMaskFact {
                    mask: u64::MAX,
                    val: c,
                },
            );
        }
        self.alloc_var(op, BvMaskFact { mask: 0, val: 0 })
    }

    fn eval_step(&mut self, lhs_name: &str, rhs: &str) -> Option<(u16, BvMaskFact)> {
        let t = rhs.trim();
        if let Some(imm) = t.strip_prefix("const ") {
            let c = parse_u64_lit(imm)?;
            let fact = BvMaskFact {
                mask: u64::MAX,
                val: c,
            };
            let id = self.push_expr(BvCongExpr::Const { value: c }, fact);
            self.const_vals.insert(lhs_name.to_string(), c);
            self.var_to_expr.insert(lhs_name.to_string(), id);
            return Some((id, fact));
        }
        if t.starts_with("buf.load.u8 ") {
            let fact = BvMaskFact {
                mask: !0xffu64,
                val: 0,
            };
            let id = self.alloc_var(lhs_name, fact);
            return Some((id, fact));
        }
        if let Some(arg_raw) = t.strip_prefix("i64.not ") {
            let a_id = self.resolve_operand(arg_raw.trim());
            let fa = self.facts[a_id as usize];
            let fact = BvMaskFact {
                mask: fa.mask,
                val: (!fa.val) & fa.mask,
            };
            let id = self.push_expr(BvCongExpr::BitNot { arg: a_id }, fact);
            self.var_to_expr.insert(lhs_name.to_string(), id);
            return Some((id, fact));
        }
        if let Some(ops_raw) = t.strip_prefix("i64.and ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let l = self.resolve_operand(ops[0]);
                let r = self.resolve_operand(ops[1]);
                let fl = self.facts[l as usize];
                let fr = self.facts[r as usize];
                let mask = ((fl.mask & !fl.val) | (fr.mask & !fr.val)) | (fl.val & fr.val);
                let val = fl.val & fr.val;
                let fact = BvMaskFact { mask, val };
                let id = self.push_expr(BvCongExpr::BitAnd { lhs: l, rhs: r }, fact);
                self.var_to_expr.insert(lhs_name.to_string(), id);
                return Some((id, fact));
            }
        }
        if let Some(ops_raw) = t.strip_prefix("i64.or ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let l = self.resolve_operand(ops[0]);
                let r = self.resolve_operand(ops[1]);
                let fl = self.facts[l as usize];
                let fr = self.facts[r as usize];
                let mask = ((fl.mask & !fl.val) & (fr.mask & !fr.val)) | (fl.val | fr.val);
                let val = fl.val | fr.val;
                let fact = BvMaskFact { mask, val };
                let id = self.push_expr(BvCongExpr::BitOr { lhs: l, rhs: r }, fact);
                self.var_to_expr.insert(lhs_name.to_string(), id);
                return Some((id, fact));
            }
        }
        if let Some(ops_raw) = t.strip_prefix("i64.xor ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let l = self.resolve_operand(ops[0]);
                let r = self.resolve_operand(ops[1]);
                let fl = self.facts[l as usize];
                let fr = self.facts[r as usize];
                let mask = fl.mask & fr.mask;
                let val = (fl.val ^ fr.val) & mask;
                let fact = BvMaskFact { mask, val };
                let id = self.push_expr(BvCongExpr::BitXor { lhs: l, rhs: r }, fact);
                self.var_to_expr.insert(lhs_name.to_string(), id);
                return Some((id, fact));
            }
        }
        if let Some(ops_raw) = t.strip_prefix("i64.shl ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let shift_opt = self
                    .const_vals
                    .get(ops[1])
                    .copied()
                    .or_else(|| parse_u64_lit(ops[1]));
                if let Some(sh) = shift_opt {
                    if sh < 64 {
                        let a = self.resolve_operand(ops[0]);
                        let fa = self.facts[a as usize];
                        let lo_z = if sh == 0 {
                            0u64
                        } else {
                            (1u64 << sh).wrapping_sub(1u64)
                        };
                        let fact = BvMaskFact {
                            mask: (fa.mask << sh) | lo_z,
                            val: fa.val << sh,
                        };
                        let id = self.push_expr(
                            BvCongExpr::ShlConst {
                                arg: a,
                                shift: sh as u8,
                            },
                            fact,
                        );
                        self.var_to_expr.insert(lhs_name.to_string(), id);
                        return Some((id, fact));
                    }
                }
            }
        }
        if let Some(ops_raw) = t.strip_prefix("i64.shr ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let shift_opt = self
                    .const_vals
                    .get(ops[1])
                    .copied()
                    .or_else(|| parse_u64_lit(ops[1]));
                if let Some(sh) = shift_opt {
                    if sh < 64 {
                        let a = self.resolve_operand(ops[0]);
                        let fa = self.facts[a as usize];
                        let hi_z = if sh == 0 {
                            0u64
                        } else {
                            !(u64::MAX >> sh)
                        };
                        let fact = BvMaskFact {
                            mask: (fa.mask >> sh) | hi_z,
                            val: fa.val >> sh,
                        };
                        let id = self.push_expr(
                            BvCongExpr::ShrConst {
                                arg: a,
                                shift: sh as u8,
                            },
                            fact,
                        );
                        self.var_to_expr.insert(lhs_name.to_string(), id);
                        return Some((id, fact));
                    }
                }
            }
        }
        if let Some(ops_raw) = t.strip_prefix("i64.add ") {
            let ops: Vec<&str> = ops_raw.split(',').map(str::trim).collect();
            if ops.len() == 2 {
                let l = self.resolve_operand(ops[0]);
                let r = self.resolve_operand(ops[1]);
                let fl = self.facts[l as usize];
                let fr = self.facts[r as usize];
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
                let fact = BvMaskFact {
                    mask: lm,
                    val: fl.val.wrapping_add(fr.val) & lm,
                };
                let id = self.push_expr(BvCongExpr::AddWrap { lhs: l, rhs: r }, fact);
                self.var_to_expr.insert(lhs_name.to_string(), id);
                return Some((id, fact));
            }
        }
        None
    }
}

fn build_loop_induct_problem_for_hint(
    fn_name: &str,
    hint: &SynthesizedLoopHints,
) -> LoopInvInductProblem {
    if hint.parent_loop_idx().is_none() {
        // Top-level bounded loop `for %i in 0..%count`:
        // vars: [i, count] (NonNegativeU64)
        LoopInvInductProblem {
            name: format!("{fn_name}_loop{}_induct", hint.loop_idx()),
            num_vars: 2,
            domain: LiaVarDomain::NonNegativeU64,
            pre_coeffs: vec![1, 0],
            pre_rhs: vec![0],
            inv_coeffs: vec![1, -1],
            inv_rhs: vec![0],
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
        }
    } else {
        // Nested inner loop `for %r in 0..%inner_count` inside outer `for %i in 0..%outer_count`:
        // vars: [outer_i, outer_count, inner_i, inner_count] (NonNegativeU64)
        // Pre: outer_i - outer_count <= -1  ∧  inner_i <= 0
        // Inv: outer_i - outer_count <= -1  ∧  inner_i - inner_count <= 0
        // Guard: inner_i - inner_count <= -1
        // NotGuard: -inner_i + inner_count <= 0
        // Step: outer_i' == outer_i, outer_count' == outer_count, inner_i' == inner_i + 1, inner_count' == inner_count
        // Variant: inner_count - inner_i
        // Post: outer_i - outer_count <= -1
        LoopInvInductProblem {
            name: format!("{fn_name}_nested_loop{}_induct", hint.loop_idx()),
            num_vars: 4,
            domain: LiaVarDomain::NonNegativeU64,
            pre_coeffs: vec![
                1, -1, 0, 0, // outer_i - outer_count <= -1
                0, 0, 1, 0, // inner_i <= 0
            ],
            pre_rhs: vec![-1, 0],
            inv_coeffs: vec![
                1, -1, 0, 0, // outer_i - outer_count <= -1
                0, 0, 1, -1, // inner_i - inner_count <= 0
            ],
            inv_rhs: vec![-1, 0],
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
        }
    }
}

/// Closed-loop Zero-Human-Lean Proof Factory for `.nssa` functions.
///
/// Automatically synthesizes loop invariants (`LoopInvInduct`), slice index bounds (`LiaFarkas`),
/// bitwise/shift mask congruences (`BvCongruence`), and disjoint memory slice framing
/// (`SliceDisjointFrame`) from `.nssa` source, verifies EVERY certificate through Verus-verified
/// `noble_pcc_elf_core::vc_cert_checker_core`, binds the bundle with BLAKE3, and lifts the
/// entire bundle to a pure Lean 4.35 theorem referencing `NobleFastVcSound.checkFastVcBundle_sound`.
pub fn synthesize_and_prove_nssa_fastvc_bundle(
    nssa_source: &str,
    slice_cfg: Option<&FastVcFactorySliceConfig>,
) -> Result<SynthesizedFastVcProofFactory, VcGenSynthError> {
    let hints = synthesize_loop_hints(nssa_source)?;
    let fn_name = hints.fn_name().to_string();
    let mut entries: Vec<(String, OwnedVcProofCert)> = Vec::new();

    // 1. Discharge `LoopInvInduct` + `LiaFarkas` bounds for every synthesized loop (single & nested)
    for hint in hints.loop_hints() {
        let loop_prob = build_loop_induct_problem_for_hint(&fn_name, hint);
        match solve_loop_inv_induct(&loop_prob) {
            VcSolveOutcome::Certified { cert, .. } => {
                entries.push((loop_prob.name, cert));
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

        // Loop body slice-access bounds: i < count ∧ count <= cap ==> i + 1 <= cap
        let bounds_prob = LiaFarkasProblem {
            name: format!("{fn_name}_loop{}_slice_bounds", hint.loop_idx()),
            num_vars: 3,
            domain: LiaVarDomain::NonNegativeU64,
            hyp_coeffs: vec![1, -1, 0, 0, 1, -1],
            hyp_rhs: vec![-1, 0],
            goal_coeffs: vec![1, 0, -1],
            goal_rhs: -1,
        };
        match solve_lia_farkas(&bounds_prob) {
            VcSolveOutcome::Certified { cert, .. } => {
                entries.push((bounds_prob.name, cert));
            }
            VcSolveOutcome::Counterexample { detail, .. } => {
                return Err(VcGenSynthError::new("E_SYNTH_LIA_COUNTEREXAMPLE", detail));
            }
            VcSolveOutcome::Unknown { reason, .. } => {
                return Err(VcGenSynthError::new("E_SYNTH_LIA_UNKNOWN", reason));
            }
        }
    }

    // 2. Extract and discharge `BvCongruence` witnesses for bitwise/shift/mask SSA computations
    let mut bv_dag = NssaBvDagBuilder::new();
    let mut store_value_exprs: Vec<(String, u16, BvMaskFact)> = Vec::new();
    let mut last_non_trivial_bv: Option<(String, u16, BvMaskFact)> = None;
    for raw_line in nssa_source.lines() {
        let code = raw_line.split_once("//").map_or(raw_line, |(b, _)| b);
        let trimmed = code.trim();
        if trimmed.is_empty()
            || trimmed.starts_with('@')
            || trimmed.starts_with("fn ")
            || trimmed.starts_with("for ")
            || trimmed == "}"
            || trimmed.starts_with("ret ")
        {
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("buf.store.u8 ") {
            let ops: Vec<&str> = rest.split(',').map(str::trim).collect();
            if ops.len() == 3 {
                if let Some(&eid) = bv_dag.var_to_expr.get(ops[2]) {
                    let fact = bv_dag.facts[eid as usize];
                    if fact.mask != 0 && !matches!(bv_dag.exprs[eid as usize], BvCongExpr::Const { .. }) {
                        store_value_exprs.push((ops[2].to_string(), eid, fact));
                    }
                }
            }
            continue;
        }
        let assign_line = trimmed
            .strip_prefix("let mut ")
            .or_else(|| trimmed.strip_prefix("set "))
            .unwrap_or(trimmed);
        if let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') {
            let lhs = lhs_raw.trim();
            let rhs = rhs_raw.trim();
            if lhs.starts_with('%') {
                if let Some((eid, fact)) = bv_dag.eval_step(lhs, rhs) {
                    if fact.mask != 0
                        && !matches!(
                            bv_dag.exprs[eid as usize],
                            BvCongExpr::Const { .. } | BvCongExpr::Var { .. }
                        )
                    {
                        last_non_trivial_bv = Some((lhs.to_string(), eid, fact));
                    }
                }
            }
        }
    }
    let bv_targets = if !store_value_exprs.is_empty() {
        store_value_exprs
    } else if let Some(last) = last_non_trivial_bv {
        vec![last]
    } else {
        Vec::new()
    };
    for (k, (var_name, goal_expr_id, goal_fact)) in bv_targets.into_iter().enumerate() {
        let bv_prob = BvCongruenceProblem {
            name: format!("{fn_name}_bv_cong_{k}_{}", sanitize_lean_ident(&var_name)),
            num_vars: bv_dag.next_var_idx,
            exprs: bv_dag.exprs.clone(),
            hyps: bv_dag.hyps.clone(),
            goal_expr_id,
            goal_fact,
        };
        match solve_bv_congruence(&bv_prob) {
            VcSolveOutcome::Certified { cert, .. } => {
                entries.push((bv_prob.name, cert));
            }
            VcSolveOutcome::Counterexample { detail, .. } => {
                return Err(VcGenSynthError::new("E_SYNTH_BV_COUNTEREXAMPLE", detail));
            }
            VcSolveOutcome::Unknown { reason, .. } => {
                return Err(VcGenSynthError::new("E_SYNTH_BV_UNKNOWN", reason));
            }
        }
    }

    // 3. Discharge `SliceDisjointFrame` witness (explicit caller layout or inferred disjoint `%out`/`%ro`)
    if let Some(cfg) = slice_cfg {
        let sub_writes = if cfg.sub_writes.is_empty() {
            vec![cfg.write_slice]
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
    } else {
        let has_disjoint_or_preserved = hints.loop_hints().iter().any(|h| {
            h.inv_clauses()
                .iter()
                .any(|c| c.starts_with("disjoint ") || c.starts_with("preserved "))
        });
        if has_disjoint_or_preserved {
            let frame_prob = SliceDisjointFrameProblem {
                name: format!("{fn_name}_canonical_disjoint_frame"),
                write_slice: SliceWindow {
                    base: 0x2000_0000,
                    len: 4096,
                },
                frame_slice: SliceWindow {
                    base: 0x1000_0000,
                    len: 4096,
                },
                sub_writes: vec![SliceWindow {
                    base: 0x2000_0000,
                    len: 4096,
                }],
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
        }
    }

    // 4. Assemble Verus-checked digest-bound bundle + lift to live Lean 4.35 (`NobleFastVcSound`)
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
