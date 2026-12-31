#![forbid(unsafe_code)]
//! True Unison-style Store-Native View (`NFD1 -> .nssa | Rust | C | annotated .nssa`).
//!
//! Projects verified `NFD1` flat hash-consed binary DAGs (`FlatDagArena`) deterministically back
//! into canonical, re-parseable `.nssa` source (yielding a bit-identical fixed-point round-trip
//! `.nssa -> .nfd1 -> .nssa -> .nfd1`), and optionally projects that canonical `.nssa` through
//! the read-only untrusted syntax viewer (`crate::view::render_nssa_view`, always preserving the
//! mandatory `NON_AUTHORITATIVE_VIEW_ONLY` banner).
//!
//! Strictly outside Noble's Trusted Computing Base (`#![forbid(unsafe_code)]`,
//! ZERO `#[allow(...)]`, ZERO `#[cfg(test)]`, ZERO `..` struct wildcards).
//!
//! Note: `NFD1` is strictly an IR/store DAG encoding, NOT an executable container format
//! (executable containers remain `.npkg` v3 only).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use noble_ssa_ast::ast::{
    LoadWidth, MemRegionClass, ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldStmt,
    WritableTableExtent, MAX_SW_FRAME_BYTES, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS,
};
use noble_verify_ext::flat_ssa_dag::{
    FlatDagArena, FlatDagNode, ReconstructedStoreWorldProg, MAX_FLAT_DAG_TREE_NODES,
};
use noble_verify_ext::refinement_types::{
    CanonFieldBase, CanonRefineExpr, CanonRefinePred, CanonicalRefinedType, MAX_REFINE_PRED_DEPTH,
};

use crate::view::{render_nssa_view, ViewIdentityContext, ViewOptions, ViewStyle};

/// Default function name emitted when rendering an alpha-canonical `StoreWorldProgRoot` DAG.
pub const DEFAULT_NFD1_VIEW_FN_NAME: &str = "nfd1_prog";

/// Maximum function identifier length accepted by `render_store_world_prog_as_nssa`.
pub const MAX_NFD1_VIEW_FN_NAME_BYTES: usize = 128;

/// Closed error code: invalid `--style` selector for `noble dag view`.
pub const E_NFD1_VIEW_INVALID_STYLE: &str = "E_NFD1_VIEW_INVALID_STYLE";

/// Closed error code: invalid `--fn-name` identifier for `noble dag view`.
pub const E_NFD1_VIEW_INVALID_FN_NAME: &str = "E_NFD1_VIEW_INVALID_FN_NAME";

/// Closed error code: `FlatDagArena` root node cannot be rendered in the requested view style.
pub const E_NFD1_VIEW_UNSUPPORTED_ROOT: &str = "E_NFD1_VIEW_UNSUPPORTED_ROOT";

/// Closed error code: reconstructed StoreWorld program violated structural rendering invariants.
pub const E_NFD1_VIEW_INVALID_PROG: &str = "E_NFD1_VIEW_INVALID_PROG";

/// Closed error code: downstream read-only syntax projection (`view.rs`) rejected the `.nssa`.
pub const E_NFD1_VIEW_PROJECTION_FAILED: &str = "E_NFD1_VIEW_PROJECTION_FAILED";

const MIN_SW_SLOTS: usize = 4;
const MAX_SW_ARITY: usize = 4;
const MAX_SW_EXTENT_EXCLUSIVE: u64 = 1u64 << 62;
const MAX_SW_STRIDE_SHIFT: usize = 30;

/// Closed rendering style selector for `noble dag view`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DagViewStyle {
    Nssa,
    Rust,
    C,
    NssaAnnotated,
}

impl DagViewStyle {
    /// Strict closed parser for `--style` values (`nssa`, `rust`, `c`, `nssa-annotated`).
    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "nssa" => Ok(Self::Nssa),
            "rust" => Ok(Self::Rust),
            "c" => Ok(Self::C),
            "nssa-annotated" => Ok(Self::NssaAnnotated),
            other => Err(format!(
                "{E_NFD1_VIEW_INVALID_STYLE}: unsupported dag view style `{other}`; \
                 expected one of `nssa`, `rust`, `c`, `nssa-annotated`"
            )),
        }
    }

    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Nssa => "nssa",
            Self::Rust => "rust",
            Self::C => "c",
            Self::NssaAnnotated => "nssa-annotated",
        }
    }

    /// Returns `true` when this style emits a read-only non-authoritative projection banner.
    #[must_use]
    pub const fn is_non_authoritative_projection(self) -> bool {
        match self {
            Self::Nssa => false,
            Self::Rust | Self::C | Self::NssaAnnotated => true,
        }
    }
}

/// Validate a function name identifier for `noble dag view` (`E_NFD1_VIEW_INVALID_FN_NAME`).
pub fn validate_nfd1_view_fn_name(name: &str) -> Result<(), String> {
    validate_ident(name)
}

/// Render an already-lifted [`ReconstructedStoreWorldProg`] into canonical `.nssa`, Rust, C, or
/// annotated `.nssa` view text without re-lifting the underlying `FlatDagArena`.
pub fn render_store_world_prog_view(
    prog: &ReconstructedStoreWorldProg,
    style: DagViewStyle,
    fn_name: &str,
) -> Result<String, String> {
    let nssa = render_store_world_prog_as_nssa(prog, fn_name)?;
    match style {
        DagViewStyle::Nssa => Ok(nssa),
        DagViewStyle::Rust => project_nssa_read_only(&nssa, ViewStyle::Rust),
        DagViewStyle::C => project_nssa_read_only(&nssa, ViewStyle::C),
        DagViewStyle::NssaAnnotated => project_nssa_read_only(&nssa, ViewStyle::NssaAnnotated),
    }
}

/// Render an already-lifted [`CanonicalRefinedType`] into re-parseable `.nssa` refinement syntax
/// (`"{base_prim} where {pred}\n"` with `DeBruijn(0)` projected to `self`), failing closed on
/// unsupported styles or non-zero DeBruijn indices.
pub fn render_canonical_refined_type_view(
    refined: &CanonicalRefinedType,
    style: DagViewStyle,
) -> Result<String, String> {
    match style {
        DagViewStyle::Nssa => {
            let pred_str = render_canon_refine_pred_as_nssa(refined.canon_pred())?;
            Ok(format!(
                "{} where {pred_str}\n",
                refined.base_prim().as_str()
            ))
        }
        DagViewStyle::Rust | DagViewStyle::C | DagViewStyle::NssaAnnotated => Err(format!(
            "{E_NFD1_VIEW_UNSUPPORTED_ROOT}: `--style {}` requires a StoreWorldProgRoot \
             NFD1 DAG (got RefinedTypeRoot; use `--style nssa`)",
            style.as_str()
        )),
    }
}

/// Render a [`CanonRefinePred`] into valid, re-parseable `.nssa` refinement predicate syntax,
/// projecting `DeBruijn(0) -> "self"` and `CanonFieldBase::DeBruijn(0) -> "self.<field>"` and
/// failing closed on any non-zero DeBruijn index (`k > 0`) or excessive nesting depth.
pub fn render_canon_refine_pred_as_nssa(pred: &CanonRefinePred) -> Result<String, String> {
    render_canon_pred_inner(pred, PredParenCtx::Top, 0)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PredParenCtx {
    Top,
    NotChild,
    AndChild,
    OrChild,
}

fn render_canon_expr_inner(expr: &CanonRefineExpr, depth: usize) -> Result<String, String> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: refinement expression depth exceeds {MAX_REFINE_PRED_DEPTH}"
        ));
    }
    let next_d = depth.saturating_add(1);
    match expr {
        CanonRefineExpr::DeBruijn(0) => Ok("self".to_string()),
        CanonRefineExpr::DeBruijn(k) => Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: non-zero DeBruijn index #{k} cannot be projected to `.nssa` `self`"
        )),
        CanonRefineExpr::Imm(v) => Ok(v.to_string()),
        CanonRefineExpr::Var(name) => Ok(name.clone()),
        CanonRefineExpr::FieldRef { base, field } => match base {
            CanonFieldBase::DeBruijn(0) => Ok(format!("self.{field}")),
            CanonFieldBase::DeBruijn(k) => Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: non-zero DeBruijn field base #{k} cannot be projected to `.nssa` `self`"
            )),
            CanonFieldBase::Var(v) => Ok(format!("{v}.{field}")),
        },
        CanonRefineExpr::BinOp { op, lhs, rhs } => {
            let l = render_canon_expr_inner(lhs, next_d)?;
            let r = render_canon_expr_inner(rhs, next_d)?;
            Ok(format!("({l} {} {r})", op.as_str()))
        }
        CanonRefineExpr::BitNot(inner) => {
            let s = render_canon_expr_inner(inner, next_d)?;
            Ok(format!("~{s}"))
        }
    }
}

fn render_canon_pred_inner(
    pred: &CanonRefinePred,
    ctx: PredParenCtx,
    depth: usize,
) -> Result<String, String> {
    if depth > MAX_REFINE_PRED_DEPTH {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: refinement predicate depth exceeds {MAX_REFINE_PRED_DEPTH}"
        ));
    }
    let next_d = depth.saturating_add(1);
    match pred {
        CanonRefinePred::BoolLit(true) => Ok("true".to_string()),
        CanonRefinePred::BoolLit(false) => Ok("false".to_string()),
        CanonRefinePred::Cmp { op, lhs, rhs } => {
            let l = render_canon_expr_inner(lhs, next_d)?;
            let r = render_canon_expr_inner(rhs, next_d)?;
            let body = format!("{l} {} {r}", op.as_str());
            if ctx == PredParenCtx::NotChild {
                Ok(format!("({body})"))
            } else {
                Ok(body)
            }
        }
        CanonRefinePred::Not(inner) => {
            let inner_s = render_canon_pred_inner(inner, PredParenCtx::NotChild, next_d)?;
            Ok(format!("!{inner_s}"))
        }
        CanonRefinePred::And(items) => {
            if items.is_empty() {
                return Err(format!(
                    "{E_NFD1_VIEW_INVALID_PROG}: empty conjunction in CanonRefinePred"
                ));
            }
            let mut parts = Vec::with_capacity(items.len());
            for item in items {
                parts.push(render_canon_pred_inner(
                    item,
                    PredParenCtx::AndChild,
                    next_d,
                )?);
            }
            let joined = parts.join(" && ");
            if ctx == PredParenCtx::NotChild {
                Ok(format!("({joined})"))
            } else {
                Ok(joined)
            }
        }
        CanonRefinePred::Or(items) => {
            if items.is_empty() {
                return Err(format!(
                    "{E_NFD1_VIEW_INVALID_PROG}: empty disjunction in CanonRefinePred"
                ));
            }
            let mut parts = Vec::with_capacity(items.len());
            for item in items {
                parts.push(render_canon_pred_inner(
                    item,
                    PredParenCtx::OrChild,
                    next_d,
                )?);
            }
            let joined = parts.join(" || ");
            if matches!(ctx, PredParenCtx::AndChild | PredParenCtx::NotChild) {
                Ok(format!("({joined})"))
            } else {
                Ok(joined)
            }
        }
    }
}

/// Render a verified `FlatDagArena` (`NFD1`) directly into canonical `.nssa`, Rust, C, or
/// annotated `.nssa` view text.
pub fn render_nfd1_view(
    arena: &FlatDagArena,
    style: DagViewStyle,
    fn_name: &str,
) -> Result<String, String> {
    validate_ident(fn_name)?;
    let root_node = arena.node(arena.root()).ok_or_else(|| {
        format!("{E_NFD1_VIEW_UNSUPPORTED_ROOT}: FlatDagArena has no valid root node")
    })?;

    match root_node {
        FlatDagNode::StoreWorldProgRoot {
            arity: _,
            num_slots: _,
            frame_bytes: _,
            ret_slot: _,
            body: _,
            entry_pre: _,
            callees: _,
            sw_callees: _,
            sw_imports: _,
        } => {
            let prog = arena
                .to_store_world_prog()
                .map_err(|e| format!("{E_NFD1_VIEW_INVALID_PROG}: {e}"))?;
            render_store_world_prog_view(&prog, style, fn_name)
        }
        FlatDagNode::RefinedTypeRoot {
            base_prim: _,
            pred: _,
        } => {
            let refined = arena
                .to_canonical_refined_type()
                .map_err(|e| format!("{E_NFD1_VIEW_INVALID_PROG}: {e}"))?;
            render_canonical_refined_type_view(&refined, style)
        }
        _ => Err(format!(
            "{E_NFD1_VIEW_UNSUPPORTED_ROOT}: standalone FlatDagNode cannot be rendered as a \
             complete `.nssa` program or refinement type"
        )),
    }
}

/// Deterministically render a reconstructed `StoreWorld` SSA program into 100% valid,
/// re-parseable canonical `.nssa` whose re-lowering produces bit-identical `NFD1` bytes.
pub fn render_store_world_prog_as_nssa(
    prog: &ReconstructedStoreWorldProg,
    fn_name: &str,
) -> Result<String, String> {
    validate_ident(fn_name)?;
    let ReconstructedStoreWorldProg {
        arity,
        num_slots,
        frame_bytes,
        ret_slot,
        body,
        entry_pre,
        callees,
        sw_callees,
        sw_imports,
    } = prog;

    if *arity == 0 || *arity > MAX_SW_ARITY {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: StoreWorld arity {arity} outside 1..={MAX_SW_ARITY}"
        ));
    }
    if *num_slots < MIN_SW_SLOTS || *num_slots > MAX_SW_SLOTS || *arity > *num_slots {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: num_slots {num_slots} invalid for arity {arity}"
        ));
    }
    let expected_frame_bytes = ((*num_slots * 8) + 15) / 16 * 16;
    if *frame_bytes != expected_frame_bytes || *frame_bytes > MAX_SW_FRAME_BYTES {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: frame_bytes {frame_bytes} != canonical \
             {expected_frame_bytes} for num_slots {num_slots}"
        ));
    }
    if *ret_slot >= *num_slots {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: ret_slot {ret_slot} >= num_slots {num_slots}"
        ));
    }

    let scan = scan_program_metadata(body, entry_pre, *arity, *num_slots, *ret_slot)?;
    let builtin_names: BTreeMap<usize, String> = callees
        .iter()
        .filter(|c| is_valid_ident(&c.canonical_name))
        .map(|c| (c.callee_idx, c.canonical_name.clone()))
        .collect();
    let sw_names: BTreeMap<usize, String> = sw_callees
        .iter()
        .map(|c| (c.callee_idx, c.canonical_name.as_str()))
        .chain(
            sw_imports
                .iter()
                .map(|imp| (imp.callee_idx, imp.diagnostic_label.as_str())),
        )
        .filter(|&(_, label)| is_valid_ident(label))
        .map(|(idx, label)| (idx, label.to_string()))
        .collect();

    let mut out = String::new();
    emit_entry_pre_directives(&mut out, entry_pre);
    emit_fn_header(&mut out, fn_name, *arity, scan.buf_prefix_len);

    let ctx = RenderContext {
        arity: *arity,
        write_counts: &scan.write_counts,
        builtin_names: &builtin_names,
        sw_names: &sw_names,
    };
    let mut declared: BTreeSet<usize> = (0..*arity).collect();
    render_stmt_tree(&mut out, body, &ctx, &mut declared)?;

    let _ = writeln!(out, "  ret %s{ret_slot}");
    out.push_str("}\n");
    Ok(out)
}

fn project_nssa_read_only(nssa: &str, style: ViewStyle) -> Result<String, String> {
    let options = ViewOptions {
        style,
        identity: ViewIdentityContext::default(),
    };
    let rendered = render_nssa_view(nssa, &options)
        .map_err(|e| format!("{E_NFD1_VIEW_PROJECTION_FAILED}: {e}"))?;
    Ok(rendered.text)
}

pub(crate) fn is_valid_ident(s: &str) -> bool {
    if s.is_empty() || s.len() > MAX_NFD1_VIEW_FN_NAME_BYTES {
        return false;
    }
    let bytes = s.as_bytes();
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    bytes[1..]
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

fn validate_ident(name: &str) -> Result<(), String> {
    if is_valid_ident(name) {
        Ok(())
    } else {
        Err(format!(
            "{E_NFD1_VIEW_INVALID_FN_NAME}: invalid function name `{name}` \
             (expected ASCII [A-Za-z_][A-Za-z0-9_]*, <= {MAX_NFD1_VIEW_FN_NAME_BYTES} bytes)"
        ))
    }
}

struct ProgramScan {
    write_counts: BTreeMap<usize, usize>,
    buf_prefix_len: usize,
}

fn record_buf_arg(max_buf: &mut Option<usize>, arg: usize, arity: usize) {
    if arg < arity {
        *max_buf = Some(match *max_buf {
            Some(prev) => prev.max(arg),
            None => arg,
        });
    }
}

fn check_slot(slot: usize, num_slots: usize, label: &str) -> Result<(), String> {
    if slot < num_slots {
        Ok(())
    } else {
        Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: {label} slot {slot} >= num_slots {num_slots}"
        ))
    }
}

fn bump_write(counts: &mut BTreeMap<usize, usize>, slot: usize) {
    let entry = counts.entry(slot).or_insert(0);
    *entry = entry.saturating_add(1);
}

#[derive(Clone)]
struct SlotBitset {
    words: Vec<u64>,
}

impl SlotBitset {
    fn with_params(num_slots: usize, arity: usize) -> Self {
        let word_len = num_slots.div_ceil(64).max(1);
        let mut bs = Self {
            words: vec![0u64; word_len],
        };
        for slot in 0..arity {
            bs.set(slot);
        }
        bs
    }

    fn set(&mut self, slot: usize) {
        let w = slot / 64;
        let b = slot % 64;
        if let Some(word) = self.words.get_mut(w) {
            *word |= 1u64 << (b as u64);
        }
    }

    fn is_set(&self, slot: usize) -> bool {
        let w = slot / 64;
        let b = slot % 64;
        self.words
            .get(w)
            .is_some_and(|&word| (word & (1u64 << (b as u64))) != 0)
    }

    fn intersect_with(&mut self, other: &Self) {
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            *dst &= src;
        }
    }
}

fn check_read_slot(
    slot: usize,
    num_slots: usize,
    def_init: &SlotBitset,
    label: &str,
) -> Result<(), String> {
    check_slot(slot, num_slots, label)?;
    if !def_init.is_set(slot) {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: {label} reads uninitialized slot %s{slot}"
        ));
    }
    Ok(())
}

struct SlotAllocState {
    arity: usize,
    num_slots: usize,
    next_slot: usize,
    seen_slots: SlotBitset,
    def_init: SlotBitset,
    write_counts: BTreeMap<usize, usize>,
}

impl SlotAllocState {
    fn new(arity: usize, num_slots: usize) -> Self {
        Self {
            arity,
            num_slots,
            next_slot: MIN_SW_SLOTS,
            seen_slots: SlotBitset::with_params(num_slots, arity),
            def_init: SlotBitset::with_params(num_slots, arity),
            write_counts: BTreeMap::new(),
        }
    }

    fn define_slot(&mut self, dst: usize, label: &str) -> Result<(), String> {
        check_slot(dst, self.num_slots, label)?;
        if dst >= self.arity && dst < MIN_SW_SLOTS {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: {label} writes reserved ABI slot %s{dst} \
                 outside 0..{} and {MIN_SW_SLOTS}..{}",
                self.arity, self.num_slots
            ));
        }
        if !self.seen_slots.is_set(dst) {
            if dst != self.next_slot {
                return Err(format!(
                    "{E_NFD1_VIEW_INVALID_PROG}: {label} first-defines non-monotonic slot \
                     %s{dst} (expected %s{})",
                    self.next_slot
                ));
            }
            self.seen_slots.set(dst);
            self.next_slot = self.next_slot.saturating_add(1);
        }
        self.def_init.set(dst);
        bump_write(&mut self.write_counts, dst);
        Ok(())
    }
}

fn validate_entry_pre(
    entry_pre: &StoreWorldEntryPre,
    arity: usize,
) -> Result<Option<usize>, String> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token: _,
    } = entry_pre;
    let mut max_buf: Option<usize> = None;

    for &(arg, len) in readable_const {
        if arg >= arity || len >= MAX_SW_EXTENT_EXCLUSIVE {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: invalid readable_const ({arg}, {len}) for arity {arity}"
            ));
        }
        record_buf_arg(&mut max_buf, arg, arity);
    }
    for &(arg, len) in writable_const {
        if arg >= arity || len >= MAX_SW_EXTENT_EXCLUSIVE {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: invalid writable_const ({arg}, {len}) for arity {arity}"
            ));
        }
        record_buf_arg(&mut max_buf, arg, arity);
    }
    for &(ptr_arg, len_arg, max_len) in readable_slices {
        if ptr_arg >= arity || len_arg >= arity || max_len >= MAX_SW_EXTENT_EXCLUSIVE {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: invalid readable_slice ({ptr_arg}, {len_arg}, \
                 {max_len}) for arity {arity}"
            ));
        }
        record_buf_arg(&mut max_buf, ptr_arg, arity);
    }
    for table in writable_tables {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = *table;
        if ptr_arg >= arity || cap_arg >= arity || max_cap >= MAX_SW_EXTENT_EXCLUSIVE {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: invalid writable_table args ({ptr_arg}, {cap_arg}, \
                 max_cap={max_cap}) for arity {arity}"
            ));
        }
        if elem_stride == 0 || !elem_stride.is_power_of_two() {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: writable_table elem_stride {elem_stride} is not a power of two"
            ));
        }
        let shift = elem_stride.trailing_zeros() as usize;
        if shift >= MAX_SW_STRIDE_SHIFT {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: writable_table elem_stride shift {shift} >= {MAX_SW_STRIDE_SHIFT}"
            ));
        }
        let max_entries_excl = 1u64 << ((62usize - shift) as u64);
        if max_cap.saturating_add(1) >= max_entries_excl {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: writable_table extent overflow (stride={elem_stride}, max_cap={max_cap})"
            ));
        }
        record_buf_arg(&mut max_buf, ptr_arg, arity);
    }
    for &(arg, lo, hi) in arg_bounds {
        if arg >= arity || lo > hi {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: invalid arg_bounds ({arg}, {lo}, {hi}) for arity {arity}"
            ));
        }
    }

    Ok(max_buf)
}

enum ScanWork<'a> {
    Stmt(&'a StoreWorldStmt),
    EnterElse {
        else_body: &'a StoreWorldStmt,
        pre_def: SlotBitset,
    },
    JoinIf {
        then_def: SlotBitset,
    },
    ExitFor {
        pre_def: SlotBitset,
    },
}

fn scan_program_metadata(
    body: &StoreWorldStmt,
    entry_pre: &StoreWorldEntryPre,
    arity: usize,
    num_slots: usize,
    ret_slot: usize,
) -> Result<ProgramScan, String> {
    let mut max_buf = validate_entry_pre(entry_pre, arity)?;
    let mut state = SlotAllocState::new(arity, num_slots);
    let mut stack: Vec<ScanWork<'_>> = vec![ScanWork::Stmt(body)];
    let mut cf_depth: usize = 0;
    let mut loop_depth: usize = 0;
    let mut visited: usize = 0;

    while let Some(work) = stack.pop() {
        match work {
            ScanWork::EnterElse { else_body, pre_def } => {
                let then_def = std::mem::replace(&mut state.def_init, pre_def);
                stack.push(ScanWork::JoinIf { then_def });
                stack.push(ScanWork::Stmt(else_body));
            }
            ScanWork::JoinIf { then_def } => {
                state.def_init.intersect_with(&then_def);
                cf_depth = cf_depth.saturating_sub(1);
            }
            ScanWork::ExitFor { pre_def } => {
                state.def_init = pre_def;
                cf_depth = cf_depth.saturating_sub(1);
                loop_depth = loop_depth.saturating_sub(1);
            }
            ScanWork::Stmt(stmt) => {
                visited = visited.saturating_add(1);
                if visited > MAX_FLAT_DAG_TREE_NODES {
                    return Err(format!(
                        "{E_NFD1_VIEW_INVALID_PROG}: statement tree exceeds {MAX_FLAT_DAG_TREE_NODES} nodes"
                    ));
                }
                match stmt {
                    StoreWorldStmt::Nop => {}
                    StoreWorldStmt::SetConst { dst, imm: _ } => {
                        state.define_slot(*dst, "SetConst.dst")?;
                    }
                    StoreWorldStmt::Copy { dst, src } => {
                        check_read_slot(*src, num_slots, &state.def_init, "Copy.src")?;
                        state.define_slot(*dst, "Copy.dst")?;
                    }
                    StoreWorldStmt::BinOp {
                        op: _,
                        dst,
                        lhs,
                        rhs,
                    } => {
                        check_read_slot(*lhs, num_slots, &state.def_init, "BinOp.lhs")?;
                        check_read_slot(*rhs, num_slots, &state.def_init, "BinOp.rhs")?;
                        state.define_slot(*dst, "BinOp.dst")?;
                    }
                    StoreWorldStmt::Load {
                        rc: _,
                        width: _,
                        dst,
                        base,
                        idx,
                    }
                    | StoreWorldStmt::LoadBE {
                        rc: _,
                        width: _,
                        dst,
                        base,
                        idx,
                    } => {
                        check_read_slot(*base, num_slots, &state.def_init, "Load.base")?;
                        check_read_slot(*idx, num_slots, &state.def_init, "Load.idx")?;
                        record_buf_arg(&mut max_buf, *base, arity);
                        state.define_slot(*dst, "Load.dst")?;
                    }
                    StoreWorldStmt::Store {
                        rc: _,
                        width: _,
                        base,
                        idx,
                        val,
                    }
                    | StoreWorldStmt::StoreBE {
                        rc: _,
                        width: _,
                        base,
                        idx,
                        val,
                    } => {
                        check_read_slot(*base, num_slots, &state.def_init, "Store.base")?;
                        check_read_slot(*idx, num_slots, &state.def_init, "Store.idx")?;
                        check_read_slot(*val, num_slots, &state.def_init, "Store.val")?;
                        record_buf_arg(&mut max_buf, *base, arity);
                    }
                    StoreWorldStmt::Call {
                        dst,
                        callee_idx: _,
                        callee_hash: _,
                        args,
                    } => {
                        if args.len() > MAX_SW_ARITY {
                            return Err(format!(
                                "{E_NFD1_VIEW_INVALID_PROG}: Call arg count {} exceeds {MAX_SW_ARITY}",
                                args.len()
                            ));
                        }
                        for &a in args {
                            check_read_slot(a, num_slots, &state.def_init, "Call.arg")?;
                        }
                        state.define_slot(*dst, "Call.dst")?;
                    }
                    StoreWorldStmt::CallSW {
                        dst,
                        callee_idx: _,
                        callee_hash: _,
                        args,
                    } => {
                        if args.is_empty() || args.len() > MAX_SW_ARITY {
                            return Err(format!(
                                "{E_NFD1_VIEW_INVALID_PROG}: CallSW arg count {} outside 1..={MAX_SW_ARITY}",
                                args.len()
                            ));
                        }
                        for &a in args {
                            check_read_slot(a, num_slots, &state.def_init, "CallSW.arg")?;
                        }
                        state.define_slot(*dst, "CallSW.dst")?;
                    }
                    StoreWorldStmt::IfNz {
                        cond,
                        then_body,
                        else_body,
                    } => {
                        check_read_slot(*cond, num_slots, &state.def_init, "IfNz.cond")?;
                        cf_depth = cf_depth.saturating_add(1);
                        if cf_depth > MAX_SW_NESTING_DEPTH {
                            return Err(format!(
                                "{E_NFD1_VIEW_INVALID_PROG}: control-flow nesting exceeds {MAX_SW_NESTING_DEPTH}"
                            ));
                        }
                        let pre_def = state.def_init.clone();
                        stack.push(ScanWork::EnterElse { else_body, pre_def });
                        stack.push(ScanWork::Stmt(then_body));
                    }
                    StoreWorldStmt::ForLoop {
                        count_slot,
                        iter_slot,
                        body: loop_body,
                    } => {
                        check_read_slot(
                            *count_slot,
                            num_slots,
                            &state.def_init,
                            "ForLoop.count_slot",
                        )?;
                        if *iter_slot == *count_slot {
                            return Err(format!(
                                "{E_NFD1_VIEW_INVALID_PROG}: ForLoop iter_slot %s{iter_slot} \
                                 equals count_slot"
                            ));
                        }
                        cf_depth = cf_depth.saturating_add(1);
                        if cf_depth > MAX_SW_NESTING_DEPTH {
                            return Err(format!(
                                "{E_NFD1_VIEW_INVALID_PROG}: control-flow nesting exceeds {MAX_SW_NESTING_DEPTH}"
                            ));
                        }
                        loop_depth = loop_depth.saturating_add(1);
                        let pre_def = state.def_init.clone();
                        state.define_slot(*iter_slot, "ForLoop.iter_slot")?;
                        stack.push(ScanWork::ExitFor { pre_def });
                        stack.push(ScanWork::Stmt(loop_body));
                    }
                    StoreWorldStmt::BreakIf { cond_slot } => {
                        if loop_depth == 0 {
                            return Err(format!(
                                "{E_NFD1_VIEW_INVALID_PROG}: BreakIf outside any ForLoop"
                            ));
                        }
                        check_read_slot(
                            *cond_slot,
                            num_slots,
                            &state.def_init,
                            "BreakIf.cond_slot",
                        )?;
                    }
                    StoreWorldStmt::Pair(first, second) => {
                        stack.push(ScanWork::Stmt(second));
                        stack.push(ScanWork::Stmt(first));
                    }
                }
            }
        }
    }

    check_read_slot(ret_slot, num_slots, &state.def_init, "ret_slot")?;
    if state.next_slot != num_slots {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: declared num_slots {num_slots} != allocated \
             monotonic slot count {}",
            state.next_slot
        ));
    }

    let buf_prefix_len = match max_buf {
        Some(idx) => idx.saturating_add(1).min(arity),
        None => 0,
    };

    Ok(ProgramScan {
        write_counts: state.write_counts,
        buf_prefix_len,
    })
}

fn emit_pre_const_pairs(out: &mut String, kind: &str, items: &[(usize, u64)]) {
    for &(arg, len) in items {
        let _ = writeln!(out, "@pre {kind} {arg} {len}");
    }
}

fn emit_pre_triples<A: std::fmt::Display, B: std::fmt::Display, C: std::fmt::Display>(
    out: &mut String,
    kind: &str,
    items: &[(A, B, C)],
) {
    for (a, b, c) in items {
        let _ = writeln!(out, "@pre {kind} {a} {b} {c}");
    }
}

fn emit_entry_pre_directives(out: &mut String, ep: &StoreWorldEntryPre) {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = ep;

    emit_pre_const_pairs(out, "readable_const", readable_const);
    emit_pre_const_pairs(out, "writable_const", writable_const);
    emit_pre_triples(out, "readable_slice", readable_slices);
    for t in writable_tables {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride,
            max_cap,
        } = t;
        let _ = writeln!(
            out,
            "@pre writable_table {ptr_arg} {cap_arg} {elem_stride} {max_cap}"
        );
    }
    emit_pre_triples(out, "arg_bounds", arg_bounds);
    if !*has_world_token {
        out.push_str("@pre has_world_token false\n");
    }
}

fn emit_fn_header(out: &mut String, fn_name: &str, arity: usize, buf_prefix_len: usize) {
    let params: Vec<String> = (0..arity)
        .map(|idx| {
            if idx < buf_prefix_len {
                format!("buf.u8 %s{idx}")
            } else {
                format!("%s{idx}: i64")
            }
        })
        .collect();
    let _ = writeln!(out, "fn {fn_name}({}) -> i64 {{", params.join(", "));
}

struct RenderContext<'a> {
    arity: usize,
    write_counts: &'a BTreeMap<usize, usize>,
    builtin_names: &'a BTreeMap<usize, String>,
    sw_names: &'a BTreeMap<usize, String>,
}

enum RenderWork<'a> {
    Stmt(&'a StoreWorldStmt, usize),
    EnterElse(&'a StoreWorldStmt, usize),
    CloseBrace(usize),
}

fn render_stmt_tree(
    out: &mut String,
    root: &StoreWorldStmt,
    ctx: &RenderContext<'_>,
    declared: &mut BTreeSet<usize>,
) -> Result<(), String> {
    let mut stack: Vec<RenderWork<'_>> = vec![RenderWork::Stmt(root, 1)];
    let mut steps: usize = 0;

    while let Some(item) = stack.pop() {
        steps = steps.saturating_add(1);
        if steps > MAX_FLAT_DAG_TREE_NODES.saturating_mul(2) {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: statement render budget exceeded"
            ));
        }
        match item {
            RenderWork::CloseBrace(indent) => {
                out.extend(std::iter::repeat_n("  ", indent));
                out.push_str("}\n");
            }
            RenderWork::EnterElse(else_body, indent) => {
                out.extend(std::iter::repeat_n("  ", indent));
                out.push_str("} else {\n");
                stack.push(RenderWork::CloseBrace(indent));
                stack.push(RenderWork::Stmt(else_body, indent.saturating_add(1)));
            }
            RenderWork::Stmt(stmt, indent) => match stmt {
                StoreWorldStmt::Nop => {}
                StoreWorldStmt::Pair(first, second) => {
                    stack.push(RenderWork::Stmt(second, indent));
                    stack.push(RenderWork::Stmt(first, indent));
                }
                StoreWorldStmt::IfNz {
                    cond,
                    then_body,
                    else_body,
                } => {
                    out.extend(std::iter::repeat_n("  ", indent));
                    let _ = writeln!(out, "if %s{cond} {{");
                    if matches!(else_body.as_ref(), StoreWorldStmt::Nop) {
                        stack.push(RenderWork::CloseBrace(indent));
                    } else {
                        stack.push(RenderWork::EnterElse(else_body, indent));
                    }
                    stack.push(RenderWork::Stmt(then_body, indent.saturating_add(1)));
                }
                StoreWorldStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    body,
                } => {
                    out.extend(std::iter::repeat_n("  ", indent));
                    let _ = writeln!(out, "for %s{iter_slot} in 0..%s{count_slot} {{");
                    declared.insert(*iter_slot);
                    stack.push(RenderWork::CloseBrace(indent));
                    stack.push(RenderWork::Stmt(body, indent.saturating_add(1)));
                }
                leaf => emit_leaf_stmt(out, leaf, indent, ctx, declared),
            },
        }
    }

    Ok(())
}

fn write_assign_lhs(
    out: &mut String,
    dst: usize,
    indent: usize,
    ctx: &RenderContext<'_>,
    declared: &mut BTreeSet<usize>,
) {
    out.extend(std::iter::repeat_n("  ", indent));
    let writes = ctx.write_counts.get(&dst).copied().unwrap_or(0);
    let is_first_mutable = dst >= ctx.arity && writes > 1 && declared.insert(dst);
    if is_first_mutable {
        let _ = write!(out, "let mut %s{dst} = ");
    } else {
        declared.insert(dst);
        let _ = write!(out, "%s{dst} = ");
    }
}

fn emit_load_stmt(
    out: &mut String,
    op_stem: &str,
    rc: MemRegionClass,
    width: LoadWidth,
    slots: [usize; 3],
    indent: usize,
    ctx: &RenderContext<'_>,
    declared: &mut BTreeSet<usize>,
) {
    write_assign_lhs(out, slots[0], indent, ctx, declared);
    let _ = writeln!(
        out,
        "{op_stem}.{}{} %s{}, %s{}",
        region_prefix(rc),
        load_width_tok(width),
        slots[1],
        slots[2]
    );
}

fn emit_store_stmt(
    out: &mut String,
    op_stem: &str,
    rc: MemRegionClass,
    width: StoreWidth,
    slots: [usize; 3],
    indent: usize,
) {
    out.extend(std::iter::repeat_n("  ", indent));
    let _ = writeln!(
        out,
        "{op_stem}.{}{} %s{}, %s{}, %s{}",
        region_prefix(rc),
        store_width_tok(width),
        slots[0],
        slots[1],
        slots[2]
    );
}

fn emit_leaf_stmt(
    out: &mut String,
    stmt: &StoreWorldStmt,
    indent: usize,
    ctx: &RenderContext<'_>,
    declared: &mut BTreeSet<usize>,
) {
    match stmt {
        StoreWorldStmt::SetConst { dst, imm } => {
            write_assign_lhs(out, *dst, indent, ctx, declared);
            let _ = writeln!(out, "const {}", format_nssa_u64_imm(*imm));
        }
        StoreWorldStmt::Copy { dst, src } => {
            write_assign_lhs(out, *dst, indent, ctx, declared);
            let _ = writeln!(out, "copy %s{src}");
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            write_assign_lhs(out, *dst, indent, ctx, declared);
            let _ = writeln!(out, "i64.{} %s{lhs}, %s{rhs}", binop_nssa_tok(*op));
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => emit_load_stmt(
            out,
            "buf.load",
            *rc,
            *width,
            [*dst, *base, *idx],
            indent,
            ctx,
            declared,
        ),
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => emit_load_stmt(
            out,
            "buf.load_be",
            *rc,
            *width,
            [*dst, *base, *idx],
            indent,
            ctx,
            declared,
        ),
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => emit_store_stmt(out, "buf.store", *rc, *width, [*base, *idx, *val], indent),
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => emit_store_stmt(
            out,
            "buf.store_be",
            *rc,
            *width,
            [*base, *idx, *val],
            indent,
        ),
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            write_assign_lhs(out, *dst, indent, ctx, declared);
            emit_call_rhs(
                out,
                "call",
                ctx.builtin_names.get(callee_idx).map(String::as_str),
                "builtin",
                *callee_idx,
                callee_hash.as_str(),
                args,
            );
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            write_assign_lhs(out, *dst, indent, ctx, declared);
            emit_call_rhs(
                out,
                "call_sw",
                ctx.sw_names.get(callee_idx).map(String::as_str),
                "sw_callee",
                *callee_idx,
                callee_hash.as_str(),
                args,
            );
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            out.extend(std::iter::repeat_n("  ", indent));
            let _ = writeln!(out, "break_if %s{cond_slot}");
        }
        StoreWorldStmt::Nop
        | StoreWorldStmt::IfNz {
            cond: _,
            then_body: _,
            else_body: _,
        }
        | StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body: _,
        }
        | StoreWorldStmt::Pair(_, _) => {}
    }
}

fn emit_call_rhs(
    out: &mut String,
    kw: &str,
    resolved_name: Option<&str>,
    fallback_prefix: &str,
    callee_idx: usize,
    callee_hash: &str,
    args: &[usize],
) {
    let rendered_args: Vec<String> = args.iter().map(|slot| format!("%s{slot}")).collect();
    match resolved_name {
        Some(name) => {
            let _ = writeln!(
                out,
                "{kw} @{name}#{callee_hash}({})",
                rendered_args.join(", ")
            );
        }
        None => {
            let _ = writeln!(
                out,
                "{kw} @{fallback_prefix}_{callee_idx}#{callee_hash}({})",
                rendered_args.join(", ")
            );
        }
    }
}

fn format_nssa_u64_imm(imm: u64) -> String {
    if imm <= u32::MAX as u64 {
        imm.to_string()
    } else {
        let signed = imm as i64;
        if signed >= -1_048_576 {
            signed.to_string()
        } else {
            format!("0x{imm:x}")
        }
    }
}

const fn binop_nssa_tok(op: ScalarBinOp) -> &'static str {
    match op {
        ScalarBinOp::Add => "add",
        ScalarBinOp::Sub => "sub",
        ScalarBinOp::Mul => "mul",
        ScalarBinOp::Band => "and",
        ScalarBinOp::Bor => "or",
        ScalarBinOp::Bxor => "xor",
        ScalarBinOp::Shl => "shl",
        ScalarBinOp::Shr => "shr",
        ScalarBinOp::Eq => "eq",
        ScalarBinOp::Ne => "ne",
        ScalarBinOp::Ult => "ult",
        ScalarBinOp::Ule => "ule",
        ScalarBinOp::Slt => "slt",
        ScalarBinOp::Sle => "sle",
    }
}

const fn region_prefix(rc: MemRegionClass) -> &'static str {
    match rc {
        MemRegionClass::Ram => "",
        MemRegionClass::MmioVolatile => "volatile.",
    }
}

const fn load_width_tok(w: LoadWidth) -> &'static str {
    match w {
        LoadWidth::U8 => "u8",
        LoadWidth::U16 => "u16",
        LoadWidth::U32 => "u32",
        LoadWidth::U64 => "u64",
    }
}

const fn store_width_tok(w: StoreWidth) -> &'static str {
    match w {
        StoreWidth::U8 => "u8",
        StoreWidth::U16 => "u16",
        StoreWidth::U32 => "u32",
        StoreWidth::U64 => "u64",
    }
}
