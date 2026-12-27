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
    WritableTableExtent, MAX_SW_NESTING_DEPTH, MAX_SW_SLOTS,
};
use noble_verify_ext::flat_ssa_dag::{
    FlatDagArena, FlatDagNode, ReconstructedStoreWorldProg, MAX_FLAT_DAG_TREE_NODES,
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
            let nssa = render_store_world_prog_as_nssa(&prog, fn_name)?;
            match style {
                DagViewStyle::Nssa => Ok(nssa),
                DagViewStyle::Rust => project_nssa_read_only(&nssa, ViewStyle::Rust),
                DagViewStyle::C => project_nssa_read_only(&nssa, ViewStyle::C),
                DagViewStyle::NssaAnnotated => {
                    project_nssa_read_only(&nssa, ViewStyle::NssaAnnotated)
                }
            }
        }
        FlatDagNode::RefinedTypeRoot {
            base_prim: _,
            pred: _,
        } => match style {
            DagViewStyle::Nssa => {
                let refined = arena
                    .to_canonical_refined_type()
                    .map_err(|e| format!("{E_NFD1_VIEW_INVALID_PROG}: {e}"))?;
                Ok(format!(
                    "{} where {}\n",
                    refined.base_prim().as_str(),
                    refined.canon_pred_string()
                ))
            }
            DagViewStyle::Rust | DagViewStyle::C | DagViewStyle::NssaAnnotated => Err(format!(
                "{E_NFD1_VIEW_UNSUPPORTED_ROOT}: `--style {}` requires a StoreWorldProgRoot \
                 NFD1 DAG (got RefinedTypeRoot; use `--style nssa`)",
                style.as_str()
            )),
        },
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
        frame_bytes: _,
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
    if *ret_slot >= *num_slots {
        return Err(format!(
            "{E_NFD1_VIEW_INVALID_PROG}: ret_slot {ret_slot} >= num_slots {num_slots}"
        ));
    }

    let scan = scan_program_metadata(body, entry_pre, *arity, *num_slots)?;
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

fn is_valid_ident(s: &str) -> bool {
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

fn scan_program_metadata(
    body: &StoreWorldStmt,
    entry_pre: &StoreWorldEntryPre,
    arity: usize,
    num_slots: usize,
) -> Result<ProgramScan, String> {
    let mut max_buf: Option<usize> = None;
    for arg in entry_pre
        .readable_const
        .iter()
        .map(|&(a, _)| a)
        .chain(entry_pre.writable_const.iter().map(|&(a, _)| a))
        .chain(entry_pre.readable_slices.iter().map(|&(p, _, _)| p))
        .chain(entry_pre.writable_tables.iter().map(|t| t.ptr_arg))
    {
        record_buf_arg(&mut max_buf, arg, arity);
    }

    let mut write_counts: BTreeMap<usize, usize> = BTreeMap::new();
    let mut stack: Vec<(&StoreWorldStmt, usize)> = vec![(body, 0)];
    let mut visited: usize = 0;

    while let Some((stmt, cf_depth)) = stack.pop() {
        visited = visited.saturating_add(1);
        if visited > MAX_FLAT_DAG_TREE_NODES {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: statement tree exceeds {MAX_FLAT_DAG_TREE_NODES} nodes"
            ));
        }
        if cf_depth > MAX_SW_NESTING_DEPTH {
            return Err(format!(
                "{E_NFD1_VIEW_INVALID_PROG}: control-flow nesting exceeds {MAX_SW_NESTING_DEPTH}"
            ));
        }
        match stmt {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::SetConst { dst, imm: _ } => {
                check_slot(*dst, num_slots, "SetConst.dst")?;
                bump_write(&mut write_counts, *dst);
            }
            StoreWorldStmt::Copy { dst, src } => {
                check_slot(*dst, num_slots, "Copy.dst")?;
                check_slot(*src, num_slots, "Copy.src")?;
                bump_write(&mut write_counts, *dst);
            }
            StoreWorldStmt::BinOp {
                op: _,
                dst,
                lhs,
                rhs,
            } => {
                check_slot(*dst, num_slots, "BinOp.dst")?;
                check_slot(*lhs, num_slots, "BinOp.lhs")?;
                check_slot(*rhs, num_slots, "BinOp.rhs")?;
                bump_write(&mut write_counts, *dst);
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
                check_slot(*dst, num_slots, "Load.dst")?;
                check_slot(*base, num_slots, "Load.base")?;
                check_slot(*idx, num_slots, "Load.idx")?;
                record_buf_arg(&mut max_buf, *base, arity);
                bump_write(&mut write_counts, *dst);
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
                check_slot(*base, num_slots, "Store.base")?;
                check_slot(*idx, num_slots, "Store.idx")?;
                check_slot(*val, num_slots, "Store.val")?;
                record_buf_arg(&mut max_buf, *base, arity);
            }
            StoreWorldStmt::Call {
                dst,
                callee_idx: _,
                callee_hash: _,
                args,
            }
            | StoreWorldStmt::CallSW {
                dst,
                callee_idx: _,
                callee_hash: _,
                args,
            } => {
                check_slot(*dst, num_slots, "Call.dst")?;
                for &a in args {
                    check_slot(a, num_slots, "Call.arg")?;
                }
                bump_write(&mut write_counts, *dst);
            }
            StoreWorldStmt::IfNz {
                cond,
                then_body,
                else_body,
            } => {
                check_slot(*cond, num_slots, "IfNz.cond")?;
                let next_cf = cf_depth.saturating_add(1);
                stack.push((else_body, next_cf));
                stack.push((then_body, next_cf));
            }
            StoreWorldStmt::ForLoop {
                count_slot,
                iter_slot,
                body: loop_body,
            } => {
                check_slot(*count_slot, num_slots, "ForLoop.count_slot")?;
                check_slot(*iter_slot, num_slots, "ForLoop.iter_slot")?;
                bump_write(&mut write_counts, *iter_slot);
                stack.push((loop_body, cf_depth.saturating_add(1)));
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                check_slot(*cond_slot, num_slots, "BreakIf.cond_slot")?;
            }
            StoreWorldStmt::Pair(first, second) => {
                stack.push((second, cf_depth));
                stack.push((first, cf_depth));
            }
        }
    }

    let buf_prefix_len = match max_buf {
        Some(idx) => idx.saturating_add(1).min(arity),
        None => 0,
    };

    Ok(ProgramScan {
        write_counts,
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
                    if stmt_is_effectively_nop(else_body) {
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

fn stmt_is_effectively_nop(stmt: &StoreWorldStmt) -> bool {
    let mut stack: Vec<&StoreWorldStmt> = vec![stmt];
    while let Some(cur) = stack.pop() {
        match cur {
            StoreWorldStmt::Nop => {}
            StoreWorldStmt::Pair(first, second) => {
                stack.push(second);
                stack.push(first);
            }
            _ => return false,
        }
    }
    true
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
