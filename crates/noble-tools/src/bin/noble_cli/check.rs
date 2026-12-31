use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::time::Instant;

use noble_tools::valence_bridge::extract_ct_secret_params;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::recipe::compute_alpha_canonical_ssa_blake3;
use serde_json::{json, Value};

use super::common::*;

const MAX_NSSA_CHECK_FILE_BYTES: u64 = 1024 * 1024;
const MAX_NSSA_CHECK_NESTING_DEPTH: usize = 64;
const MAX_NSSA_CHECK_SLOTS: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NssaBlockMode {
    TopLevel,
    IfThen,
    ClosedOnly,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum NssaBlockClose {
    Brace,
    ElseBrace,
    ElseIf {
        rest: String,
        line_no: usize,
        col_no: usize,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct NssaAuditHazard {
    code: &'static str,
    severity: &'static str,
    line: usize,
    column: usize,
    message: String,
    hint: String,
}

#[derive(Clone, Debug)]
struct NssaCheckReport {
    fn_name: String,
    arity: usize,
    slot_count: usize,
    pre_directive_count: usize,
    stmt_count: usize,
    loop_count: usize,
    branch_count: usize,
    whole_input_exhausted: bool,
    definite_assignment_ok: bool,
    linearity_ok: bool,
    ct_policy_declared: bool,
    hazards: Vec<NssaAuditHazard>,
}

struct NssaSourceLine {
    line_no: usize,
    col_no: usize,
    text: String,
}

struct NssaStaticChecker {
    lines: Vec<NssaSourceLine>,
    pos: usize,
    fn_name: String,
    param_names: Vec<String>,
    param_is_buf: BTreeSet<String>,
    slots: BTreeMap<String, usize>,
    defined: BTreeSet<String>,
    mutable_vars: BTreeSet<String>,
    const_vars: BTreeSet<String>,
    bounded_vars: BTreeSet<String>,
    secret_vars: BTreeSet<String>,
    secret_bufs: BTreeSet<String>,
    ct_policy_declared: bool,
    pre_directive_count: usize,
    stmt_count: usize,
    loop_count: usize,
    branch_count: usize,
    nesting_depth: usize,
    loop_depth: usize,
    next_slot: usize,
    hazards: Vec<NssaAuditHazard>,
}

fn nssa_check_err(code: &'static str, line: usize, col: usize, msg: impl Into<String>) -> CliError {
    CliError::fail(code, format!("line {line}:{col}: {}", msg.into()))
}

fn ensure_nssa_check_ok(
    cond: bool,
    code: &'static str,
    line: usize,
    col: usize,
    msg: impl FnOnce() -> String,
) -> Result<(), CliError> {
    if cond {
        Ok(())
    } else {
        Err(nssa_check_err(code, line, col, msg()))
    }
}

fn nssa_strip_comment_with_col(raw: &str) -> (usize, &str) {
    let code = strip_nssa_line_comment(raw);
    let lead = code.bytes().take_while(|b| b.is_ascii_whitespace()).count();
    (lead.saturating_add(1), code.trim())
}

fn nssa_validate_ident(name: &str, line: usize, col: usize) -> Result<String, CliError> {
    let trimmed = name.trim();
    let mut chars = trimmed.chars();
    let Some(first) = chars.next() else {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            "empty function identifier",
        ));
    };
    if !(first.is_ascii_alphabetic() || first == '_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("invalid function identifier `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn nssa_validate_var(name: &str, line: usize, col: usize) -> Result<String, CliError> {
    let trimmed = name.trim();
    let Some(rest) = trimmed.strip_prefix('%') else {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("expected SSA variable starting with `%`, got `{trimmed}`"),
        ));
    };
    if rest.is_empty()
        || !rest
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '.')
    {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("invalid SSA variable name `{trimmed}`"),
        ));
    }
    Ok(trimmed.to_string())
}

fn nssa_parse_u64(tok: &str, line: usize, col: usize) -> Result<u64, CliError> {
    let s = tok.trim().replace('_', "");
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16).map_err(|e| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("invalid hex immediate `{tok}`: {e}"),
            )
        })
    } else if let Some(neg) = s.strip_prefix('-') {
        let mag = neg.parse::<u64>().map_err(|e| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("invalid negative immediate `{tok}`: {e}"),
            )
        })?;
        Ok(0u64.wrapping_sub(mag))
    } else {
        s.parse::<u64>().map_err(|e| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("invalid integer immediate `{tok}`: {e}"),
            )
        })
    }
}

fn nssa_parse_arg_idx(tok: &str, line: usize, col: usize) -> Result<usize, CliError> {
    let raw = nssa_parse_u64(tok, line, col)?;
    let idx = usize::try_from(raw).map_err(|_| {
        nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("@pre arg index {raw} out of range (0..4)"),
        )
    })?;
    ensure_nssa_check_ok(idx < 4, "E_SW_PARSE", line, col, || {
        format!("@pre arg index {idx} out of range (0..4)")
    })?;
    Ok(idx)
}

impl NssaStaticChecker {
    fn new(src: &str) -> Self {
        let mut lines = Vec::new();
        for (idx, raw) in src.lines().enumerate() {
            let (col_no, clean) = nssa_strip_comment_with_col(raw);
            if !clean.is_empty() {
                lines.push(NssaSourceLine {
                    line_no: idx.saturating_add(1),
                    col_no,
                    text: clean.to_string(),
                });
            }
        }
        let (ct_policy_declared, secret_vars) = extract_ct_secret_params(src);
        Self {
            lines,
            pos: 0,
            fn_name: String::new(),
            param_names: Vec::new(),
            param_is_buf: BTreeSet::new(),
            slots: BTreeMap::new(),
            defined: BTreeSet::new(),
            mutable_vars: BTreeSet::new(),
            const_vars: BTreeSet::new(),
            bounded_vars: BTreeSet::new(),
            secret_vars,
            secret_bufs: BTreeSet::new(),
            ct_policy_declared,
            pre_directive_count: 0,
            stmt_count: 0,
            loop_count: 0,
            branch_count: 0,
            nesting_depth: 0,
            loop_depth: 0,
            next_slot: 4,
            hazards: Vec::new(),
        }
    }

    fn record_hazard(
        &mut self,
        code: &'static str,
        severity: &'static str,
        line: usize,
        column: usize,
        message: impl Into<String>,
        hint: impl Into<String>,
    ) {
        self.hazards.push(NssaAuditHazard {
            code,
            severity,
            line,
            column,
            message: message.into(),
            hint: hint.into(),
        });
    }

    fn define_var(
        &mut self,
        name: &str,
        is_mut_decl: bool,
        is_explicit_set: bool,
        line: usize,
        col: usize,
    ) -> Result<String, CliError> {
        let key = nssa_validate_var(name, line, col)?;
        if is_mut_decl {
            self.mutable_vars.insert(key.clone());
        } else if self.defined.contains(&key)
            && !self.mutable_vars.contains(&key)
            && !is_explicit_set
        {
            self.record_hazard(
                "H_SSA_LINEARITY_REASSIGN",
                "warning",
                line,
                col,
                format!("reassignment to immutable SSA binding `{key}`"),
                format!("declare `{key}` with `let mut {key} = ...` or bind a fresh SSA name"),
            );
        }
        if !self.slots.contains_key(&key) {
            let slot = self.next_slot;
            self.next_slot = self.next_slot.saturating_add(1);
            self.slots.insert(key.clone(), slot);
        }
        self.defined.insert(key.clone());
        Ok(key)
    }

    fn lookup_var(&self, name: &str, line: usize, col: usize) -> Result<String, CliError> {
        let key = nssa_validate_var(name, line, col)?;
        ensure_nssa_check_ok(
            self.defined.contains(&key),
            "E_SW_UNINIT_VAR",
            line,
            col,
            || format!("read of unassigned SSA variable `{name}`"),
        )?;
        Ok(key)
    }

    fn resolve_operand(
        &self,
        tok: &str,
        line: usize,
        col: usize,
    ) -> Result<(Option<String>, bool, bool), CliError> {
        let t = tok.trim();
        if t.starts_with('%') {
            let v = self.lookup_var(t, line, col)?;
            let is_secret = self.secret_vars.contains(&v) || self.secret_bufs.contains(&v);
            let is_bounded = self.const_vars.contains(&v) || self.bounded_vars.contains(&v);
            Ok((Some(v), is_secret, is_bounded))
        } else {
            let _ = nssa_parse_u64(t, line, col)?;
            Ok((None, false, true))
        }
    }

    fn parse_pre_directive(
        &mut self,
        rest: &str,
        line: usize,
        col: usize,
        bounded_arg_indices: &mut BTreeSet<usize>,
    ) -> Result<(), CliError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        let Some(&kind) = tokens.first() else {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                "empty `@pre` directive",
            ));
        };
        let expect_len = |want: usize, expected_msg: &str| -> Result<(), CliError> {
            ensure_nssa_check_ok(tokens.len() == want, "E_SW_PARSE", line, col, || {
                expected_msg.to_string()
            })
        };
        let parse_lt_2p62 = |tok: &str, label: &str| -> Result<(), CliError> {
            let n = nssa_parse_u64(tok, line, col)?;
            if n >= (1u64 << 62) {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line,
                    col,
                    format!("{label} {n} must be < 2^62"),
                ));
            }
            Ok(())
        };
        match kind {
            "readable_const" | "writable_const" => {
                expect_len(3, &format!("expected `@pre {kind} <arg_idx> <bytes>`"))?;
                let _a = nssa_parse_arg_idx(tokens[1], line, col)?;
                parse_lt_2p62(tokens[2], &format!("{kind} size"))?;
            }
            "readable_slice" => {
                expect_len(
                    4,
                    "expected `@pre readable_slice <ptr_arg> <len_arg> <max_len>`",
                )?;
                let _p = nssa_parse_arg_idx(tokens[1], line, col)?;
                let l = nssa_parse_arg_idx(tokens[2], line, col)?;
                parse_lt_2p62(tokens[3], "readable_slice max_len")?;
                bounded_arg_indices.insert(l);
            }
            "writable_table" => {
                expect_len(
                    5,
                    "expected `@pre writable_table <ptr_arg> <cap_arg> <stride> <max_cap>`",
                )?;
                let _p = nssa_parse_arg_idx(tokens[1], line, col)?;
                let c = nssa_parse_arg_idx(tokens[2], line, col)?;
                let stride = nssa_parse_u64(tokens[3], line, col)?;
                let _max_cap = nssa_parse_u64(tokens[4], line, col)?;
                if stride == 0 || !stride.is_power_of_two() {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line,
                        col,
                        format!("writable_table stride {stride} must be a non-zero power of two"),
                    ));
                }
                bounded_arg_indices.insert(c);
            }
            "arg_bounds" | "arg_bound" => {
                expect_len(4, "expected `@pre arg_bounds <arg_idx> <lo> <hi>`")?;
                let a = nssa_parse_arg_idx(tokens[1], line, col)?;
                let lo = nssa_parse_u64(tokens[2], line, col)?;
                let hi = nssa_parse_u64(tokens[3], line, col)?;
                ensure_nssa_check_ok(lo <= hi, "E_SW_PARSE", line, col, || {
                    format!("arg_bounds lo ({lo}) > hi ({hi})")
                })?;
                bounded_arg_indices.insert(a);
            }
            "has_world_token" => {
                if tokens.len() != 2 || (tokens[1] != "true" && tokens[1] != "false") {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line,
                        col,
                        "expected `@pre has_world_token <true|false>`",
                    ));
                }
            }
            other => {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line,
                    col,
                    format!("unsupported `@pre` directive `{other}`"),
                ));
            }
        }
        self.pre_directive_count = self.pre_directive_count.saturating_add(1);
        Ok(())
    }

    fn parse_fn_header(&mut self, bounded_arg_indices: &BTreeSet<usize>) -> Result<(), CliError> {
        let Some(entry) = self.lines.get(self.pos) else {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                1,
                1,
                "empty StoreWorld .nssa source",
            ));
        };
        let line_no = entry.line_no;
        let col_no = entry.col_no;
        let header = entry.text.clone();
        self.pos = self.pos.saturating_add(1);

        let rest = header.strip_prefix("fn ").ok_or_else(|| {
            nssa_check_err(
                "E_SW_PARSE",
                line_no,
                col_no,
                "expected `fn <name>(...) -> i64 {`",
            )
        })?;
        let open_paren = rest.find('(').ok_or_else(|| {
            nssa_check_err("E_SW_PARSE", line_no, col_no, "missing `(` in fn header")
        })?;
        let close_paren = rest.find(')').ok_or_else(|| {
            nssa_check_err("E_SW_PARSE", line_no, col_no, "missing `)` in fn header")
        })?;
        if close_paren < open_paren {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line_no,
                col_no,
                "malformed parameter list in fn header",
            ));
        }
        self.fn_name = nssa_validate_ident(&rest[..open_paren], line_no, col_no.saturating_add(3))?;
        let ret_part = rest[close_paren.saturating_add(1)..]
            .trim()
            .strip_suffix('{')
            .ok_or_else(|| {
                nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "function header must end with `{`",
                )
            })?;
        let ret_ty = ret_part
            .trim()
            .strip_prefix("->")
            .map(str::trim)
            .ok_or_else(|| {
                nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "function header must specify `-> i64 {`",
                )
            })?;
        ensure_nssa_check_ok(ret_ty == "i64", "E_SW_PARSE", line_no, col_no, || {
            format!("StoreWorld functions must return `i64`, got `{ret_ty}`")
        })?;
        let params_str = rest[open_paren.saturating_add(1)..close_paren].trim();
        if params_str.is_empty() {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line_no,
                col_no,
                "function must declare 1..4 parameters",
            ));
        }
        for (slot_idx, raw_param) in params_str.split(',').enumerate() {
            if slot_idx >= 4 {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "System V ABI supports at most 4 parameters",
                ));
            }
            let p = raw_param.trim();
            let (name, is_buf) =
                if let Some(v) = p.strip_prefix("buf.u8 ").or_else(|| p.strip_prefix("buf ")) {
                    (v.trim(), true)
                } else if let Some((v, ty)) = p.split_once(':') {
                    if ty.trim() != "i64" {
                        return Err(nssa_check_err(
                            "E_SW_PARSE",
                            line_no,
                            col_no,
                            format!("unsupported parameter type `{}`", ty.trim()),
                        ));
                    }
                    (v.trim(), false)
                } else {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line_no,
                        col_no,
                        format!("invalid parameter syntax `{p}`"),
                    ));
                };
            let vname = nssa_validate_var(name, line_no, col_no)?;
            if self.slots.insert(vname.clone(), slot_idx).is_some() {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    format!("duplicate parameter `{vname}`"),
                ));
            }
            self.defined.insert(vname.clone());
            self.param_names.push(vname.clone());
            if is_buf {
                self.param_is_buf.insert(vname.clone());
                if self.secret_vars.remove(&vname) {
                    self.secret_bufs.insert(vname.clone());
                }
            }
            if bounded_arg_indices.contains(&slot_idx) {
                self.bounded_vars.insert(vname);
            }
        }
        Ok(())
    }

    fn parse_close_brace(
        mode: NssaBlockMode,
        line: &str,
        after_brace: &str,
        line_no: usize,
        col_no: usize,
    ) -> Result<NssaBlockClose, CliError> {
        match mode {
            NssaBlockMode::TopLevel => Err(nssa_check_err(
                "E_SW_TRAILING_SOURCE",
                line_no,
                col_no,
                format!("unexpected trailing source after top-level `}}`: `{line}`"),
            )),
            NssaBlockMode::ClosedOnly => Err(nssa_check_err(
                "E_SW_PARSE",
                line_no,
                col_no,
                format!("unexpected tokens after `}}`: `{line}`"),
            )),
            NssaBlockMode::IfThen => {
                if let Some(after_else) = after_brace.strip_prefix("else") {
                    if after_else.trim() == "{" {
                        return Ok(NssaBlockClose::ElseBrace);
                    }
                    if let Some(else_if_rest) = after_else
                        .strip_prefix(char::is_whitespace)
                        .map(str::trim_start)
                        .and_then(|s| s.strip_prefix("if"))
                        .and_then(|s| s.strip_prefix(char::is_whitespace))
                    {
                        return Ok(NssaBlockClose::ElseIf {
                            rest: else_if_rest.trim_start().to_string(),
                            line_no,
                            col_no,
                        });
                    }
                }
                Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    format!("unexpected tokens after `}}`: `{line}`"),
                ))
            }
        }
    }

    fn parse_block(&mut self, mode: NssaBlockMode) -> Result<(bool, NssaBlockClose), CliError> {
        let is_top_level = mode == NssaBlockMode::TopLevel;
        let mut saw_ret = false;
        while self.pos < self.lines.len() {
            let line_no = self.lines[self.pos].line_no;
            let col_no = self.lines[self.pos].col_no;
            let line = self.lines[self.pos].text.clone();
            self.pos = self.pos.saturating_add(1);

            if line == "}" {
                return Ok((saw_ret, NssaBlockClose::Brace));
            }
            if let Some(after_brace) = line.strip_prefix('}') {
                let close =
                    Self::parse_close_brace(mode, &line, after_brace.trim(), line_no, col_no)?;
                return Ok((saw_ret, close));
            }
            ensure_nssa_check_ok(
                !(is_top_level && saw_ret),
                "E_SW_UNREACHABLE_AFTER_RET",
                line_no,
                col_no,
                || format!("statement `{line}` after terminal `ret` is unreachable"),
            )?;
            self.stmt_count = self.stmt_count.saturating_add(1);

            if let Some(rest) = line.strip_prefix("for ") {
                self.parse_for_stmt(rest, line_no, col_no)?;
            } else if let Some(arg) = line.strip_prefix("ret ") {
                if !is_top_level {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line_no,
                        col_no,
                        "`ret` is only permitted at function top level",
                    ));
                }
                let _ = self.resolve_operand(arg, line_no, col_no)?;
                saw_ret = true;
            } else if line == "ret" {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "`ret` requires a return operand",
                ));
            } else if let Some(rest) = line.strip_prefix("if ") {
                self.parse_if_stmt(rest, line_no, col_no)?;
            } else if line == "break_if" {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "`break_if` requires a condition operand",
                ));
            } else if let Some(arg) = line.strip_prefix("break_if ") {
                if self.loop_depth == 0 {
                    return Err(nssa_check_err(
                        "E_SW_BREAK_OUTSIDE_LOOP",
                        line_no,
                        col_no,
                        "`break_if` is only permitted inside a `for` loop",
                    ));
                }
                let (_v, is_secret, _b) = self.resolve_operand(arg, line_no, col_no)?;
                self.record_secret_branch_hazard(
                    is_secret,
                    line_no,
                    col_no,
                    || format!("secret-dependent `break_if {arg}` leaks loop trip count"),
                    "remove secret early-exit and accumulate a branchless mask",
                );
            } else if let Some(rest) = line.strip_prefix("buf.store_be.") {
                self.parse_buf_store(rest, line_no, col_no)?;
            } else if let Some(rest) = line.strip_prefix("buf.store.") {
                self.parse_buf_store(rest, line_no, col_no)?;
            } else {
                let (is_mut_decl, is_explicit_set, assign_line) =
                    if let Some(after) = line.strip_prefix("let mut ") {
                        (true, false, after)
                    } else if let Some(after) = line.strip_prefix("set ") {
                        (false, true, after)
                    } else {
                        (false, false, line.as_str())
                    };
                let Some((lhs_raw, rhs_raw)) = assign_line.split_once('=') else {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line_no,
                        col_no,
                        format!("unrecognized statement `{line}`"),
                    ));
                };
                self.parse_assignment(
                    lhs_raw.trim(),
                    rhs_raw.trim(),
                    is_mut_decl,
                    is_explicit_set,
                    line_no,
                    col_no,
                )?;
            }
        }
        Err(nssa_check_err(
            "E_SW_PARSE",
            self.lines.last().map(|l| l.line_no).unwrap_or(1),
            1,
            "unexpected EOF before closing `}`",
        ))
    }

    fn parse_buf_store(&mut self, rest: &str, line: usize, col: usize) -> Result<(), CliError> {
        let rest = rest.strip_prefix("volatile.").unwrap_or(rest);
        let parts = nssa_parse_buf_op_parts(
            rest,
            "store",
            3,
            "buf.store expects `<base>, <idx>, <val>`",
            line,
            col,
        )?;
        let (base_var, _base_sec, _) = self.resolve_operand(parts[0], line, col)?;
        let (_idx_var, idx_sec, _) = self.resolve_operand(parts[1], line, col)?;
        let (_val_var, val_sec, _) = self.resolve_operand(parts[2], line, col)?;
        if idx_sec {
            self.record_secret_index_hazard(
                "store",
                parts[1],
                "use a public index and branchless masking for constant-time memory stores",
                line,
                col,
            );
        }
        if val_sec {
            if let Some(b) = base_var {
                self.secret_bufs.insert(b);
            }
        }
        Ok(())
    }

    fn parse_call_syntax(
        &mut self,
        call_expr: &str,
        kind: &str,
        missing_code: &'static str,
        line: usize,
        col: usize,
    ) -> Result<bool, CliError> {
        let open = call_expr.find('(').ok_or_else(|| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("expected `(` in {kind} `{call_expr}`"),
            )
        })?;
        let close = call_expr.rfind(')').ok_or_else(|| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("expected `)` in {kind} `{call_expr}`"),
            )
        })?;
        if close < open || !call_expr[close.saturating_add(1)..].trim().is_empty() {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("malformed {kind} expression `{call_expr}`"),
            ));
        }
        let target = call_expr[..open].trim();
        if !target.contains('#') {
            return Err(nssa_check_err(
                missing_code,
                line,
                col,
                format!("{kind} target `{target}` missing mandatory `#<blake3>` hash binding"),
            ));
        }
        let args_str = call_expr[open.saturating_add(1)..close].trim();
        let mut argc = 0usize;
        let mut any_secret = false;
        if !args_str.is_empty() {
            for raw_arg in args_str.split(',') {
                ensure_nssa_check_ok(argc < 4, "E_SW_PARSE", line, col, || {
                    format!("{kind} passes >4 args (System V ABI max is 4)")
                })?;
                let (_, sec, _) = self.resolve_operand(raw_arg.trim(), line, col)?;
                if sec {
                    any_secret = true;
                }
                argc = argc.saturating_add(1);
            }
        }
        if kind == "call_sw" && argc == 0 {
            return Err(nssa_check_err(
                "E_SW_CALLEE_ARITY_MISMATCH",
                line,
                col,
                "call_sw passes 0 args (System V ABI requires 1..=4)",
            ));
        }
        Ok(any_secret)
    }

    fn parse_assignment(
        &mut self,
        lhs: &str,
        rhs: &str,
        is_mut_decl: bool,
        is_explicit_set: bool,
        line: usize,
        col: usize,
    ) -> Result<(), CliError> {
        let (is_const, is_bounded, is_secret) = if let Some(rest) = rhs.strip_prefix("call_sw ") {
            let sec = self.parse_call_syntax(
                rest.trim(),
                "call_sw",
                "E_SW_CALLEE_UNKNOWN_HASH",
                line,
                col,
            )?;
            (false, false, sec)
        } else if let Some(rest) = rhs.strip_prefix("call ") {
            let sec =
                self.parse_call_syntax(rest.trim(), "call", "E_CALL_UNKNOWN_HASH", line, col)?;
            (false, false, sec)
        } else if let Some(rest) = rhs
            .strip_prefix("buf.load_be.")
            .or_else(|| rhs.strip_prefix("buf.load."))
        {
            let rest = rest.strip_prefix("volatile.").unwrap_or(rest);
            let parts = nssa_parse_buf_op_parts(
                rest,
                "load",
                2,
                "buf.load expects `<base>, <idx>`",
                line,
                col,
            )?;
            let (base_var, base_sec, _) = self.resolve_operand(parts[0], line, col)?;
            let (_idx_var, idx_sec, _) = self.resolve_operand(parts[1], line, col)?;
            if idx_sec {
                self.record_secret_index_hazard(
                    "load",
                    parts[1],
                    "avoid secret-indexed table lookups; use constant-scan or bitsliced arithmetic",
                    line,
                    col,
                );
            }
            let from_secret_buf = base_var
                .as_ref()
                .map(|b| self.secret_bufs.contains(b))
                .unwrap_or(false);
            (false, false, base_sec || from_secret_buf)
        } else if let Some(rest) = rhs.strip_prefix("i64.") {
            let (op_name, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
                nssa_check_err("E_SW_PARSE", line, col, format!("invalid `i64.{rest}`"))
            })?;
            let parts: Vec<&str> = ops.split(',').collect();
            if parts.len() != 2 {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line,
                    col,
                    format!("`i64.{op_name}` expects two comma-separated operands"),
                ));
            }
            let (lv, lsec, lb) = self.resolve_operand(parts[0], line, col)?;
            let (rv, rsec, rb) = self.resolve_operand(parts[1], line, col)?;
            match op_name.trim() {
                "add" | "sub" | "mul" | "and" | "or" | "xor" | "shl" | "shr" | "eq" | "ne"
                | "ult" | "ule" | "ugt" | "uge" | "lt" | "slt" | "le" | "sle" | "gt" | "sgt"
                | "ge" | "sge" => {}
                other => {
                    return Err(nssa_check_err(
                        "E_SW_PARSE",
                        line,
                        col,
                        format!("unsupported binary op `i64.{other}`"),
                    ));
                }
            }
            // If `i64.ule %x, %bound` or `i64.ult %x, %bound` is evaluated against a bounded value,
            // mark `%x` as guarded-bounded for downstream loop audits.
            if let Some(var) = match op_name.trim() {
                "ule" | "ult" | "sle" | "slt" if rb => lv,
                "uge" | "ugt" | "sge" | "sgt" if lb => rv,
                _ => None,
            } {
                self.bounded_vars.insert(var);
            }
            let derived_bounded = match op_name.trim() {
                "and" => lb || rb,
                "shr" | "add" | "sub" | "mul" => lb && rb,
                _ => false,
            };
            (false, derived_bounded, lsec || rsec)
        } else if let Some(imm_str) = rhs.strip_prefix("const ") {
            let _ = nssa_parse_u64(imm_str.trim(), line, col)?;
            (true, true, false)
        } else if let Some(src_str) = rhs.strip_prefix("copy ") {
            let (_v, sec, b) = self.resolve_operand(src_str.trim(), line, col)?;
            (false, b, sec)
        } else if rhs.starts_with('%') {
            let (_v, sec, b) = self.resolve_operand(rhs, line, col)?;
            (false, b, sec)
        } else {
            let _ = nssa_parse_u64(rhs, line, col)?;
            (true, true, false)
        };

        let dst = self.define_var(lhs, is_mut_decl, is_explicit_set, line, col)?;
        if is_const {
            self.const_vars.insert(dst.clone());
        } else {
            self.const_vars.remove(&dst);
        }
        if is_bounded {
            self.bounded_vars.insert(dst.clone());
        }
        if is_secret {
            self.secret_vars.insert(dst);
        } else if !is_mut_decl && !is_explicit_set {
            self.secret_vars.remove(&dst);
        }
        Ok(())
    }

    fn check_nesting_depth(&self, line: usize, col: usize) -> Result<(), CliError> {
        if self.nesting_depth >= MAX_NSSA_CHECK_NESTING_DEPTH {
            return Err(nssa_check_err(
                "E_SW_NESTING_TOO_DEEP",
                line,
                col,
                format!(
                    "control-flow nesting depth exceeds maximum {MAX_NSSA_CHECK_NESTING_DEPTH}"
                ),
            ));
        }
        Ok(())
    }

    fn record_secret_branch_hazard(
        &mut self,
        is_secret: bool,
        line: usize,
        col: usize,
        msg: impl FnOnce() -> String,
        fix: &'static str,
    ) {
        if is_secret {
            self.record_hazard("H_CT_SECRET_BRANCH", "warning", line, col, msg(), fix);
        }
    }

    fn parse_if_stmt(&mut self, rest: &str, line: usize, col: usize) -> Result<(), CliError> {
        self.check_nesting_depth(line, col)?;
        let cond_str = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                nssa_check_err("E_SW_PARSE", line, col, "`if` header must end with `{`")
            })?
            .trim();
        let (_cv, cond_secret, _) = self.resolve_operand(cond_str, line, col)?;
        self.branch_count = self.branch_count.saturating_add(1);
        self.record_secret_branch_hazard(
            cond_secret,
            line,
            col,
            || format!("secret-dependent branch `if {cond_str}` violates constant-time discipline"),
            "replace branch with branchless mask/select arithmetic (`i64.and`/`i64.or`/`i64.xor`)",
        );

        let pre_defined = self.defined.clone();
        self.nesting_depth = self.nesting_depth.saturating_add(1);
        let (_, close) = match self.parse_block(NssaBlockMode::IfThen) {
            Ok(v) => v,
            Err(e) => {
                self.nesting_depth = self.nesting_depth.saturating_sub(1);
                return Err(e);
            }
        };
        let then_defined = self.defined.clone();

        match close {
            NssaBlockClose::Brace => {
                self.defined = pre_defined;
            }
            NssaBlockClose::ElseBrace => {
                self.defined = pre_defined;
                if let Err(e) = self.parse_block(NssaBlockMode::ClosedOnly) {
                    self.nesting_depth = self.nesting_depth.saturating_sub(1);
                    return Err(e);
                }
                self.defined = then_defined.intersection(&self.defined).cloned().collect();
            }
            NssaBlockClose::ElseIf {
                rest: else_if_rest,
                line_no: e_line,
                col_no: e_col,
            } => {
                self.defined = pre_defined;
                if let Err(e) = self.parse_if_stmt(&else_if_rest, e_line, e_col) {
                    self.nesting_depth = self.nesting_depth.saturating_sub(1);
                    return Err(e);
                }
                self.defined = then_defined.intersection(&self.defined).cloned().collect();
            }
        }
        self.nesting_depth = self.nesting_depth.saturating_sub(1);
        Ok(())
    }

    fn parse_for_stmt(&mut self, rest: &str, line: usize, col: usize) -> Result<(), CliError> {
        self.check_nesting_depth(line, col)?;
        let header = rest
            .strip_suffix('{')
            .ok_or_else(|| {
                nssa_check_err("E_SW_PARSE", line, col, "`for` header must end with `{`")
            })?
            .trim();
        let (iter_raw, range_raw) = header.split_once(" in ").ok_or_else(|| {
            nssa_check_err("E_SW_PARSE", line, col, "expected `for %i in 0..<count> {`")
        })?;
        let count_tok = range_raw.trim().strip_prefix("0..").ok_or_else(|| {
            nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                format!("`for` range must start with `0..`, got `{range_raw}`"),
            )
        })?;
        let (count_var, count_secret, count_bounded) =
            self.resolve_operand(count_tok.trim(), line, col)?;
        self.loop_count = self.loop_count.saturating_add(1);
        if count_secret {
            self.record_hazard(
                "H_CT_SECRET_LOOP_BOUND",
                "warning",
                line,
                col,
                format!(
                    "secret-dependent loop bound `0..{}` leaks iteration count",
                    count_tok.trim()
                ),
                "loop over a public constant bound and mask interior updates",
            );
        } else if !count_bounded {
            self.record_hazard(
                "H_LOOP_UNBOUNDED_PARAM",
                "warning",
                line,
                col,
                format!(
                    "loop bound `{}` lacks an explicit `@pre arg_bounds` / `@pre readable_slice` or `i64.ule` upper-bound guard",
                    count_tok.trim()
                ),
                "constrain the trip count with `@pre arg_bounds <arg> 0 <MAX>` or an explicit `i64.ule` guard before the loop",
            );
        }

        let pre_defined = self.defined.clone();
        let iter_var = self.define_var(iter_raw.trim(), false, false, line, col)?;
        if count_var.as_deref() == Some(iter_var.as_str()) {
            self.defined = pre_defined;
            return Err(nssa_check_err(
                "E_SW_PARSE",
                line,
                col,
                "`for` iterator slot must differ from count slot",
            ));
        }
        self.bounded_vars.insert(iter_var);
        self.nesting_depth = self.nesting_depth.saturating_add(1);
        self.loop_depth = self.loop_depth.saturating_add(1);
        let body_res = self.parse_block(NssaBlockMode::ClosedOnly);
        self.loop_depth = self.loop_depth.saturating_sub(1);
        self.nesting_depth = self.nesting_depth.saturating_sub(1);
        body_res?;
        self.defined = pre_defined;
        Ok(())
    }

    fn run(mut self) -> Result<NssaCheckReport, CliError> {
        let mut bounded_arg_indices = BTreeSet::new();
        while let Some(entry) = self.lines.get(self.pos) {
            let line_no = entry.line_no;
            let col_no = entry.col_no;
            let text = entry.text.clone();
            if let Some(rest) = text.strip_prefix("@pre ") {
                self.parse_pre_directive(rest.trim(), line_no, col_no, &mut bounded_arg_indices)?;
                self.pos = self.pos.saturating_add(1);
                continue;
            } else if text == "@pre" {
                return Err(nssa_check_err(
                    "E_SW_PARSE",
                    line_no,
                    col_no,
                    "empty `@pre` directive",
                ));
            }
            break;
        }
        self.parse_fn_header(&bounded_arg_indices)?;
        let (saw_ret, _close) = self.parse_block(NssaBlockMode::TopLevel)?;
        if let Some(trail) = self.lines.get(self.pos) {
            return Err(nssa_check_err(
                "E_SW_TRAILING_SOURCE",
                trail.line_no,
                trail.col_no,
                format!(
                    "unexpected trailing source after top-level `}}`: `{}`",
                    trail.text
                ),
            ));
        }
        if !saw_ret {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                self.lines.last().map(|l| l.line_no).unwrap_or(1),
                1,
                "function body missing terminal `ret <operand>`",
            ));
        }
        let slot_count = self.next_slot.max(4);
        if slot_count > MAX_NSSA_CHECK_SLOTS {
            return Err(nssa_check_err(
                "E_SW_PARSE",
                1,
                1,
                format!("function uses {slot_count} slots (exceeds cap {MAX_NSSA_CHECK_SLOTS})"),
            ));
        }
        let linearity_ok = !self
            .hazards
            .iter()
            .any(|h| h.code == "H_SSA_LINEARITY_REASSIGN");

        Ok(NssaCheckReport {
            fn_name: self.fn_name,
            arity: self.param_names.len(),
            slot_count,
            pre_directive_count: self.pre_directive_count,
            stmt_count: self.stmt_count,
            loop_count: self.loop_count,
            branch_count: self.branch_count,
            whole_input_exhausted: true,
            definite_assignment_ok: true,
            linearity_ok,
            ct_policy_declared: self.ct_policy_declared,
            hazards: self.hazards,
        })
    }
    fn record_secret_index_hazard(
        &mut self,
        op: &str,
        idx_expr: &str,
        hint: &str,
        line: usize,
        col: usize,
    ) {
        self.record_hazard(
            "H_CT_SECRET_TABLE_LOOKUP",
            "warning",
            line,
            col,
            format!("secret-dependent memory {op} index `{}`", idx_expr.trim()),
            hint,
        );
    }
}

fn nssa_parse_buf_op_parts<'a>(
    rest: &'a str,
    op_kind: &str,
    expected_arity: usize,
    arity_msg: &str,
    line: usize,
    col: usize,
) -> Result<Vec<&'a str>, CliError> {
    let (width_tok, ops) = rest.split_once(char::is_whitespace).ok_or_else(|| {
        nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("invalid {op_kind} syntax `{rest}`"),
        )
    })?;
    if !matches!(width_tok.trim(), "u8" | "u16" | "u32" | "u64") {
        return Err(nssa_check_err(
            "E_SW_PARSE",
            line,
            col,
            format!("unsupported {op_kind} width `{}`", width_tok.trim()),
        ));
    }
    let parts: Vec<&str> = ops.split(',').collect();
    ensure_nssa_check_ok(
        parts.len() == expected_arity,
        "E_SW_PARSE",
        line,
        col,
        || arity_msg.to_string(),
    )?;
    Ok(parts)
}

pub(crate) fn cmd_check(args: &[String]) -> Result<(), CliError> {
    let started = Instant::now();
    let mut nssa_path: Option<PathBuf> = None;
    let flags = vec![("--nssa", CliFlagTarget::path("a file path", &mut nssa_path))];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(
        args,
        "noble check",
        flags,
        CliPositionalPath::FlagAlias {
            label: ".nssa path",
            flag: "--nssa",
        },
    )?
    else {
        eprintln!("usage: noble check <FILE.nssa> [--json]");
        return Err(CliError::help("noble check"));
    };

    let path =
        nssa_path.ok_or_else(|| CliError::usage("usage: noble check <FILE.nssa> [--json]"))?;
    let bytes = read_regular_file_bounded(&path, MAX_NSSA_CHECK_FILE_BYTES, ".nssa source")?;
    let src = String::from_utf8(bytes).map_err(|e| {
        CliError::fail(
            "E_SW_PARSE",
            format!(".nssa source is not valid UTF-8: {e}"),
        )
    })?;

    let report = NssaStaticChecker::new(&src).run()?;
    let ssa_blake3 = compute_alpha_canonical_ssa_blake3(&src);
    let source_blake3 = encode_hex(blake3::hash(src.as_bytes()).as_bytes());
    let elapsed_us = started.elapsed().as_micros();
    let elapsed_ms = (elapsed_us as f64) / 1000.0;

    let NssaCheckReport {
        fn_name,
        arity,
        slot_count,
        pre_directive_count,
        stmt_count,
        loop_count,
        branch_count,
        whole_input_exhausted,
        definite_assignment_ok,
        linearity_ok,
        ct_policy_declared,
        hazards,
    } = report;

    let ct_hazard_count = hazards
        .iter()
        .filter(|h| h.code.starts_with("H_CT_"))
        .count();
    let loop_hazard_count = hazards
        .iter()
        .filter(|h| h.code.starts_with("H_LOOP_"))
        .count();
    const PREFLIGHT_NOTICE: &str = "Static preflight ONLY — `noble check` performs fast syntax, definite-assignment, linearity, alpha-canonical hashing, and CT/loop hazard checks. It NEVER replays Lean proofs or admits execution.";

    match format {
        OutputFormat::Json => {
            let hazard_rows: Vec<Value> = hazards
                .iter()
                .map(|h| {
                    let NssaAuditHazard {
                        code,
                        severity,
                        line,
                        column,
                        message,
                        hint,
                    } = h;
                    json!({
                        "code": code,
                        "severity": severity,
                        "line": line,
                        "column": column,
                        "message": message,
                        "hint": hint,
                    })
                })
                .collect();
            let out = json!({
                "ok": true,
                "trust_role": "static_preflight_only",
                "execution_admitted": false,
                "proof_replayed": false,
                "notice": PREFLIGHT_NOTICE,
                "path": path.display().to_string(),
                "fn_name": fn_name,
                "arity": arity,
                "slot_count": slot_count,
                "pre_directive_count": pre_directive_count,
                "stmt_count": stmt_count,
                "loop_count": loop_count,
                "branch_count": branch_count,
                "ssa_blake3": ssa_blake3,
                "source_blake3": source_blake3,
                "whole_input_exhausted": whole_input_exhausted,
                "definite_assignment_ok": definite_assignment_ok,
                "linearity_ok": linearity_ok,
                "ct_policy_declared": ct_policy_declared,
                "ct_hazard_count": ct_hazard_count,
                "loop_hazard_count": loop_hazard_count,
                "hazard_count": hazard_rows.len(),
                "hazards": hazard_rows,
                "elapsed_ms": elapsed_ms,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("NOBLE CHECK PASS: {} ({fn_name})", path.display());
            println!("  trust_role          : static_preflight_only (execution_admitted=false)");
            println!("  ssa_blake3 (alpha)  : {ssa_blake3}");
            println!("  source_blake3       : {source_blake3}");
            println!(
                "  structure           : arity={arity}, slots={slot_count}, @pre={pre_directive_count}, stmts={stmt_count}, loops={loop_count}, branches={branch_count}"
            );
            println!(
                "  static_audits       : whole_input_exhausted={whole_input_exhausted}, definite_assignment_ok={definite_assignment_ok}, linearity_ok={linearity_ok}, ct_hazards={ct_hazard_count}, loop_hazards={loop_hazard_count}"
            );
            println!("  elapsed_ms          : {elapsed_ms:.3}");
            for h in &hazards {
                println!(
                    "  [{} {} line {}:{}] {} (hint: {})",
                    h.severity, h.code, h.line, h.column, h.message, h.hint
                );
            }
        }
    }
    Ok(())
}

// ============================================================================
// Native `noble delta <encode|verify>` (NLD1 Binary Merkle-Delta CLI)
// ============================================================================
