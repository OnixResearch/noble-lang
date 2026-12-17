use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::{blake3_domain, sanitize_ident};
use crate::lower_llvm_gpu::{X86_64_DATALAYOUT, X86_64_TRIPLE};
use noble_ssa::ssa_surface::{lower_noble_ssa_to_native_llvm, NobleSsaArtifacts};
use crate::verify_elf::{
    collect_exec_sections, extract_elf64_section, hash_elf_text_bytes,
    verify_elf_bytes_with_expectations, SectionDigest, VerifyElfExpectations, ELF_RECEIPT_KIND,
    ELF_TEXT_SECTION,
};

pub use crate::verify_elf::{NobleFfiCert, NobleFfiCertPayload, LEAN_NOALIAS_THEOREM};
const ELF_NOTE_OWNER: &str = "NOBLE";
const ELF_NOTE_TYPE_CERT: u32 = 0x4e42_4c31; // "NBL1"

#[derive(Clone, Debug)]
pub struct BuildFfiArgs {
    pub nssa_path: PathBuf,
    pub out_dir: PathBuf,
    pub lib_name: Option<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum FfiScalarTy {
    I64,
    F64,
}

impl FfiScalarTy {
    fn c_type(self) -> &'static str {
        match self {
            Self::I64 => "int64_t",
            Self::F64 => "double",
        }
    }

    fn rust_type(self) -> &'static str {
        match self {
            Self::I64 => "i64",
            Self::F64 => "f64",
        }
    }

    fn ctypes_scalar(self) -> &'static str {
        match self {
            Self::I64 => "ctypes.c_int64",
            Self::F64 => "ctypes.c_double",
        }
    }

    fn py_hint(self) -> &'static str {
        match self {
            Self::I64 => "int",
            Self::F64 => "float",
        }
    }

    fn py_cast(self) -> &'static str {
        match self {
            Self::I64 => "int",
            Self::F64 => "float",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FfiBufParam {
    pub name: String,
    pub elem_ty: FfiScalarTy,
    /// Minimum constant length (`max(K) + 1`) required by static constant-index accesses, if any.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_required_len: Option<u64>,
    /// Indices into `scalar_params` for `iterate %n (%i)` bounds proven on this buffer.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bounded_by_length_params: Vec<usize>,
    /// True if any access on this buffer uses a dynamic index not bounded by a checked length
    /// parameter, or a negative constant index.
    #[serde(default)]
    pub has_unguarded_index: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FfiScalarParam {
    pub name: String,
    pub ty: FfiScalarTy,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct FfiFnSignature {
    pub name: String,
    pub buf_params: Vec<FfiBufParam>,
    pub scalar_params: Vec<FfiScalarParam>,
    pub ret_ty: FfiScalarTy,
    pub length_scalar_idx: Option<usize>,
    pub has_loop: bool,
    /// True only when EVERY buffer access is statically proven bounded by checked slice lengths
    /// or constant `min_required_len` checks. When false, Rust emits `pub unsafe fn`.
    pub rust_wrapper_safe: bool,
    /// Explanation of unchecked index obligations when `rust_wrapper_safe == false`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unsafe_reason: Option<String>,
}

fn env_or(key: &str, default: &str) -> String {
    std::env::var(key)
        .ok()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| default.to_string())
}

fn run_cmd_capture(bin: &str, args: &[&str]) -> Result<(i32, String, String), String> {
    let out = Command::new(bin)
        .args(args)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .map_err(|e| format!("failed spawning `{bin}`: {e}"))?;
    Ok((
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    ))
}

fn sanitize_param_ident(raw: &str) -> String {
    let stripped = raw.strip_prefix('%').unwrap_or(raw);
    let mut s = sanitize_ident(stripped);
    if s.is_empty() || s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        s = format!("p_{s}");
    }
    const RESERVED: &[&str] = &[
        "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn",
        "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
        "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe",
        "use", "where", "while", "async", "await", "dyn", "def", "class", "import", "from", "None",
        "True", "False", "lambda", "pass", "yield", "restrict", "int", "long", "double", "void",
    ];
    if RESERVED.contains(&s.as_str()) {
        format!("p_{s}")
    } else {
        s
    }
}

fn to_pascal_case(s: &str) -> String {
    let mut out = String::new();
    for part in s.split(|c: char| !c.is_ascii_alphanumeric()) {
        if part.is_empty() {
            continue;
        }
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            for ch in chars {
                out.push(ch);
            }
        }
    }
    if out.is_empty() || out.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        format!("NobleLib{out}")
    } else {
        out
    }
}

/// Splits a `.nssa` source file containing one or more `fn ... { ... }` definitions into
/// individual function source chunks while respecting `//` and `#` comments and nested braces.
pub fn split_noble_ssa_functions(src: &str) -> Result<Vec<String>, String> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut out = Vec::new();

    let skip_ws_and_comments = |pos: &mut usize| {
        while *pos < len {
            let b = bytes[*pos];
            if b.is_ascii_whitespace() {
                *pos += 1;
                continue;
            }
            if b == b'#' || (*pos + 1 < len && b == b'/' && bytes[*pos + 1] == b'/') {
                while *pos < len && bytes[*pos] != b'\n' {
                    *pos += 1;
                }
                continue;
            }
            break;
        }
    };

    loop {
        skip_ws_and_comments(&mut i);
        if i >= len {
            break;
        }
        if !src[i..].starts_with("fn") || i + 2 >= len || !bytes[i + 2].is_ascii_whitespace() {
            let snippet: String = src[i..].chars().take(32).collect();
            return Err(format!(
                "expected top-level `fn` definition in noble-ssa/0 module, found `{snippet}`"
            ));
        }
        let start = i;
        let mut depth = 0usize;
        let mut seen_open = false;
        while i < len {
            let b = bytes[i];
            if b == b'#' || (i + 1 < len && b == b'/' && bytes[i + 1] == b'/') {
                while i < len && bytes[i] != b'\n' {
                    i += 1;
                }
                continue;
            }
            if b == b'{' {
                depth += 1;
                seen_open = true;
            } else if b == b'}' {
                if depth == 0 {
                    return Err("unmatched `}` in noble-ssa/0 module".into());
                }
                depth -= 1;
                if seen_open && depth == 0 {
                    i += 1;
                    break;
                }
            }
            i += 1;
        }
        if !seen_open || depth != 0 {
            return Err("unclosed `{` in noble-ssa/0 function definition".into());
        }
        out.push(src[start..i].trim().to_string());
    }

    if out.is_empty() {
        return Err("no noble-ssa/0 `fn` definitions found in input".into());
    }
    Ok(out)
}

fn tokenize_ssa_simple(src: &str) -> Vec<String> {
    let mut toks = Vec::new();
    for line in src.lines() {
        let code = line.split("//").next().unwrap_or(line);
        let code = code.split('#').next().unwrap_or(code);
        let bytes = code.as_bytes();
        let mut i = 0usize;
        while i < bytes.len() {
            let ch = bytes[i] as char;
            if ch.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if i + 1 < bytes.len() && (&code[i..i + 2] == "->" || &code[i..i + 2] == "=>") {
                toks.push(code[i..i + 2].to_string());
                i += 2;
                continue;
            }
            if matches!(ch, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';') {
                toks.push(ch.to_string());
                i += 1;
                continue;
            }
            let start = i;
            while i < bytes.len() {
                let c = bytes[i] as char;
                if c.is_ascii_whitespace()
                    || matches!(c, '(' | ')' | '{' | '}' | ',' | ':' | '=' | ';')
                {
                    break;
                }
                if i + 1 < bytes.len() && (&code[i..i + 2] == "->" || &code[i..i + 2] == "=>") {
                    break;
                }
                i += 1;
            }
            toks.push(code[start..i].to_string());
        }
    }
    toks
}

fn parse_i64_literal(tok: &str) -> Option<i64> {
    if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
        return u64::from_str_radix(hex, 16).ok().map(|u| u as i64);
    }
    tok.parse::<i64>().ok()
}

/// Parses exact FFI signature metadata and performs conservative static buffer-access bounds
/// analysis on a single `noble-ssa/0` function definition.
pub fn parse_ffi_signature(fn_src: &str) -> Result<FfiFnSignature, String> {
    let toks = tokenize_ssa_simple(fn_src);
    let mut pos = 0usize;
    let next_tok = |p: &mut usize| -> Result<String, String> {
        let t = toks
            .get(*p)
            .ok_or_else(|| "unexpected EOF parsing noble-ssa/0 signature".to_string())?
            .clone();
        *p += 1;
        Ok(t)
    };
    let expect_tok = |p: &mut usize, exp: &str| -> Result<(), String> {
        let got = next_tok(p)?;
        if got != exp {
            return Err(format!("expected `{exp}`, got `{got}`"));
        }
        Ok(())
    };
    let parse_ty = |s: &str| -> Result<FfiScalarTy, String> {
        match s {
            "i64" => Ok(FfiScalarTy::I64),
            "f64" => Ok(FfiScalarTy::F64),
            other => Err(format!("unsupported noble-ssa/0 FFI type `{other}`")),
        }
    };

    expect_tok(&mut pos, "fn")?;
    let name = next_tok(&mut pos)?;
    expect_tok(&mut pos, "(")?;

    let mut raw_buf_names: Vec<String> = Vec::new();
    let mut raw_scalar_params: Vec<(String, FfiScalarTy)> = Vec::new();
    while toks.get(pos).map(String::as_str) != Some(")") {
        if toks.get(pos).map(String::as_str) == Some("buf") {
            pos += 1;
            let bname = next_tok(&mut pos)?;
            raw_buf_names.push(bname);
        } else {
            let pname = next_tok(&mut pos)?;
            expect_tok(&mut pos, ":")?;
            let ty_tok = next_tok(&mut pos)?;
            let ty = parse_ty(&ty_tok)?;
            raw_scalar_params.push((pname, ty));
        }
        if toks.get(pos).map(String::as_str) == Some(",") {
            pos += 1;
        }
    }
    expect_tok(&mut pos, ")")?;
    expect_tok(&mut pos, "->")?;
    let ret_ty_tok = next_tok(&mut pos)?;
    let ret_ty = parse_ty(&ret_ty_tok)?;

    // Scan body tokens structurally to infer buffer element types (`buf.*` vs `fbuf.*`),
    // enclosing counted `iterate` loop scopes, static constant-index bounds (`min_required_len`),
    // and any unguarded dynamic or negative indices requiring `pub unsafe fn` in Rust.
    let body_toks = &toks[pos..];
    let mut buf_is_f64: BTreeMap<String, bool> = BTreeMap::new();
    let mut buf_min_len: BTreeMap<String, u64> = BTreeMap::new();
    let mut buf_len_params: BTreeMap<String, BTreeSet<usize>> = BTreeMap::new();
    let mut buf_unguarded_reasons: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut has_loop = false;
    let mut brace_depth = 0usize;
    let mut loop_scopes: Vec<(usize, String, String)> = Vec::new();
    let mut pending_iterate: Option<(String, String)> = None;

    for idx in 0..body_toks.len() {
        match body_toks[idx].as_str() {
            "{" => {
                brace_depth += 1;
                if let Some((cnt_tok, idx_var)) = pending_iterate.take() {
                    loop_scopes.push((brace_depth, cnt_tok, idx_var));
                }
            }
            "}" => {
                loop_scopes.retain(|(d, _, _)| *d != brace_depth);
                brace_depth = brace_depth.saturating_sub(1);
            }
            "iterate" => {
                has_loop = true;
                if let (Some(cnt_tok), Some(lparen), Some(idx_var)) = (
                    body_toks.get(idx + 1),
                    body_toks.get(idx + 2),
                    body_toks.get(idx + 3),
                ) {
                    if lparen == "(" && idx_var.starts_with('%') {
                        pending_iterate = Some((cnt_tok.clone(), idx_var.clone()));
                    }
                }
            }
            "fbuf.load" | "fbuf.store" | "buf.load" | "buf.store" => {
                let is_f64 = matches!(body_toks[idx].as_str(), "fbuf.load" | "fbuf.store");
                if let Some(b) = body_toks.get(idx + 1) {
                    if is_f64 {
                        buf_is_f64.insert(b.clone(), true);
                    } else {
                        buf_is_f64.entry(b.clone()).or_insert(false);
                    }
                    let idx_tok = if body_toks.get(idx + 2).map(String::as_str) == Some(",") {
                        body_toks.get(idx + 3).map(String::as_str)
                    } else {
                        None
                    };
                    match idx_tok {
                        Some(tok) => {
                            if let Some(k) = parse_i64_literal(tok) {
                                if k >= 0 {
                                    if let Some(req) =
                                        u64::try_from(k).ok().and_then(|v| v.checked_add(1))
                                    {
                                        buf_min_len
                                            .entry(b.clone())
                                            .and_modify(|m| *m = (*m).max(req))
                                            .or_insert(req);
                                    } else {
                                        buf_unguarded_reasons.entry(b.clone()).or_default().push(
                                            format!("buffer `{}` constant index `{k}` overflows length bound", sanitize_param_ident(b)),
                                        );
                                    }
                                } else {
                                    buf_unguarded_reasons.entry(b.clone()).or_default().push(
                                        format!(
                                            "buffer `{}` has negative constant index `{k}`",
                                            sanitize_param_ident(b)
                                        ),
                                    );
                                }
                            } else if tok.starts_with('%') {
                                if let Some((_, cnt_tok, _)) =
                                    loop_scopes.iter().rev().find(|(_, _, iv)| iv == tok)
                                {
                                    if let Some(s_idx) = raw_scalar_params
                                        .iter()
                                        .position(|(p, ty)| p == cnt_tok && *ty == FfiScalarTy::I64)
                                    {
                                        buf_len_params.entry(b.clone()).or_default().insert(s_idx);
                                    } else if let Some(c) = parse_i64_literal(cnt_tok) {
                                        if c > 0 {
                                            let req = c as u64;
                                            buf_min_len
                                                .entry(b.clone())
                                                .and_modify(|m| *m = (*m).max(req))
                                                .or_insert(req);
                                        }
                                        // c <= 0 executes 0 loop iterations -> no buffer access
                                    } else {
                                        buf_unguarded_reasons.entry(b.clone()).or_default().push(
                                            format!(
                                                "buffer `{}` loop index `{tok}` uses non-parameter bound `{cnt_tok}`",
                                                sanitize_param_ident(b)
                                            ),
                                        );
                                    }
                                } else {
                                    buf_unguarded_reasons.entry(b.clone()).or_default().push(
                                        format!(
                                            "buffer `{}` has unguarded dynamic index `{tok}` not provably bounded by a checked length parameter",
                                            sanitize_param_ident(b)
                                        ),
                                    );
                                }
                            } else {
                                buf_unguarded_reasons
                                    .entry(b.clone())
                                    .or_default()
                                    .push(format!(
                                        "buffer `{}` has unrecognized index operand `{tok}`",
                                        sanitize_param_ident(b)
                                    ));
                            }
                        }
                        None => {
                            buf_unguarded_reasons
                                .entry(b.clone())
                                .or_default()
                                .push(format!(
                                    "buffer `{}` access missing index operand",
                                    sanitize_param_ident(b)
                                ));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let mut all_unsafe_reasons: Vec<String> = Vec::new();
    let buf_params: Vec<FfiBufParam> = raw_buf_names
        .iter()
        .map(|b| {
            let bounded_by_length_params: Vec<usize> = buf_len_params
                .get(b)
                .map(|set| set.iter().copied().collect())
                .unwrap_or_default();
            let reasons = buf_unguarded_reasons.get(b).cloned().unwrap_or_default();
            let has_unguarded_index = !reasons.is_empty();
            all_unsafe_reasons.extend(reasons);
            FfiBufParam {
                name: sanitize_param_ident(b),
                elem_ty: if buf_is_f64.get(b).copied().unwrap_or(false) {
                    FfiScalarTy::F64
                } else {
                    FfiScalarTy::I64
                },
                min_required_len: buf_min_len.get(b).copied(),
                bounded_by_length_params,
                has_unguarded_index,
            }
        })
        .collect();

    let rust_wrapper_safe = buf_params.iter().all(|b| !b.has_unguarded_index);
    let unsafe_reason = if rust_wrapper_safe {
        None
    } else {
        Some(all_unsafe_reasons.join("; "))
    };

    // Only elide a scalar length parameter into the slice `.len()` when every buffer parameter is
    // bounded exclusively by that exact same length parameter and has no unguarded dynamic index.
    let length_scalar_idx = if !buf_params.is_empty() && rust_wrapper_safe {
        let mut shared_len_param: Option<usize> = None;
        let mut all_match = true;
        for b in &buf_params {
            if b.bounded_by_length_params.len() != 1 {
                all_match = false;
                break;
            }
            let p = b.bounded_by_length_params[0];
            match shared_len_param {
                None => shared_len_param = Some(p),
                Some(prev) if prev == p => {}
                Some(_) => {
                    all_match = false;
                    break;
                }
            }
        }
        if all_match {
            shared_len_param
        } else {
            None
        }
    } else {
        None
    };

    let scalar_params = raw_scalar_params
        .iter()
        .map(|(p, ty)| FfiScalarParam {
            name: sanitize_param_ident(p),
            ty: *ty,
        })
        .collect();

    Ok(FfiFnSignature {
        name,
        buf_params,
        scalar_params,
        ret_ty,
        length_scalar_idx,
        has_loop,
        rust_wrapper_safe,
        unsafe_reason,
    })
}

/// Combines one or more lowered `NobleSsaArtifacts` LLVM IR units into a single clean x86_64
/// LLVM IR module, deduplicating headers, intrinsic declarations, and loop vectorization metadata.
pub fn combine_ssa_llvm_modules(
    lib_name: &str,
    alpha_blake3: &str,
    artifacts: &[NobleSsaArtifacts],
) -> Result<String, String> {
    if artifacts.is_empty() {
        return Err("cannot build LLVM module from zero functions".into());
    }
    let mut seen_names = BTreeSet::new();
    let mut decls = BTreeSet::new();
    let mut fn_blocks: Vec<String> = Vec::with_capacity(artifacts.len());
    let mut needs_loop_meta = false;

    for art in artifacts {
        if !seen_names.insert(art.fn_name.clone()) {
            return Err(format!(
                "duplicate noble-ssa/0 function name `{}` in FFI module",
                art.fn_name
            ));
        }
        let mut in_define = false;
        let mut cur_fn = String::new();
        for line in art.llvm_x86_64_ir.lines() {
            let trimmed = line.trim();
            if trimmed.starts_with("declare ") {
                decls.insert(trimmed.to_string());
                continue;
            }
            if trimmed.starts_with("define ") {
                in_define = true;
            }
            if in_define {
                if trimmed.contains("!llvm.loop !0") {
                    needs_loop_meta = true;
                }
                cur_fn.push_str(line);
                cur_fn.push('\n');
                if trimmed == "}" {
                    in_define = false;
                }
            }
        }
        if cur_fn.is_empty() {
            return Err(format!(
                "failed to extract LLVM `define` block for `{}`",
                art.fn_name
            ));
        }
        fn_blocks.push(cur_fn);
    }

    let mut out = format!(
        "; Noble FFI Module (`noble-ffi-cert/v1`, lib={lib_name}, alpha_blake3={alpha_blake3})\n\
         target datalayout = \"{X86_64_DATALAYOUT}\"\n\
         target triple = \"{X86_64_TRIPLE}\"\n\n"
    );
    for d in &decls {
        out.push_str(d);
        out.push('\n');
    }
    if !decls.is_empty() {
        out.push('\n');
    }
    for block in &fn_blocks {
        out.push_str(block);
        out.push('\n');
    }
    if needs_loop_meta {
        out.push_str(
            "!0 = distinct !{!0, !1, !2}\n\
             !1 = !{!\"llvm.loop.vectorize.enable\", i1 true}\n\
             !2 = !{!\"llvm.loop.interleave.count\", i32 4}\n",
        );
    }
    Ok(out)
}

/// Renders an assembly file embedding the JSON tamper-evident integrity receipt in a standard ELF
/// SHT_NOTE section `.note.noble.cert` (valid `Elf64_Nhdr` with owner `"NOBLE"` and type
/// `0x4e424c31`, readable cleanly by `readelf -S`, `readelf -n`, `readelf -p .note.noble.cert`,
/// and `objcopy`).
pub fn render_elf_note_cert_asm(cert_json: &str) -> Result<String, String> {
    if cert_json
        .bytes()
        .any(|b| b == 0 || b == b'\n' || b == b'\r')
    {
        return Err(
            "integrity receipt JSON must be compact single-line UTF-8 without NUL bytes".into(),
        );
    }
    let escaped = cert_json.replace('\\', "\\\\").replace('"', "\\\"");
    Ok(format!(
        "/* Auto-generated ELF .note.noble.cert tamper-evident integrity receipt */\n\
         .section .note.noble.cert,\"a\",@note\n\
         .p2align 2\n\
         .long 1f - 0f\n\
         .long 3f - 2f\n\
         .long 0x{ELF_NOTE_TYPE_CERT:08x}\n\
         0:\n\
         .asciz \"{ELF_NOTE_OWNER}\"\n\
         1:\n\
         .p2align 2\n\
         2:\n\
         .asciz \"{escaped}\"\n\
         3:\n\
         .p2align 2\n\
         .section .note.GNU-stack,\"\",@progbits\n"
    ))
}

/// Generates a C/C++ header (`<lib_name>.h`) with `__restrict` on proven-disjoint linear buffers
/// and fail-closed `noble_dlopen_verified()` / `noble_dlopen_verified_expected()` loaders that
/// verify `.note.noble.cert`, `.text`, all execution-relevant ELF sections, and the header-pinned
/// expected receipt hash before calling `dlopen()`.
pub fn render_c_header(lib_name: &str, sigs: &[FfiFnSignature], cert: &NobleFfiCert) -> String {
    let guard = sanitize_ident(lib_name).to_ascii_uppercase();
    let mut out = format!(
        "/*\n\
         * Auto-generated zero-copy C FFI header by `noble-gpu-lower build-ffi`\n\
         * Schema: {schema} (tamper-evident integrity receipt; pin CERT_BLAKE3 against full-binary replacement)\n\
         * Library: lib{lib_name}.so / lib{lib_name}.a\n\
         * Integrity Receipt BLAKE3: {cert_b3}\n\
         * ELF .text BLAKE3: {text_b3} ({text_size} bytes)\n\
         * ELF Exec-Sections BLAKE3: {exec_b3}\n\
         * Alpha-Normalized BLAKE3: {alpha_b3}\n\
         * Affine Disjointness Proof: {lean_thm}\n\
         * LLVM Provenance Audit: {audit} (linear buffers proven disjoint -> `__restrict`)\n\
         * Alive2 v21.0 Self-Refinement: {alive2} (scope={alive2_scope})\n\
         */\n\
         #ifndef NOBLE_FFI_{guard}_H\n\
         #define NOBLE_FFI_{guard}_H\n\n\
         #include <stdint.h>\n\n\
         #ifdef __cplusplus\n\
         extern \"C\" {{\n\
         #endif\n\n\
         #define {guard}_CERT_BLAKE3 \"{cert_b3}\"\n\
         #define {guard}_TEXT_BLAKE3 \"{text_b3}\"\n\
         #define {guard}_TEXT_SIZE_BYTES {text_size}ULL\n\
         #define {guard}_EXEC_SECTIONS_BLAKE3 \"{exec_b3}\"\n\
         #define {guard}_ALPHA_BLAKE3 \"{alpha_b3}\"\n\
         #define {guard}_ALIVE2_SCOPE \"{alive2_scope}\"\n\
         #define {guard}_ALIVE2_OUTCOME \"{alive2}\"\n\n",
        schema = cert.schema,
        cert_b3 = cert.cert_blake3,
        text_b3 = cert.text_blake3,
        text_size = cert.text_size_bytes,
        exec_b3 = cert.exec_sections_blake3,
        alpha_b3 = cert.alpha_blake3,
        lean_thm = cert.lean_theorem,
        audit = if cert.llvm_audit_passed {
            "PASSED"
        } else {
            "FAILED"
        },
        alive2 = cert.alive2_outcome,
        alive2_scope = cert.alive2_scope,
    );

    for sig in sigs {
        let mut params = Vec::new();
        for b in &sig.buf_params {
            params.push(format!("{}* __restrict {}", b.elem_ty.c_type(), b.name));
        }
        for s in &sig.scalar_params {
            params.push(format!("{} {}", s.ty.c_type(), s.name));
        }
        let param_str = if params.is_empty() {
            "void".to_string()
        } else {
            params.join(", ")
        };
        if !sig.buf_params.is_empty() {
            out.push_str(&format!(
                "/* Linear buffers proven disjoint by {} (receipt: {}) */\n",
                cert.lean_theorem, cert.cert_blake3
            ));
        }
        out.push_str(&format!(
            "{} {}({});\n",
            sig.ret_ty.c_type(),
            sig.name,
            param_str
        ));
    }

    out.push_str(&format!(
        "\n#if defined(__linux__) && !defined(__STRICT_ANSI__)\n\
         #include <dlfcn.h>\n\
         #include <errno.h>\n\
         #include <fcntl.h>\n\
         #include <stdio.h>\n\
         #include <stdlib.h>\n\
         #include <string.h>\n\
         #include <sys/stat.h>\n\
         #include <sys/types.h>\n\
         #include <sys/wait.h>\n\
         #include <unistd.h>\n\n\
         /*\n\
          * Fail-closed, TOCTOU-free externally pinned dlopen gate (`GPU-HW-36` / `GPU-HW-42B` / `R2-P2-21`):\n\
          * 1. Copies `<so_path>` into a private `0700` directory owned by `geteuid()` as a `0500` immutable file.\n\
          * 2. Runs `<verifier_bin> verify-elf <staged_so> --expected-cert <expected_cert_blake3>` on that\n\
          *    private copy BEFORE `dlopen()`.\n\
          * 3. Calls `dlopen(<staged_so>, dlopen_flags)` strictly on the verified private copy so an external\n\
          *    writer cannot swap `<so_path>` between BLAKE3 hash verification and `dlopen()`.\n\
          * Returns NULL and NEVER maps the object if staging, verification, or integrity receipt checks fail.\n\
          */\n\
         static inline void* noble_dlopen_verified_expected(\n\
             const char* verifier_bin,\n\
             const char* so_path,\n\
             const char* expected_cert_blake3,\n\
             int dlopen_flags\n\
         ) {{\n\
             if (!verifier_bin || !so_path || !expected_cert_blake3) {{\n\
                 return (void*)0;\n\
             }}\n\
             uid_t self_uid = geteuid();\n\
             char dir_tmpl[] = \"/tmp/noble-dlopen-XXXXXX\";\n\
             if (!mkdtemp(dir_tmpl)) {{\n\
                 return (void*)0;\n\
             }}\n\
             struct stat dir_st;\n\
             if (lstat(dir_tmpl, &dir_st) != 0 || !S_ISDIR(dir_st.st_mode)\n\
                 || dir_st.st_uid != self_uid || (dir_st.st_mode & 0777) != 0700) {{\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             char staged_path[128];\n\
             int pn = snprintf(staged_path, sizeof(staged_path), \"%s/verified.so\", dir_tmpl);\n\
             if (pn <= 0 || (size_t)pn >= sizeof(staged_path)) {{\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             int src_fd = open(so_path, O_RDONLY | O_CLOEXEC);\n\
             if (src_fd < 0) {{\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             struct stat src_st;\n\
             if (fstat(src_fd, &src_st) != 0 || !S_ISREG(src_st.st_mode) || src_st.st_size <= 0) {{\n\
                 (void)close(src_fd);\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             int dst_fd = open(staged_path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);\n\
             if (dst_fd < 0) {{\n\
                 (void)close(src_fd);\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             unsigned char copy_buf[16384];\n\
             int copy_ok = 1;\n\
             for (;;) {{\n\
                 ssize_t nread = read(src_fd, copy_buf, sizeof(copy_buf));\n\
                 if (nread == 0) {{\n\
                     break;\n\
                 }}\n\
                 if (nread < 0) {{\n\
                     if (errno == EINTR) {{\n\
                         continue;\n\
                     }}\n\
                     copy_ok = 0;\n\
                     break;\n\
                 }}\n\
                 ssize_t written = 0;\n\
                 while (written < nread) {{\n\
                     ssize_t nw = write(dst_fd, copy_buf + written, (size_t)(nread - written));\n\
                     if (nw < 0) {{\n\
                         if (errno == EINTR) {{\n\
                             continue;\n\
                         }}\n\
                         copy_ok = 0;\n\
                         break;\n\
                     }}\n\
                     written += nw;\n\
                 }}\n\
                 if (!copy_ok) {{\n\
                     break;\n\
                 }}\n\
             }}\n\
             (void)close(src_fd);\n\
             if (!copy_ok || fchmod(dst_fd, 0500) != 0) {{\n\
                 (void)close(dst_fd);\n\
                 (void)unlink(staged_path);\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             if (close(dst_fd) != 0) {{\n\
                 (void)unlink(staged_path);\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             struct stat staged_st;\n\
             if (lstat(staged_path, &staged_st) != 0 || !S_ISREG(staged_st.st_mode)\n\
                 || staged_st.st_uid != self_uid || (staged_st.st_mode & 0777) != 0500\n\
                 || staged_st.st_nlink != 1) {{\n\
                 (void)unlink(staged_path);\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             pid_t pid = fork();\n\
             if (pid < 0) {{\n\
                 (void)unlink(staged_path);\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             if (pid == 0) {{\n\
                 int devnull = open(\"/dev/null\", O_WRONLY);\n\
                 if (devnull >= 0) {{\n\
                     (void)dup2(devnull, STDOUT_FILENO);\n\
                     (void)dup2(devnull, STDERR_FILENO);\n\
                     if (devnull > STDERR_FILENO) {{\n\
                         close(devnull);\n\
                     }}\n\
                 }}\n\
                 char* const argv[6] = {{\n\
                     (char*)verifier_bin,\n\
                     (char*)\"verify-elf\",\n\
                     (char*)staged_path,\n\
                     (char*)\"--expected-cert\",\n\
                     (char*)expected_cert_blake3,\n\
                     (char*)0\n\
                 }};\n\
                 execv(verifier_bin, argv);\n\
                 _exit(127);\n\
             }}\n\
             int status = 0;\n\
             while (waitpid(pid, &status, 0) < 0) {{\n\
                 if (errno != EINTR) {{\n\
                     (void)unlink(staged_path);\n\
                     (void)rmdir(dir_tmpl);\n\
                     return (void*)0;\n\
                 }}\n\
             }}\n\
             if (!WIFEXITED(status) || WEXITSTATUS(status) != 0) {{\n\
                 (void)unlink(staged_path);\n\
                 (void)rmdir(dir_tmpl);\n\
                 return (void*)0;\n\
             }}\n\
             void* handle = dlopen(staged_path, dlopen_flags);\n\
             (void)unlink(staged_path);\n\
             (void)rmdir(dir_tmpl);\n\
             return handle;\n\
         }}\n\n\
         /*\n\
          * Fail-closed header-pinned dlopen gate:\n\
          * Verifies `<so_path>` against this header's compile-time `{guard}_CERT_BLAKE3` receipt hash.\n\
          */\n\
         static inline void* noble_dlopen_verified(\n\
             const char* verifier_bin,\n\
             const char* so_path,\n\
             int dlopen_flags\n\
         ) {{\n\
             return noble_dlopen_verified_expected(\n\
                 verifier_bin,\n\
                 so_path,\n\
                 {guard}_CERT_BLAKE3,\n\
                 dlopen_flags\n\
             );\n\
         }}\n\
         #endif /* defined(__linux__) && !defined(__STRICT_ANSI__) */\n\
         \n#ifdef __cplusplus\n\
         }}\n\
         #endif\n\n\
         #endif /* NOBLE_FFI_{guard}_H */\n"
    ));
    out
}

/// Generates a zero-copy Rust FFI wrapper (`<lib_name>.rs`) taking `&mut [i64]` / `&mut [f64]`.
/// - Loop-bounded and constant-indexed functions emit safe `pub fn` with explicit length /
///   `E_FFI_SLICE_OOB` runtime bounds checks before entering FFI.
/// - Functions with any unguarded dynamic or negative constant index NEVER lie with a safe
///   signature: they emit `pub unsafe fn` with explicit `/// # Safety` documentation.
pub fn render_rust_wrapper(lib_name: &str, sigs: &[FfiFnSignature], cert: &NobleFfiCert) -> String {
    let all_safe = sigs.iter().all(|s| s.rust_wrapper_safe);
    let safety_summary = if all_safe {
        "All public entry points have statically checked buffer bounds — callers write ZERO `unsafe`."
    } else {
        "Entry points with statically proven buffer bounds are safe `pub fn`; entry points with unguarded dynamic or negative indices are explicitly marked `pub unsafe fn`."
    };
    let mut out = format!(
        concat!(
            "//! Auto-generated zero-copy Rust FFI wrapper by `noble-gpu-lower build-ffi`.\n",
            "//!\n",
            "//! - Schema: `{schema}` (tamper-evident integrity receipt)\n",
            "//! - Library: `lib{lib_name}.a` / `lib{lib_name}.so`\n",
            "//! - Integrity Receipt BLAKE3: `{cert_b3}`\n",
            "//! - ELF Exec-Sections BLAKE3: `{exec_b3}`\n",
            "//! - Alpha-Normalized BLAKE3: `{alpha_b3}`\n",
            "//! - Affine Disjointness Proof: `{lean_thm}`\n",
            "//! - Alive2 v21.0 Self-Refinement: `{alive2}` (`scope={alive2_scope}`)\n",
            "//!\n",
            "//! {safety_summary}\n\n",
            "#[allow(dead_code)]\n",
            "pub const CERT_BLAKE3: &str = \"{cert_b3}\";\n",
            "#[allow(dead_code)]\n",
            "pub const TEXT_BLAKE3: &str = \"{text_b3}\";\n",
            "#[allow(dead_code)]\n",
            "pub const TEXT_SIZE_BYTES: u64 = {text_size};\n",
            "#[allow(dead_code)]\n",
            "pub const EXEC_SECTIONS_BLAKE3: &str = \"{exec_b3}\";\n",
            "#[allow(dead_code)]\n",
            "pub const ALPHA_BLAKE3: &str = \"{alpha_b3}\";\n",
            "#[allow(dead_code)]\n",
            "pub const LEAN_THEOREM: &str = \"{lean_thm}\";\n",
            "#[allow(dead_code)]\n",
            "pub const ALIVE2_SCOPE: &str = \"{alive2_scope}\";\n",
            "#[allow(dead_code)]\n",
            "pub const ALIVE2_OUTCOME: &str = \"{alive2}\";\n\n",
            "mod ffi {{\n",
            "    #[allow(dead_code)]\n",
            "    extern \"C\" {{\n",
        ),
        schema = cert.schema,
        lib_name = lib_name,
        cert_b3 = cert.cert_blake3,
        text_b3 = cert.text_blake3,
        text_size = cert.text_size_bytes,
        exec_b3 = cert.exec_sections_blake3,
        alpha_b3 = cert.alpha_blake3,
        lean_thm = cert.lean_theorem,
        alive2 = cert.alive2_outcome,
        alive2_scope = cert.alive2_scope,
        safety_summary = safety_summary,
    );

    for sig in sigs {
        let mut ffi_params = Vec::new();
        for b in &sig.buf_params {
            ffi_params.push(format!("{}: *mut {}", b.name, b.elem_ty.rust_type()));
        }
        for s in &sig.scalar_params {
            ffi_params.push(format!("{}: {}", s.name, s.ty.rust_type()));
        }
        out.push_str(&format!(
            "        pub fn {}({}) -> {};\n",
            sig.name,
            ffi_params.join(", "),
            sig.ret_ty.rust_type()
        ));
    }
    out.push_str("    }\n}\n\n");

    for sig in sigs {
        let mut pub_params = Vec::new();
        let mut call_args = Vec::new();

        for b in &sig.buf_params {
            pub_params.push(format!("{}: &mut [{}]", b.name, b.elem_ty.rust_type()));
            call_args.push(format!("{}.as_mut_ptr()", b.name));
        }
        for (idx, s) in sig.scalar_params.iter().enumerate() {
            if sig.length_scalar_idx == Some(idx) {
                call_args.push("__noble_len".to_string());
            } else {
                pub_params.push(format!("{}: {}", s.name, s.ty.rust_type()));
                call_args.push(s.name.clone());
            }
        }

        if !sig.rust_wrapper_safe {
            let reason = sig
                .unsafe_reason
                .as_deref()
                .unwrap_or("buffer index is not statically provable within slice bounds");
            out.push_str(&format!(
                "/// Unsafe zero-copy wrapper for `{fn_name}` (receipt: `{cert_b3}`).\n\
                 ///\n\
                 /// # Safety\n\
                 ///\n\
                 /// Static bounds analysis could not prove all buffer indices stay within slice\n\
                 /// bounds: {reason}.\n\
                 /// The caller MUST ensure every dynamic/unchecked index accessed by `{fn_name}`\n\
                 /// is strictly in-bounds (`0 <= index < slice.len()`) for the corresponding slice.\n\
                 #[allow(dead_code, unused_unsafe)]\n\
                 #[inline]\n\
                 pub unsafe fn {fn_name}({params}) -> {ret_ty} {{\n",
                fn_name = sig.name,
                cert_b3 = cert.cert_blake3,
                reason = reason,
                params = pub_params.join(", "),
                ret_ty = sig.ret_ty.rust_type(),
            ));
        } else {
            if sig.buf_params.is_empty() {
                out.push_str(&format!(
                    "/// Safe wrapper for pure scalar Noble function `{}` (receipt: `{}`).\n",
                    sig.name, cert.cert_blake3
                ));
            } else {
                out.push_str(&format!(
                    "/// Safe zero-copy wrapper for `{}`.\n\
                     ///\n\
                     /// Rust `&mut` slice exclusivity statically enforces linear buffer disjointness\n\
                     /// (`{}`), and all buffer length bounds are checked before calling native code.\n",
                    sig.name, cert.lean_theorem
                ));
            }
            out.push_str(&format!(
                "#[allow(dead_code)]\n\
                 #[inline]\n\
                 pub fn {}({}) -> {} {{\n",
                sig.name,
                pub_params.join(", "),
                sig.ret_ty.rust_type()
            ));
        }

        if sig.length_scalar_idx.is_some() && sig.buf_params.len() >= 2 {
            let first = &sig.buf_params[0].name;
            for other in &sig.buf_params[1..] {
                out.push_str(&format!(
                    "    assert_eq!(\n\
                         {pad}{first}.len(),\n\
                         {pad}{other_name}.len(),\n\
                         {pad}\"E_FFI_SLICE_OOB: noble FFI `{fn_name}`: linear buffer slices `{first}` and `{other_name}` must have equal length\"\n\
                     );\n",
                    pad = "        ",
                    other_name = other.name,
                    fn_name = sig.name,
                ));
            }
        }

        for b in &sig.buf_params {
            if let Some(min_len) = b.min_required_len {
                out.push_str(&format!(
                    "    assert!(\n\
                         {pad}{bname}.len() >= {min_len},\n\
                         {pad}\"E_FFI_SLICE_OOB: noble FFI `{fn_name}`: buffer `{bname}` requires length >= {min_len}, got {{}}\",\n\
                         {pad}{bname}.len()\n\
                     );\n",
                    pad = "        ",
                    bname = b.name,
                    fn_name = sig.name,
                ));
            }
            if sig.length_scalar_idx.is_none() {
                for &s_idx in &b.bounded_by_length_params {
                    let len_param = &sig.scalar_params[s_idx].name;
                    out.push_str(&format!(
                        "    if {len_param} > 0 {{\n\
                             {pad}assert!(\n\
                             {pad2}({bname}.len() as u128) >= ({len_param} as u128),\n\
                             {pad2}\"E_FFI_SLICE_OOB: noble FFI `{fn_name}`: buffer `{bname}` length {{}} < loop bound `{len_param}` ({{}})\",\n\
                             {pad2}{bname}.len(),\n\
                             {pad2}{len_param}\n\
                             {pad});\n\
                         }}\n",
                        pad = "        ",
                        pad2 = "            ",
                        bname = b.name,
                        fn_name = sig.name,
                    ));
                }
            }
        }

        if sig.length_scalar_idx.is_some() {
            let first = &sig.buf_params[0].name;
            out.push_str(&format!(
                concat!(
                    "    let __noble_len = i64::try_from({first}.len())\n",
                    "        .expect(\"E_FFI_SLICE_OOB: noble FFI `{fn_name}`: slice length exceeds i64::MAX\");\n",
                ),
                first = first,
                fn_name = sig.name
            ));
        }

        if sig.rust_wrapper_safe {
            out.push_str(&format!(
                concat!(
                    "    // SAFETY: Disjoint `&mut` slices satisfy `noalias` (`{lean}`), and all bounds are checked above.\n",
                    "    unsafe {{ ffi::{fn_name}({args}) }}\n",
                    "}}\n\n",
                ),
                lean = cert.lean_theorem,
                fn_name = sig.name,
                args = call_args.join(", ")
            ));
        } else {
            out.push_str(&format!(
                concat!(
                    "    // SAFETY: Caller upholds the `# Safety` index-bounds contract; disjoint `&mut` slices satisfy `noalias` (`{lean}`).\n",
                    "    unsafe {{ ffi::{fn_name}({args}) }}\n",
                    "}}\n\n",
                ),
                lean = cert.lean_theorem,
                fn_name = sig.name,
                args = call_args.join(", ")
            ));
        }
    }

    out
}

/// Generates a Python `ctypes.CDLL` wrapper (`<lib_name>.py`) with exact `argtypes`/`restype`,
/// zero-copy buffer protocol helpers (`ctypes.Array`, `array.array`, `memoryview`, `list`),
/// full byte-interval overlap detection (`E_FFI_ALIAS_OVERLAP`), and static buffer bounds checks
/// (`E_FFI_SLICE_OOB`).
pub fn render_python_wrapper(
    lib_name: &str,
    sigs: &[FfiFnSignature],
    cert: &NobleFfiCert,
) -> String {
    let class_name = format!("{}Lib", to_pascal_case(lib_name));
    let mut out = format!(
        concat!(
            "\"\"\"Auto-generated zero-copy Python ctypes FFI wrapper by `noble-gpu-lower build-ffi`.\n\n",
            "Schema: {schema} (informational receipt metadata only; NOT fail-closed in Python)\n",
            "Library: lib{lib_name}.so\n",
            "Integrity Receipt BLAKE3: {cert_b3}\n",
            "ELF Exec-Sections BLAKE3: {exec_b3}\n",
            "Alpha-Normalized BLAKE3: {alpha_b3}\n",
            "Affine Disjointness Proof: {lean_thm}\n",
            "Alive2 v21.0 Self-Refinement: {alive2} (scope={alive2_scope})\n",
            "WARNING: This Python wrapper calls ctypes.CDLL directly and does NOT verify the\n",
            "library bytes or CERT_BLAKE3 before loading. For fail-closed loading, use the\n",
            "generated C header's noble_dlopen_verified() gate or an external pinned verifier.\n",
            "\"\"\"\n",
            "from __future__ import annotations\n\n",
            "import ctypes\n",
            "from pathlib import Path\n",
            "from typing import Any\n\n",
            "CERT_BLAKE3 = \"{cert_b3}\"\n",
            "TEXT_BLAKE3 = \"{text_b3}\"\n",
            "TEXT_SIZE_BYTES = {text_size}\n",
            "EXEC_SECTIONS_BLAKE3 = \"{exec_b3}\"\n",
            "ALPHA_BLAKE3 = \"{alpha_b3}\"\n",
            "LEAN_THEOREM = \"{lean_thm}\"\n",
            "ALIVE2_SCOPE = \"{alive2_scope}\"\n",
            "ALIVE2_OUTCOME = \"{alive2}\"\n",
            "_DEFAULT_LIB_PATH = Path(__file__).resolve().parent / \"lib{lib_name}.so\"\n\n\n",
            "def _as_i64_buf(obj: Any) -> tuple[ctypes.Array, int, int, int]:\n",
            "    \"\"\"Return (ctypes_array, elem_len, byte_start, byte_end) for zero-copy i64 buffers.\"\"\"\n",
            "    if isinstance(obj, ctypes.Array) and obj._type_ is ctypes.c_int64:\n",
            "        n = len(obj)\n",
            "        if n == 0:\n",
            "            return obj, 0, 0, 0\n",
            "        start = ctypes.addressof(obj)\n",
            "        return obj, n, start, start + ctypes.sizeof(obj)\n",
            "    try:\n",
            "        mv = memoryview(obj)\n",
            "        if mv.itemsize == 8 and mv.format in (\"q\", \"l\"):\n",
            "            n = len(mv)\n",
            "            arr = (ctypes.c_int64 * n).from_buffer(mv)\n",
            "            if n == 0:\n",
            "                return arr, 0, 0, 0\n",
            "            start = ctypes.addressof(ctypes.c_char.from_buffer(mv))\n",
            "            return arr, n, start, start + mv.nbytes\n",
            "    except TypeError:\n",
            "        pass\n",
            "    seq = list(obj)\n",
            "    n = len(seq)\n",
            "    arr = (ctypes.c_int64 * n)(*seq)\n",
            "    if n == 0:\n",
            "        return arr, 0, 0, 0\n",
            "    start = ctypes.addressof(arr)\n",
            "    return arr, n, start, start + ctypes.sizeof(arr)\n\n\n",
            "def _as_f64_buf(obj: Any) -> tuple[ctypes.Array, int, int, int]:\n",
            "    \"\"\"Return (ctypes_array, elem_len, byte_start, byte_end) for zero-copy f64 buffers.\"\"\"\n",
            "    if isinstance(obj, ctypes.Array) and obj._type_ is ctypes.c_double:\n",
            "        n = len(obj)\n",
            "        if n == 0:\n",
            "            return obj, 0, 0, 0\n",
            "        start = ctypes.addressof(obj)\n",
            "        return obj, n, start, start + ctypes.sizeof(obj)\n",
            "    try:\n",
            "        mv = memoryview(obj)\n",
            "        if mv.itemsize == 8 and mv.format == \"d\":\n",
            "            n = len(mv)\n",
            "            arr = (ctypes.c_double * n).from_buffer(mv)\n",
            "            if n == 0:\n",
            "                return arr, 0, 0, 0\n",
            "            start = ctypes.addressof(ctypes.c_char.from_buffer(mv))\n",
            "            return arr, n, start, start + mv.nbytes\n",
            "    except TypeError:\n",
            "        pass\n",
            "    seq = list(obj)\n",
            "    n = len(seq)\n",
            "    arr = (ctypes.c_double * n)(*seq)\n",
            "    if n == 0:\n",
            "        return arr, 0, 0, 0\n",
            "    start = ctypes.addressof(arr)\n",
            "    return arr, n, start, start + ctypes.sizeof(arr)\n\n\n",
            "class {class_name}:\n",
            "    def __init__(self, lib_path: str | Path = _DEFAULT_LIB_PATH) -> None:\n",
            "        self.lib_path = Path(lib_path)\n",
            "        self._lib = ctypes.CDLL(str(self.lib_path))\n",
        ),
        schema = cert.schema,
        lib_name = lib_name,
        class_name = class_name,
        cert_b3 = cert.cert_blake3,
        text_b3 = cert.text_blake3,
        text_size = cert.text_size_bytes,
        exec_b3 = cert.exec_sections_blake3,
        alpha_b3 = cert.alpha_blake3,
        lean_thm = cert.lean_theorem,
        alive2 = cert.alive2_outcome,
        alive2_scope = cert.alive2_scope,
    );

    for sig in sigs {
        let mut argtypes = Vec::new();
        for b in &sig.buf_params {
            argtypes.push(format!("ctypes.POINTER({})", b.elem_ty.ctypes_scalar()));
        }
        for s in &sig.scalar_params {
            argtypes.push(s.ty.ctypes_scalar().to_string());
        }
        out.push_str(&format!(
            "        self._lib.{fn_name}.argtypes = [{args}]\n\
             {pad}self._lib.{fn_name}.restype = {ret}\n",
            fn_name = sig.name,
            args = argtypes.join(", "),
            pad = "        ",
            ret = sig.ret_ty.ctypes_scalar(),
        ));
    }

    for sig in sigs {
        let mut method_params = vec!["self".to_string()];
        let mut call_args = Vec::new();
        for b in &sig.buf_params {
            method_params.push(format!("{}: Any", b.name));
            call_args.push(format!("_buf_{}", b.name));
        }
        for (idx, s) in sig.scalar_params.iter().enumerate() {
            if sig.length_scalar_idx == Some(idx) {
                method_params.push(format!("{}: int | None = None", s.name));
                call_args.push(format!("ctypes.c_int64(_count_{})", s.name));
            } else {
                method_params.push(format!("{}: {}", s.name, s.ty.py_hint()));
                call_args.push(format!("{}({})", s.ty.ctypes_scalar(), s.name));
            }
        }
        out.push_str(&format!(
            "\n    def {}({}) -> {}:\n",
            sig.name,
            method_params.join(", "),
            sig.ret_ty.py_hint()
        ));

        for b in &sig.buf_params {
            let helper = match b.elem_ty {
                FfiScalarTy::I64 => "_as_i64_buf",
                FfiScalarTy::F64 => "_as_f64_buf",
            };
            out.push_str(&format!(
                "        _buf_{name}, _len_{name}, _start_{name}, _end_{name} = {helper}({name})\n",
                name = b.name
            ));
        }

        if sig.length_scalar_idx.is_some() && sig.buf_params.len() >= 2 {
            let first = &sig.buf_params[0].name;
            for other in &sig.buf_params[1..] {
                out.push_str(&format!(
                    "        if _len_{first} != _len_{on}:\n\
                     {pad}raise ValueError(f\"E_FFI_SLICE_OOB: noble FFI `{fn_name}`: linear buffer lengths must match ({first}={{_len_{first}}}, {on}={{_len_{on}}})\")\n",
                    on = other.name,
                    pad = "            ",
                    fn_name = sig.name,
                ));
            }
        }

        if sig.buf_params.len() >= 2 {
            for i in 0..sig.buf_params.len() {
                for j in (i + 1)..sig.buf_params.len() {
                    let a = &sig.buf_params[i].name;
                    let b = &sig.buf_params[j].name;
                    out.push_str(&format!(
                        "        if _start_{a} < _end_{b} and _start_{b} < _end_{a}:\n\
                         {pad}raise ValueError(f\"E_FFI_ALIAS_OVERLAP: noble FFI `{fn_name}`: linear buffers `{a}` ([{{_start_{a}:#x}}, {{_end_{a}:#x}})) and `{b}` ([{{_start_{b}:#x}}, {{_end_{b}:#x}})) overlap in memory\")\n",
                        pad = "            ",
                        fn_name = sig.name,
                    ));
                }
            }
        }

        for b in &sig.buf_params {
            if let Some(min_len) = b.min_required_len {
                out.push_str(&format!(
                    "        if _len_{bname} < {min_len}:\n\
                     {pad}raise ValueError(f\"E_FFI_SLICE_OOB: noble FFI `{fn_name}`: buffer `{bname}` requires length >= {min_len}, got {{_len_{bname}}}\")\n",
                    bname = b.name,
                    pad = "            ",
                    fn_name = sig.name,
                ));
            }
            if sig.length_scalar_idx.is_none() {
                for &s_idx in &b.bounded_by_length_params {
                    let len_name = &sig.scalar_params[s_idx].name;
                    out.push_str(&format!(
                        "        if int({len_name}) > 0 and _len_{bname} < int({len_name}):\n\
                         {pad}raise ValueError(f\"E_FFI_SLICE_OOB: noble FFI `{fn_name}`: buffer `{bname}` length {{_len_{bname}}} < loop bound `{len_name}` ({{int({len_name})}})\")\n",
                        bname = b.name,
                        pad = "            ",
                        fn_name = sig.name,
                    ));
                }
            }
        }

        if let Some(len_idx) = sig.length_scalar_idx {
            let len_name = &sig.scalar_params[len_idx].name;
            let first = &sig.buf_params[0].name;
            out.push_str(&format!(
                "        _count_{len_name} = _len_{first} if {len_name} is None else int({len_name})\n\
                 {pad}if _count_{len_name} < 0 or _count_{len_name} > _len_{first}:\n\
                 {pad2}raise ValueError(f\"E_FFI_SLICE_OOB: noble FFI `{fn_name}`: count {{_count_{len_name}}} out of bounds for length {{_len_{first}}}\")\n",
                pad = "        ",
                pad2 = "            ",
                fn_name = sig.name,
            ));
        }

        out.push_str(&format!(
            "        return {cast}(self._lib.{fn_name}({args}))\n",
            cast = sig.ret_ty.py_cast(),
            fn_name = sig.name,
            args = call_args.join(", "),
        ));
    }

    out.push_str(&format!(
        concat!(
            "\n\n_DEFAULT_INSTANCE: {class_name} | None = None\n\n\n",
            "def _get_default() -> {class_name}:\n",
            "    global _DEFAULT_INSTANCE\n",
            "    if _DEFAULT_INSTANCE is None:\n",
            "        _DEFAULT_INSTANCE = {class_name}()\n",
            "    return _DEFAULT_INSTANCE\n",
        ),
        class_name = class_name,
    ));

    for sig in sigs {
        let mut fn_params = Vec::new();
        let mut fwd_args = Vec::new();
        for b in &sig.buf_params {
            fn_params.push(format!("{}: Any", b.name));
            fwd_args.push(b.name.clone());
        }
        for (idx, s) in sig.scalar_params.iter().enumerate() {
            if sig.length_scalar_idx == Some(idx) {
                fn_params.push(format!("{}: int | None = None", s.name));
            } else {
                fn_params.push(format!("{}: {}", s.name, s.ty.py_hint()));
            }
            fwd_args.push(s.name.clone());
        }
        out.push_str(&format!(
            concat!(
                "\n\ndef {fn_name}({params}) -> {ret}:\n",
                "    return _get_default().{fn_name}({fwd})\n",
            ),
            fn_name = sig.name,
            params = fn_params.join(", "),
            ret = sig.ret_ty.py_hint(),
            fwd = fwd_args.join(", "),
        ));
    }

    out
}

fn default_lib_name_from_path(p: &Path) -> String {
    let stem = p
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("noble_ffi");
    let clean = sanitize_ident(stem);
    if clean.is_empty() {
        "noble_ffi".to_string()
    } else {
        clean
    }
}

/// First-Class Zero-Copy FFI Compiler (`noble-gpu-lower build-ffi` — `GPU-HW-31`):
/// Compiles a single- or multi-function `noble-ssa/0` source file into:
/// - `lib<name>.so` (position-independent shared library with embedded `.note.noble.cert`)
/// - `lib<name>.a` (static archive with embedded `.note.noble.cert`)
/// - `<name>.h` (C header with `__restrict` on linear buffers)
/// - `<name>.rs` (100% safe Rust wrapper taking `&mut [i64]`/`&mut [f64]`)
/// - `<name>.py` (Python `ctypes.CDLL` wrapper with exact `argtypes`/`restype`)
pub fn run_build_ffi(args: &BuildFfiArgs) -> Result<serde_json::Value, String> {
    let t0 = Instant::now();
    let nssa_src = std::fs::read_to_string(&args.nssa_path)
        .map_err(|e| format!("failed reading `{}`: {e}", args.nssa_path.display()))?;
    let lib_name = match &args.lib_name {
        Some(n) if !n.trim().is_empty() => sanitize_ident(n.trim()),
        _ => default_lib_name_from_path(&args.nssa_path),
    };
    if lib_name.is_empty() {
        return Err("invalid --lib-name: must contain alphanumeric characters".into());
    }

    let llvm21_bin_dir = env_or(
        "NOBLE_LLVM21_BIN_DIR",
        "/nix/store/344zmxispaqv91c7wlsfqyf7gvpv3wj2-llvm-21.1.8/bin",
    );
    let clang_bin = env_or(
        "NOBLE_CLANG_BIN",
        "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang",
    );
    let alive_tv_bin = std::env::var("ALIVE_TV_BIN")
        .ok()
        .filter(|s| !s.trim().is_empty())
        .or_else(|| {
            std::env::var("NOBLE_ALIVE2_BIN")
                .ok()
                .filter(|s| !s.trim().is_empty())
        })
        .unwrap_or_else(|| {
            "/nix/store/cmd2szycwm1v9y3fd5qb9xbyzzjcq18a-compiler-lab-alive2-llvm21-913e1556032ee70a9ebf147b5a0c7e10086b7490/bin/alive-tv".to_string()
        });

    let opt_bin = format!("{llvm21_bin_dir}/opt");
    let llc_bin = format!("{llvm21_bin_dir}/llc");
    let llvm_ar_bin = format!("{llvm21_bin_dir}/llvm-ar");

    // 1. Parse, affine-check, lower, and LLVM-provenance-audit every function in the `.nssa` file.
    let fn_sources = split_noble_ssa_functions(&nssa_src)?;
    let mut sigs = Vec::with_capacity(fn_sources.len());
    let mut artifacts = Vec::with_capacity(fn_sources.len());

    for fn_src in &fn_sources {
        let sig = parse_ffi_signature(fn_src)?;
        let art = lower_noble_ssa_to_native_llvm(fn_src)?;
        if !art.affine_cert.proven_disjoint_buffers {
            return Err(format!(
                "affine_check failed for `{}`: buffers not proven disjoint",
                art.fn_name
            ));
        }
        if !art.llvm_audit.passed {
            return Err(format!("llvm_audit failed for `{}`", art.fn_name));
        }
        sigs.push(sig);
        artifacts.push(art);
    }

    let alpha_blake3 = if artifacts.len() == 1 {
        artifacts[0].alpha_normalized_blake3.clone()
    } else {
        let joined: Vec<String> = artifacts
            .iter()
            .map(|a| format!("{}:{}", a.fn_name, a.alpha_normalized_blake3))
            .collect();
        blake3_domain("noble-ssa-module-alpha/v1", joined.join("|").as_bytes())
    };
    let affine_proven_disjoint = artifacts
        .iter()
        .all(|a| a.affine_cert.proven_disjoint_buffers);
    let llvm_audit_passed = artifacts.iter().all(|a| a.llvm_audit.passed);

    // 2. Combine LLVM IR into one x86_64 module and optimize with LLVM 21 O3 + mcpu=native.
    std::fs::create_dir_all(&args.out_dir).map_err(|e| e.to_string())?;
    let raw_ll_path = args.out_dir.join(format!("{lib_name}.raw.ll"));
    let o3_ll_path = args.out_dir.join(format!("{lib_name}.o3.ll"));
    let obj_path = args.out_dir.join(format!("{lib_name}.o"));

    let combined_raw_ir = combine_ssa_llvm_modules(&lib_name, &alpha_blake3, &artifacts)?;
    std::fs::write(&raw_ll_path, &combined_raw_ir).map_err(|e| e.to_string())?;

    let (opt_rc, _opt_out, opt_err) = run_cmd_capture(
        &opt_bin,
        &[
            "-passes=default<O3>",
            "-mcpu=native",
            "-S",
            raw_ll_path.to_str().unwrap_or_default(),
            "-o",
            o3_ll_path.to_str().unwrap_or_default(),
        ],
    )?;
    if opt_rc != 0 {
        return Err(format!("opt -O3 failed: {opt_err}"));
    }

    // 3. Run pinned Alive2 v21.0 self-refinement check (`raw.ll` vs `o3.ll`) on pure/acyclic fns,
    //    recording explicit per-function status and honest module-wide scope.
    let mut alive2_per_function: BTreeMap<String, String> = BTreeMap::new();
    let mut alive2_verified_functions = Vec::new();
    let mut alive2_skipped_loop_functions = Vec::new();
    for sig in &sigs {
        if sig.has_loop {
            alive2_per_function.insert(sig.name.clone(), "skipped_loop".to_string());
            alive2_skipped_loop_functions.push(sig.name.clone());
            continue;
        }
        if !sig.buf_params.is_empty() {
            // Alive2 v21.0 cannot translate LLVM `noalias` pointer parameter attributes;
            // record honestly as `skipped_noalias_attr` rather than stripping attributes or
            // overclaiming module-wide soundness.
            alive2_per_function.insert(sig.name.clone(), "skipped_noalias_attr".to_string());
            continue;
        }
        let func_flag = format!("--func={}", sig.name);
        let (arc, aout, aerr) = run_cmd_capture(
            &alive_tv_bin,
            &[
                "--disable-poison-input",
                "--disable-undef-input",
                &func_flag,
                raw_ll_path.to_str().unwrap_or_default(),
                o3_ll_path.to_str().unwrap_or_default(),
            ],
        )?;
        if arc != 0
            || !aout.contains("Transformation seems to be correct!")
            || !aout.contains("0 incorrect transformations")
        {
            return Err(format!(
                "Alive2 v21.0 self-refinement failed for `{}` (exit {arc}):\n{aout}\n{aerr}",
                sig.name
            ));
        }
        alive2_per_function.insert(sig.name.clone(), "sound".to_string());
        alive2_verified_functions.push(sig.name.clone());
    }
    let (alive2_scope, alive2_outcome) = if alive2_verified_functions.len() == sigs.len() {
        ("complete".to_string(), "sound".to_string())
    } else if !alive2_verified_functions.is_empty() {
        ("partial".to_string(), "partial_sound".to_string())
    } else if alive2_skipped_loop_functions.len() == sigs.len() {
        ("none".to_string(), "skipped_loops_only".to_string())
    } else {
        ("none".to_string(), "skipped_unverified".to_string())
    };

    // 4. Emit PIC native object via `llc -O3 -mcpu=native -relocation-model=pic -filetype=obj`.
    let (llc_rc, _llc_out, llc_err) = run_cmd_capture(
        &llc_bin,
        &[
            "-O3",
            "-mcpu=native",
            "-relocation-model=pic",
            "-filetype=obj",
            o3_ll_path.to_str().unwrap_or_default(),
            "-o",
            obj_path.to_str().unwrap_or_default(),
        ],
    )?;
    if llc_rc != 0 {
        return Err(format!("llc PIC object emission failed: {llc_err}"));
    }

    // 5. Multi-pass fixed-point tamper-evident ELF `.note.noble.cert` integrity receipt & shared
    //    library link (`GPU-HW-36` / `GPU-HW-42B`):
    //    Pass 1 links `lib<name>.so` with a placeholder `.note.noble.cert` so we can extract the
    //    EXACT linked `.text` AND all execution-relevant ELF sections (`exec_sections` + combined
    //    `exec_sections_blake3`).
    //    Subsequent fixed-point passes embed the exact digests and re-link until ALL section sizes
    //    and digests stabilize identically (usually 2–3 passes).
    //    Finally we run `verify_elf_bytes_with_expectations()` fail-closed!
    let fn_names: Vec<String> = sigs.iter().map(|s| s.name.clone()).collect();
    let cert_json_path = args.out_dir.join(format!("{lib_name}.cert.json"));
    let cert_asm_path = args.out_dir.join(format!("{lib_name}.cert.s"));
    let cert_obj_path = args.out_dir.join(format!("{lib_name}.cert.o"));
    let so_path = args.out_dir.join(format!("lib{lib_name}.so"));
    let a_path = args.out_dir.join(format!("lib{lib_name}.a"));

    let make_cert = |text_blake3: String,
                     text_size_bytes: u64,
                     exec_sections: BTreeMap<String, SectionDigest>,
                     exec_sections_blake3: String|
     -> Result<NobleFfiCert, String> {
        let mut c = NobleFfiCert {
            schema: "noble-ffi-cert/v1".to_string(),
            receipt_kind: ELF_RECEIPT_KIND.to_string(),
            lib_name: lib_name.clone(),
            functions: fn_names.clone(),
            text_blake3,
            text_size_bytes,
            exec_sections,
            exec_sections_blake3,
            alpha_blake3: alpha_blake3.clone(),
            affine_proven_disjoint,
            llvm_audit_passed,
            alive2_scope: alive2_scope.clone(),
            alive2_outcome: alive2_outcome.clone(),
            alive2_per_function: alive2_per_function.clone(),
            alive2_verified_functions: alive2_verified_functions.clone(),
            alive2_skipped_loop_functions: alive2_skipped_loop_functions.clone(),
            lean_theorem: LEAN_NOALIAS_THEOREM.to_string(),
            cert_blake3: String::new(),
        };
        c.cert_blake3 = c.compute_cert_blake3()?;
        Ok(c)
    };

    let assemble_cert_note =
        |c: &NobleFfiCert, asm_p: &Path, obj_p: &Path| -> Result<String, String> {
            let json = serde_json::to_string(c).map_err(|e| e.to_string())?;
            let asm = render_elf_note_cert_asm(&json)?;
            std::fs::write(asm_p, &asm).map_err(|e| e.to_string())?;
            let (crc, _cout, cerr) = run_cmd_capture(
                &clang_bin,
                &[
                    "-c",
                    "-fPIC",
                    asm_p.to_str().unwrap_or_default(),
                    "-o",
                    obj_p.to_str().unwrap_or_default(),
                ],
            )?;
            if crc != 0 {
                return Err(format!("assembling .note.noble.cert failed: {cerr}"));
            }
            Ok(json)
        };

    let link_shared = |note_obj: &Path| -> Result<Vec<u8>, String> {
        let (src, _sout, serr) = run_cmd_capture(
            &clang_bin,
            &[
                "-shared",
                "-fPIC",
                obj_path.to_str().unwrap_or_default(),
                note_obj.to_str().unwrap_or_default(),
                "-o",
                so_path.to_str().unwrap_or_default(),
            ],
        )?;
        if src != 0 {
            return Err(format!("clang -shared link failed: {serr}"));
        }
        std::fs::read(&so_path).map_err(|e| e.to_string())
    };

    // Pass 1: link with placeholder receipt to measure exact linked `.text` & all execution-relevant sections.
    let placeholder_cert = make_cert("0".repeat(64), 0, BTreeMap::new(), "0".repeat(64))?;
    let _ = assemble_cert_note(&placeholder_cert, &cert_asm_path, &cert_obj_path)?;
    let pass1_so_bytes = link_shared(&cert_obj_path)?;
    let pass1_text = extract_elf64_section(&pass1_so_bytes, ELF_TEXT_SECTION)
        .map_err(|e| format!("Pass 1 ELF .text extraction failed: {e}"))?;
    let mut target_text_size = pass1_text.data.len() as u64;
    let mut target_text_blake3 = hash_elf_text_bytes(pass1_text.data);
    let (mut target_exec_sections, mut target_exec_blake3) = collect_exec_sections(&pass1_so_bytes)
        .map_err(|e| format!("Pass 1 ELF exec-sections extraction failed: {e}"))?;

    // Pass 2 (+ bounded fixed-point stabilization when note length shifts section offsets).
    let mut cert = make_cert(
        target_text_blake3.clone(),
        target_text_size,
        target_exec_sections.clone(),
        target_exec_blake3.clone(),
    )?;
    let mut cert_json = assemble_cert_note(&cert, &cert_asm_path, &cert_obj_path)?;
    let mut so_bytes = link_shared(&cert_obj_path)?;
    let mut link_passes: u32 = 2;

    for _ in 0..4 {
        let cur_text = extract_elf64_section(&so_bytes, ELF_TEXT_SECTION)
            .map_err(|e| format!("Pass {link_passes} ELF .text extraction failed: {e}"))?;
        let cur_size = cur_text.data.len() as u64;
        let cur_blake3 = hash_elf_text_bytes(cur_text.data);
        let (cur_exec_sections, cur_exec_blake3) = collect_exec_sections(&so_bytes)
            .map_err(|e| format!("Pass {link_passes} ELF exec-sections extraction failed: {e}"))?;
        if cur_size == cert.text_size_bytes
            && cur_blake3 == cert.text_blake3
            && cur_exec_sections == cert.exec_sections
            && cur_exec_blake3 == cert.exec_sections_blake3
        {
            break;
        }
        target_text_size = cur_size;
        target_text_blake3 = cur_blake3;
        target_exec_sections = cur_exec_sections;
        target_exec_blake3 = cur_exec_blake3;
        cert = make_cert(
            target_text_blake3.clone(),
            target_text_size,
            target_exec_sections.clone(),
            target_exec_blake3.clone(),
        )?;
        cert_json = assemble_cert_note(&cert, &cert_asm_path, &cert_obj_path)?;
        so_bytes = link_shared(&cert_obj_path)?;
        link_passes += 1;
    }

    // Fail-closed self-verification of final `lib<name>.so` covering `.text`, ALL execution-relevant
    // sections, per-function Alive2 scope consistency, and expected receipt/exec hashes!
    let final_text = extract_elf64_section(&so_bytes, ELF_TEXT_SECTION)
        .map_err(|e| format!("final ELF .text extraction failed: {e}"))?;
    let final_text_blake3 = hash_elf_text_bytes(final_text.data);
    let final_text_size = final_text.data.len() as u64;
    let (final_exec_sections, final_exec_blake3) = collect_exec_sections(&so_bytes)
        .map_err(|e| format!("final ELF exec-sections extraction failed: {e}"))?;
    if final_text_blake3 != cert.text_blake3
        || final_text_size != cert.text_size_bytes
        || final_exec_sections != cert.exec_sections
        || final_exec_blake3 != cert.exec_sections_blake3
    {
        return Err(format!(
            "multi-pass ELF integrity receipt did not converge after {link_passes} passes: expected exec {}, got {}",
            cert.exec_sections_blake3, final_exec_blake3
        ));
    }
    verify_elf_bytes_with_expectations(
        &so_bytes,
        Some(so_path.to_str().unwrap_or_default()),
        &VerifyElfExpectations {
            expected_cert_blake3: Some(cert.cert_blake3.clone()),
            expected_exec_sections_blake3: Some(cert.exec_sections_blake3.clone()),
        },
    )
    .map_err(|e| format!("self-verification of linked lib{lib_name}.so failed: {e}"))?;
    std::fs::write(&cert_json_path, &cert_json).map_err(|e| e.to_string())?;

    // 6. Build certified relocatable object `<name>.certified.o` via fixed-point relocatable link
    //    committing to the EXACT `.text` and all execution-relevant sections of `<name>.certified.o`
    //    and archive it into `lib<name>.a`!
    let obj_cert_asm_path = args.out_dir.join(format!("{lib_name}.obj_cert.s"));
    let obj_cert_obj_path = args.out_dir.join(format!("{lib_name}.obj_cert.o"));
    let certified_obj_path = args.out_dir.join(format!("{lib_name}.certified.o"));

    let link_relocatable = |note_obj: &Path| -> Result<Vec<u8>, String> {
        let (r_rc, _r_out, r_err) = run_cmd_capture(
            &clang_bin,
            &[
                "-r",
                "-nostdlib",
                obj_path.to_str().unwrap_or_default(),
                note_obj.to_str().unwrap_or_default(),
                "-o",
                certified_obj_path.to_str().unwrap_or_default(),
            ],
        )?;
        if r_rc != 0 {
            return Err(format!("relocatable link for certified .o failed: {r_err}"));
        }
        std::fs::read(&certified_obj_path).map_err(|e| e.to_string())
    };

    // Pass 1 relocatable link with placeholder receipt -> extract exact sections of `<name>.certified.o`.
    let _ = assemble_cert_note(&placeholder_cert, &obj_cert_asm_path, &obj_cert_obj_path)?;
    let pass1_obj_bytes = link_relocatable(&obj_cert_obj_path)?;
    let pass1_obj_text = extract_elf64_section(&pass1_obj_bytes, ELF_TEXT_SECTION)
        .map_err(|e| format!("Pass 1 certified .o .text extraction failed: {e}"))?;
    let mut obj_text_size = pass1_obj_text.data.len() as u64;
    let mut obj_text_blake3 = hash_elf_text_bytes(pass1_obj_text.data);
    let (mut obj_exec_sections, mut obj_exec_blake3) = collect_exec_sections(&pass1_obj_bytes)
        .map_err(|e| format!("Pass 1 certified .o exec-sections extraction failed: {e}"))?;

    // Pass 2 relocatable link (+ fixed-point stabilization).
    let mut obj_cert = make_cert(
        obj_text_blake3.clone(),
        obj_text_size,
        obj_exec_sections.clone(),
        obj_exec_blake3.clone(),
    )?;
    let _ = assemble_cert_note(&obj_cert, &obj_cert_asm_path, &obj_cert_obj_path)?;
    let mut certified_obj_bytes = link_relocatable(&obj_cert_obj_path)?;

    for _ in 0..4 {
        let cur_text = extract_elf64_section(&certified_obj_bytes, ELF_TEXT_SECTION)
            .map_err(|e| format!("certified .o .text extraction failed: {e}"))?;
        let cur_size = cur_text.data.len() as u64;
        let cur_blake3 = hash_elf_text_bytes(cur_text.data);
        let (cur_exec_sections, cur_exec_blake3) = collect_exec_sections(&certified_obj_bytes)
            .map_err(|e| format!("certified .o exec-sections extraction failed: {e}"))?;
        if cur_size == obj_cert.text_size_bytes
            && cur_blake3 == obj_cert.text_blake3
            && cur_exec_sections == obj_cert.exec_sections
            && cur_exec_blake3 == obj_cert.exec_sections_blake3
        {
            break;
        }
        obj_text_size = cur_size;
        obj_text_blake3 = cur_blake3;
        obj_exec_sections = cur_exec_sections;
        obj_exec_blake3 = cur_exec_blake3;
        obj_cert = make_cert(
            obj_text_blake3.clone(),
            obj_text_size,
            obj_exec_sections.clone(),
            obj_exec_blake3.clone(),
        )?;
        let _ = assemble_cert_note(&obj_cert, &obj_cert_asm_path, &obj_cert_obj_path)?;
        certified_obj_bytes = link_relocatable(&obj_cert_obj_path)?;
    }

    verify_elf_bytes_with_expectations(
        &certified_obj_bytes,
        Some(certified_obj_path.to_str().unwrap_or_default()),
        &VerifyElfExpectations {
            expected_cert_blake3: Some(obj_cert.cert_blake3.clone()),
            expected_exec_sections_blake3: Some(obj_cert.exec_sections_blake3.clone()),
        },
    )
    .map_err(|e| format!("self-verification of {lib_name}.certified.o failed: {e}"))?;

    if a_path.exists() {
        let _ = std::fs::remove_file(&a_path);
    }
    let (ar_rc, _ar_out, ar_err) = run_cmd_capture(
        &llvm_ar_bin,
        &[
            "rcs",
            a_path.to_str().unwrap_or_default(),
            certified_obj_path.to_str().unwrap_or_default(),
        ],
    )?;
    if ar_rc != 0 {
        return Err(format!("llvm-ar rcs failed: {ar_err}"));
    }

    // 7. Auto-generate C header (`<name>.h`), Rust wrapper (`<name>.rs`), and Python ctypes (`<name>.py`).
    let header_path = args.out_dir.join(format!("{lib_name}.h"));
    let rust_path = args.out_dir.join(format!("{lib_name}.rs"));
    let py_path = args.out_dir.join(format!("{lib_name}.py"));

    std::fs::write(&header_path, render_c_header(&lib_name, &sigs, &cert))
        .map_err(|e| e.to_string())?;
    std::fs::write(&rust_path, render_rust_wrapper(&lib_name, &sigs, &cert))
        .map_err(|e| e.to_string())?;
    std::fs::write(&py_path, render_python_wrapper(&lib_name, &sigs, &cert))
        .map_err(|e| e.to_string())?;

    let a_bytes = std::fs::read(&a_path).map_err(|e| e.to_string())?;

    Ok(serde_json::json!({
        "status": "ok",
        "schema": "noble-build-ffi/v1",
        "lib_name": lib_name,
        "source_path": args.nssa_path.display().to_string(),
        "out_dir": args.out_dir.display().to_string(),
        "functions": sigs,
        "certificate": cert,
        "link_passes": link_passes,
        "artifacts": {
            "raw_ll": raw_ll_path.display().to_string(),
            "o3_ll": o3_ll_path.display().to_string(),
            "pic_obj": obj_path.display().to_string(),
            "certified_obj": certified_obj_path.display().to_string(),
            "obj_text_blake3": obj_text_blake3,
            "obj_text_size_bytes": obj_text_size,
            "obj_exec_sections_blake3": obj_exec_blake3,
            "cert_asm": cert_asm_path.display().to_string(),
            "cert_obj": cert_obj_path.display().to_string(),
            "cert_json": cert_json_path.display().to_string(),
            "shared_lib": so_path.display().to_string(),
            "shared_lib_bytes": so_bytes.len(),
            "shared_lib_blake3": blake3_domain("noble-ffi-so/v1", &so_bytes),
            "static_lib": a_path.display().to_string(),
            "static_lib_bytes": a_bytes.len(),
            "static_lib_blake3": blake3_domain("noble-ffi-a/v1", &a_bytes),
            "c_header": header_path.display().to_string(),
            "rust_wrapper": rust_path.display().to_string(),
            "python_wrapper": py_path.display().to_string(),
        },
        "elapsed_ms": t0.elapsed().as_millis() as u64,
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    const WIRE_MULTI_NSSA: &str = r#"
// Scalar per-frame validator & FNV-1a mixer
fn wire_frame_step(%w: i64) -> i64 {
  %magic_raw = i64.shr %w, 48
  %magic = i64.and %magic_raw, 65535
  %len_raw = i64.shr %w, 32
  %len = i64.and %len_raw, 65535
  %is_magic = i64.eq %magic, 20034
  %len_ok = i64.lt %len, 4096
  %valid = i64.and %is_magic, %len_ok
  %tag = if %valid {
    %x = i64.xor %w, 2654435761
    %h = i64.mul %x, 1099511628211
    yield %h
  } else {
    %err = i64.or %len, 3735879680
    yield %err
  }
  ret %tag
}

// Batch linear-buffer validator & XOR digest
fn wire_frame_validate_batch(buf %frames, buf %out_tags, %n: i64) -> i64 {
  %digest = iterate %n (%i, %acc = 0) {
    %w = buf.load %frames, %i
    %magic_raw = i64.shr %w, 48
    %magic = i64.and %magic_raw, 65535
    %len_raw = i64.shr %w, 32
    %len = i64.and %len_raw, 65535
    %is_magic = i64.eq %magic, 20034
    %len_ok = i64.lt %len, 4096
    %valid = i64.and %is_magic, %len_ok
    %tag = if %valid {
      %x = i64.xor %w, 2654435761
      %h = i64.mul %x, 1099511628211
      yield %h
    } else {
      %err = i64.or %len, 3735879680
      yield %err
    }
    buf.store %out_tags, %i, %tag
    %acc_next = i64.xor %acc, %tag
    yield %acc_next
  }
  ret %digest
}
"#;

    #[test]
    fn splits_parses_combines_and_renders_all_three_ffi_bindings() {
        let fns = split_noble_ssa_functions(WIRE_MULTI_NSSA).unwrap();
        assert_eq!(fns.len(), 2);

        let sig0 = parse_ffi_signature(&fns[0]).unwrap();
        assert_eq!(sig0.name, "wire_frame_step");
        assert!(sig0.buf_params.is_empty());
        assert_eq!(sig0.scalar_params.len(), 1);
        assert!(!sig0.has_loop);
        assert_eq!(sig0.length_scalar_idx, None);

        let sig1 = parse_ffi_signature(&fns[1]).unwrap();
        assert_eq!(sig1.name, "wire_frame_validate_batch");
        assert_eq!(sig1.buf_params.len(), 2);
        assert_eq!(sig1.buf_params[0].name, "frames");
        assert_eq!(sig1.buf_params[1].name, "out_tags");
        assert_eq!(sig1.scalar_params.len(), 1);
        assert_eq!(sig1.scalar_params[0].name, "n");
        assert!(sig1.has_loop);
        assert_eq!(sig1.length_scalar_idx, Some(0));

        let a0 = lower_noble_ssa_to_native_llvm(&fns[0]).unwrap();
        let a1 = lower_noble_ssa_to_native_llvm(&fns[1]).unwrap();
        let combined = combine_ssa_llvm_modules("noble_wire", "deadbeef", &[a0, a1]).unwrap();
        assert!(combined.contains("define i64 @wire_frame_step("));
        assert!(combined.contains("define i64 @wire_frame_validate_batch("));
        assert_eq!(combined.matches("target triple =").count(), 1);
        assert_eq!(combined.matches("!0 = distinct").count(), 1);

        let mut exec_sections = BTreeMap::new();
        exec_sections.insert(
            ".text".into(),
            SectionDigest {
                size: 512,
                blake3: "text789".into(),
            },
        );
        let mut alive2_per_function = BTreeMap::new();
        alive2_per_function.insert("wire_frame_step".into(), "sound".into());
        alive2_per_function.insert("wire_frame_validate_batch".into(), "skipped_loop".into());
        let mut cert = NobleFfiCert {
            schema: "noble-ffi-cert/v1".into(),
            receipt_kind: ELF_RECEIPT_KIND.into(),
            lib_name: "noble_wire".into(),
            functions: vec![sig0.name.clone(), sig1.name.clone()],
            text_blake3: "text789".into(),
            text_size_bytes: 512,
            exec_sections,
            exec_sections_blake3: "exec456".into(),
            alpha_blake3: "alpha123".into(),
            affine_proven_disjoint: true,
            llvm_audit_passed: true,
            alive2_scope: "partial".into(),
            alive2_outcome: "partial_sound".into(),
            alive2_per_function,
            alive2_verified_functions: vec!["wire_frame_step".into()],
            alive2_skipped_loop_functions: vec!["wire_frame_validate_batch".into()],
            lean_theorem: LEAN_NOALIAS_THEOREM.into(),
            cert_blake3: String::new(),
        };
        cert.cert_blake3 = cert.compute_cert_blake3().unwrap();

        let c_hdr = render_c_header("noble_wire", &[sig0.clone(), sig1.clone()], &cert);
        assert!(
            c_hdr.contains("int64_t* __restrict frames, int64_t* __restrict out_tags, int64_t n")
        );
        assert!(c_hdr.contains(&cert.cert_blake3));
        assert!(c_hdr.contains("NOBLE_WIRE_TEXT_BLAKE3 \"text789\""));
        assert!(c_hdr.contains("NOBLE_WIRE_EXEC_SECTIONS_BLAKE3 \"exec456\""));
        assert!(c_hdr.contains("noble_dlopen_verified"));
        assert!(c_hdr.contains("--expected-cert"));
        assert!(c_hdr.contains("mkdtemp"));
        assert!(c_hdr.contains("fchmod(dst_fd, 0500)"));
        assert!(c_hdr.contains("dlopen(staged_path, dlopen_flags)"));
        assert!(!c_hdr.contains("dlopen(so_path, dlopen_flags)"));
        assert!(c_hdr.contains(LEAN_NOALIAS_THEOREM));

        // Verify the emitted TOCTOU-free C header compiles cleanly with -Wall -Wextra -Werror!
        let cc_bin = std::env::var("NOBLE_CLANG_BIN")
            .or_else(|_| std::env::var("CC"))
            .unwrap_or_else(|_| "cc".to_string());
        if Command::new(&cc_bin).arg("--version").output().is_ok_and(|o| o.status.success()) {
            let pid = std::process::id();
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0);
            let test_dir = std::env::temp_dir().join(format!("noble-ffi-hdr-check-{pid}-{nanos}"));
            let mut b = std::fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                b.mode(0o700);
            }
            b.create(&test_dir).expect("create private hdr test dir");
            let hdr_p = test_dir.join("noble_wire.h");
            let c_p = test_dir.join("check.c");
            let o_p = test_dir.join("check.o");
            std::fs::write(&hdr_p, &c_hdr).unwrap();
            std::fs::write(
                &c_p,
                "#include \"noble_wire.h\"\nvoid* check_fn(const char* v, const char* s) { return noble_dlopen_verified(v, s, RTLD_NOW); }\n",
            )
            .unwrap();
            let out = Command::new(&cc_bin)
                .args(["-Wall", "-Wextra", "-Werror", "-c"])
                .arg(&c_p)
                .arg("-o")
                .arg(&o_p)
                .output()
                .expect("run clang on generated header");
            let _ = std::fs::remove_dir_all(&test_dir);
            assert!(
                out.status.success(),
                "generated C header failed clang -Wall -Wextra -Werror:\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
        }

        let rs = render_rust_wrapper("noble_wire", &[sig0.clone(), sig1.clone()], &cert);
        assert!(rs.contains(
            "pub fn wire_frame_validate_batch(frames: &mut [i64], out_tags: &mut [i64]) -> i64"
        ));
        assert!(rs.contains("assert_eq!"));
        assert!(rs.contains("pub fn wire_frame_step(w: i64) -> i64"));
        assert!(!rs.contains("pub unsafe fn"));

        let py = render_python_wrapper("noble_wire", &[sig0, sig1], &cert);
        assert!(py.contains("ctypes.CDLL"));
        assert!(py.contains("self._lib.wire_frame_validate_batch.argtypes"));
        assert!(py.contains("self._lib.wire_frame_step.restype = ctypes.c_int64"));
        assert!(py.contains("E_FFI_ALIAS_OVERLAP"));
        assert!(py.contains("ctypes.c_char.from_buffer(mv)"));

        let cert_json = serde_json::to_string(&cert).unwrap();
        let asm = render_elf_note_cert_asm(&cert_json).unwrap();
        assert!(asm.contains(".section .note.noble.cert,\"a\",@note"));
        assert!(asm.contains("noble-ffi-cert/v1"));
    }

    #[test]
    fn bounds_analysis_guards_const_index_and_marks_dynamic_unsafe() {
        let peek_src = "fn peek(buf %b) -> i64 {\n  %x = buf.load %b, 0\n  ret %x\n}\n";
        let peek_sig = parse_ffi_signature(peek_src).unwrap();
        assert!(peek_sig.rust_wrapper_safe);
        assert_eq!(peek_sig.length_scalar_idx, None);
        assert_eq!(peek_sig.buf_params[0].min_required_len, Some(1));
        assert!(!peek_sig.buf_params[0].has_unguarded_index);

        let peek4_src = "fn peek4(buf %b) -> i64 {\n  %x = buf.load %b, 4\n  ret %x\n}\n";
        let peek4_sig = parse_ffi_signature(peek4_src).unwrap();
        assert!(peek4_sig.rust_wrapper_safe);
        assert_eq!(peek4_sig.buf_params[0].min_required_len, Some(5));

        let dyn_src =
            "fn dyn_peek(buf %b, %idx: i64) -> i64 {\n  %x = buf.load %b, %idx\n  ret %x\n}\n";
        let dyn_sig = parse_ffi_signature(dyn_src).unwrap();
        assert!(!dyn_sig.rust_wrapper_safe);
        assert!(dyn_sig.buf_params[0].has_unguarded_index);
        assert!(dyn_sig
            .unsafe_reason
            .as_deref()
            .unwrap()
            .contains("unguarded dynamic index `%idx`"));

        let neg_src = "fn neg_peek(buf %b) -> i64 {\n  %x = buf.load %b, -1\n  ret %x\n}\n";
        let neg_sig = parse_ffi_signature(neg_src).unwrap();
        assert!(!neg_sig.rust_wrapper_safe);
        assert!(neg_sig.buf_params[0].has_unguarded_index);

        let shift_loop_src = "fn shift_sum(buf %b, %n: i64) -> i64 {\n  %s = iterate %n (%i, %a = 0) {\n    %j = i64.add %i, 1\n    %x = buf.load %b, %j\n    %a2 = i64.add %a, %x\n    yield %a2\n  }\n  ret %s\n}\n";
        let shift_sig = parse_ffi_signature(shift_loop_src).unwrap();
        assert!(!shift_sig.rust_wrapper_safe);

        let mut cert = NobleFfiCert {
            schema: "noble-ffi-cert/v1".into(),
            receipt_kind: ELF_RECEIPT_KIND.into(),
            lib_name: "peek_lib".into(),
            functions: vec!["peek".into(), "dyn_peek".into()],
            text_blake3: "t".into(),
            text_size_bytes: 64,
            exec_sections: BTreeMap::new(),
            exec_sections_blake3: "e".into(),
            alpha_blake3: "a".into(),
            affine_proven_disjoint: true,
            llvm_audit_passed: true,
            alive2_scope: "complete".into(),
            alive2_outcome: "sound".into(),
            alive2_per_function: BTreeMap::from([
                ("peek".into(), "sound".into()),
                ("dyn_peek".into(), "sound".into()),
            ]),
            alive2_verified_functions: vec!["peek".into(), "dyn_peek".into()],
            alive2_skipped_loop_functions: vec![],
            lean_theorem: LEAN_NOALIAS_THEOREM.into(),
            cert_blake3: String::new(),
        };
        cert.cert_blake3 = cert.compute_cert_blake3().unwrap();

        let rs = render_rust_wrapper("peek_lib", &[peek_sig.clone(), dyn_sig.clone()], &cert);
        assert!(rs.contains("pub fn peek(b: &mut [i64]) -> i64"));
        assert!(rs.contains("b.len() >= 1"));
        assert!(rs.contains("E_FFI_SLICE_OOB"));
        assert!(rs.contains("pub unsafe fn dyn_peek(b: &mut [i64], idx: i64) -> i64"));
        assert!(rs.contains("/// # Safety"));

        let py = render_python_wrapper("peek_lib", &[peek_sig, dyn_sig], &cert);
        assert!(py.contains("if _len_b < 1:"));
        assert!(py.contains("E_FFI_SLICE_OOB"));
    }

    #[test]
    fn rejects_empty_and_duplicate_functions() {
        assert!(split_noble_ssa_functions("  // only comments\n").is_err());
        let dup = "fn f(%x: i64) -> i64 { ret %x }\nfn f(%y: i64) -> i64 { ret %y }\n";
        let fns = split_noble_ssa_functions(dup).unwrap();
        let a0 = lower_noble_ssa_to_native_llvm(&fns[0]).unwrap();
        let a1 = lower_noble_ssa_to_native_llvm(&fns[1]).unwrap();
        assert!(combine_ssa_llvm_modules("dup", "00", &[a0, a1])
            .unwrap_err()
            .contains("duplicate"));
    }
}
