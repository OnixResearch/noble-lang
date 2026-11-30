use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use serde::{Deserialize, Serialize};

/// Kind of indexed Noble declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum DeclKind {
    Def,
    Opaque,
    Variant,
    Contract,
    Lemma,
    Proof,
}

/// Dual content-addressed identity record for a Noble declaration (`UCB-ID-01`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct DeclRecord {
    pub module: String,
    pub version: String,
    pub name: String,
    pub kind: DeclKind,
    pub source_path: String,
    pub signature: String,
    /// Alpha-normalized (De Bruijn indexed) signature/proposition for `find`.
    pub normalized_sig: String,
    /// Verbatim source text (for bidirectional Git `.noble` export & `reflect` syntax).
    pub raw_source: String,
    /// True if all values/captures stay within pure `Data` (eligible for `bundle`/`admit`).
    pub is_data_only: bool,
    /// Declared effect row (empty = pure).
    pub effects: Vec<String>,
    /// Direct referenced declaration keys (`module.name` or local `name`).
    pub deps: Vec<String>,
    /// Alpha-invariant structural BLAKE3 digest (local renames preserve this!).
    pub structural_hash: String,
    /// Verbatim syntax BLAKE3 digest (`L14`: `[ 1 1 + ]` != `[ 2 ]`).
    pub syntax_hash: String,
    /// Nominal salted BLAKE3 digest (`DX-TYPE-01`/`03`: `UserId` != `OrderId`).
    pub nominal_hash: String,
    /// Full dependency-closure BLAKE3 digest.
    pub closure_hash: String,
}

impl DeclRecord {
    pub fn fq_name(&self) -> String {
        format!("{}@{}.{}", self.module, self.version, self.name)
    }
}

pub fn blake3_hex(domain: &str, payload: &[u8]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(domain.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(payload);
    hasher.finalize().to_hex().to_string()
}

/// Tokenizes Noble / S-expr source cleanly, stripping `;;` and `#` line comments.
pub fn tokenize(src: &str) -> Vec<String> {
    let mut tokens = Vec::new();
    for line in src.lines() {
        let trimmed = line.trim_start();
        if trimmed.starts_with('>') {
            // Skip runnable `> watch` doc lines from executable token stream!
            continue;
        }
        let code = line.split(";;").next().unwrap_or(line);
        let bytes = code.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let b = bytes[i];
            if b.is_ascii_whitespace() {
                i += 1;
                continue;
            }
            if matches!(b, b'(' | b')' | b'[' | b']' | b'{' | b'}') {
                tokens.push((b as char).to_string());
                i += 1;
                continue;
            }
            if b == b'"' {
                let start = i;
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' && i + 1 < bytes.len() {
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
                if i < bytes.len() {
                    i += 1;
                }
                tokens.push(code[start..i].to_string());
                continue;
            }
            let start = i;
            while i < bytes.len()
                && !bytes[i].is_ascii_whitespace()
                && !matches!(bytes[i], b'(' | b')' | b'[' | b']' | b'{' | b'}')
            {
                i += 1;
            }
            tokens.push(code[start..i].to_string());
        }
    }
    tokens
}

/// Alpha-normalizes bound variable names (`bound_names`) in a token stream into
/// canonical De Bruijn indices (`$0`, `$1`, ...) while leaving keywords, types,
/// numbers, and free identifiers intact.
pub fn alpha_normalize_tokens(tokens: &[String], bound_names: &[String]) -> Vec<String> {
    let mut map: BTreeMap<String, String> = BTreeMap::new();
    for name in bound_names {
        if !map.contains_key(name) {
            let idx = map.len();
            map.insert(name.clone(), format!("${idx}"));
        }
    }
    let mut out = Vec::with_capacity(tokens.len());
    let mut i = 0;
    while i < tokens.len() {
        let tok = &tokens[i];
        // Normalize `(in x)` / `(out y)` by renaming the referenced binder!
        if tok == "("
            && i + 3 < tokens.len()
            && (tokens[i + 1] == "in" || tokens[i + 1] == "out")
            && tokens[i + 3] == ")"
        {
            out.push("(".to_string());
            out.push(tokens[i + 1].clone());
            let mapped = map
                .get(&tokens[i + 2])
                .cloned()
                .unwrap_or_else(|| tokens[i + 2].clone());
            out.push(mapped);
            out.push(")".to_string());
            i += 4;
            continue;
        }
        // Normalize binder declarations `(x I64)` inside `(input ...)` / `(output ...)` / `(forall ...)`
        if let Some(mapped) = map.get(tok) {
            out.push(mapped.clone());
        } else {
            out.push(tok.clone());
        }
        i += 1;
    }
    out
}

/// Canonicalizes a proposition or type signature pattern modulo alpha-renaming
/// so `(Eq I64 (add x y) (add y x))` and `(Eq I64 (add a b) (add b a))` produce
/// the exact same normalized query key.
pub fn normalize_pattern(pattern: &str) -> String {
    let tokens = tokenize(pattern);
    let reserved: BTreeSet<&str> = [
        "(", ")", "[", "]", "{", "}", "Eq", "eq", "I64", "Bool", "Boolean", "Unit", "Text", "add",
        "sub", "mul", "lt", "le", "and", "or", "not", "true", "false", "forall", "->", "in", "out",
        "Pair", "Sum", "List", "Result", "Option", "Data",
    ]
    .into_iter()
    .collect();
    let mut var_map: BTreeMap<String, String> = BTreeMap::new();
    let mut out = Vec::with_capacity(tokens.len());
    for tok in &tokens {
        let is_num = tok.parse::<i64>().is_ok();
        let is_str = tok.starts_with('"');
        if reserved.contains(tok.as_str()) || is_num || is_str || tok.contains('.') {
            out.push(tok.clone());
        } else {
            let next_id = var_map.len();
            let norm = var_map
                .entry(tok.clone())
                .or_insert_with(|| format!("?{next_id}"))
                .clone();
            out.push(norm);
        }
    }
    out.join(" ")
}

fn find_matching(tokens: &[String], open_idx: usize, open: &str, close: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (i, tok) in tokens.iter().enumerate().skip(open_idx) {
        if tok == open {
            depth += 1;
        } else if tok == close {
            depth -= 1;
            if depth == 0 {
                return Some(i);
            }
        }
    }
    None
}

/// Parses a single `.noble-contract` S-expression file into a `DeclRecord`.
pub fn parse_contract_file(path: &Path, src: &str) -> Option<DeclRecord> {
    let tokens = tokenize(src);
    if tokens.len() < 5 || tokens[0] != "(" || tokens[1] != "contract" {
        return None;
    }
    let version = tokens[2].clone();
    let name = tokens[3].clone();

    // Collect bound input/output/param names in canonical order for alpha-normalization!
    let mut bound_names = Vec::new();
    let mut input_types = Vec::new();
    let mut output_types = Vec::new();
    let mut program_tokens = Vec::new();
    let mut ensures_tokens = Vec::new();

    let mut i = 4;
    while i + 1 < tokens.len() {
        if tokens[i] == "(" {
            let Some(end) = find_matching(&tokens, i, "(", ")") else {
                break;
            };
            let head = tokens[i + 1].as_str();
            match head {
                "input" | "output" | "param" => {
                    let mut j = i + 2;
                    while j + 3 <= end {
                        if tokens[j] == "(" && tokens[j + 3] == ")" {
                            bound_names.push(tokens[j + 1].clone());
                            if head == "input" {
                                input_types.push(tokens[j + 2].clone());
                            } else if head == "output" {
                                output_types.push(tokens[j + 2].clone());
                            }
                            j += 4;
                        } else {
                            j += 1;
                        }
                    }
                }
                "program" => {
                    program_tokens = tokens[i + 2..end].to_vec();
                }
                "ensures" => {
                    ensures_tokens = tokens[i + 2..end].to_vec();
                }
                _ => {}
            }
            i = end + 1;
        } else {
            i += 1;
        }
    }

    // Strip the contract name token from the structural stream so renaming the contract
    // or its local input/output variable names preserves `structural_hash`!
    let mut body_tokens = Vec::new();
    body_tokens.push(tokens[1].clone());
    body_tokens.push(tokens[2].clone());
    body_tokens.extend_from_slice(&tokens[4..]);
    let alpha_tokens = alpha_normalize_tokens(&body_tokens, &bound_names);
    let structural_hash = blake3_hex("noble-structural/v1", alpha_tokens.join(" ").as_bytes());
    let syntax_hash = blake3_hex("noble-syntax/v1", tokens.join(" ").as_bytes());
    let nominal_hash = blake3_hex(
        "noble-nominal/v1",
        format!("contract@{version}::{name}::contract::{structural_hash}").as_bytes(),
    );
    let sig = format!(
        "({} -> {}) ensures {}",
        input_types.join(" "),
        output_types.join(" "),
        ensures_tokens.join(" ")
    );
    let normalized_sig = normalize_pattern(&ensures_tokens.join(" "));
    let is_data_only = !program_tokens
        .iter()
        .any(|t| t == "resource" || t == "emit");
    let closure_hash = blake3_hex(
        "noble-closure/v1",
        format!("{structural_hash}::").as_bytes(),
    );

    Some(DeclRecord {
        module: "contract".to_string(),
        version,
        name,
        kind: DeclKind::Contract,
        source_path: path.to_string_lossy().into_owned(),
        signature: sig,
        normalized_sig,
        raw_source: src.to_string(),
        is_data_only,
        effects: vec![],
        deps: vec![],
        structural_hash,
        syntax_hash,
        nominal_hash,
        closure_hash,
    })
}

/// Parses a `.noble` module file into its individual `DeclRecord`s (defs, opaques,
/// variants, lemmas, contracts, proofs).
pub fn parse_module_file(path: &Path, src: &str) -> Vec<DeclRecord> {
    let tokens = tokenize(src);
    if tokens.len() < 4 || tokens[0] != "module" {
        if let Some(c) = parse_contract_file(path, src) {
            return vec![c];
        }
        return vec![];
    }
    let mod_spec = &tokens[1];
    let (module, version) = mod_spec
        .split_once('@')
        .map(|(m, v)| (m.to_string(), v.to_string()))
        .unwrap_or_else(|| (mod_spec.clone(), "1".to_string()));

    let Some(body_start) = tokens.iter().position(|t| t == "[") else {
        return vec![];
    };
    let Some(body_end) = find_matching(&tokens, body_start, "[", "]") else {
        return vec![];
    };

    let mut decls = Vec::new();
    let mut i = body_start + 1;
    while i < body_end {
        match tokens[i].as_str() {
            "export" => {
                // Skip `export <name>` or `export proof <name>`
                i += 2;
                if i < body_end && tokens[i - 1] == "proof" {
                    i += 1;
                }
            }
            "def" => {
                if i + 2 >= body_end {
                    break;
                }
                let name = tokens[i + 1].clone();
                // Optional signature/effects before `[ ... ]`
                let mut cursor = i + 2;
                let mut effects = Vec::new();
                let mut sig_tokens = Vec::new();
                while cursor < body_end && tokens[cursor] != "[" {
                    if tokens[cursor] == "effect" && cursor + 1 < body_end {
                        effects.push(tokens[cursor + 1].clone());
                        cursor += 2;
                    } else {
                        sig_tokens.push(tokens[cursor].clone());
                        cursor += 1;
                    }
                }
                if cursor < body_end && tokens[cursor] == "[" {
                    if let Some(end) = find_matching(&tokens, cursor, "[", "]") {
                        let body = &tokens[cursor..=end];
                        let deps = collect_def_deps(body, &name);
                        let is_data_only = !body.iter().any(|t| {
                            t == "resource.new" || t == "linear.resource" || t == "test.emit"
                        }) && effects.is_empty();
                        let syntax_hash = blake3_hex("noble-syntax/v1", body.join(" ").as_bytes());
                        let structural_hash =
                            blake3_hex("noble-structural/v1", body.join(" ").as_bytes());
                        let nominal_hash = blake3_hex(
                            "noble-nominal/v1",
                            format!("{module}@{version}::{name}::def::{structural_hash}")
                                .as_bytes(),
                        );
                        let sig = if sig_tokens.is_empty() {
                            body.join(" ")
                        } else {
                            sig_tokens.join(" ")
                        };
                        let normalized_sig = normalize_pattern(&sig);
                        decls.push(DeclRecord {
                            module: module.clone(),
                            version: version.clone(),
                            name,
                            kind: DeclKind::Def,
                            source_path: path.to_string_lossy().into_owned(),
                            signature: sig,
                            normalized_sig,
                            raw_source: format!("def {} {}", tokens[i + 1], body.join(" ")),
                            is_data_only,
                            effects,
                            deps,
                            structural_hash: structural_hash.clone(),
                            syntax_hash,
                            nominal_hash,
                            closure_hash: structural_hash,
                        });
                        i = end + 1;
                        continue;
                    }
                }
                i += 1;
            }
            "opaque" | "variant" => {
                let kind = if tokens[i] == "opaque" {
                    DeclKind::Opaque
                } else {
                    DeclKind::Variant
                };
                if i + 2 >= body_end {
                    break;
                }
                let name = tokens[i + 1].clone();
                let cursor = i + 2;
                let end = if cursor < body_end && tokens[cursor] == "[" {
                    find_matching(&tokens, cursor, "[", "]").unwrap_or(cursor)
                } else {
                    cursor
                };
                let body = &tokens[cursor..=end];
                let structural_hash = blake3_hex("noble-structural/v1", body.join(" ").as_bytes());
                let syntax_hash =
                    blake3_hex("noble-syntax/v1", tokens[i..=end].join(" ").as_bytes());
                // DX-TYPE-01/03: Nominal types ALWAYS salt with `(module, version, name, kind)`!
                let nominal_hash = blake3_hex(
                    "noble-nominal/v1",
                    format!(
                        "{module}@{version}::{name}::{}::{structural_hash}",
                        tokens[i]
                    )
                    .as_bytes(),
                );
                let is_data_only = !body.iter().any(|t| t == "Resource" || t == "resource");
                decls.push(DeclRecord {
                    module: module.clone(),
                    version: version.clone(),
                    name,
                    kind,
                    source_path: path.to_string_lossy().into_owned(),
                    signature: format!("{} {}", tokens[i], body.join(" ")),
                    normalized_sig: normalize_pattern(&body.join(" ")),
                    raw_source: tokens[i..=end].join(" "),
                    is_data_only,
                    effects: vec![],
                    deps: vec![],
                    structural_hash,
                    syntax_hash,
                    nominal_hash: nominal_hash.clone(),
                    closure_hash: nominal_hash,
                });
                i = end + 1;
            }
            "proof" => {
                // `proof 1 <name> : <prop> [ <body> ]` (reviewed lemma) or `proof 1 <name> for <contract> [ ... ]`
                if i + 3 >= body_end {
                    break;
                }
                let name = tokens[i + 2].clone();
                let mut cursor = i + 3;
                let mut prop_tokens = Vec::new();
                let mut bound_vars = Vec::new();
                let mut is_lemma = false;
                let mut deps = Vec::new();
                if cursor < body_end && tokens[cursor] == ":" {
                    is_lemma = true;
                    cursor += 1;
                    if cursor < body_end && tokens[cursor] == "[" {
                        if let Some(prop_end) = find_matching(&tokens, cursor, "[", "]") {
                            prop_tokens.extend_from_slice(&tokens[cursor + 1..prop_end]);
                            cursor = prop_end + 1;
                        }
                    } else {
                        while cursor < body_end && tokens[cursor] != "[" {
                            prop_tokens.push(tokens[cursor].clone());
                            cursor += 1;
                        }
                    }
                    // Extract Pi / forall binders `(Pi (a I64) ...)` or `(forall (a I64) ...)`
                    let mut k = 0;
                    while k + 4 < prop_tokens.len() {
                        if matches!(prop_tokens[k].as_str(), "Pi" | "forall")
                            && prop_tokens[k + 1] == "("
                        {
                            bound_vars.push(prop_tokens[k + 2].clone());
                        }
                        k += 1;
                    }
                } else if cursor < body_end && tokens[cursor] == "for" && cursor + 1 < body_end {
                    deps.push(tokens[cursor + 1].clone());
                    cursor += 2;
                }
                if cursor < body_end && tokens[cursor] == "[" {
                    if let Some(end) = find_matching(&tokens, cursor, "[", "]") {
                        let body = &tokens[cursor..=end];
                        // Collect `(use <lemma>)` dependencies
                        let mut k = 0;
                        while k + 2 < body.len() {
                            if body[k] == "(" && body[k + 1] == "use" {
                                deps.push(body[k + 2].clone());
                            }
                            k += 1;
                        }
                        let mut combined = prop_tokens.clone();
                        combined.extend_from_slice(body);
                        let alpha = alpha_normalize_tokens(&combined, &bound_vars);
                        let structural_hash =
                            blake3_hex("noble-structural/v1", alpha.join(" ").as_bytes());
                        let syntax_hash =
                            blake3_hex("noble-syntax/v1", combined.join(" ").as_bytes());
                        let nominal_hash = blake3_hex(
                            "noble-nominal/v1",
                            format!("{module}@{version}::{name}::proof::{structural_hash}")
                                .as_bytes(),
                        );
                        // Extract inner Eq proposition for clean alpha-invariant search!
                        let inner_prop = extract_inner_prop(&prop_tokens);
                        let normalized_sig = normalize_pattern(&inner_prop);
                        decls.push(DeclRecord {
                            module: module.clone(),
                            version: version.clone(),
                            name,
                            kind: if is_lemma {
                                DeclKind::Lemma
                            } else {
                                DeclKind::Proof
                            },
                            source_path: path.to_string_lossy().into_owned(),
                            signature: prop_tokens.join(" "),
                            normalized_sig,
                            raw_source: tokens[i..=end].join(" "),
                            is_data_only: true,
                            effects: vec![],
                            deps,
                            structural_hash: structural_hash.clone(),
                            syntax_hash,
                            nominal_hash,
                            closure_hash: structural_hash,
                        });
                        i = end + 1;
                        continue;
                    }
                }
                i += 1;
            }
            "contract" => {
                if i + 3 >= body_end {
                    break;
                }
                let name = tokens[i + 2].clone();
                if i + 3 < body_end && tokens[i + 3] == "[" {
                    if let Some(end) = find_matching(&tokens, i + 3, "[", "]") {
                        let body = &tokens[i + 3..=end];
                        let mut deps = Vec::new();
                        for w in body.windows(2) {
                            if w[0] == "subject" {
                                deps.push(w[1].clone());
                            }
                        }
                        let structural_hash =
                            blake3_hex("noble-structural/v1", body.join(" ").as_bytes());
                        let syntax_hash =
                            blake3_hex("noble-syntax/v1", tokens[i..=end].join(" ").as_bytes());
                        let nominal_hash = blake3_hex(
                            "noble-nominal/v1",
                            format!("{module}@{version}::{name}::contract::{structural_hash}")
                                .as_bytes(),
                        );
                        decls.push(DeclRecord {
                            module: module.clone(),
                            version: version.clone(),
                            name,
                            kind: DeclKind::Contract,
                            source_path: path.to_string_lossy().into_owned(),
                            signature: body.join(" "),
                            normalized_sig: normalize_pattern(&body.join(" ")),
                            raw_source: tokens[i..=end].join(" "),
                            is_data_only: true,
                            effects: vec![],
                            deps,
                            structural_hash: structural_hash.clone(),
                            syntax_hash,
                            nominal_hash,
                            closure_hash: structural_hash,
                        });
                        i = end + 1;
                        continue;
                    }
                }
                i += 1;
            }
            _ => i += 1,
        }
    }

    finalize_closures(&mut decls);
    decls
}

fn extract_inner_prop(prop_tokens: &[String]) -> String {
    // Strip nested `(Pi (v T) ...)` / `(forall (v T) ...)` wrappers so `(Eq I64 ...)` is exposed for `find`.
    let mut slice = prop_tokens;
    while slice.len() >= 8
        && slice[0] == "("
        && matches!(slice[1].as_str(), "Pi" | "forall")
        && slice[2] == "("
        && slice[5] == ")"
        && slice[slice.len() - 1] == ")"
    {
        slice = &slice[6..slice.len() - 1];
    }
    slice.join(" ")
}

fn collect_def_deps(body: &[String], self_name: &str) -> Vec<String> {
    let builtins: BTreeSet<&str> = [
        "[", "]", "(", ")", "+", "-", "*", "=", "dup", "drop", "swap", "over", "dip", "quote",
        "compose", "run", "reflect", "unit", "pair", "unpair", "inl", "inr", "case", "if", "nil",
        "cons", "true", "false",
    ]
    .into_iter()
    .collect();
    let mut deps = BTreeSet::new();
    for tok in body {
        if builtins.contains(tok.as_str())
            || tok == self_name
            || tok.parse::<i64>().is_ok()
            || tok.starts_with('"')
        {
            continue;
        }
        deps.insert(tok.clone());
    }
    deps.into_iter().collect()
}

/// Computes transitive `closure_hash` for every declaration inside a parsed workspace/module.
pub fn finalize_closures(decls: &mut [DeclRecord]) {
    let mut by_name: BTreeMap<String, String> = BTreeMap::new();
    for d in decls.iter() {
        by_name.insert(d.name.clone(), d.structural_hash.clone());
        by_name.insert(d.fq_name(), d.structural_hash.clone());
    }
    // Fixed-point propagate closure hashes (bounded by decls.len() + 1)
    for _ in 0..=decls.len() {
        let mut changed = false;
        let snapshot: BTreeMap<String, String> = decls
            .iter()
            .flat_map(|d| {
                [
                    (d.name.clone(), d.closure_hash.clone()),
                    (d.fq_name(), d.closure_hash.clone()),
                ]
            })
            .collect();
        for d in decls.iter_mut() {
            let base = if matches!(d.kind, DeclKind::Opaque | DeclKind::Variant) {
                &d.nominal_hash
            } else {
                &d.structural_hash
            };
            let mut dep_hashes: Vec<String> = d
                .deps
                .iter()
                .map(|dep| {
                    snapshot
                        .get(dep)
                        .cloned()
                        .unwrap_or_else(|| format!("ext:{dep}"))
                })
                .collect();
            dep_hashes.sort();
            let next = blake3_hex(
                "noble-closure/v1",
                format!("{base}::{}", dep_hashes.join(",")).as_bytes(),
            );
            if next != d.closure_hash {
                d.closure_hash = next;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

/// Scans a directory recursively for `.noble` and `.noble-contract` files and returns all records.
pub fn scan_workspace(root: &Path) -> Result<Vec<DeclRecord>, String> {
    let mut files = Vec::new();
    collect_files(root, &mut files)?;
    files.sort();
    let mut all = Vec::new();
    for file in files {
        let src = std::fs::read_to_string(&file)
            .map_err(|e| format!("failed reading {}: {e}", file.display()))?;
        if file.extension().and_then(|e| e.to_str()) == Some("noble-contract") {
            if let Some(rec) = parse_contract_file(&file, &src) {
                all.push(rec);
            }
        } else {
            all.extend(parse_module_file(&file, &src));
        }
    }
    finalize_closures(&mut all);
    Ok(all)
}

fn collect_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) -> Result<(), String> {
    if dir.is_file() {
        out.push(dir.to_path_buf());
        return Ok(());
    }
    let entries =
        std::fs::read_dir(dir).map_err(|e| format!("failed reading dir {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error: {e}"))?;
        let p = entry.path();
        if p.is_dir() {
            collect_files(&p, out)?;
        } else if matches!(
            p.extension().and_then(|e| e.to_str()),
            Some("noble" | "noble-contract")
        ) {
            out.push(p);
        }
    }
    Ok(())
}
