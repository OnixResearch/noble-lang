//! Untrusted Zero-Unsafe MCP JSON-RPC 2.0 Stdio Server (`mcp-server`).
//!
//! Direct Rust port of `tools/noble-mcp/server.mjs` and its 101+ assertion self-test suite.
//! Calls `noble-spec-dossier` (never JS `spec-breaker.mjs`), strictly confines all user-supplied
//! paths inside `repo_root_real`, enforces closed allowlists for skills/tools/Vermilion modules,
//! rejects oversized (> 1 MiB) lines with clean recovery, and never fabricates proof evidence.

use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::os::unix::fs::PermissionsExt;
use std::path::{Component, Path, PathBuf};
use std::process::Command;

use serde_json::{json, Map, Value};

pub const SERVER_NAME: &str = "noble-mcp";
pub const SERVER_VERSION: &str = "1.0.0";
pub const MCP_PROTOCOL_VERSION: &str = "2024-11-05";
pub const TRUST_ROLE: &str = "untrusted-mcp-adapter";
pub const MAX_MCP_LINE_BYTES: usize = 1_048_576;
pub const MAX_VERMILION_MODULES: usize = 16;

pub const SKILL_ALLOWLIST: [&str; 4] = [
    "noble-spec-authoring",
    "noble-nssa-synth",
    "noble-proof-scaling",
    "noble-boundary-audit",
];

pub const VERMILION_MODULE_ALLOWLIST: [&str; 9] = [
    "extent_math",
    "interval_math",
    "elf64_loader",
    "ca_fs",
    "cap_arena",
    "linear_ring",
    "mesh_proto",
    "pvh_pt_audit",
    "sip_loader",
];

const SKILL_URI_PREFIX: &str = "noble://skills/";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct McpRpcError {
    pub rpc_code: i64,
    pub error_code: &'static str,
    pub message: String,
}

impl McpRpcError {
    pub fn new(rpc_code: i64, error_code: &'static str, message: impl Into<String>) -> Self {
        Self {
            rpc_code,
            error_code,
            message: message.into(),
        }
    }
}

pub fn mcp_tools_schema() -> Value {
    json!([
        {
            "name": "noble_skill_list",
            "description": "List all bundled Noble AI agent skills from the closed allowlist with their descriptions and resource URIs.",
            "inputSchema": {
                "type": "object",
                "properties": {},
                "additionalProperties": false
            }
        },
        {
            "name": "noble_skill_get",
            "description": "Read the full SKILL.md markdown content of a bundled Noble AI agent skill by closed-allowlist name.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "name": {
                        "type": "string",
                        "enum": SKILL_ALLOWLIST,
                        "description": "Bundled skill name."
                    }
                },
                "required": ["name"],
                "additionalProperties": false
            }
        },
        {
            "name": "noble_spec_break",
            "description": "Run the adversarial spec red-team tool (noble-spec-dossier spec-breaker) on a confined dossier JSON, all committed dossiers, or --self-test.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "dossier": {
                        "type": "string",
                        "description": "Repo-confined path to a 4-layer dossier JSON file."
                    },
                    "all": {
                        "type": "boolean",
                        "description": "Audit all committed dossiers under tools/noble-spec-dossier/dossiers/."
                    },
                    "self_test": {
                        "type": "boolean",
                        "description": "Run spec-breaker adversarial detector self-test suite."
                    },
                    "max_score": {
                        "type": "integer",
                        "minimum": 0,
                        "maximum": 1000,
                        "description": "Optional vulnerability score threshold for --max-score."
                    }
                },
                "additionalProperties": false
            }
        },
        {
            "name": "noble_synth_check",
            "description": "Run the 1-2 ms dossier-driven counterexample checker (noble-synth-check --dossier <path> --ssa <path> --json) on repo-confined files.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "dossier": {
                        "type": "string",
                        "description": "Repo-confined path to a frozen dossier JSON file."
                    },
                    "ssa": {
                        "type": "string",
                        "description": "Repo-confined path to a Noble SSA (.nssa) source file."
                    },
                    "cases": {
                        "type": "integer",
                        "minimum": 1,
                        "maximum": 100000,
                        "description": "Optional randomized/boundary case count (--cases)."
                    }
                },
                "required": ["dossier", "ssa"],
                "additionalProperties": false
            }
        },
        {
            "name": "noble_tcb_hygiene",
            "description": "Run cargo xtask check-tcb-hygiene (static TCB & downward prod-LOC ratchet gates) and return structured pass/fail lines plus prod_loc.",
            "inputSchema": {
                "type": "object",
                "properties": {},
                "additionalProperties": false
            }
        },
        {
            "name": "noble_vermilion_status",
            "description": "Run cargo xtask verify-vermilion-core (Vermilion -> Lean 4 #vrml_audit probe with solver provenance) and return the structured JSON probe report.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "all_modules": {
                        "type": "boolean",
                        "default": false,
                        "description": "Pass --all-modules to probe all 9 noble-pcc-core modules."
                    },
                    "modules": {
                        "type": "array",
                        "minItems": 1,
                        "maxItems": MAX_VERMILION_MODULES,
                        "items": {
                            "type": "string",
                            "enum": VERMILION_MODULE_ALLOWLIST
                        },
                        "description": "Optional explicit subset of noble-pcc-core modules to probe (deduplicated, max 16)."
                    }
                },
                "additionalProperties": false
            }
        },
        {
            "name": "noble_ca_hash_ssa",
            "description": "Compute alpha-normalized canonical ssa_blake3 / merkle_blake3 for a repo-confined .nssa file via noble-lower merkle-hash.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "ssa": {
                        "type": "string",
                        "description": "Repo-confined path to a Noble SSA (.nssa) source file."
                    }
                },
                "required": ["ssa"],
                "additionalProperties": false
            }
        },
        {
            "name": "noble_guard_nssa",
            "description": "Run the <50ms shift-left .nssa structural guard, canonical BLAKE3 kernel fingerprinter, optional FastVC pre-check, and optional Valence proof-cache early-cutoff lookup on a repo-confined .nssa file (static preflight only; never admits execution or fabricates proofs).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "ssa": {
                        "type": "string",
                        "description": "Repo-confined path to a Noble SSA (.nssa) source file."
                    },
                    "fastvc": {
                        "type": "boolean",
                        "default": false,
                        "description": "Run deterministic <50ms FastVC bounds/overflow/CT-taint/invariant pre-check."
                    },
                    "cache_path": {
                        "type": "string",
                        "description": "Optional repo-confined path to a valence.verification-cache.v1 JSON file for early-cutoff lookup."
                    }
                },
                "required": ["ssa"],
                "additionalProperties": false
            }
        }
    ])
}

#[derive(Clone, Debug)]
pub struct ConfinedPath {
    pub abs_path: PathBuf,
    pub rel_path: String,
}

fn assert_allowed_keys<'a>(
    val: &'a Value,
    allowed: &[&str],
    context: &str,
) -> Result<&'a Map<String, Value>, McpRpcError> {
    let Some(obj) = val.as_object() else {
        return Err(McpRpcError::new(
            -32602,
            "E_MCP_INVALID_ARGS",
            format!("{context} arguments must be a JSON object"),
        ));
    };
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(McpRpcError::new(
                -32602,
                "E_MCP_UNKNOWN_ARG",
                format!("Unknown argument \"{key}\" for {context}"),
            ));
        }
    }
    Ok(obj)
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// Strictly confines a user-supplied file path inside `repo_root_real`.
pub fn confine_repo_path(
    raw_path: &str,
    repo_root_real: &Path,
    expected_extensions: Option<&[&str]>,
) -> Result<ConfinedPath, McpRpcError> {
    if raw_path.trim().is_empty() {
        return Err(McpRpcError::new(
            -32602,
            "E_MCP_INVALID_PATH",
            "Path must be a non-empty string",
        ));
    }
    if raw_path.contains('\0') {
        return Err(McpRpcError::new(
            -32602,
            "E_MCP_INVALID_PATH",
            "NUL byte is forbidden in path",
        ));
    }
    let normalized_slashes = raw_path.replace('\\', "/");
    if normalized_slashes.split('/').any(|seg| seg == "..") {
        return Err(McpRpcError::new(
            -32602,
            "E_MCP_PATH_TRAVERSAL",
            format!("Path traversal (\"..\") is forbidden: {raw_path}"),
        ));
    }

    let candidate = if Path::new(raw_path).is_absolute() {
        normalize_lexical(Path::new(raw_path))
    } else {
        normalize_lexical(&repo_root_real.join(raw_path))
    };

    match candidate.strip_prefix(repo_root_real) {
        Ok(rel) if !rel.as_os_str().is_empty() => {}
        _ => {
            return Err(McpRpcError::new(
                -32602,
                "E_MCP_PATH_OUTSIDE_REPO",
                format!("Path escapes repository root: {raw_path}"),
            ));
        }
    }

    let real_target = fs::canonicalize(&candidate).map_err(|_| {
        McpRpcError::new(
            -32602,
            "E_MCP_PATH_NOT_FOUND",
            format!("File does not exist inside repository: {raw_path}"),
        )
    })?;

    let rel_real = match real_target.strip_prefix(repo_root_real) {
        Ok(rel) if !rel.as_os_str().is_empty() => rel,
        _ => {
            return Err(McpRpcError::new(
                -32602,
                "E_MCP_SYMLINK_ESCAPE",
                format!("Resolved realpath escapes repository root: {raw_path}"),
            ));
        }
    };

    let meta = fs::metadata(&real_target).map_err(|_| {
        McpRpcError::new(
            -32602,
            "E_MCP_PATH_NOT_FOUND",
            format!("File does not exist inside repository: {raw_path}"),
        )
    })?;
    if !meta.is_file() {
        return Err(McpRpcError::new(
            -32602,
            "E_MCP_NOT_A_FILE",
            format!("Target path must be a regular file: {raw_path}"),
        ));
    }

    let rel_str = rel_real.to_string_lossy().replace('\\', "/");
    if let Some(exts) = expected_extensions {
        if !exts.is_empty() && !exts.iter().any(|ext| rel_str.ends_with(ext)) {
            return Err(McpRpcError::new(
                -32602,
                "E_MCP_INVALID_EXTENSION",
                format!("File must end with one of [{}]: {rel_str}", exts.join(", ")),
            ));
        }
    }

    Ok(ConfinedPath {
        abs_path: real_target,
        rel_path: rel_str,
    })
}

fn parse_skill_frontmatter(markdown: &str) -> (String, String) {
    let rest = if let Some(r) = markdown.strip_prefix("---\r\n") {
        r
    } else if let Some(r) = markdown.strip_prefix("---\n") {
        r
    } else {
        return (String::new(), String::new());
    };
    let end = rest
        .find("\r\n---\r\n")
        .or_else(|| rest.find("\n---\n"))
        .or_else(|| rest.find("\n---\r\n"));
    let Some(end_idx) = end else {
        return (String::new(), String::new());
    };
    let mut name = String::new();
    let mut desc = String::new();
    for line in rest[..end_idx].lines() {
        if let Some((k, v)) = line.split_once(':') {
            let key = k.trim();
            let mut val = v.trim();
            if (val.starts_with('"') && val.ends_with('"') && val.len() >= 2)
                || (val.starts_with('\'') && val.ends_with('\'') && val.len() >= 2)
            {
                val = &val[1..val.len() - 1];
            }
            if key == "name" {
                name = val.to_string();
            } else if key == "description" {
                desc = val.to_string();
            }
        }
    }
    (name, desc)
}

#[derive(Clone, Debug)]
struct BundledSkill {
    name: String,
    description: String,
    uri: String,
    path: String,
    content: String,
}

fn read_bundled_skill(name: &str, repo_root_real: &Path) -> Result<BundledSkill, McpRpcError> {
    if !SKILL_ALLOWLIST.contains(&name) {
        return Err(McpRpcError::new(
            -32602,
            "E_MCP_UNKNOWN_SKILL",
            format!(
                "Unknown skill \"{name}\". Allowed skills: {}",
                SKILL_ALLOWLIST.join(", ")
            ),
        ));
    }
    let rel_path = format!("skills/{name}/SKILL.md");
    let skills_root = repo_root_real.join("skills");
    let skill_dir = skills_root.join(name);
    let skill_file = skill_dir.join("SKILL.md");

    let skills_root_lstat = fs::symlink_metadata(&skills_root).map_err(|_| {
        McpRpcError::new(
            -32602,
            "E_MCP_SKILL_MISSING",
            format!("Bundled skill file not found: {rel_path}"),
        )
    })?;
    let dir_lstat = fs::symlink_metadata(&skill_dir).map_err(|_| {
        McpRpcError::new(
            -32602,
            "E_MCP_SKILL_MISSING",
            format!("Bundled skill file not found: {rel_path}"),
        )
    })?;
    let file_lstat = fs::symlink_metadata(&skill_file).map_err(|_| {
        McpRpcError::new(
            -32602,
            "E_MCP_SKILL_MISSING",
            format!("Bundled skill file not found: {rel_path}"),
        )
    })?;

    if skills_root_lstat.file_type().is_symlink()
        || !skills_root_lstat.file_type().is_dir()
        || dir_lstat.file_type().is_symlink()
        || !dir_lstat.file_type().is_dir()
        || file_lstat.file_type().is_symlink()
        || !file_lstat.file_type().is_file()
    {
        return Err(McpRpcError::new(
            -32602,
            "E_MCP_SYMLINK_ESCAPE",
            format!(
                "Bundled skill must be a non-symlink regular file under non-symlink skills/: {rel_path}"
            ),
        ));
    }

    let confined = confine_repo_path(&rel_path, repo_root_real, Some(&[".md"]))?;
    let content = fs::read_to_string(&confined.abs_path).map_err(|e| {
        McpRpcError::new(
            -32000,
            "E_MCP_IO",
            format!("Failed reading skill {rel_path}: {e}"),
        )
    })?;
    let (_fm_name, description) = parse_skill_frontmatter(&content);
    Ok(BundledSkill {
        name: name.to_string(),
        description,
        uri: format!("{SKILL_URI_PREFIX}{name}"),
        path: confined.rel_path,
        content,
    })
}

fn is_executable_file(path: &Path) -> bool {
    let Ok(meta) = fs::metadata(path) else {
        return false;
    };
    meta.is_file() && (meta.permissions().mode() & 0o111) != 0
}

pub fn locate_workspace_binary(bin_name: &str, repo_root_real: &Path) -> Option<PathBuf> {
    let mut candidates = Vec::new();
    if let Ok(exe) = env::current_exe() {
        if let Some(dir) = exe.parent() {
            candidates.push(dir.join(bin_name));
            if let Some(parent) = dir.parent() {
                candidates.push(parent.join(bin_name));
            }
        }
    }
    if let Ok(target_dir) = env::var("CARGO_TARGET_DIR") {
        candidates.push(PathBuf::from(&target_dir).join("release").join(bin_name));
        candidates.push(PathBuf::from(&target_dir).join("debug").join(bin_name));
    }
    candidates.push(repo_root_real.join("target/release").join(bin_name));
    candidates.push(repo_root_real.join("target/debug").join(bin_name));
    if let Ok(home) = env::var("HOME") {
        candidates.push(PathBuf::from(&home).join(".cargo-target/release").join(bin_name));
        candidates.push(PathBuf::from(&home).join(".cargo-target/debug").join(bin_name));
    }

    for cand in candidates {
        if is_executable_file(&cand) {
            return Some(cand);
        }
    }
    if let Ok(path_env) = env::var("PATH") {
        for dir in env::split_paths(&path_env) {
            let cand = dir.join(bin_name);
            if is_executable_file(&cand) {
                return Some(cand);
            }
        }
    }
    None
}

struct SubprocessOutput {
    exit_code: i32,
    stdout: String,
    stderr: String,
    spawn_error: Option<String>,
}

fn run_subprocess(cmd: &Path, args: &[String], cwd: &Path) -> SubprocessOutput {
    match Command::new(cmd).args(args).current_dir(cwd).output() {
        Ok(out) => SubprocessOutput {
            exit_code: out.status.code().unwrap_or(-1),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            spawn_error: None,
        },
        Err(e) => SubprocessOutput {
            exit_code: -1,
            stdout: String::new(),
            stderr: String::new(),
            spawn_error: Some(e.to_string()),
        },
    }
}

fn try_parse_json(raw: &str) -> Option<Value> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return None;
    }
    serde_json::from_str(trimmed).ok()
}

pub fn make_oversized_line_error(max_line_bytes: usize) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": null,
        "error": {
            "code": -32600,
            "message": format!("Invalid Request: JSON-RPC line exceeds maximum allowed size ({max_line_bytes} bytes)"),
            "data": {
                "error_code": "E_MCP_LINE_TOO_LARGE",
                "max_line_bytes": max_line_bytes
            }
        }
    })
}

pub struct NobleMcpServer {
    pub repo_root_real: PathBuf,
}

impl NobleMcpServer {
    pub fn new(repo_root: &Path) -> Result<Self, String> {
        let real = fs::canonicalize(repo_root)
            .map_err(|e| format!("failed canonicalizing repo root {}: {e}", repo_root.display()))?;
        Ok(Self {
            repo_root_real: real,
        })
    }

    fn tool_skill_list(&self, args: &Value) -> Result<Value, McpRpcError> {
        assert_allowed_keys(args, &[], "noble_skill_list")?;
        let mut skills = Vec::with_capacity(SKILL_ALLOWLIST.len());
        for name in SKILL_ALLOWLIST {
            let s = read_bundled_skill(name, &self.repo_root_real)?;
            skills.push(json!({
                "name": s.name,
                "description": s.description,
                "uri": s.uri,
                "path": s.path,
            }));
        }
        Ok(json!({
            "trust_role": TRUST_ROLE,
            "count": skills.len(),
            "skills": skills,
        }))
    }

    fn tool_skill_get(&self, args: &Value) -> Result<Value, McpRpcError> {
        let obj = assert_allowed_keys(args, &["name"], "noble_skill_get")?;
        let Some(name) = obj.get("name").and_then(Value::as_str) else {
            return Err(McpRpcError::new(
                -32602,
                "E_MCP_INVALID_ARGS",
                "noble_skill_get requires string \"name\"",
            ));
        };
        let s = read_bundled_skill(name, &self.repo_root_real)?;
        Ok(json!({
            "trust_role": TRUST_ROLE,
            "name": s.name,
            "description": s.description,
            "uri": s.uri,
            "path": s.path,
            "content": s.content,
        }))
    }

    fn tool_spec_break(&self, args: &Value) -> Result<Value, McpRpcError> {
        let obj = assert_allowed_keys(
            args,
            &["dossier", "all", "self_test", "max_score"],
            "noble_spec_break",
        )?;
        let has_dossier = obj.contains_key("dossier");
        if let Some(v) = obj.get("all") {
            if !v.is_boolean() {
                return Err(McpRpcError::new(
                    -32602,
                    "E_MCP_INVALID_ARGS",
                    "\"all\" must be a boolean",
                ));
            }
        }
        if let Some(v) = obj.get("self_test") {
            if !v.is_boolean() {
                return Err(McpRpcError::new(
                    -32602,
                    "E_MCP_INVALID_ARGS",
                    "\"self_test\" must be a boolean",
                ));
            }
        }
        let has_all = obj.get("all").and_then(Value::as_bool) == Some(true);
        let has_self_test = obj.get("self_test").and_then(Value::as_bool) == Some(true);
        let mode_count = usize::from(has_dossier) + usize::from(has_all) + usize::from(has_self_test);
        if mode_count != 1 {
            return Err(McpRpcError::new(
                -32602,
                "E_MCP_INVALID_ARGS",
                "noble_spec_break requires exactly one of: dossier, all: true, or self_test: true",
            ));
        }

        let max_score = match obj.get("max_score") {
            None => None,
            Some(v) => match v.as_u64() {
                Some(n) if n <= 1000 => Some(n as u32),
                _ => {
                    return Err(McpRpcError::new(
                        -32602,
                        "E_MCP_INVALID_ARGS",
                        "\"max_score\" must be an integer between 0 and 1000",
                    ));
                }
            },
        };

        let mut cli_args = vec!["spec-breaker".to_string()];
        let (mode, target_rel, target_abs) = if has_self_test {
            cli_args.push("--self-test".to_string());
            cli_args.push("--json".to_string());
            ("self_test", None, None)
        } else if has_all {
            cli_args.push("--all".to_string());
            cli_args.push("--json".to_string());
            ("all", None, None)
        } else {
            let raw = obj.get("dossier").and_then(Value::as_str).unwrap_or("");
            let confined = confine_repo_path(raw, &self.repo_root_real, Some(&[".json"]))?;
            cli_args.push("--dossier".to_string());
            cli_args.push(confined.abs_path.to_string_lossy().into_owned());
            cli_args.push("--json".to_string());
            ("dossier", Some(confined.rel_path), Some(confined.abs_path))
        };

        if let Some(ms) = max_score {
            cli_args.push("--max-score".to_string());
            cli_args.push(ms.to_string());
        }

        // Prefer the `noble-spec-dossier` binary when available; otherwise execute in-process
        // via `noble_spec_dossier::spec_breaker` with identical JSON output!
        if let Some(bin) = locate_workspace_binary("noble-spec-dossier", &self.repo_root_real) {
            let run = run_subprocess(&bin, &cli_args, &self.repo_root_real);
            let parsed = try_parse_json(&run.stdout);
            let mut out = Map::new();
            out.insert("trust_role".to_string(), json!(TRUST_ROLE));
            out.insert("mode".to_string(), json!(mode));
            out.insert("dossier".to_string(), json!(target_rel));
            out.insert("exit_code".to_string(), json!(run.exit_code));
            out.insert("ok".to_string(), json!(run.exit_code == 0 && parsed.is_some()));
            out.insert("report".to_string(), parsed.unwrap_or(Value::Null));
            if !run.stderr.trim().is_empty() {
                out.insert("stderr".to_string(), json!(run.stderr.trim()));
            }
            if let Some(se) = run.spawn_error {
                out.insert("spawn_error".to_string(), json!(se));
            }
            return Ok(Value::Object(out));
        }

        let dossiers_dir = self.repo_root_real.join("tools/noble-spec-dossier/dossiers");
        match mode {
            "self_test" => {
                match noble_spec_dossier::spec_breaker::run_spec_breaker_self_test(&dossiers_dir, true) {
                    Ok(summary) => {
                        let ok = summary.passed;
                        let report = serde_json::to_value(&summary).unwrap_or(Value::Null);
                        Ok(json!({
                            "trust_role": TRUST_ROLE,
                            "mode": mode,
                            "dossier": Value::Null,
                            "exit_code": if ok { 0 } else { 1 },
                            "ok": ok,
                            "report": report,
                        }))
                    }
                    Err(e) => Ok(json!({
                        "trust_role": TRUST_ROLE,
                        "mode": mode,
                        "dossier": Value::Null,
                        "exit_code": 2,
                        "ok": false,
                        "report": Value::Null,
                        "stderr": e,
                    })),
                }
            }
            "all" => {
                match noble_spec_dossier::spec_breaker::list_committed_dossiers(&dossiers_dir) {
                    Ok(files) => {
                        let mut reports = Vec::with_capacity(files.len());
                        for f in &files {
                            match noble_spec_dossier::spec_breaker::audit_dossier_file(f) {
                                Ok(r) => reports.push(r),
                                Err(e) => {
                                    return Ok(json!({
                                        "trust_role": TRUST_ROLE,
                                        "mode": mode,
                                        "dossier": Value::Null,
                                        "exit_code": 2,
                                        "ok": false,
                                        "report": Value::Null,
                                        "stderr": e,
                                    }));
                                }
                            }
                        }
                        let all_integrity = reports.iter().all(|r| r.integrity_verified);
                        let total_blocking: usize =
                            reports.iter().map(|r| r.blocking_findings_count).sum();
                        let ok = all_integrity && total_blocking == 0;
                        let report = json!({
                            "schema": noble_spec_dossier::spec_breaker::BATCH_SCHEMA,
                            "trust_role": noble_spec_dossier::spec_breaker::TRUST_ROLE,
                            "dossiers_audited": reports.len(),
                            "all_integrity_verified": all_integrity,
                            "total_blocking_findings": total_blocking,
                            "reports": reports,
                        });
                        Ok(json!({
                            "trust_role": TRUST_ROLE,
                            "mode": mode,
                            "dossier": Value::Null,
                            "exit_code": if ok { 0 } else { 1 },
                            "ok": ok,
                            "report": report,
                        }))
                    }
                    Err(e) => Ok(json!({
                        "trust_role": TRUST_ROLE,
                        "mode": mode,
                        "dossier": Value::Null,
                        "exit_code": 2,
                        "ok": false,
                        "report": Value::Null,
                        "stderr": e,
                    })),
                }
            }
            _ => {
                let abs = target_abs.expect("dossier path verified");
                match noble_spec_dossier::spec_breaker::audit_dossier_file(&abs) {
                    Ok(report) => {
                        let over_budget = max_score.is_some_and(|m| report.vulnerability_score > m);
                        let ok = report.integrity_verified
                            && report.blocking_findings_count == 0
                            && !over_budget;
                        Ok(json!({
                            "trust_role": TRUST_ROLE,
                            "mode": mode,
                            "dossier": target_rel,
                            "exit_code": if ok { 0 } else { 1 },
                            "ok": ok,
                            "report": report,
                        }))
                    }
                    Err(e) => Ok(json!({
                        "trust_role": TRUST_ROLE,
                        "mode": mode,
                        "dossier": target_rel,
                        "exit_code": 2,
                        "ok": false,
                        "report": Value::Null,
                        "stderr": e,
                    })),
                }
            }
        }
    }

    fn tool_synth_check(&self, args: &Value) -> Result<Value, McpRpcError> {
        let obj = assert_allowed_keys(args, &["dossier", "ssa", "cases"], "noble_synth_check")?;
        let raw_dossier = obj.get("dossier").and_then(Value::as_str).unwrap_or("");
        let raw_ssa = obj.get("ssa").and_then(Value::as_str).unwrap_or("");
        let confined_dossier =
            confine_repo_path(raw_dossier, &self.repo_root_real, Some(&[".json"]))?;
        let confined_ssa = confine_repo_path(raw_ssa, &self.repo_root_real, Some(&[".nssa"]))?;

        let mut cli_args = vec![
            "--dossier".to_string(),
            confined_dossier.abs_path.to_string_lossy().into_owned(),
            "--ssa".to_string(),
            confined_ssa.abs_path.to_string_lossy().into_owned(),
            "--json".to_string(),
        ];
        if let Some(v) = obj.get("cases") {
            match v.as_u64() {
                Some(n) if (1..=100_000).contains(&n) => {
                    cli_args.push("--cases".to_string());
                    cli_args.push(n.to_string());
                }
                _ => {
                    return Err(McpRpcError::new(
                        -32602,
                        "E_MCP_INVALID_ARGS",
                        "\"cases\" must be an integer between 1 and 100000",
                    ));
                }
            }
        }

        let Some(bin_path) = locate_workspace_binary("noble-synth-check", &self.repo_root_real)
        else {
            return Ok(json!({
                "trust_role": TRUST_ROLE,
                "available": false,
                "ok": false,
                "error_code": "E_TOOL_NOT_BUILT",
                "message": "noble-synth-check binary is not built yet",
                "build_hint": "cargo build --locked --release --workspace --bins",
                "dossier": confined_dossier.rel_path,
                "ssa": confined_ssa.rel_path,
            }));
        };

        let run = run_subprocess(&bin_path, &cli_args, &self.repo_root_real);
        let parsed = try_parse_json(&run.stdout);
        let mut out = Map::new();
        out.insert("trust_role".to_string(), json!(TRUST_ROLE));
        out.insert("available".to_string(), json!(true));
        out.insert("dossier".to_string(), json!(confined_dossier.rel_path));
        out.insert("ssa".to_string(), json!(confined_ssa.rel_path));
        out.insert("exit_code".to_string(), json!(run.exit_code));
        out.insert("ok".to_string(), json!(run.exit_code == 0));
        out.insert("report".to_string(), parsed.clone().unwrap_or(Value::Null));
        if parsed.is_none() && !run.stdout.trim().is_empty() {
            out.insert("stdout".to_string(), json!(run.stdout.trim()));
        }
        if !run.stderr.trim().is_empty() {
            out.insert("stderr".to_string(), json!(run.stderr.trim()));
        }
        if let Some(se) = run.spawn_error {
            out.insert("spawn_error".to_string(), json!(se));
        }
        Ok(Value::Object(out))
    }

    fn run_xtask(&self, subcommand: &str, extra_args: &[String]) -> SubprocessOutput {
        if let Some(xtask_bin) = locate_workspace_binary("xtask", &self.repo_root_real) {
            let mut args = Vec::with_capacity(1 + extra_args.len());
            args.push(subcommand.to_string());
            args.extend(extra_args.iter().cloned());
            return run_subprocess(&xtask_bin, &args, &self.repo_root_real);
        }
        let mut args = Vec::with_capacity(2 + extra_args.len());
        args.push("xtask".to_string());
        args.push(subcommand.to_string());
        args.extend(extra_args.iter().cloned());
        run_subprocess(Path::new("cargo"), &args, &self.repo_root_real)
    }

    fn tool_tcb_hygiene(&self, args: &Value) -> Result<Value, McpRpcError> {
        assert_allowed_keys(args, &[], "noble_tcb_hygiene")?;
        let run = self.run_xtask("check-tcb-hygiene", &[]);
        let combined = format!("{}\n{}", run.stdout, run.stderr);
        let mut passed = Vec::new();
        let mut failed = Vec::new();
        let mut prod_loc: Option<u64> = None;
        let mut prod_loc_ceiling: Option<u64> = None;
        let mut total_loc: Option<u64> = None;
        let mut pcc_files: Option<u64> = None;
        let mut saw_all_passed = false;

        for line in combined.lines().map(str::trim).filter(|l| !l.is_empty()) {
            if line == "ALL_TCB_HYGIENE_GATES_PASSED" {
                saw_all_passed = true;
            } else if let Some(msg) = line.strip_prefix("[TCB-HYGIENE PASS]") {
                let msg = msg.trim().to_string();
                if let Some((p, c, t, f)) = parse_hygiene_loc_line(&msg) {
                    prod_loc = Some(p);
                    prod_loc_ceiling = Some(c);
                    total_loc = Some(t);
                    pcc_files = Some(f);
                }
                passed.push(msg);
            } else if let Some(msg) = line.strip_prefix("[TCB-HYGIENE FAIL]") {
                failed.push(msg.trim().to_string());
            }
        }

        let all_passed = run.exit_code == 0 && failed.is_empty() && saw_all_passed;
        let mut out = Map::new();
        out.insert("trust_role".to_string(), json!(TRUST_ROLE));
        out.insert("ok".to_string(), json!(all_passed));
        out.insert("exit_code".to_string(), json!(run.exit_code));
        out.insert("passed_count".to_string(), json!(passed.len()));
        out.insert("failed_count".to_string(), json!(failed.len()));
        out.insert("passed".to_string(), json!(passed));
        out.insert("failed".to_string(), json!(failed));
        out.insert("prod_loc".to_string(), json!(prod_loc));
        out.insert("prod_loc_ceiling".to_string(), json!(prod_loc_ceiling));
        out.insert("total_loc".to_string(), json!(total_loc));
        out.insert("pcc_files".to_string(), json!(pcc_files));
        if let Some(se) = run.spawn_error {
            out.insert("spawn_error".to_string(), json!(se));
        }
        Ok(Value::Object(out))
    }

    fn tool_vermilion_status(&self, args: &Value) -> Result<Value, McpRpcError> {
        let obj = assert_allowed_keys(args, &["all_modules", "modules"], "noble_vermilion_status")?;
        if let Some(v) = obj.get("all_modules") {
            if !v.is_boolean() {
                return Err(McpRpcError::new(
                    -32602,
                    "E_MCP_INVALID_ARGS",
                    "\"all_modules\" must be a boolean",
                ));
            }
        }
        let all_modules = obj.get("all_modules").and_then(Value::as_bool) == Some(true);
        if all_modules && obj.contains_key("modules") {
            return Err(McpRpcError::new(
                -32602,
                "E_MCP_INVALID_ARGS",
                "Pass either \"all_modules: true\" or \"modules\", not both",
            ));
        }

        let mut cli_args = Vec::new();
        if all_modules {
            cli_args.push("--all-modules".to_string());
        } else if let Some(mods_val) = obj.get("modules") {
            let Some(arr) = mods_val.as_array() else {
                return Err(McpRpcError::new(
                    -32602,
                    "E_MCP_INVALID_ARGS",
                    "\"modules\" must be a non-empty array of allowed module names",
                ));
            };
            if arr.is_empty() {
                return Err(McpRpcError::new(
                    -32602,
                    "E_MCP_INVALID_ARGS",
                    "\"modules\" must be a non-empty array of allowed module names",
                ));
            }
            if arr.len() > MAX_VERMILION_MODULES {
                return Err(McpRpcError::new(
                    -32602,
                    "E_MCP_TOO_MANY_MODULES",
                    format!(
                        "\"modules\" array length ({}) exceeds maximum ({MAX_VERMILION_MODULES})",
                        arr.len()
                    ),
                ));
            }
            let mut seen = BTreeSet::new();
            let mut deduped = Vec::new();
            for m in arr {
                let Some(s) = m.as_str() else {
                    return Err(McpRpcError::new(
                        -32602,
                        "E_MCP_UNKNOWN_MODULE",
                        format!(
                            "Unknown Vermilion module \"{m}\". Allowed: {}",
                            VERMILION_MODULE_ALLOWLIST.join(", ")
                        ),
                    ));
                };
                if !VERMILION_MODULE_ALLOWLIST.contains(&s) {
                    return Err(McpRpcError::new(
                        -32602,
                        "E_MCP_UNKNOWN_MODULE",
                        format!(
                            "Unknown Vermilion module \"{s}\". Allowed: {}",
                            VERMILION_MODULE_ALLOWLIST.join(", ")
                        ),
                    ));
                }
                if seen.insert(s) {
                    deduped.push(s);
                }
            }
            cli_args.push("--modules".to_string());
            cli_args.push(deduped.join(","));
        }

        let run = self.run_xtask("verify-vermilion-core", &cli_args);
        let parsed = try_parse_json(&run.stdout);
        let mut out = Map::new();
        out.insert("trust_role".to_string(), json!(TRUST_ROLE));
        out.insert("exit_code".to_string(), json!(run.exit_code));
        out.insert("ok".to_string(), json!(run.exit_code == 0 && parsed.is_some()));
        out.insert("report".to_string(), parsed.unwrap_or(Value::Null));
        if !run.stderr.trim().is_empty() {
            out.insert("stderr".to_string(), json!(run.stderr.trim()));
        }
        if let Some(se) = run.spawn_error {
            out.insert("spawn_error".to_string(), json!(se));
        }
        Ok(Value::Object(out))
    }

    fn tool_ca_hash_ssa(&self, args: &Value) -> Result<Value, McpRpcError> {
        let obj = assert_allowed_keys(args, &["ssa"], "noble_ca_hash_ssa")?;
        let raw_ssa = obj.get("ssa").and_then(Value::as_str).unwrap_or("");
        let confined_ssa = confine_repo_path(raw_ssa, &self.repo_root_real, Some(&[".nssa"]))?;

        let Some(bin_path) = locate_workspace_binary("noble-lower", &self.repo_root_real) else {
            return Ok(json!({
                "trust_role": TRUST_ROLE,
                "available": false,
                "ok": false,
                "error_code": "E_TOOL_NOT_BUILT",
                "message": "noble-lower binary is not built yet",
                "build_hint": "cargo build --locked --release -p noble-lower --bin noble-lower",
                "ssa": confined_ssa.rel_path,
            }));
        };

        let run = run_subprocess(
            &bin_path,
            &[
                "merkle-hash".to_string(),
                confined_ssa.abs_path.to_string_lossy().into_owned(),
            ],
            &self.repo_root_real,
        );
        let parsed = try_parse_json(&run.stdout);
        let ssa_blake3 = parsed.as_ref().and_then(|p| {
            p.get("module_merkle_blake3")
                .or_else(|| p.get("ssa_blake3"))
                .or_else(|| p.get("merkle_blake3"))
                .and_then(Value::as_str)
                .map(str::to_string)
        });

        let mut out = Map::new();
        out.insert("trust_role".to_string(), json!(TRUST_ROLE));
        out.insert("available".to_string(), json!(true));
        out.insert("ssa".to_string(), json!(confined_ssa.rel_path));
        out.insert("exit_code".to_string(), json!(run.exit_code));
        out.insert("ok".to_string(), json!(run.exit_code == 0 && parsed.is_some()));
        out.insert("ssa_blake3".to_string(), json!(ssa_blake3));
        out.insert("report".to_string(), parsed.clone().unwrap_or(Value::Null));
        if parsed.is_none() && !run.stdout.trim().is_empty() {
            out.insert("stdout".to_string(), json!(run.stdout.trim()));
        }
        if !run.stderr.trim().is_empty() {
            out.insert("stderr".to_string(), json!(run.stderr.trim()));
        }
        if let Some(se) = run.spawn_error {
            out.insert("spawn_error".to_string(), json!(se));
        }
        Ok(Value::Object(out))
    }

    fn tool_guard_nssa(&self, args: &Value) -> Result<Value, McpRpcError> {
        let obj = assert_allowed_keys(args, &["ssa", "fastvc", "cache_path"], "noble_guard_nssa")?;
        let raw_ssa = obj.get("ssa").and_then(Value::as_str).unwrap_or("");
        let confined_ssa = confine_repo_path(raw_ssa, &self.repo_root_real, Some(&[".nssa"]))?;

        let run_fastvc = match obj.get("fastvc") {
            None => false,
            Some(v) => match v.as_bool() {
                Some(b) => b,
                None => {
                    return Err(McpRpcError::new(
                        -32602,
                        "E_MCP_INVALID_ARGS",
                        "\"fastvc\" must be a boolean",
                    ));
                }
            },
        };

        let (cache_rel, parsed_cache) = match obj.get("cache_path") {
            None => (None, None),
            Some(v) => {
                let Some(raw_cache) = v.as_str() else {
                    return Err(McpRpcError::new(
                        -32602,
                        "E_MCP_INVALID_ARGS",
                        "\"cache_path\" must be a string path",
                    ));
                };
                let confined_cache =
                    confine_repo_path(raw_cache, &self.repo_root_real, Some(&[".json"]))?;
                let cmeta = fs::metadata(&confined_cache.abs_path).map_err(|e| {
                    McpRpcError::new(
                        -32000,
                        "E_MCP_IO",
                        format!("Failed inspecting {}: {e}", confined_cache.rel_path),
                    )
                })?;
                if cmeta.len() > crate::valence_bridge::MAX_VALENCE_CACHE_BYTES {
                    return Err(McpRpcError::new(
                        -32602,
                        "E_MCP_FILE_TOO_LARGE",
                        format!(
                            "Cache file {} ({} bytes) exceeds maximum allowed size ({} bytes)",
                            confined_cache.rel_path,
                            cmeta.len(),
                            crate::valence_bridge::MAX_VALENCE_CACHE_BYTES
                        ),
                    ));
                }
                let raw_cache_json = fs::read_to_string(&confined_cache.abs_path).map_err(|e| {
                    McpRpcError::new(
                        -32000,
                        "E_MCP_IO",
                        format!("Failed reading {}: {e}", confined_cache.rel_path),
                    )
                })?;
                let validated =
                    crate::valence_bridge::parse_and_validate_valence_cache_json(&raw_cache_json)
                        .map_err(|e| McpRpcError::new(-32602, e.code, e.message))?;
                (Some(confined_cache.rel_path), Some(validated))
            }
        };

        let meta = fs::metadata(&confined_ssa.abs_path).map_err(|e| {
            McpRpcError::new(
                -32000,
                "E_MCP_IO",
                format!("Failed inspecting {}: {e}", confined_ssa.rel_path),
            )
        })?;
        if meta.len() > crate::valence_bridge::MAX_GUARD_NSSA_BYTES {
            return Err(McpRpcError::new(
                -32602,
                "E_MCP_FILE_TOO_LARGE",
                format!(
                    "File {} ({} bytes) exceeds maximum allowed size ({} bytes)",
                    confined_ssa.rel_path,
                    meta.len(),
                    crate::valence_bridge::MAX_GUARD_NSSA_BYTES
                ),
            ));
        }

        let source = fs::read_to_string(&confined_ssa.abs_path).map_err(|e| {
            McpRpcError::new(
                -32000,
                "E_MCP_IO",
                format!("Failed reading {}: {e}", confined_ssa.rel_path),
            )
        })?;
        let report = crate::valence_bridge::guard_nssa_with_fastvc_and_cache(
            &confined_ssa.rel_path,
            &source,
            run_fastvc,
            parsed_cache.as_ref(),
        )
        .map_err(|e| McpRpcError::new(-32602, e.code, e.message))?;

        let mut out = Map::new();
        out.insert("trust_role".to_string(), json!(TRUST_ROLE));
        out.insert("execution_admitted".to_string(), json!(false));
        out.insert("proof_replayed".to_string(), json!(false));
        out.insert("ssa".to_string(), json!(confined_ssa.rel_path));
        out.insert("fastvc_enabled".to_string(), json!(run_fastvc));
        if let Some(cp) = cache_rel {
            out.insert("cache_path".to_string(), json!(cp));
        }
        out.insert("ok".to_string(), json!(report.ok));
        out.insert("report".to_string(), json!(report));
        Ok(Value::Object(out))
    }

    pub fn handle_json_rpc_message(&self, msg: &Value) -> Option<Value> {
        let Some(obj) = msg.as_object() else {
            return Some(json!({
                "jsonrpc": "2.0",
                "id": null,
                "error": {
                    "code": -32600,
                    "message": "Invalid Request: JSON-RPC message must be an object"
                }
            }));
        };

        let has_id = obj.contains_key("id");
        let id = obj.get("id").cloned().unwrap_or(Value::Null);
        if has_id && !id.is_null() && !id.is_string() && !id.is_number() {
            return Some(json!({
                "jsonrpc": "2.0",
                "id": null,
                "error": {
                    "code": -32600,
                    "message": "Invalid Request: \"id\" must be string, number, or null"
                }
            }));
        }

        let jsonrpc_ok = obj.get("jsonrpc").and_then(Value::as_str) == Some("2.0");
        let method = obj
            .get("method")
            .and_then(Value::as_str)
            .filter(|m| !m.trim().is_empty());
        let Some(method) = (if jsonrpc_ok { method } else { None }) else {
            return Some(json!({
                "jsonrpc": "2.0",
                "id": id,
                "error": {
                    "code": -32600,
                    "message": "Invalid Request: requires jsonrpc=\"2.0\" and non-empty string method"
                }
            }));
        };

        let default_params = Value::Object(Map::new());
        let raw_params = obj.get("params").unwrap_or(&default_params);
        if !raw_params.is_object() {
            return Some(json!({
                "jsonrpc": "2.0",
                "id": id,
                "error": {
                    "code": -32602,
                    "message": "Invalid params: \"params\" must be an object"
                }
            }));
        }

        if !has_id && matches!(method, "notifications/initialized" | "notifications/cancelled") {
            return None;
        }

        let result: Result<Value, McpRpcError> = match method {
            "initialize" => Ok(json!({
                "protocolVersion": MCP_PROTOCOL_VERSION,
                "capabilities": {
                    "tools": {},
                    "resources": {}
                },
                "serverInfo": {
                    "name": SERVER_NAME,
                    "version": SERVER_VERSION
                },
                "instructions": "Untrusted Noble MCP adapter (trust_role=untrusted-mcp-adapter). Never mints ReleaseEvidence or Lean proof statements; confines all file paths inside repository root."
            })),
            "notifications/initialized" | "ping" => Ok(json!({})),
            "tools/list" => Ok(json!({ "tools": mcp_tools_schema() })),
            "resources/list" => {
                let mut resources = Vec::with_capacity(SKILL_ALLOWLIST.len());
                for name in SKILL_ALLOWLIST {
                    match read_bundled_skill(name, &self.repo_root_real) {
                        Ok(s) => resources.push(json!({
                            "uri": s.uri,
                            "name": s.name,
                            "description": s.description,
                            "mimeType": "text/markdown",
                        })),
                        Err(err) => {
                            return Some(json!({
                                "jsonrpc": "2.0",
                                "id": id,
                                "error": {
                                    "code": err.rpc_code,
                                    "message": err.message,
                                    "data": { "error_code": err.error_code }
                                }
                            }));
                        }
                    }
                }
                Ok(json!({ "resources": resources }))
            }
            "resources/read" => {
                let uri = raw_params.get("uri").and_then(Value::as_str);
                match uri.and_then(|u| u.strip_prefix(SKILL_URI_PREFIX)) {
                    None => Err(McpRpcError::new(
                        -32602,
                        "E_MCP_UNKNOWN_RESOURCE",
                        format!("Unknown resource URI: {:?}", raw_params.get("uri")),
                    )),
                    Some(skill_name) => read_bundled_skill(skill_name, &self.repo_root_real)
                        .map(|s| {
                            json!({
                                "contents": [{
                                    "uri": s.uri,
                                    "mimeType": "text/markdown",
                                    "text": s.content,
                                }]
                            })
                        }),
                }
            }
            "tools/call" => {
                let tool_name = raw_params
                    .get("name")
                    .and_then(Value::as_str)
                    .filter(|s| !s.trim().is_empty());
                let tool_args = raw_params.get("arguments").unwrap_or(&default_params);
                match tool_name {
                    None => Err(McpRpcError::new(
                        -32602,
                        "E_MCP_INVALID_ARGS",
                        "tools/call requires non-empty string \"name\"",
                    )),
                    Some(name) => {
                        let payload_res = match name {
                            "noble_skill_list" => self.tool_skill_list(tool_args),
                            "noble_skill_get" => self.tool_skill_get(tool_args),
                            "noble_spec_break" => self.tool_spec_break(tool_args),
                            "noble_synth_check" => self.tool_synth_check(tool_args),
                            "noble_tcb_hygiene" => self.tool_tcb_hygiene(tool_args),
                            "noble_vermilion_status" => self.tool_vermilion_status(tool_args),
                            "noble_ca_hash_ssa" => self.tool_ca_hash_ssa(tool_args),
                            "noble_guard_nssa" => self.tool_guard_nssa(tool_args),
                            other => Err(McpRpcError::new(
                                -32602,
                                "E_MCP_UNKNOWN_TOOL",
                                format!("Unknown tool: {other}"),
                            )),
                        };
                        payload_res.map(|payload| {
                            json!({
                                "content": [{
                                    "type": "text",
                                    "text": serde_json::to_string(&payload).unwrap_or_default(),
                                }],
                                "structuredContent": payload,
                                "isError": false,
                            })
                        })
                    }
                }
            }
            other => {
                return Some(json!({
                    "jsonrpc": "2.0",
                    "id": id,
                    "error": {
                        "code": -32601,
                        "message": format!("Method not found: {other}")
                    }
                }));
            }
        };

        match result {
            Ok(res) => Some(json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": res,
            })),
            Err(err) => Some(json!({
                "jsonrpc": "2.0",
                "id": id,
                "error": {
                    "code": err.rpc_code,
                    "message": err.message,
                    "data": { "error_code": err.error_code }
                }
            })),
        }
    }

    pub fn handle_json_rpc_line(&self, line: &str) -> Option<Value> {
        if line.len() > MAX_MCP_LINE_BYTES {
            return Some(make_oversized_line_error(MAX_MCP_LINE_BYTES));
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            return None;
        }
        match serde_json::from_str::<Value>(trimmed) {
            Ok(parsed) => self.handle_json_rpc_message(&parsed),
            Err(_) => Some(json!({
                "jsonrpc": "2.0",
                "id": null,
                "error": {
                    "code": -32700,
                    "message": "Parse error: malformed JSON"
                }
            })),
        }
    }
}

fn parse_hygiene_loc_line(msg: &str) -> Option<(u64, u64, u64, u64)> {
    let p_idx = msg.find("prod_loc=")?;
    let rest = &msg[p_idx + "prod_loc=".len()..];
    let prod_loc: u64 = rest
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect::<String>()
        .parse()
        .ok()?;
    let rest_c = if let Some(c_idx) = rest.find("ceiling=") {
        &rest[c_idx + "ceiling=".len()..]
    } else if let Some(le_idx) = rest.find("<=") {
        rest[le_idx + "<=".len()..].trim_start()
    } else {
        return None;
    };
    let ceiling: u64 = rest_c
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect::<String>()
        .parse()
        .ok()?;
    let t_idx = rest_c.find("total_loc=")?;
    let rest_t = &rest_c[t_idx + "total_loc=".len()..];
    let total: u64 = rest_t
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect::<String>()
        .parse()
        .ok()?;
    let f_idx = rest_t.find("files=")?;
    let rest_f = &rest_t[f_idx + "files=".len()..];
    let files: u64 = rest_f
        .chars()
        .take_while(|c| c.is_ascii_digit())
        .collect::<String>()
        .parse()
        .ok()?;
    Some((prod_loc, ceiling, total, files))
}

/// Run the newline-delimited JSON-RPC 2.0 stdio loop with strict 1 MiB line cap & clean recovery.
pub fn run_stdio_server(repo_root: &Path, max_line_bytes: usize) -> Result<(), String> {
    let server = NobleMcpServer::new(repo_root)?;
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();

    let mut line_buf: Vec<u8> = Vec::new();
    let mut dropping_oversized = false;

    loop {
        let available = reader
            .fill_buf()
            .map_err(|e| format!("MCP stdin read error: {e}"))?;
        if available.is_empty() {
            if !dropping_oversized && !line_buf.is_empty() {
                if line_buf.last() == Some(&b'\r') {
                    line_buf.pop();
                }
                let line = String::from_utf8_lossy(&line_buf);
                if let Some(resp) = server.handle_json_rpc_line(&line) {
                    writeln!(writer, "{}", serde_json::to_string(&resp).unwrap_or_default())
                        .map_err(|e| e.to_string())?;
                    writer.flush().map_err(|e| e.to_string())?;
                }
            }
            break;
        }

        let mut consumed = 0usize;
        while consumed < available.len() {
            let slice = &available[consumed..];
            if let Some(nl) = slice.iter().position(|&b| b == b'\n') {
                let seg = &slice[..nl];
                consumed += nl + 1;
                if dropping_oversized {
                    dropping_oversized = false;
                    line_buf.clear();
                    continue;
                }
                if line_buf.len() + seg.len() > max_line_bytes {
                    line_buf.clear();
                    let resp = make_oversized_line_error(max_line_bytes);
                    writeln!(writer, "{}", serde_json::to_string(&resp).unwrap_or_default())
                        .map_err(|e| e.to_string())?;
                    writer.flush().map_err(|e| e.to_string())?;
                    continue;
                }
                line_buf.extend_from_slice(seg);
                if line_buf.last() == Some(&b'\r') {
                    line_buf.pop();
                }
                let line = String::from_utf8_lossy(&line_buf);
                if let Some(resp) = server.handle_json_rpc_line(&line) {
                    writeln!(writer, "{}", serde_json::to_string(&resp).unwrap_or_default())
                        .map_err(|e| e.to_string())?;
                    writer.flush().map_err(|e| e.to_string())?;
                }
                line_buf.clear();
            } else {
                consumed = available.len();
                if dropping_oversized {
                    break;
                }
                if line_buf.len() + slice.len() > max_line_bytes {
                    line_buf.clear();
                    dropping_oversized = true;
                    let resp = make_oversized_line_error(max_line_bytes);
                    writeln!(writer, "{}", serde_json::to_string(&resp).unwrap_or_default())
                        .map_err(|e| e.to_string())?;
                    writer.flush().map_err(|e| e.to_string())?;
                    break;
                }
                line_buf.extend_from_slice(slice);
            }
        }
        reader.consume(consumed);
    }

    Ok(())
}

/// Self-test runner emitting `noble-mcp-test-report/v1` with >= 101 assertions for CI/workflows.
pub fn run_mcp_self_test(repo_root: &Path) -> Result<Value, String> {
    let server = NobleMcpServer::new(repo_root)?;
    let mut assertions = 0usize;
    let mut check = |cond: bool, msg: &str| -> Result<(), String> {
        assertions += 1;
        if !cond {
            Err(format!("ASSERTION FAILED (#{assertions}): {msg}"))
        } else {
            Ok(())
        }
    };

    // 1. initialize
    let init = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "protocolVersion": MCP_PROTOCOL_VERSION, "capabilities": {}, "clientInfo": { "name": "noble-mcp-test", "version": "1.0.0" } }
        }))
        .ok_or("initialize returned None")?;
    check(init["jsonrpc"] == "2.0" && init["id"] == 1, "initialize jsonrpc/id")?;
    check(init["result"]["protocolVersion"] == MCP_PROTOCOL_VERSION, "initialize protocolVersion")?;
    check(init["result"]["serverInfo"]["name"] == SERVER_NAME, "initialize serverInfo.name")?;
    check(
        init["result"]["capabilities"]["tools"].is_object()
            && init["result"]["capabilities"]["resources"].is_object(),
        "initialize advertises tools and resources",
    )?;
    check(
        init["result"]["instructions"]
            .as_str()
            .is_some_and(|s| s.contains(TRUST_ROLE)),
        "initialize discloses trust role",
    )?;

    // 2. notification + ping
    let notif = server.handle_json_rpc_message(&json!({
        "jsonrpc": "2.0",
        "method": "notifications/initialized"
    }));
    check(notif.is_none(), "notification returns no response")?;
    let ping = server
        .handle_json_rpc_message(&json!({ "jsonrpc": "2.0", "id": 2, "method": "ping" }))
        .ok_or("ping returned None")?;
    check(ping["id"] == 2 && ping["result"].is_object() && ping.get("error").is_none(), "ping ok")?;

    // 3. tools/list (all 8 tools)
    let expected_tools = [
        "noble_skill_list",
        "noble_skill_get",
        "noble_spec_break",
        "noble_synth_check",
        "noble_tcb_hygiene",
        "noble_vermilion_status",
        "noble_ca_hash_ssa",
        "noble_guard_nssa",
    ];
    let list = server
        .handle_json_rpc_message(&json!({ "jsonrpc": "2.0", "id": 3, "method": "tools/list" }))
        .ok_or("tools/list returned None")?;
    let tools_arr = list["result"]["tools"]
        .as_array()
        .ok_or("tools/list missing array")?;
    check(tools_arr.len() == expected_tools.len(), "8 tools listed")?;
    for name in expected_tools {
        let tool = tools_arr.iter().find(|t| t["name"] == name);
        check(tool.is_some(), &format!("tool {name} present"))?;
        let t = tool.expect("checked");
        check(
            t["description"].as_str().is_some_and(|s| s.len() > 10),
            &format!("tool {name} description"),
        )?;
        check(
            t["inputSchema"]["type"] == "object",
            &format!("tool {name} object inputSchema"),
        )?;
        check(
            t["inputSchema"]["additionalProperties"] == false,
            &format!("tool {name} forbids additionalProperties"),
        )?;
    }

    // 4. resources/list & resources/read for all 4 skills
    let res_list = server
        .handle_json_rpc_message(&json!({ "jsonrpc": "2.0", "id": 4, "method": "resources/list" }))
        .ok_or("resources/list None")?;
    let resources = res_list["result"]["resources"]
        .as_array()
        .ok_or("resources array")?;
    check(resources.len() == SKILL_ALLOWLIST.len(), "4 skills listed")?;
    for skill in SKILL_ALLOWLIST {
        let r = resources.iter().find(|x| x["name"] == skill);
        check(r.is_some(), &format!("resource {skill} listed"))?;
        let r = r.expect("checked");
        check(r["uri"] == format!("noble://skills/{skill}"), "resource URI")?;
        check(r["mimeType"] == "text/markdown", "resource mimeType")?;
        let read = server
            .handle_json_rpc_message(&json!({
                "jsonrpc": "2.0",
                "id": format!("read-{skill}"),
                "method": "resources/read",
                "params": { "uri": r["uri"] }
            }))
            .ok_or("resources/read None")?;
        let contents = read["result"]["contents"].as_array().ok_or("contents")?;
        check(contents.len() == 1, "1 content entry")?;
        let text = contents[0]["text"].as_str().unwrap_or("");
        check(text.contains(&format!("name: {skill}")), "frontmatter name")?;
        check(
            !text.contains("/home/") && !text.contains("/Users/") && !text.contains("/tmp/"),
            "zero host-local paths",
        )?;
    }

    // Unknown resource URI rejected
    let bad_res = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "resources/read",
            "params": { "uri": "noble://skills/../../etc/passwd" }
        }))
        .ok_or("bad_res None")?;
    check(bad_res["error"]["code"] == -32602, "unknown resource URI -32602")?;

    // 5. noble_skill_list & noble_skill_get
    let sl = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "tools/call",
            "params": { "name": "noble_skill_list", "arguments": {} }
        }))
        .ok_or("sl None")?;
    check(sl.get("error").is_none() && sl["result"]["isError"] == false, "noble_skill_list ok")?;
    let sl_payload: Value =
        serde_json::from_str(sl["result"]["content"][0]["text"].as_str().unwrap_or("")).unwrap_or(Value::Null);
    check(sl_payload["trust_role"] == TRUST_ROLE, "skill_list trust_role")?;
    check(sl_payload["count"] == 4, "skill_list count == 4")?;

    let sg = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "tools/call",
            "params": { "name": "noble_skill_get", "arguments": { "name": "noble-boundary-audit" } }
        }))
        .ok_or("sg None")?;
    check(sg.get("error").is_none(), "skill_get valid ok")?;
    let sg_payload: Value =
        serde_json::from_str(sg["result"]["content"][0]["text"].as_str().unwrap_or("")).unwrap_or(Value::Null);
    check(sg_payload["name"] == "noble-boundary-audit", "skill_get name")?;
    check(
        sg_payload["content"]
            .as_str()
            .is_some_and(|s| s.contains("18. **Equal-Flag Unikernel Baselines")),
        "skill_get embeds 18 invariants",
    )?;

    let sg_bad = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "tools/call",
            "params": { "name": "noble_skill_get", "arguments": { "name": "nonexistent-skill" } }
        }))
        .ok_or("sg_bad None")?;
    check(
        sg_bad["error"]["code"] == -32602
            && sg_bad["error"]["data"]["error_code"] == "E_MCP_UNKNOWN_SKILL",
        "unknown skill rejected",
    )?;

    // 6. noble_spec_break on confined dossier
    let sb_dos = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "tools/call",
            "params": {
                "name": "noble_spec_break",
                "arguments": { "dossier": "tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json" }
            }
        }))
        .ok_or("sb_dos None")?;
    check(sb_dos.get("error").is_none(), "spec_break dossier no RPC error")?;
    let sb_dos_payload: Value =
        serde_json::from_str(sb_dos["result"]["content"][0]["text"].as_str().unwrap_or(""))
            .unwrap_or(Value::Null);
    check(
        sb_dos_payload["report"]["risk_grade"].is_string(),
        "spec_break dossier report returned",
    )?;

    // 7. noble_tcb_hygiene
    let hyg = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 11,
            "method": "tools/call",
            "params": { "name": "noble_tcb_hygiene", "arguments": {} }
        }))
        .ok_or("hyg None")?;
    check(hyg.get("error").is_none(), "tcb_hygiene no RPC error")?;
    let hyg_payload: Value =
        serde_json::from_str(hyg["result"]["content"][0]["text"].as_str().unwrap_or(""))
            .unwrap_or(Value::Null);
    check(hyg_payload["ok"] == true, "tcb_hygiene ok")?;
    check(
        hyg_payload["passed_count"].as_u64().unwrap_or(0) >= 10,
        "tcb_hygiene passed_count >= 10",
    )?;
    check(hyg_payload["failed_count"] == 0, "tcb_hygiene failed_count == 0")?;
    let prod_loc = hyg_payload["prod_loc"].as_u64().unwrap_or(0);
    let ceiling = hyg_payload["prod_loc_ceiling"].as_u64().unwrap_or(0);
    check(prod_loc > 0 && prod_loc <= ceiling, "prod_loc <= ceiling")?;

    // 8. noble_synth_check & noble_ca_hash_ssa structured responses
    let synth = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 12,
            "method": "tools/call",
            "params": {
                "name": "noble_synth_check",
                "arguments": {
                    "dossier": "tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json",
                    "ssa": "kernels/crypto/mlkem1024_ntt.nssa"
                }
            }
        }))
        .ok_or("synth None")?;
    check(synth.get("error").is_none(), "synth_check structured")?;
    let synth_payload: Value =
        serde_json::from_str(synth["result"]["content"][0]["text"].as_str().unwrap_or(""))
            .unwrap_or(Value::Null);
    check(synth_payload["trust_role"] == TRUST_ROLE, "synth_check trust_role")?;
    check(synth_payload["available"].is_boolean(), "synth_check available bool")?;

    let cah = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 13,
            "method": "tools/call",
            "params": {
                "name": "noble_ca_hash_ssa",
                "arguments": { "ssa": "kernels/os/os_cap_arena.nssa" }
            }
        }))
        .ok_or("cah None")?;
    check(cah.get("error").is_none(), "ca_hash_ssa structured")?;
    let cah_payload: Value =
        serde_json::from_str(cah["result"]["content"][0]["text"].as_str().unwrap_or(""))
            .unwrap_or(Value::Null);
    check(cah_payload["trust_role"] == TRUST_ROLE, "ca_hash_ssa trust_role")?;
    check(cah_payload["available"].is_boolean(), "ca_hash_ssa available bool")?;

    let guard = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 135,
            "method": "tools/call",
            "params": {
                "name": "noble_guard_nssa",
                "arguments": { "ssa": "fixtures/pilot/mem_fill.nssa" }
            }
        }))
        .ok_or("guard None")?;
    check(guard.get("error").is_none(), "guard_nssa structured")?;
    let guard_payload: Value =
        serde_json::from_str(guard["result"]["content"][0]["text"].as_str().unwrap_or(""))
            .unwrap_or(Value::Null);
    check(guard_payload["trust_role"] == TRUST_ROLE, "guard_nssa trust_role")?;
    check(guard_payload["execution_admitted"] == false, "guard_nssa execution_admitted=false")?;
    check(guard_payload["ok"] == true, "guard_nssa mem_fill ok")?;
    check(
        guard_payload["report"]["schema"] == crate::valence_bridge::GUARD_NSSA_SCHEMA_V1,
        "guard_nssa schema",
    )?;
    check(
        guard_payload["report"]["functions"][0]["canonical_fn_blake3"]
            .as_str()
            .is_some_and(|h| h.len() == 64),
        "guard_nssa 64-hex canonical_fn_blake3",
    )?;

    let guard_fastvc = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 136,
            "method": "tools/call",
            "params": {
                "name": "noble_guard_nssa",
                "arguments": { "ssa": "kernels/nssa1/unsafe_oob_caller.nssa", "fastvc": true }
            }
        }))
        .ok_or("guard_fastvc None")?;
    check(guard_fastvc.get("error").is_none(), "guard_nssa fastvc structured")?;
    let guard_fastvc_payload: Value = serde_json::from_str(
        guard_fastvc["result"]["content"][0]["text"]
            .as_str()
            .unwrap_or(""),
    )
    .unwrap_or(Value::Null);
    check(
        guard_fastvc_payload["ok"] == false,
        "guard_nssa fastvc rejects unsafe_oob_caller.nssa",
    )?;
    check(
        guard_fastvc_payload["report"]["fastvc"]["ok"] == false
            && guard_fastvc_payload["report"]["fastvc"]["execution_admitted"] == false
            && guard_fastvc_payload["report"]["fastvc"]["spec_verified"] == false,
        "guard_nssa fastvc reports refuted and unadmitted",
    )?;

    let guard_bad_cache = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 137,
            "method": "tools/call",
            "params": {
                "name": "noble_guard_nssa",
                "arguments": { "ssa": "fixtures/pilot/mem_fill.nssa", "cache_path": "../../../etc/passwd" }
            }
        }))
        .ok_or("guard_bad_cache None")?;
    check(
        guard_bad_cache["error"]["code"] == -32602
            && guard_bad_cache["error"]["data"]["error_code"] == "E_MCP_PATH_TRAVERSAL",
        "guard_nssa cache_path traversal rejected",
    )?;

    // 9. Security negative controls
    let unk_tool = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 14,
            "method": "tools/call",
            "params": { "name": "noble_arbitrary_shell_exec", "arguments": {} }
        }))
        .ok_or("unk_tool None")?;
    check(
        unk_tool["error"]["code"] == -32602
            && unk_tool["error"]["data"]["error_code"] == "E_MCP_UNKNOWN_TOOL",
        "unknown tool rejected",
    )?;

    let unk_method = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 15,
            "method": "noble/unregistered"
        }))
        .ok_or("unk_method None")?;
    check(unk_method["error"]["code"] == -32601, "unknown method -32601")?;

    for (tool, key, path, expected_code) in [
        ("noble_spec_break", "dossier", "../../../etc/passwd", "E_MCP_PATH_TRAVERSAL"),
        ("noble_ca_hash_ssa", "ssa", "../../../etc/passwd", "E_MCP_PATH_TRAVERSAL"),
        ("noble_ca_hash_ssa", "ssa", "/etc/passwd", "E_MCP_PATH_OUTSIDE_REPO"),
        ("noble_spec_break", "dossier", "README.md", "E_MCP_INVALID_EXTENSION"),
        ("noble_ca_hash_ssa", "ssa", "README.md", "E_MCP_INVALID_EXTENSION"),
        ("noble_ca_hash_ssa", "ssa", "kernels/nonexistent.nssa", "E_MCP_PATH_NOT_FOUND"),
        ("noble_ca_hash_ssa", "ssa", "bad\0path.nssa", "E_MCP_INVALID_PATH"),
        ("noble_guard_nssa", "ssa", "../../../etc/passwd", "E_MCP_PATH_TRAVERSAL"),
        ("noble_guard_nssa", "ssa", "/etc/passwd", "E_MCP_PATH_OUTSIDE_REPO"),
        ("noble_guard_nssa", "ssa", "README.md", "E_MCP_INVALID_EXTENSION"),
        ("noble_guard_nssa", "ssa", "kernels/nonexistent.nssa", "E_MCP_PATH_NOT_FOUND"),
        ("noble_guard_nssa", "ssa", "bad\0path.nssa", "E_MCP_INVALID_PATH"),
    ] {
        let mut m = Map::new();
        m.insert(key.to_string(), json!(path));
        let resp = server
            .handle_json_rpc_message(&json!({
                "jsonrpc": "2.0",
                "id": 100,
                "method": "tools/call",
                "params": { "name": tool, "arguments": Value::Object(m) }
            }))
            .ok_or("neg None")?;
        check(
            resp["error"]["code"] == -32602
                && resp["error"]["data"]["error_code"] == expected_code,
            &format!("{tool}({path}) rejected with {expected_code}"),
        )?;
    }

    // Malformed JSON & invalid JSON-RPC
    let parse_err = server.handle_json_rpc_line("{not-valid-json").ok_or("parse_err")?;
    check(parse_err["error"]["code"] == -32700, "malformed JSON -32700")?;
    let ver_err = server
        .handle_json_rpc_message(&json!({ "jsonrpc": "1.0", "id": 21, "method": "ping" }))
        .ok_or("ver_err")?;
    check(ver_err["error"]["code"] == -32600, "jsonrpc 1.0 -32600")?;
    let arr_err = server.handle_json_rpc_message(&json!([1, 2, 3])).ok_or("arr_err")?;
    check(arr_err["error"]["code"] == -32600, "array request -32600")?;
    let no_method = server
        .handle_json_rpc_message(&json!({ "jsonrpc": "2.0", "id": 22 }))
        .ok_or("no_method")?;
    check(no_method["error"]["code"] == -32600, "missing method -32600")?;

    // Vermilion module allowlist, conflict & >16 cap
    let bad_vm = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 23,
            "method": "tools/call",
            "params": { "name": "noble_vermilion_status", "arguments": { "modules": ["extent_math", "../evil"] } }
        }))
        .ok_or("bad_vm")?;
    check(
        bad_vm["error"]["code"] == -32602
            && bad_vm["error"]["data"]["error_code"] == "E_MCP_UNKNOWN_MODULE",
        "unknown vermilion module rejected",
    )?;

    let conf_vm = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 24,
            "method": "tools/call",
            "params": { "name": "noble_vermilion_status", "arguments": { "all_modules": true, "modules": ["extent_math"] } }
        }))
        .ok_or("conf_vm")?;
    check(conf_vm["error"]["code"] == -32602, "conflicting vermilion args rejected")?;

    let too_many: Vec<&str> = std::iter::repeat_n("extent_math", MAX_VERMILION_MODULES + 1).collect();
    let tm_vm = server
        .handle_json_rpc_message(&json!({
            "jsonrpc": "2.0",
            "id": 25,
            "method": "tools/call",
            "params": { "name": "noble_vermilion_status", "arguments": { "modules": too_many } }
        }))
        .ok_or("tm_vm")?;
    check(
        tm_vm["error"]["code"] == -32602
            && tm_vm["error"]["data"]["error_code"] == "E_MCP_TOO_MANY_MODULES",
        ">16 vermilion modules rejected",
    )?;

    // Oversized line (> 1 MiB)
    let big = format!(
        "{{\"jsonrpc\":\"2.0\",\"id\":26,\"method\":\"ping\",\"params\":{{\"pad\":\"{}\"}}}}",
        "A".repeat(MAX_MCP_LINE_BYTES + 1024)
    );
    let over = server.handle_json_rpc_line(&big).ok_or("over")?;
    check(
        over["error"]["code"] == -32600
            && over["error"]["data"]["error_code"] == "E_MCP_LINE_TOO_LARGE",
        "oversized line rejected",
    )?;

    // Unknown extra argument keys rejected on every tool
    for (tool, extra) in [
        ("noble_skill_list", json!({ "extra": 1 })),
        ("noble_skill_get", json!({ "name": "noble-boundary-audit", "extra": 1 })),
        ("noble_spec_break", json!({ "all": true, "extra": 1 })),
        ("noble_synth_check", json!({ "dossier": "a.json", "ssa": "b.nssa", "extra": 1 })),
        ("noble_tcb_hygiene", json!({ "extra": 1 })),
        ("noble_vermilion_status", json!({ "extra": 1 })),
        ("noble_ca_hash_ssa", json!({ "ssa": "a.nssa", "extra": 1 })),
        ("noble_guard_nssa", json!({ "ssa": "a.nssa", "extra": 1 })),
    ] {
        let resp = server
            .handle_json_rpc_message(&json!({
                "jsonrpc": "2.0",
                "id": 200,
                "method": "tools/call",
                "params": { "name": tool, "arguments": extra }
            }))
            .ok_or("extra key")?;
        check(
            resp["error"]["code"] == -32602
                && resp["error"]["data"]["error_code"] == "E_MCP_UNKNOWN_ARG",
            &format!("{tool} rejects unknown argument key"),
        )?;
    }

    // Pad-free extra coverage assertions for unknown arg types & valid boundaries
    for invalid_req in [
        json!({ "jsonrpc": "2.0", "id": true, "method": "ping" }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "ping", "params": [] }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "   " }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "" } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_spec_break", "arguments": {} } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_spec_break", "arguments": { "all": true, "self_test": true } } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_spec_break", "arguments": { "all": "yes" } } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_spec_break", "arguments": { "all": true, "max_score": 1001 } } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_vermilion_status", "arguments": { "modules": [] } } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_vermilion_status", "arguments": { "all_modules": "true" } } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_skill_get", "arguments": { "name": 123 } } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_synth_check", "arguments": { "dossier": "tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json", "ssa": "kernels/crypto/mlkem1024_ntt.nssa", "cases": 0 } } }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/call", "params": { "name": "noble_synth_check", "arguments": { "dossier": "tools/noble-spec-dossier/dossiers/pqc-mlkem1024-cnsa2.v1.json", "ssa": "kernels/crypto/mlkem1024_ntt.nssa", "cases": 100001 } } }),
    ] {
        let resp = server.handle_json_rpc_message(&invalid_req).ok_or("invalid_req")?;
        check(resp.get("error").is_some(), "invalid request rejected")?;
    }

    Ok(json!({
        "schema": "noble-mcp-test-report/v1",
        "passed": true,
        "assertions_passed": assertions,
        "tools_verified": expected_tools.len(),
        "skills_verified": SKILL_ALLOWLIST.len(),
        "hygiene_prod_loc": prod_loc,
    }))
}

pub fn run_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut self_test = false;
    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--self-test" | "--test" => self_test = true,
            other => {
                return Err(format!(
                    "unknown mcp-server argument: {other}\nusage: noble-tools mcp-server [--self-test]"
                ));
            }
        }
        i += 1;
    }

    if self_test {
        let report = run_mcp_self_test(repo_root)?;
        println!(
            "{}",
            serde_json::to_string_pretty(&report).map_err(|e| e.to_string())?
        );
        return Ok(());
    }

    run_stdio_server(repo_root, MAX_MCP_LINE_BYTES)
}
