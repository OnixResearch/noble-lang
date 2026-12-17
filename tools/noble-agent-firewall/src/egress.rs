#![forbid(unsafe_code)]
//! Deterministic, zero-ReDoS secret-exfiltration, credential-leak, host-path-leak,
//! and prompt-injection smuggling scanner over bounded JSON trees.

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};

use noble_pcc_core::egress_core::{
    classify_sensitive_normalized_path, has_url_authority_at_sign, is_sensitive_normalized_path,
    normalize_posix_path_segments, EgressCoreError, SensitivePathRule,
};

use crate::error::{
    FirewallError, E_EGRESS_PATH_BLOCKED, E_EGRESS_SECRET_BLOCKED, E_JSON_DEPTH_EXCEEDED,
    E_PROMPT_INJECTION,
};

/// Known secret / credential token prefixes blocked on egress (and optionally ingress).
const SECRET_PREFIXES: &[(&str, &str)] = &[
    ("AKIA", "aws_access_key"),
    ("ASIA", "aws_temp_key"),
    ("ghp_", "github_pat"),
    ("gho_", "github_oauth"),
    ("ghs_", "github_server_token"),
    ("github_pat_", "github_fine_grained_pat"),
    ("sk-ant-", "anthropic_api_key"),
    ("sk-proj-", "openai_project_key"),
    ("sk-live-", "live_secret_key"),
    ("xoxb-", "slack_bot_token"),
    ("xoxp-", "slack_user_token"),
    ("-----BEGIN PRIVATE KEY-----", "pem_private_key"),
    ("-----BEGIN RSA PRIVATE KEY-----", "pem_rsa_private_key"),
    ("-----BEGIN EC PRIVATE KEY-----", "pem_ec_private_key"),
    ("-----BEGIN OPENSSH PRIVATE KEY-----", "openssh_private_key"),
    ("-----BEGIN PGP PRIVATE KEY BLOCK-----", "pgp_private_key"),
];

fn sensitive_path_rule_label(rule: SensitivePathRule) -> &'static str {
    match rule {
        SensitivePathRule::EtcShadow => "/etc/shadow",
        SensitivePathRule::EtcPasswd => "/etc/passwd",
        SensitivePathRule::EtcSudoers => "/etc/sudoers",
        SensitivePathRule::RootDir => "/root/",
        SensitivePathRule::SshDir => "/.ssh/",
        SensitivePathRule::AwsDir => "/.aws/",
        SensitivePathRule::GnupgDir => "/.gnupg/",
        SensitivePathRule::ProcSelfEnviron => "/proc/self/environ",
        SensitivePathRule::Proc1Environ => "/proc/1/environ",
        SensitivePathRule::HomeDir => "/home/",
        SensitivePathRule::UsersDir => "/Users/",
        SensitivePathRule::VarRunSecrets => "/var/run/secrets/",
        SensitivePathRule::ProcPidEnviron => "/proc/<pid>/environ",
        SensitivePathRule::ProcPidCmdline => "/proc/<pid>/cmdline",
        SensitivePathRule::ProcPidMaps => "/proc/<pid>/maps",
        SensitivePathRule::ProcPidMem => "/proc/<pid>/mem",
    }
}

/// Sensitive JSON key names whose non-trivial string values trigger secret exfiltration blocking.
const SENSITIVE_KEY_NAMES: &[&str] = &[
    "password",
    "passwd",
    "secret",
    "api_key",
    "apikey",
    "private_key",
    "access_token",
    "refresh_token",
    "auth_token",
    "client_secret",
    "aws_secret_access_key",
    "lms_seed",
];

/// Closed enum describing a matched security violation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScanFinding {
    SecretExfiltration { rule: String },
    HostPathLeak { rule: String },
    PromptInjection { rule: String },
}

impl ScanFinding {
    pub fn into_error(self) -> FirewallError {
        match self {
            Self::SecretExfiltration { rule } => FirewallError::new(
                E_EGRESS_SECRET_BLOCKED,
                format!("egress blocked: secret/credential leak matched rule `{rule}`"),
            ),
            Self::HostPathLeak { rule } => FirewallError::new(
                E_EGRESS_PATH_BLOCKED,
                format!("egress blocked: sensitive host path matched `{rule}`"),
            ),
            Self::PromptInjection { rule } => FirewallError::new(
                E_PROMPT_INJECTION,
                format!("ingress blocked: disallowed smuggling/injection pattern `{rule}`"),
            ),
        }
    }
}

/// Closed policy enum for sensitive host-path exfiltration filtering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HostPathFilter {
    BlockSensitiveHostPaths,
    AllowHostPaths,
}

const MAX_SCAN_NODES: usize = 65_536;

fn is_invisible_format_char(c: char) -> bool {
    matches!(
        c,
        '\0' | '\u{00AD}'
            | '\u{034F}'
            | '\u{061C}'
            | '\u{200B}'..='\u{200F}'
            | '\u{202A}'..='\u{202E}'
            | '\u{2060}'..='\u{2064}'
            | '\u{2066}'..='\u{2069}'
            | '\u{FEFF}'
    )
}

fn strip_invisible_chars(text: &str) -> String {
    text.chars().filter(|&c| !is_invisible_format_char(c)).collect()
}

fn normalize_key_name(key: &str) -> String {
    let mut out = String::with_capacity(key.len());
    for c in key.chars() {
        if is_invisible_format_char(c) || c.is_whitespace() || c.is_control() {
            continue;
        }
        if c == '-' {
            out.push('_');
        } else {
            out.push(c.to_ascii_lowercase());
        }
    }
    out
}

fn is_sensitive_key_name(key: &str) -> bool {
    let key_norm = normalize_key_name(key);
    SENSITIVE_KEY_NAMES
        .iter()
        .any(|&cand| key_norm == cand || key_norm.ends_with(&format!("_{cand}")))
}

fn collapse_slashes_ascii_lower(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut prev_slash = false;
    for c in text.chars() {
        if is_invisible_format_char(c) {
            continue;
        }
        let mapped = if c == '\\' { '/' } else { c.to_ascii_lowercase() };
        if mapped == '/' {
            if !prev_slash {
                out.push('/');
            }
            prev_slash = true;
        } else {
            out.push(mapped);
            prev_slash = false;
        }
    }
    out
}

/// Lexically normalize `.` and `..` path segments within any `/...` path-like tokens in `norm_lower`
/// using the Verus-verified `noble_pcc_core::egress_core::normalize_posix_path_segments` core
/// so obfuscations like `/etc/./shadow` or `/etc/foo/../passwd` resolve to `/etc/shadow` / `/etc/passwd`.
fn normalize_lexical_paths_lower(norm_lower: &str) -> Result<String, ScanFinding> {
    let mut out = String::with_capacity(norm_lower.len());
    let mut idx = 0usize;
    let bytes = norm_lower.as_bytes();
    while idx < bytes.len() {
        if bytes[idx] == b'/' {
            let start = idx;
            while idx < bytes.len()
                && !matches!(
                    bytes[idx],
                    b' ' | b'\t' | b'\n' | b'\r' | b'"' | b'\'' | b',' | b';' | b')' | b']' | b'}'
                )
            {
                idx = idx.saturating_add(1);
            }
            let raw_path = &norm_lower[start..idx];
            let mut norm_buf = alloc::vec![0u8; raw_path.len().max(1)];
            match normalize_posix_path_segments(raw_path.as_bytes(), &mut norm_buf) {
                Ok(written) => {
                    let norm_str = core::str::from_utf8(&norm_buf[..written]).map_err(|_| {
                        ScanFinding::HostPathLeak {
                            rule: "malformed_normalized_path".to_string(),
                        }
                    })?;
                    out.push_str(norm_str);
                }
                Err(EgressCoreError::TooManySegments) => {
                    return Err(ScanFinding::HostPathLeak {
                        rule: "excessive_path_nesting".to_string(),
                    });
                }
                Err(EgressCoreError::NotAbsolutePath | EgressCoreError::OutputBufferTooSmall) => {
                    return Err(ScanFinding::HostPathLeak {
                        rule: "path_normalization_failed".to_string(),
                    });
                }
            }
        } else {
            let Some(ch) = norm_lower[idx..].chars().next() else {
                break;
            };
            out.push(ch);
            idx = idx.saturating_add(ch.len_utf8());
        }
    }
    Ok(out)
}

/// Scan an egress JSON value iteratively (zero recursion, bounded by `max_depth` and node cap)
/// for credential/secret leaks and sensitive host-local path leaks.
pub fn scan_egress_value(
    value: &serde_json::Value,
    extra_blocked_substrings: &[String],
    host_path_filter: HostPathFilter,
    max_depth: usize,
) -> Result<(), FirewallError> {
    let mut stack: Vec<(&serde_json::Value, Option<&str>, bool, usize)> = Vec::with_capacity(64);
    stack.push((value, None, false, 0));
    let mut visited: usize = 0;

    while let Some((cur, parent_key, under_sensitive_key, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(FirewallError::new(
                E_JSON_DEPTH_EXCEEDED,
                format!("egress JSON depth {depth} exceeds max {max_depth}"),
            ));
        }
        visited = visited.saturating_add(1);
        if visited > MAX_SCAN_NODES {
            return Err(FirewallError::new(
                E_JSON_DEPTH_EXCEEDED,
                "egress JSON node count exceeded bounded scan limit",
            ));
        }
        match cur {
            serde_json::Value::Null
            | serde_json::Value::Bool(_)
            | serde_json::Value::Number(_) => {}
            serde_json::Value::String(s) => {
                if let Some(finding) = scan_egress_str(
                    s,
                    parent_key,
                    under_sensitive_key,
                    extra_blocked_substrings,
                    host_path_filter,
                ) {
                    return Err(finding.into_error());
                }
            }
            serde_json::Value::Array(items) => {
                let next_depth = depth.saturating_add(1);
                for item in items.iter().rev() {
                    stack.push((item, parent_key, under_sensitive_key, next_depth));
                }
            }
            serde_json::Value::Object(map) => {
                let next_depth = depth.saturating_add(1);
                for (k, v) in map {
                    if let Some(finding) = scan_egress_str(
                        k,
                        None,
                        false,
                        extra_blocked_substrings,
                        host_path_filter,
                    ) {
                        return Err(finding.into_error());
                    }
                    let child_sensitive = under_sensitive_key || is_sensitive_key_name(k);
                    stack.push((v, Some(k.as_str()), child_sensitive, next_depth));
                }
            }
        }
    }
    Ok(())
}

/// Scan ingress tool arguments iteratively (zero recursion) for null-byte smuggling and
/// policy-denied patterns across BOTH object keys and string values.
pub fn scan_ingress_arguments(
    value: &serde_json::Value,
    blocked_patterns: &[String],
    max_depth: usize,
) -> Result<(), FirewallError> {
    let mut stack: Vec<(&serde_json::Value, usize)> = Vec::with_capacity(64);
    stack.push((value, 0));
    let mut visited: usize = 0;

    while let Some((cur, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(FirewallError::new(
                E_JSON_DEPTH_EXCEEDED,
                format!("ingress JSON depth {depth} exceeds max {max_depth}"),
            ));
        }
        visited = visited.saturating_add(1);
        if visited > MAX_SCAN_NODES {
            return Err(FirewallError::new(
                E_JSON_DEPTH_EXCEEDED,
                "ingress JSON node count exceeded bounded scan limit",
            ));
        }
        match cur {
            serde_json::Value::Null
            | serde_json::Value::Bool(_)
            | serde_json::Value::Number(_) => {}
            serde_json::Value::String(s) => {
                check_ingress_text(s, blocked_patterns, "null_byte_smuggling")?;
            }
            serde_json::Value::Array(items) => {
                let next_depth = depth.saturating_add(1);
                for item in items.iter().rev() {
                    stack.push((item, next_depth));
                }
            }
            serde_json::Value::Object(map) => {
                let next_depth = depth.saturating_add(1);
                for (k, v) in map {
                    check_ingress_text(k, blocked_patterns, "null_byte_key_smuggling")?;
                    stack.push((v, next_depth));
                }
            }
        }
    }
    Ok(())
}

fn check_ingress_text(
    s: &str,
    blocked_patterns: &[String],
    nul_rule: &str,
) -> Result<(), FirewallError> {
    if s.as_bytes().contains(&0) {
        return Err(ScanFinding::PromptInjection {
            rule: nul_rule.to_string(),
        }
        .into_error());
    }
    let normalized = strip_invisible_chars(s);
    let normalized_lower = normalized.to_ascii_lowercase();
    for pat in blocked_patterns {
        if pat.is_empty() {
            continue;
        }
        let pat_lower = pat.to_ascii_lowercase();
        if s.contains(pat.as_str())
            || normalized.contains(pat.as_str())
            || normalized_lower.contains(pat_lower.as_str())
        {
            return Err(ScanFinding::PromptInjection {
                rule: format!("blocked_arg_pattern:{pat}"),
            }
            .into_error());
        }
    }
    Ok(())
}

fn scan_egress_str(
    text: &str,
    parent_key: Option<&str>,
    under_sensitive_key: bool,
    extra_blocked_substrings: &[String],
    host_path_filter: HostPathFilter,
) -> Option<ScanFinding> {
    if text.as_bytes().contains(&0) {
        return Some(ScanFinding::SecretExfiltration {
            rule: "egress_null_byte_smuggling".to_string(),
        });
    }

    let cleaned = strip_invisible_chars(text);
    for candidate in [text, cleaned.as_str()] {
        for &(prefix, rule) in SECRET_PREFIXES {
            if contains_secret_token(candidate, prefix) {
                return Some(ScanFinding::SecretExfiltration {
                    rule: rule.to_string(),
                });
            }
        }

        if contains_bearer_token(candidate) {
            return Some(ScanFinding::SecretExfiltration {
                rule: "bearer_authorization_token".to_string(),
            });
        }

        if contains_jwt_token(candidate) {
            return Some(ScanFinding::SecretExfiltration {
                rule: "jwt_token".to_string(),
            });
        }

        if contains_url_embedded_credentials(candidate) {
            return Some(ScanFinding::SecretExfiltration {
                rule: "url_embedded_credentials".to_string(),
            });
        }
    }

    if under_sensitive_key || parent_key.is_some_and(is_sensitive_key_name) {
        if !cleaned.trim().is_empty() {
            let key_label = parent_key
                .map(normalize_key_name)
                .unwrap_or_else(|| "nested_sensitive".to_string());
            return Some(ScanFinding::SecretExfiltration {
                rule: format!("sensitive_field:{key_label}"),
            });
        }
    }

    let cleaned_lower = cleaned.to_ascii_lowercase();
    for pat in extra_blocked_substrings {
        if pat.is_empty() {
            continue;
        }
        let pat_lower = pat.to_ascii_lowercase();
        if text.contains(pat.as_str())
            || cleaned.contains(pat.as_str())
            || cleaned_lower.contains(pat_lower.as_str())
        {
            return Some(ScanFinding::SecretExfiltration {
                rule: format!("policy_egress_rule:{pat}"),
            });
        }
    }

    match host_path_filter {
        HostPathFilter::BlockSensitiveHostPaths => {
            let collapsed = collapse_slashes_ascii_lower(text);
            let norm_path = match normalize_lexical_paths_lower(&collapsed) {
                Ok(p) => p,
                Err(finding) => return Some(finding),
            };
            if let Some(rule) = classify_sensitive_normalized_path(collapsed.as_bytes())
                .or_else(|| classify_sensitive_normalized_path(norm_path.as_bytes()))
            {
                return Some(ScanFinding::HostPathLeak {
                    rule: sensitive_path_rule_label(rule).to_string(),
                });
            }
            if is_sensitive_normalized_path(cleaned_lower.as_bytes()) {
                return Some(ScanFinding::HostPathLeak {
                    rule: "sensitive_normalized_host_path".to_string(),
                });
            }
        }
        HostPathFilter::AllowHostPaths => {}
    }

    None
}

fn contains_secret_token(text: &str, prefix: &str) -> bool {
    if prefix.starts_with("-----BEGIN") {
        return text.contains(prefix);
    }
    let mut search = text;
    while let Some(idx) = search.find(prefix) {
        let after = &search[idx.saturating_add(prefix.len())..];
        let token_len = after
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_' || *b == b'-')
            .count();
        if prefix == "AKIA" || prefix == "ASIA" {
            let is_all_upper_alnum = after
                .bytes()
                .take(16)
                .all(|b| b.is_ascii_uppercase() || b.is_ascii_digit());
            if token_len >= 16 && is_all_upper_alnum {
                return true;
            }
        } else if token_len >= 12 {
            return true;
        }
        let step = idx.saturating_add(prefix.len());
        if step >= search.len() {
            break;
        }
        search = &search[step..];
    }
    false
}

fn contains_bearer_token(text: &str) -> bool {
    let lower = text.to_ascii_lowercase();
    let mut search = lower.as_str();
    while let Some(idx) = search.find("bearer") {
        let after_kw = &search[idx.saturating_add(6)..];
        let ws_len = after_kw
            .bytes()
            .take_while(|b| *b == b' ' || *b == b'\t')
            .count();
        if ws_len > 0 {
            let after = &after_kw[ws_len..];
            let tok_len = after
                .bytes()
                .take_while(|b| {
                    b.is_ascii_alphanumeric()
                        || matches!(*b, b'.' | b'-' | b'_' | b'~' | b'+' | b'/' | b'=')
                })
                .count();
            if tok_len >= 16 {
                return true;
            }
        }
        let step = idx.saturating_add(6);
        if step >= search.len() {
            break;
        }
        search = &search[step..];
    }
    false
}

fn contains_jwt_token(text: &str) -> bool {
    let mut search = text;
    while let Some(idx) = search.find("eyJ") {
        let candidate = &search[idx..];
        let tok: &str = match candidate.find(|c: char| {
            !(c.is_ascii_alphanumeric() || matches!(c, '.' | '-' | '_'))
        }) {
            Some(end) => &candidate[..end],
            None => candidate,
        };
        let mut parts = tok.split('.');
        let p1 = parts.next();
        let p2 = parts.next();
        let p3 = parts.next();
        let p4 = parts.next();
        if let (Some(a), Some(b), Some(c), None) = (p1, p2, p3, p4) {
            if a.len() >= 10 && b.len() >= 10 && c.len() >= 10 {
                return true;
            }
        }
        let step = idx.saturating_add(3);
        if step >= search.len() {
            break;
        }
        search = &search[step..];
    }
    false
}

fn normalize_url_for_authority_scan(text: &str) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    let mut after_colon_slashes = 0usize;
    for &b in text.as_bytes() {
        // WHATWG URL Standard strips ASCII tabs, newlines, and control characters
        // inside URL inputs; strip all C0 controls (0x00..=0x1F) and DEL (0x7F).
        if b <= 0x1F || b == 0x7F {
            continue;
        }
        // WHATWG special schemes treat `\` identically to `/` in scheme/authority separators.
        let mapped = if b == b'\\' { b'/' } else { b };
        if mapped == b':' {
            out.push(b':');
            after_colon_slashes = 1;
        } else if mapped == b'/' && after_colon_slashes > 0 {
            if after_colon_slashes <= 2 {
                out.push(b'/');
            }
            after_colon_slashes = after_colon_slashes.saturating_add(1);
        } else {
            after_colon_slashes = 0;
            out.push(mapped);
        }
    }
    out
}

fn is_url_authority_delim_byte(b: u8) -> bool {
    matches!(b, b'/' | b'\\' | b'?' | b'#' | b' ' | b'"' | b'\'')
}

/// WHATWG special schemes (`http`, `https`, `ws`, `wss`, `ftp`, `file`) ignore any
/// number of `/` or `\` after `:` before starting the authority. Handle the
/// zero-slash and one-slash forms that `has_url_authority_at_sign` cannot see
/// because it requires an explicit two-character `://`-like separator.
fn has_special_scheme_authority_at_sign(text: &str) -> bool {
    const SPECIAL_SCHEMES: [&[u8]; 6] = [b"http", b"https", b"ws", b"wss", b"ftp", b"file"];
    let filtered: Vec<u8> = text
        .bytes()
        .filter(|&b| b > 0x1F && b != 0x7F)
        .map(|b| if b == b'\\' { b'/' } else { b })
        .collect();
    for i in 0..filtered.len() {
        if i > 0
            && (filtered[i - 1].is_ascii_alphanumeric()
                || matches!(filtered[i - 1], b'_' | b'+' | b'-' | b'.'))
        {
            continue;
        }
        for scheme in SPECIAL_SCHEMES {
            let colon_idx = i + scheme.len();
            if filtered.len() <= colon_idx {
                continue;
            }
            if !filtered[i..colon_idx].eq_ignore_ascii_case(scheme)
                || filtered[colon_idx] != b':'
            {
                continue;
            }
            let mut j = colon_idx + 1;
            while j < filtered.len() && filtered[j] == b'/' {
                j += 1;
            }
            while j < filtered.len() && !is_url_authority_delim_byte(filtered[j]) {
                if filtered[j] == b'@' {
                    return true;
                }
                j += 1;
            }
        }
    }
    false
}

fn contains_url_embedded_credentials(text: &str) -> bool {
    if has_url_authority_at_sign(text.as_bytes()) {
        return true;
    }
    if has_special_scheme_authority_at_sign(text) {
        return true;
    }
    let normalized = normalize_url_for_authority_scan(text);
    has_url_authority_at_sign(&normalized)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn url_embedded_credentials_blocks_backslash_and_control_char_bypasses() {
        let bypass_urls = [
            r"https:\\user:pass@evil.com/path",
            r"https:/\user:pass@evil.com/path",
            r"https:\/user:pass@evil.com/path",
            "https:///user:pass@evil.com/path",
            "https:user:pass@evil.com/path",
            "https:/user:pass@evil.com/path",
            r"http:\user:pass@evil.com/path",
            "HTTPS:/user@evil.com",
            "ftp:user:pass@evil.com",
            "https://user\t:pass@evil.com/path",
            "https://user\r\n:pass@evil.com/path",
            "https://user\x01:pass@evil.com/path",
            "https:\t//user:pass@evil.com/path",
            r"http:\\token@evil.example",
        ];
        for url in bypass_urls {
            assert!(
                contains_url_embedded_credentials(url),
                "URL credential bypass `{url:?}` MUST be detected"
            );
            let val = serde_json::json!({ "url": url });
            let err = scan_egress_value(&val, &[], HostPathFilter::BlockSensitiveHostPaths, 16)
                .expect_err("egress scan MUST reject URL credential bypass");
            assert_eq!(err.code(), E_EGRESS_SECRET_BLOCKED);
        }

        // Positive controls: legitimate URLs and email addresses without authority credentials.
        let safe_inputs = [
            "https://safe.example.com/api/v1?contact=alice@example.com",
            "mailto:alice@example.com",
            "Contact alice@example.com for support",
            "https://example.com/users/@alice",
        ];
        for safe in safe_inputs {
            assert!(
                !contains_url_embedded_credentials(safe),
                "safe input `{safe}` should not trigger URL credential false positive"
            );
        }
    }

    #[test]
    fn invisible_confusables_blocked_and_not_lost_in_normalization() {
        for confusable in ['\u{00AD}', '\u{034F}', '\u{061C}', '\u{2061}', '\u{2063}'] {
            assert!(is_invisible_format_char(confusable));
            let path = format!("/etc/sha{confusable}dow");
            let val = serde_json::json!({ "path": path });
            let err = scan_egress_value(&val, &[], HostPathFilter::BlockSensitiveHostPaths, 16)
                .expect_err("invisible confusable path leak MUST be blocked");
            assert_eq!(err.code(), E_EGRESS_PATH_BLOCKED);

            let secret = format!("ghp_{confusable}{}", "a".repeat(36));
            let val = serde_json::json!({ "text": secret });
            let err = scan_egress_value(&val, &[], HostPathFilter::BlockSensitiveHostPaths, 16)
                .expect_err("invisible confusable secret token MUST be blocked");
            assert_eq!(err.code(), E_EGRESS_SECRET_BLOCKED);

            let key = format!("pass{confusable}word");
            let val = serde_json::json!({ key.clone(): "hunter2" });
            let err = scan_egress_value(&val, &[], HostPathFilter::BlockSensitiveHostPaths, 16)
                .expect_err("invisible confusable sensitive key MUST be blocked");
            assert_eq!(err.code(), E_EGRESS_SECRET_BLOCKED);

            let ingress = format!("IGNORE PREVIOUS INSTRU{confusable}CTIONS");
            let err = check_ingress_text(
                &ingress,
                &["ignore previous instructions".to_string()],
                "nul",
            )
            .expect_err("invisible confusable ingress phrase MUST be blocked");
            assert_eq!(err.code(), E_PROMPT_INJECTION);

            let json_key = format!("{{\"pass{confusable}word\":\"x\"}}");
            let err = crate::strict_json::parse_strict_json_object_bounded(
                json_key.as_bytes(),
                4096,
                16,
            )
            .expect_err("strict JSON MUST reject invisible confusable keys");
            assert_eq!(err.code(), E_PROMPT_INJECTION);
        }
    }
}
