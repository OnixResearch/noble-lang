# `noble-agent-firewall` — Verified AI Agent MCP Firewall

A standalone `#![forbid(unsafe_code)]`, `0 #[allow]`, zero-classical-crypto **fail-closed JSON-RPC 2.0 MCP security proxy** (`stdio`, Unix domain socket, and loopback-only HTTP/1.1) authenticated by proof-carrying `.npkg` gatekeeper policy bundles via `noble-witness-check`.

## Security Properties & TCB Invariants

1. **Fail-Closed `.npkg` Policy Bundle Admission Before First Request:**
   `FirewallEngine` cannot be constructed without a sealed `VerifiedPolicyBundle` (private fields, ZERO `Deserialize`, ZERO `Default`). Supports:
   - **Post-Quantum SP 800-208 `LMS_SHAKE_M32_H5`** (`--lms-pubkey-hex` / `--lms-pubkey-json`) — ZERO Ed25519/RSA/ECDSA.
   - **Keyless Zero-Trust BLAKE3** (`--pinned-spec-manifest`, `noble-pinned-spec-manifest/v2` exact-code pins).
   - **Defense-in-Depth** (both LMS pubkey + pinned code manifest).
   - **`noble-execd` Unix-Socket `LibraryAdmit` RPC** (`--execd-socket`).
   Any 1-bit tamper in the `.npkg` container, ELF64 `PF_X`, witness, or LMS approval fails closed at startup before a single MCP request is accepted.
2. **RFC 8259 Strict JSON Defense:**
   Rejects duplicate keys at **every** nesting level (`E_FW_DUPLICATE_JSON_KEY`), non-object roots, trailing tokens, oversized payloads (`E_FW_PAYLOAD_TOO_LARGE`), and deep nesting bombs (`E_FW_JSON_DEPTH_EXCEEDED`).
3. **Closed Method & Tool Allowlist + Prompt-Injection Smuggling Defense:**
   Denies every MCP method and `tools/call` tool name not explicitly listed in `noble-agent-firewall-policy/v1`, plus null-byte and policy-configured argument smuggling patterns (`E_FW_METHOD_DENIED`, `E_FW_TOOL_DENIED`, `E_FW_PROMPT_INJECTION`). Denied requests never reach the upstream MCP server.
4. **Zero-ReDoS Egress Secret & Host-Path Exfiltration Filter:**
   Iteratively scans (zero recursion, bounded node & depth caps) every upstream MCP response before returning to the untrusted agent, blocking AWS/GitHub/Anthropic/OpenAI/Slack keys, PEM private keys, JWTs, Bearer tokens, URL credentials, sensitive key fields (`api_key`, `password`, `secret`, `private_key`, etc.), custom policy substrings (`E_FW_EGRESS_SECRET_BLOCKED`), and sensitive host paths (`/etc/shadow`, `/.ssh/`, `/home/`, `/proc/self/environ`, `E_FW_EGRESS_PATH_BLOCKED`).
5. **BLAKE3-Chained Tamper-Evident Audit Log:**
   Every decision mints a sealed `VerifiedFirewallDecision` (private fields, ZERO `Deserialize`, `Serialize` ONLY) and appends an `AuditChainEntry` chained by domain-separated BLAKE3 over every field (explicit destructuring, zero `..` wildcards). Any 1-bit mutation, truncation, reordering, or policy-digest drift is detected by `verify-audit`.

## Usage

```bash
# Run exhaustive 16-test E2E adversarial suite
cargo test --offline --manifest-path tools/noble-agent-firewall/Cargo.toml

# Static Octet check (0 errors, 0 #[allow], #![forbid(unsafe_code)])
(cd tools/noble-agent-firewall && cargo-octet check)

# Proxy an upstream MCP server over stdio with keyless BLAKE3 pinned-spec-manifest
noble-agent-firewall serve-stdio \
  --npkg gatekeeper.npkg \
  --pinned-spec-manifest spec-pins.json \
  --policy firewall-policy.json \
  --audit-log audit.ndjson \
  -- my-mcp-server

# Verify tamper-evident BLAKE3 audit chain
noble-agent-firewall verify-audit \
  --audit-log audit.ndjson \
  --expected-policy-blake3 <64-hex-chars>
```
