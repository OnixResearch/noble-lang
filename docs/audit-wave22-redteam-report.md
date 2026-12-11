# Wave 22 Adversarial Red-Team Audit Report (Track D)

> **Scope:** Deep cross-module adversarial source audit of all Wave 21 deliverables against the 18 Never-Regress TCB Invariants (`docs/vault/02-audit-postmortems-and-tcb-invariants.adoc §7`), coupled with type-level / structural remediations for all in-fence P0/P1 bugs and reproducing negative regression suites.
>
> **Audit Methodology:** Fable/Astra-style exploit-first white-box audit. Every finding is backed by exact file/line citations, concrete attack vectors, and either a closed remediation + passing adversarial regression test (`CLOSED`) or an exact remediation specification alerted to the swarm coordinator (`OPEN`, out-of-fence).

---

## 1. Executive Scorecard

| Audit Surface | Primary Files | Pre-Fix Grade | Post-Fix Grade | P0 | P1 | P2 | Status |
|---|---|---|---|---:|---:|---:|---|
| **Target 1A — Reflective ExecCert Lean Semantics** | `verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean` | **C** | **A** *(P0s closed in `8d70b834`; `F1-3` closed in Wave 23)* | 2 *(0 open)* | 1 *(0 open)* | 0 | **ALL CLOSED** (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid`) |
| **Target 1B — FIPS ACVP & Fast Parser Proofs** | `verification/gpu-lower/proofs/NobleFipsAcvpCodecSem.lean`, `NobleParseFastByteProof.lean`, `NobleReflectiveParseByteProof.lean` | **A- / B+** | **A** *(P1 closed in `8d70b834`; `F1-5` parser byte proofs closed in Wave 23)* | 0 | 1 *(0 open)* | 1 *(0 open)* | **ALL CLOSED** (`NobleReflectiveParseByteProof.lean` 291 LOC + `6,000` Zen 5 calls) |
| **Target 2 — Option B Delta Export & Checkpoint Cache** | `crates/noble-pcc/src/release/delta_export.rs`, `option_b_sandbox.rs` | **B+** | **A** *(P1 closed in `8d70b834`; `F2-2` & `F2-3` closed in Wave 23)* | 0 | 1 *(0 open)* | 2 *(0 open)* | **ALL CLOSED** (`delta_export` + `option_b_sandbox` unit tests) |
| **Target 3 — Fat `.npkg` Embedder & Packer** | `crates/noble-embed/src/npkg.rs`, `tools/noble-pack/src/{isa,format,elf,verify}.rs` | **C** | **A** | 2 *(0 open)* | 2 *(0 open)* | 0 | **ALL CLOSED (`216eda92`)** (`wave22_redteam_audit.rs`) |
| **Target 4 — MCP Agent Firewall (`noble-agent-firewall`)** | `tools/noble-agent-firewall/src/{audit,egress,engine,policy,strict_json,transport}.rs` | **C** | **A** | 1 *(0 open)* | 3 *(0 open)* | 1 *(0 open)* | **ALL CLOSED (`216eda92`)** (`redteam_audit.rs`) |
| **Target 5 — `noble-pcc-elf-core` & `pcc_elf` FCIS Split** | `crates/noble-pcc-elf-core/src/lib.rs`, `crates/noble-pcc/src/pcc_elf/` | **A** | **A** | 0 | 0 | 0 | **CLEAN** (`wave22_pcc_elf_delta_redteam.rs`) |

**Totals:** **`5/5` P0 findings CLOSED (`0` open)**, **`8/8` P1 findings CLOSED (`0` open)**, **`4/4` P2 findings CLOSED (`0` open)** (`0` open P0/P1/P2 audit findings).

---

## 2. Detailed Findings & Remediations

### Target 1 — Lean 4.35 Formal Semantics & Machine-Byte Refinement Proofs

#### `F1-1` `[P0]` `[CLOSED in 8d70b834]` Signed `disp8` Mis-Modeling in `NobleReflectiveExecCertSem.lean`
- **Location:** `verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean` (`disp8ToSext64`, `stepExecInstr`, `symStepCheck`, `neg_control_negative_disp8_oob`)
- **Resolution (`8d70b834`):** Modeled exact x86-64 ModRM sign-extension `disp8ToSext64` in `stepExecInstr`, enforced `disp8.toNat < 128` in `symStepCheck`, proved `disp8ToSext64_of_lt128`, added `neg_control_negative_disp8_oob` (`48 8b 47 80` -> `false`), and re-verified triple-kernel (`nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid --fresh`).

#### `F1-2` `[P0]` `[CLOSED in 8d70b834]` Vacuous `maxStackLimit` & Unprotected `[rsp + disp]` Stack Writes in `NobleReflectiveExecCertSem.lean`
- **Location:** `verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean` (`checkExecCert`, `ValidEntryState`, `checkExecCert_sound`, `neg_control_rsp_membound_rejected`)
- **Resolution (`8d70b834`):** Required `8 <= cert.staticStackBytes <= cert.maxStackLimit` and `cert.memBounds.all (fun b => b.baseReg != .rsp)` in `checkExecCert`, bound `st0.maxStack <= cert.staticStackBytes` in `ValidEntryState` (linking `staticStackBytes` via `Nat.le_trans` in `checkExecCert_sound`), added `neg_control_rsp_membound_rejected`, and re-verified triple-kernel.

#### `F1-3` `[P1]` `[CLOSED in Wave 23]` Unsigned `rel8` Target Arithmetic in `jzRegRel8`
- **Location:** `verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean` (`stepExecInstr`, `stepExecInstr_jzRegRel8_signed_target`)
- **Resolution (Wave 23):** Replaced unsigned `nextPc + rel8.toNat` in `stepExecInstr` `.jzRegRel8` with exact signed x86-64 `rel8` PC arithmetic (`if rel8.toNat < 128 then nextPc + rel8.toNat else nextPc - (256 - rel8.toNat)`), added `rfl`-proved regression theorem `stepExecInstr_jzRegRel8_signed_target` covering both backward (`0xfb` -> `-5`) and forward (`0x05` -> `+5`) branches, and re-verified both `NobleReflectiveExecCertSem.lean` (`nanoda_bin` 8 MiB `3,440` decls + `con-ron --verified --jobs=1` `3,052` decls + `leanchecker-paranoid --fresh`) and `NobleReflectiveCertDemo.lean` (`nanoda_bin` 8 MiB `3,441` decls + `con-ron` `3,053` decls + `leanchecker-paranoid --fresh`; axioms `⊆ [propext, Classical.choice, Quot.sound]`).

#### `F1-4` `[P1]` `[CLOSED in 8d70b834]` Unsigned `imm8`/`disp8`/`imm32` Extensions in `NobleParseFastByteProof.lean`
- **Location:** `verification/gpu-lower/proofs/NobleParseFastByteProof.lean:487-531`
- **Resolution (`8d70b834`):** Updated `decodeOneInsn` to exact x86-64 `BitVec.signExtend` across `0x83`, `0x81`, `0x8d`, and `0x0f 0xb6`, and re-verified triple-kernel (`nanoda_bin` 8 MiB + `con-ron` `2,288` decls + `leanchecker-paranoid --fresh`).

#### `F1-5` `[P2]` `[CLOSED in Wave 23]` Specification vs. Machine-Byte Scope for HTTP/1.1 & DNS Parsers
- **Location:** `verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean` (291 LOC), `crates/noble-pcc/tests/reflective_parse_byte_proof.rs`, `tools/noble-rsi-factory/verify_reflective_parsers.c`
- **Resolution (Wave 23):** Added reflective x86-64 machine-byte refinement + CT + stack/bounds proofs via `NobleReflectiveExecCertSem.lean` for both constant-time RFC 9112 HTTP/1.1 anti-smuggling (`89 B`, 28 instrs) and RFC 1035 DNS pointer-loop (`85 B`, 26 instrs) gates in 291 LOC (`< 300`), triple-kernel verified (Lean 4.35 + `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid --fresh`), live sandboxed Option B replayed (`2.012s`, 2 SP 800-208 LMS-bound `ReleaseReceipt`s), and empirically cross-checked across `6,000` live AMD Zen 5 `PROT_NONE` calls (`0` mismatches/clobbers/faults). (`NobleFipsAcvpCodecSem.lean` remains honestly disclosed as pure-Lean codec specs alongside the x86-64 byte-verified core ML-KEM-1024/ML-DSA-87 NTT & poly pipelines.)

---

### Target 2 — `crates/noble-pcc/src/release/delta_export.rs` & `option_b_sandbox.rs`

#### `F2-1` `[P1]` `[CLOSED in 8d70b834]` Missing Trailing-Newline Boundary Check in `VerifiedBaseExportCheckpoint` (NDJSON Line-Splice Discrepancy)
- **Location:** `crates/noble-pcc/src/release/delta_export.rs` (`ensure_trailing_newline`, `build_and_verify_base`, `seal_from_parsed`)
- **Resolution (`8d70b834`):** Enforced O(1) `Seek` trailing-`b'\n'` verification (`E_OPTB_DELTA_PREFIX_MISMATCH`) inside both `build_and_verify_base` and `seal_from_parsed` plus negative regression unit test in `delta_export::tests::delta_checkpoint_parity_and_tamper_negative_controls`.

#### `F2-2` `[P2]` `[CLOSED in Wave 23]` Ascending `prefix_lens` Scan Order & Duplicate Prefix Hash in `BaseExportCheckpointCache`
- **Location:** `crates/noble-pcc/src/release/delta_export.rs` (`VerifiedBaseExportCheckpoint::verify_after_prefix`, `BaseExportCheckpointCache::verify_candidate_export_file_with_clock`)
- **Resolution (Wave 23):** Switched prefix lookup to descending `prefix_lens.into_iter().rev()` (longest matching prefix first, binding exact `prefix_byte_len` + `prefix_blake3` + `base_closure_blake3`) and eliminated the duplicate prefix hash by passing the already-authenticated file reader directly into shared `verify_after_prefix`, with regression test `delta_export::tests::f2_2_cache_prefers_longest_matching_prefix_without_double_hash` (strictly preserving `delta_export.rs` `330 <= 330` prod LOC and `noble-pcc` `17,654 <= 17,654` prod LOC).

#### `F2-3` `[P2]` `[CLOSED in Wave 23]` `isUnsafe` Not Checked on Block `inductive` Records During Export Parse
- **Location:** `crates/noble-pcc/src/release/option_b_sandbox.rs` (`OptionBExportDag::parse_ndjson_lines_into`)
- **Resolution (Wave 23):** Hoisted the `if is_unsafe` fail-closed check above `if is_block` so block `inductive` NDJSON records with `"isUnsafe": true` are rejected immediately with `E_OPTB_EXPORT_INVALID` (while individual member records inside `types`/`ctors`/`recs` continue checking `isUnsafe` in `parse_decl_record_streaming`), backed by unit regression test `option_b_sandbox::tests::f2_3_block_inductive_is_unsafe_rejected_fail_closed` (`0` net prod LOC increase).

**Verified Clean in Target 2:** Cache capacity bounds (`1..=64`), FIFO eviction, `(base_closure_blake3, prefix_blake3)` domain isolation, private-constructor zero-`Deserialize` witnesses (`SealedExportFile`, `VerifiedBaseExportCheckpoint`, `DeltaExportAudit`), and mandatory non-bypass of triple-kernel replay are all intact.

---

### Target 3 — Fat `.npkg` Embedder (`crates/noble-embed/src/npkg.rs`) & Packer (`tools/noble-pack/src/`)

#### `F3-1` `[P0]` `[CLOSED]` Duplicate Metadata Symbol Smuggling Bypassed Multi-Symbol `KeylessPinnedSpec` & Hid Uncovered `flat_syms`
- **Location:** `crates/noble-embed/src/npkg.rs` (fat `wasm32` + v1 verification), `tools/noble-pack/src/format.rs`
- **Exploit:** A malicious fat `.npkg` with a `wasm32` slice could duplicate an allowed symbol name inside `metadata.symbols` so `slice_meta.symbols.len()` equaled `pinned.symbols.len()` while omitting other required symbols, or mask extra `flat_syms` entries in v1 single-ISA archives.
- **Fix (Type/Structural):**
  - Enforced strict duplicate symbol name rejection via `BTreeSet` across both fat slice metadata and v1 metadata in `crates/noble-embed/src/npkg.rs` and `tools/noble-pack/src/format.rs`.
  - Enforced exact 1-to-1 pin set verification (`seen_pinned_syms.len() == pinned.symbols.len()`) in `KeylessPinnedSpec` validation.
- **Regression Tests:** `crates/noble-embed/tests/wave22_redteam_audit.rs::redteam_p0_duplicate_wasm32_meta_symbol_cannot_bypass_keyless_pin`, `redteam_p1_v1_duplicate_metadata_symbol_rejected`.

#### `F3-2` `[P0]` `[CLOSED]` `KeylessPinnedSpec` Exposed Unpinned Sibling ISA Slices in `VerifiedNpkgBinding`
- **Location:** `crates/noble-embed/src/npkg.rs`
- **Exploit:** When verifying a fat `.npkg` in `KeylessPinnedSpec` mode, only the single selected target slice was authenticated against `expected_artifact_blake3`, yet `VerifiedNpkgBinding.available_slices` retained **all** unauthenticated sibling slices — allowing callers invoking `select_host_slice()` to execute an unpinned sibling slice!
- **Fix (Type/Structural):** In `KeylessPinnedSpec` mode, `VerifiedNpkgBinding.available_slices` is now restricted exclusively to the single authenticated `selected_slice` so unpinned siblings are unrepresentable in the verified handle.
- **Regression Test:** `crates/noble-embed/tests/wave22_redteam_audit.rs::redteam_p0_keyless_pinned_spec_never_exposes_unpinned_sibling_slices`.

#### `F3-3` `[P1]` `[CLOSED]` ELF Header/Segment Validation Gaps in `crates/noble-embed/src/npkg.rs` (Invariant 9 Parity Across x86_64 & AArch64)
- **Location:** `crates/noble-embed/src/npkg.rs`
- **Vulnerabilities Fixed:**
  1. Missing `e_type` (`ET_EXEC` vs `ET_DYN`) parity check against the `.npkg` header `NPKG_FLAG_ELF_ET_EXEC` / `NPKG_FLAG_ELF_ET_DYN` flags.
  2. `PT_INTERP` was not explicitly refused (`E_EMBED_ELF_INTERP_FORBIDDEN`).
  3. `ET_EXEC` images containing `PT_DYNAMIC` were not rejected.
  4. `PT_DYNAMIC` `p_memsz == p_filesz`, single `PT_DYNAMIC` uniqueness, full forbidden dynamic-tag audit (`DT_NEEDED`, `DT_INIT*`, `DT_FINI*`, `DT_PREINIT*`, `DT_TEXTREL`, `DT_REL*`, `DT_JMPREL`, `DT_SONAME`, `DT_RPATH`, `DT_RUNPATH`, `DT_SYMBOLIC`, `DT_FLAGS*`, `DT_BIND_NOW`), mandatory `DT_NULL` terminator, and Invariant 9 mapped-byte equality (`PT_DYNAMIC` file bytes == `PT_LOAD` mapped slice at `p_vaddr`) were missing or incomplete on `aarch64`.
  5. `payload_size_bytes == 0` was not explicitly rejected, and fat `header.abi_id` was not bound to `isa_slices[0].abi_id`.
- **Regression Tests:** `crates/noble-embed/tests/wave22_redteam_audit.rs::redteam_p1_elf_type_mismatch_pt_interp_and_aarch64_pt_dynamic_split_view_rejected`, `redteam_p1_lms_height_confusion_classical_sig_and_detached_abi_rejected`.

#### `F3-4` `[P1]` `[CLOSED]` `tools/noble-pack` Duplicate JSON Keys, `PF_X` `p_memsz`, Single-ISA Cross-Checks & Temp-File Hardening
- **Location:** `tools/noble-pack/src/{elf.rs,format.rs,verify.rs}`
- **Fixes Applied:**
  - `elf.rs`: enforced `p_memsz == p_filesz` on `PF_X` `PT_LOAD` (`ElfError::ExecSegmentMemszMismatch`).
  - `format.rs`: added strict recursive duplicate-key-rejecting JSON parser (`parse_strict_metadata_json`), duplicate metadata symbol refusal in fat & v1 slices, fat `header.abi_id == verified_slices[0].abi_id` binding, ELF `e_type` vs header flag parity, single-ISA v1 `payload` vs `exec_text` parity, 1-to-1 `metadata.symbols` verification, and fail-closed `UnknownIsaProfile` on invalid v1 `isa_required`.
  - `verify.rs`: hardened `TempFileGuard::create` with `create_new(true)` and Unix `0o600` permissions.

---

### Target 4 — MCP Agent Firewall (`tools/noble-agent-firewall/src/`)

#### `F4-1` `[P0]` `[CLOSED]` HTTP/1.1 Request Smuggling (`CL+TE`, Duplicate `Content-Length`, `obs-fold`) & Server-Loop Crash DoS
- **Location:** `tools/noble-agent-firewall/src/transport.rs`
- **Exploit:** `handle_http_connection` accepted `Transfer-Encoding` alongside `Content-Length`, overwrote duplicate `Content-Length` headers instead of rejecting them, accepted `+10`/malformed `Content-Length`, allowed whitespace before `:` and `obs-fold` continuation lines, accepted bodies on `GET /health`, and propagated client framing errors straight out of `serve_loopback_http` (allowing one malformed request to terminate the entire daemon).
- **Fix:** Enforced strict RFC 9112 request-line (`METHOD SP PATH SP HTTP/1.1`) and header parsing: fail-closed `400 Bad Request` on `Transfer-Encoding`, duplicate or non-digit `Content-Length`, whitespace before `:`, `obs-fold`, control chars, non-UTF-8, truncated bodies, and `GET /health` with non-zero `Content-Length`; `414`/`431` on oversized lines or `> 64` headers / `> 16 KiB` total headers; isolated per-connection `E_IO` disconnects in `serve_loopback_http` with zero ignored `Result`s.
- **Regression Test:** `tools/noble-agent-firewall/tests/redteam_audit.rs::redteam_p0_http_request_smuggling_and_server_survival`.

#### `F4-2` `[P1]` `[CLOSED]` Stdio Oversized-Line Tail-Smuggling Desync & Unix Socket Arbitrary File/Symlink Unlink
- **Location:** `tools/noble-agent-firewall/src/transport.rs`
- **Exploit:**
  1. `read_bounded_line` returned `E_PAYLOAD_TOO_LARGE` after reading `max_bytes + 1` without draining the remainder of the line up to `\n`, causing the unconsumed tail of an oversized frame to be interpreted as the *next* JSON-RPC message (tail smuggling).
  2. `serve_unix_socket` unlinked any pre-existing `socket_path` without inspecting `symlink_metadata`, allowing symlink or regular-file clobbering.
- **Fix:** Drained oversized lines up to `\n` (bounded by `MAX_OVERSIZED_DRAIN_BYTES = 1 MiB`) so frame boundaries stay synchronized; restricted `serve_unix_socket` unlink strictly to `FileTypeExt::is_socket()` via `symlink_metadata` (refusing symlinks and regular files with `E_SYMLINK_REJECTED` / `E_TRANSPORT`).
- **Regression Tests:** `tools/noble-agent-firewall/tests/redteam_audit.rs::redteam_p1_stdio_oversized_line_tail_smuggling_prevented`, `redteam_p1_unix_socket_refuses_symlink_and_regular_file_unlink`.

#### `F4-3` `[P1]` `[CLOSED]` Audit Sink Symlink/TOCTOU, Silent Genesis Fork & Duplicate JSON Keys in Audit Verification
- **Location:** `tools/noble-agent-firewall/src/audit.rs`
- **Exploit:** `AuditChain::append` opened the audit file via `OpenOptions` without `O_NOFOLLOW`/`fstat` checks or `0o600` mode, allowed appending a fresh `seq == 0` genesis entry onto a non-empty existing audit log (forking the chain), and `parse_and_verify_audit_ndjson` used standard `serde_json::from_str` (accepting duplicate JSON keys).
- **Fix:** Opened `sink_path` with `O_NOFOLLOW` + `0o600` + `fstat().is_file()` (mapping `ELOOP` to `E_SYMLINK_REJECTED`), verified `metadata().len() == 0` before appending `seq == 0` (`E_AUDIT_CHAIN_TAMPERED`), and switched audit NDJSON line parsing to `parse_strict_json_object_bounded`.
- **Regression Test:** `tools/noble-agent-firewall/tests/redteam_audit.rs::redteam_p1_audit_sink_symlink_fork_and_duplicate_key_rejected`.

#### `F4-4` `[P1]` `[CLOSED]` Egress Secret/Path Bypasses, Ingress Sibling/Key Smuggling & Control-Char Key Injection
- **Location:** `tools/noble-agent-firewall/src/{strict_json.rs,egress.rs,engine.rs}`
- **Exploits Closed:**
  1. Egress missed hyphenated secret keys (`x-api-key`), nested objects/arrays under sensitive keys (`{"client_secret":{"v":"..."}}`), lowercase/tab `bearer\t...`, zero-width Unicode (`U+200B`, bidi/format chars) split secrets (`AK\u{200B}IA...`), NUL bytes in egress values, and double-slash/case-varied host paths (`etc//shadow`, mixed-case user-dir paths).
  2. Ingress scanned only `params.arguments`, allowing prompt-injection/NUL/secret smuggling in `params._meta`, extra top-level fields, or object keys.
  3. `strict_json.rs` did not reject NUL / ASCII control chars / invisible Unicode format/bidi chars inside JSON keys.
- **Fixes Applied:** Normalized sensitive keys and propagated `under_sensitive_key` recursively; stripped invisible Unicode format chars prior to egress secret/path and ingress pattern checks; rejected NUL/control/invisible chars on all JSON keys (`strict_json.rs`) and egress values (`egress.rs`); scanned the entire parsed ingress JSON-RPC object including keys (`engine.rs`, `egress.rs`).
- **Regression Tests:** `tools/noble-agent-firewall/tests/redteam_audit.rs::redteam_p1_ingress_sibling_params_and_key_smuggling_blocked`, `redteam_p1_egress_secret_and_path_smuggling_bypasses_closed`.

#### `F4-5` `[P2]` `[CLOSED]` Non-Strict JSON Parsing on `noble-execd` Admission RPC Response
- **Location:** `tools/noble-agent-firewall/src/policy.rs`
- **Fix:** Replaced `serde_json::from_slice` on `noble-execd` RPC responses with `parse_strict_json_object_bounded` so duplicate keys or depth bombs from an IPC peer fail closed.

---

### Target 5 — `crates/noble-pcc-elf-core/src/` & `crates/noble-pcc/src/pcc_elf/` (Grade: **A**)

- **FCIS Split & Feature Gate Audit:** `cargo check --offline --no-default-features -p noble-pcc --lib --bins` passes cleanly, confirming the Wave 21 `pvh-audit` feature gate cleanly decouples `noble-pcc-core` without breaking `noble-pcc-elf-core` or `pcc_elf`.
- **Structural TCB Invariants:** Verified `#![forbid(unsafe_code)]`, `0` safety-lint `#[allow(...)]` suppressions, `0` `..` struct wildcards inside TCB digest/binding/admission functions, and exact enforcement of `PN_XNUM` rejection, W+X rejection (`E_PCC_WX_SEGMENT`), `DT_NEEDED`/`DT_INIT_ARRAY` refusal, Invariant 8 PVH physical non-overlap, Invariant 9 `PT_DYNAMIC` mapped-byte equality, and Invariant 10 half-open interval union accounting.
- **Regression Test:** `crates/noble-pcc/tests/wave22_pcc_elf_delta_redteam.rs::redteam_pcc_elf_core_and_fcis_split_invariants`.

---

## 3. 18 Never-Regress TCB Invariants Cross-Check

| Invariant(s) | Audit Outcome | Notes |
|---|---|---|
| **1–7, 11–13, 15, 18** | **PASS** | Consumer-owned statements/receipts, `src_snapshot` pinning, `SealedExportFile` private constructors, `BaseExportCheckpointCache` fail-closed closure/prefix isolation, `0` classical sigs in `.npkg` & firewall policy. |
| **8–10** | **PASS (after F3-3/F3-4)** | `noble-pcc-elf-core` & `pcc_elf` clean; AArch64 `PT_DYNAMIC` mapped-byte equality (Invariant 9) and `PF_X` `p_memsz == p_filesz` (Invariant 10) closed in `noble-embed` and `noble-pack`. |
| **14** | **PASS (after `8d70b834` + Wave 23)** | Exact signed `disp8`/`imm8`/`rel8`/`imm32` extensions closed across `NobleReflectiveExecCertSem.lean` (`F1-1`, `F1-3`) & `NobleParseFastByteProof.lean` (`F1-4`) and triple-kernel verified. |
| **16** | **PASS (after F3-1/F3-2 + Wave 23)** | Zero `..` wildcards in audited TCB digest/binding functions; `KeylessPinnedSpec` makes unpinned sibling slices unrepresentable; `DeclValuePolicy` & `ReplayRequirement` closed enums eliminate the final 2 `cargo-octet` `raw_bool_parameter` warnings (`Status: clean — 0 Findings, 0 Warnings, 0 Errors` across all 5 TCB crates). |
| **17** | **PASS (after `8d70b834`)** | `NobleReflectiveExecCertSem.lean` (`F1-2`) enforces `8 <= staticStackBytes <= maxStackLimit`, forbids `.rsp` in `memBounds`, and binds `st0.maxStack <= staticStackBytes` in `ValidEntryState`. |

---

## 4. Verification Receipts

All mandatory verification gates executed cleanly offline on the committed state:

- `cargo test --offline -p noble-embed -p noble-pcc --test wave22_pcc_elf_delta_redteam`: **2/2 PASS**
- `cargo test --offline -p noble-embed` (unit + `wave22_redteam_audit`): **7/7 PASS** (`2` unit + `5` new red-team tests)
- `cargo test --offline --manifest-path tools/noble-pack/Cargo.toml`: **5/5 PASS**
- `cargo test --offline --manifest-path tools/noble-agent-firewall/Cargo.toml`: **22/22 PASS** (`16` E2E + `6` new red-team tests)
- `cargo check --offline --no-default-features -p noble-pcc --lib --bins`: **PASS**
- `cargo-octet check -p noble-embed`: **Status: clean — 0 Findings, 0 Warnings, 0 Errors**
- `(cd tools/noble-agent-firewall && cargo-octet check)`: **0 Errors** (and `0` `ignored_result` warnings)
- `./scripts/check-tcb-hygiene.sh`: **10/10 PASS (`ALL_TCB_HYGIENE_GATES_PASSED`, `noble-pcc` `prod_loc=17654 <= 17654`)**
- `bun scripts/check-tcb-rule-ledger.mjs`: **PASS (`30/30` rules, `74` symbols, `102` tests, `34` bedrock files, `tcb_lock_verified: true`)**
- `cargo-octet check` (all 5 TCB crates): **Status: clean — 0 Findings, 0 Warnings, 0 Errors**
- `cargo check --offline --workspace && cargo test --offline -p noble-pcc --lib -p noble-witness-check` + `cargo test --offline -p noble-witness-check`: **`0` warnings; `118/118` `noble-pcc` lib PASS, `2/2` `noble-witness-check` lib PASS, `15/15` `witness_check_cli` PASS**
- Triple-kernel Lean 4.35 verification (`F1-3` closure):
  - `NobleReflectiveExecCertSem`: `nanoda_bin` 8 MiB (`3,440` decls, `0` errors) + `con-ron --verified --jobs=1` (`3,052` decls) + `leanchecker-paranoid --fresh` PASS; axioms `⊆ [propext, Classical.choice, Quot.sound]`
  - `NobleReflectiveCertDemo`: `nanoda_bin` 8 MiB (`3,441` decls, `0` errors) + `con-ron --verified --jobs=1` (`3,053` decls) + `leanchecker-paranoid --fresh` PASS; axioms `⊆ [propext, Classical.choice, Quot.sound]`
- Host-path scan on `docs/audit-wave22-redteam-report.md`: **0 matches**

Upstream Friction: none
