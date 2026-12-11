# Wave 22 Adversarial Red-Team Audit Report (Track D)

> **Scope:** Deep cross-module adversarial source audit of all Wave 21 deliverables against the 18 Never-Regress TCB Invariants (`docs/vault/02-audit-postmortems-and-tcb-invariants.adoc §7`), coupled with type-level / structural remediations for all in-fence P0/P1 bugs and reproducing negative regression suites.
>
> **Audit Methodology:** Fable/Astra-style exploit-first white-box audit. Every finding is backed by exact file/line citations, concrete attack vectors, and either a closed remediation + passing adversarial regression test (`CLOSED`) or an exact remediation specification alerted to the swarm coordinator (`OPEN`, out-of-fence).

---

## 1. Executive Scorecard

| Audit Surface | Primary Files | Pre-Fix Grade | Post-Fix Grade | P0 | P1 | P2 | Status |
|---|---|---|---|---:|---:|---:|---|
| **Target 1A — Reflective ExecCert Lean Semantics** | `verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean` | **C** | **C** *(out-of-fence)* | 2 | 1 | 0 | `OPEN` (alerted `@coordinator`) |
| **Target 1B — FIPS ACVP & Fast Parser Proofs** | `verification/gpu-lower/proofs/NobleFipsAcvpCodecSem.lean`, `NobleParseFastByteProof.lean` | **A- / B+** | **A- / B+** *(out-of-fence)* | 0 | 1 | 1 | `OPEN` (alerted `@coordinator`) |
| **Target 2 — Option B Delta Export & Checkpoint Cache** | `crates/noble-pcc/src/release/delta_export.rs`, `option_b_sandbox.rs` | **B+** | **B+** *(out-of-fence)* | 0 | 1 | 2 | `OPEN` (probed + alerted `@coordinator`) |
| **Target 3 — Fat `.npkg` Embedder & Packer** | `crates/noble-embed/src/npkg.rs`, `tools/noble-pack/src/{isa,format,elf,verify}.rs` | **C** | **A** | 2 | 2 | 0 | **ALL CLOSED** (`wave22_redteam_audit.rs`) |
| **Target 4 — MCP Agent Firewall (`noble-agent-firewall`)** | `tools/noble-agent-firewall/src/{audit,egress,engine,policy,strict_json,transport}.rs` | **C** | **A** | 1 | 3 | 1 | **ALL CLOSED** (`redteam_audit.rs`) |
| **Target 5 — `noble-pcc-elf-core` & `pcc_elf` FCIS Split** | `crates/noble-pcc-elf-core/src/lib.rs`, `crates/noble-pcc/src/pcc_elf/` | **A** | **A** | 0 | 0 | 0 | **CLEAN** (`wave22_pcc_elf_delta_redteam.rs`) |

**Totals:** `5` P0 findings (`3` CLOSED in-fence, `2` OPEN out-of-fence in Lean), `8` P1 findings (`5` CLOSED in-fence, `3` OPEN out-of-fence in Lean / `delta_export.rs`), `4` P2 findings (`1` CLOSED in-fence, `3` OPEN out-of-fence).

---

## 2. Detailed Findings & Remediations

### Target 1 — Lean 4.35 Formal Semantics & Machine-Byte Refinement Proofs

#### `F1-1` `[P0]` `[OPEN — Out-of-Fence]` Signed `disp8` Mis-Modeling in `NobleReflectiveExecCertSem.lean`
- **Location:** `verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean:437-454`, `765-780`
- **Root Cause:** `stepExecInstr` evaluates `loadU64Disp8` and `storeU64Disp8` using unsigned `disp8.toNat` (`0..255`), and `symStepCheck` enforces `disp8.toNat + 8 <= bound`. On real x86-64 hardware, ModRM `mod = 01` **sign-extends** `disp8` to `[-128, +127]`.
- **Exploit:** A forged `ExecCert` carrying machine bytes `48 8b 47 80` (`mov rax, [rdi - 128]`) for a 256-byte buffer passes `checkExecCert = true` (since `128 + 8 <= 256` in the unsigned model) while dereferencing `rdi - 128` out-of-bounds before the buffer start on AMD Zen 5 silicon.
- **Invariant Violated:** Invariant 14 (Exact Width & Spec Parity on Target Decoders).
- **Exact Remediation:** Require `disp8.toNat < 128` inside `decodeRexW` (rejecting negative displacements at decode time) OR sign-extend `disp8` in `stepExecInstr` and require `disp8.toNat < 128` in `symStepCheck`. Re-verify with triple-kernel + strict 8 MiB `nanoda_bin`.

#### `F1-2` `[P0]` `[OPEN — Out-of-Fence]` Vacuous `maxStackLimit` & Unprotected `[rsp + disp]` Stack Writes in `NobleReflectiveExecCertSem.lean`
- **Location:** `verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean:179-180`, `465-466`, `702-708`, `771-780`, `851`, `882`, `1429`
- **Root Cause:**
  1. `MachineState.stackUsed` and `MachineState.maxStack` are never updated by any decoded instruction (`execBytesBounded` leaves `maxStack` equal to its entry value), making the proved postcondition `stF.maxStack <= cert.maxStackLimit` a tautology derived directly from `ValidEntryState` (`st0.maxStack <= cert.maxStackLimit`) — completely decoupled from `cert.staticStackBytes` and actual stack traffic.
  2. `storeU64Disp0`/`storeU64Disp8` permit arbitrary writes to `[rsp + disp]` whenever `cert.memBounds` includes an entry for `.rsp`, allowing a certified function to overwrite its caller's return address at `[rsp + 0]` without failing `checkExecCert`.
- **Invariant Violated:** Invariant 17 (Arbitrary `stackMem0`, Definite Assignment & Concrete `peakStackFn`).
- **Exact Remediation:**
  1. Reject `baseReg == .rsp` in `checkExecCert`'s `memBounds` validation (or carve out `[rsp, rsp + 8)` return-address protection and require explicit arbitrary `stackMem0` preservation).
  2. Require `cert.staticStackBytes >= 8` (accounting for the call return address) and thread `cert.staticStackBytes` + explicit stack-frame allocation instructions (`sub rsp, imm` / `push`) into `MachineState.stackUsed` / `MachineState.maxStack`.

#### `F1-3` `[P1]` `[OPEN — Out-of-Fence]` Unsigned `rel8` Target Arithmetic in `jzRegRel8`
- **Location:** `verification/gpu-lower/proofs/NobleReflectiveExecCertSem.lean:461-464`
- **Root Cause:** `jzRegRel8` computes `nextPc + rel8.toNat` unsigned instead of signed 8-bit relative offset (`-128..+127`). Currently unreachable through `checkExecCert` because `symStepCheck` rejects `.jzRegRel8` (`line 781`), so non-exploitable today but a latent soundness trap if `jzRegRel8` is enabled.
- **Exact Remediation:** Implement signed `rel8` PC arithmetic or explicitly restrict `rel8.toNat < 128` in `decodeOne` / `stepExecInstr`.

#### `F1-4` `[P1]` `[OPEN — Out-of-Fence]` Unsigned `imm8`/`disp8`/`imm32` Extensions in `NobleParseFastByteProof.lean`
- **Location:** `verification/gpu-lower/proofs/NobleParseFastByteProof.lean:487-531`
- **Root Cause:** `decodeOneInsn` decodes x86-64 `0x83` (`add/sub/cmp r/m64, imm8`), `0x8d` (`lea r64, [reg + disp8]`), `0x0f 0xb6` (`movzx r64, byte [reg + disp8]`), and `0x48 0x81 0xf9` (`cmp rcx, imm32`) using unsigned `toNat` rather than x86-64 sign-extension. All concrete UTF-8 chunks in the current proof use small positive immediates (`< 128` and `65536`), so `utf8_fast_exec_refines_spec` remains true on silicon today, but any future chunk using `imm8 >= 0x80` or `imm32 >= 0x8000_0000` would silently diverge from hardware.
- **Invariant Violated:** Invariant 14 (Exact Width & Spec Parity on Target Decoders).
- **Exact Remediation:** Guard `imm8 < 128`, `disp8 < 128`, and `imm32 < 0x8000_0000` in `decodeOneInsn` (or model exact sign-extension).

#### `F1-5` `[P2]` `[OPEN — Honest Boundary Disclosure]` Specification vs. Machine-Byte Scope in `NobleFipsAcvpCodecSem.lean` and `NobleParseFastByteProof.lean`
- **Location:** `verification/gpu-lower/proofs/NobleFipsAcvpCodecSem.lean`, `NobleParseFastByteProof.lean` §5–6
- **Observation:** `NobleFipsAcvpCodecSem.lean` (ML-KEM / ML-DSA byte codecs + ACVP KATs) and `NobleParseFastByteProof.lean` §5–6 (HTTP/1.1 request parser and DNS wire parser) are sound, non-vacuous pure-Lean specifications (`0 sorry`, `0 bv_decide`), whereas full x86-64 machine-byte refinement currently covers `noble_utf8_validate_fast` (`utf8_fast_exec_refines_spec`). Ensure external docs continue disclosing this tier boundary honestly.

---

### Target 2 — `crates/noble-pcc/src/release/delta_export.rs` & `option_b_sandbox.rs`

#### `F2-1` `[P1]` `[OPEN — Out-of-Fence]` Missing Trailing-Newline Boundary Check in `VerifiedBaseExportCheckpoint` (NDJSON Line-Splice Discrepancy)
- **Location:** `crates/noble-pcc/src/release/delta_export.rs:136-209`
- **Root Cause:** `VerifiedBaseExportCheckpoint::build_and_verify_base` and `seal_from_parsed` do not verify that `base_sealed` ends with `b'\n'`. Because `OptionBExportDag::parse_ndjson_lines_into` uses `BufRead::read_line`, a non-`\n`-terminated base export parses cleanly as `base_sealed`. If a candidate export is formed as `base_no_nl || delta` (spliced without `\n` onto the final base JSON line), full `verify_option_b_export_file` **rejects** it (`E_OPTB_EXPORT_INVALID`), whereas `verify_candidate_export_file_with_clock` hashes `base_no_nl` (`0..prefix_byte_len`), matches `prefix_blake3`, and then reads `delta` from byte `prefix_byte_len` as a fresh line — **accepting** a candidate that full verification and independent kernels reject!
- **Note on Security Severity:** Independent triple-kernel replay (`nanoda_bin`, `con-ron`, `leanchecker-paranoid`) runs over the full candidate export file and rejects malformed spliced NDJSON, preventing a full proof forgery; however, this breaks semantic equivalence between full and delta Option B AST verification.
- **Repro Probe:** `crates/noble-pcc/tests/wave22_pcc_elf_delta_redteam.rs::redteam_delta_export_cache_bounds_and_line_splice_probe` proves the precondition (`compute_pinned_base_decl_digest` accepts non-`\n`-terminated NDJSON base) and proves full `verify_option_b_export` rejects the line-spliced candidate with `E_OPTB_EXPORT_INVALID`.
- **Exact Remediation:** Enforce that `base_sealed` ends with `b'\n'` inside both `build_and_verify_base` and `seal_from_parsed` (returning `E_OPTB_DELTA_CHECKPOINT_UNVERIFIED` if the final byte is not `b'\n'`).

#### `F2-2` `[P2]` `[OPEN — Out-of-Fence]` Ascending `prefix_lens` Scan Order & Duplicate Prefix Hash in `BaseExportCheckpointCache`
- **Location:** `crates/noble-pcc/src/release/delta_export.rs:298-320`
- **Observation:** `BaseExportCheckpointCache::verify_candidate_export_file_with_clock` iterates `BTreeSet<u64>` `prefix_lens` in ascending order (so a shorter cached prefix shadows a longer cached prefix for the same closure), and hashes the matching prefix a second time inside `VerifiedBaseExportCheckpoint::verify_candidate_export_file_with_clock`. Not a soundness bug, but iterating `.rev()` and avoiding double-hashing improves hit selectivity and latency.

#### `F2-3` `[P2]` `[OPEN — Out-of-Fence]` `isUnsafe` Not Checked on Block `inductive` Records During Export Parse
- **Location:** `crates/noble-pcc/src/release/option_b_sandbox.rs:2965-2979`
- **Observation:** While `def` checks `safety == "safe"`, block `inductive` parsing does not inspect `isUnsafe` during NDJSON ingestion. Mitigated downstream by mandatory triple-kernel replay (`nanoda_bin` + `con-ron` + `leanchecker-paranoid`), which rejects unsafe inductives; rejecting `isUnsafe: true` in `ExportDag` provides cleaner fail-fast defense-in-depth.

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
| **14** | **OPEN (F1-1, F1-3, F1-4)** | Unsigned `disp8`/`imm8`/`rel8`/`imm32` extensions in `NobleReflectiveExecCertSem.lean` & `NobleParseFastByteProof.lean` (out-of-fence; alerted `@coordinator`). |
| **16** | **PASS (after F3-1/F3-2)** | Zero `..` wildcards in audited TCB digest/binding functions; `KeylessPinnedSpec` now makes unpinned sibling slices unrepresentable in `VerifiedNpkgBinding`; `SealedExportFile` unforgeable outside `noble-pcc`. |
| **17** | **OPEN (F1-2)** | `NobleReflectiveExecCertSem.lean` leaves `maxStack` unlinked from `staticStackBytes` and allows `[rsp + disp]` writes via `memBounds` (out-of-fence; alerted `@coordinator`). |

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
- `./scripts/check-tcb-hygiene.sh`: **10/10 PASS (`ALL_TCB_HYGIENE_GATES_PASSED`)**
- Host-path scan on `docs/audit-wave22-redteam-report.md`: **0 matches**

Upstream Friction: none
