# Step 7B: Broader Model Migrations & Matched Cost Comparisons

> **Scope & Provenance:** Every line count, Lean 4.35 compile time, `leanexport` size, `nanoda_bin` (strict 8 MiB stack, `ulimit -s 8192`) declaration count/time/peak RSS, `con-ron --verified --jobs=1` declaration count/time/peak RSS, `leanchecker-paranoid --fresh` verdict, and `verification/pcc-route-coverage.json` entry below was measured live on the reference AMD Zen 5 host against the Step 7B tree (`Lean 4.35.0`, `nanoda_bin 0.4.19`, `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh`). Zero `.olean` files are committed.

---

## 1. Model Migration Summary (All 4 Admitted x86-64 Models)

Step 4 (`verification/gpu-lower/proofs/NobleRegionBridge.lean`) bridged `NobleRegionMachine` to **Model 1 (`X86_64RegAllocLinkedSem`)** under 7 explicit bridge invariants (`FlagLivenessInv`, `MemPermInv`, `InitReadInv`, `StackRepInv`, `RetContInv`, `FaultInv`, `ResourceAccInv`). Step 7B (`verification/gpu-lower/proofs/NobleModelMigrations.lean`, `5,912` lines, `0` errors, `0` warnings) migrates the remaining **3 admitted models** one at a time under the exact same 7 invariants, with **arbitrary `stackMem0 : Mem` and `mem0 : Mem`**, zero `emptyMem` defaults, zero `sorry`/`admit`/`native_decide`/`bv_decide`, and `0` duplicate core type definitions (`noble-ci-gates lean-core-uniqueness`: `192` `.lean` files, `0` violations).

| # | Admitted Target Model | Module | State Relation | Entry / Step / Transfer Theorems | Concrete Promoted Instance | Key Model-Specific Semantics Handled |
|---|---|---|---|---|---|---|
| **1** | `X86_64RegAllocLinkedSem` (Step 4) | `NobleRegionBridge.lean` (`4,078` L) | `BridgeStateRel` | `bridge_entry`, `bridge_step`, `bridge_transfer` | `bridge_promote_mem_fill` (`47 B` writable-output `mem_fill`) | Unified `Mem`, strict flag clearing (`ExecRALinkedStrictFlags` + `ExecRALinked`), caller/callee frames |
| **2** | `X86_64RegAllocSem` (Step 7B) | `NobleModelMigrations.lean` | `BridgeToRegAllocRel` | `bridge_to_regalloc_entry`, `bridge_to_regalloc_step`, `bridge_to_regalloc_sim`, `bridge_to_regalloc_transfer` (+ `execX86StrictFlags_to_execX86`) | `bridge_regalloc_inst_spilling_leaf` (`43 B`, 15 insns, `32 B` spill frame `[rbp-8]`/`[rbp-16]`, RO load + WR store, arbitrary `stackMem0`/`mem0`/`flags0`) | **Halt-on-return semantics:** `X86_64RegAllocSem.stepInst .ret` sets `halted := true` without advancing `rsp` (`stFin.regs .rsp = a.sp`, `u.r .rsp = a.sp + 8#64`, `readMem64Le stFin.mem a.sp = readMem64Le a.stackMem0 a.sp`) |
| **3** | `X86_64StoreWorldSem` (Step 7B) | `NobleModelMigrations.lean` | `BridgeToStoreWorldRel` | `bridge_to_storeworld_entry`, `bridge_to_storeworld_step`, `bridge_to_storeworld_sim`, `bridge_to_storeworld_transfer` | `bridge_storeworld_inst` (`39 B`, 3 fragments, conditional `cmp`/`je` branch, writable byte store, `10`/`12` exact insns) | **Strict flag-clearing correspondence** via `X86_64FlagSafety.CallLinkAndStoreWorld` (`ExecStoreWorldStrictFlags`, `ExecStoreWorld`, `ExecStoreWorldLinkedStrictFlags`, `ExecStoreWorldLinked`) + split heap/stack memory |
| **4** | `X86_64CallLinkSem` (Step 7B) | `NobleModelMigrations.lean` | `BridgeToCallLinkRel` | `bridge_to_calllink_entry`, `bridge_to_calllink_step`, `bridge_to_calllink_sim`, `bridge_to_calllink_transfer` | `clPlacedCallee_bridge_certified` + `bridge_calllink_inst` (`36 B` linked image = `25 B` caller + `11 B` bridge-certified callee @ `targetOff = 25`, `7` caller steps + `4` callee insns = **`11` inclusive insns**) | **Concrete call-link state & callee-table correspondence** (`CalleeTableCorresp`: `linkTableWellFormed`, `hasBytesAt`, `LinkedCalleeEntryFlagsInvariant`, `CalleeResourceSound`, `CalleeFramePreserving`) across `ExecCallLinkStrictFlags`, `ExecCallLink`, `ExecLinkedBinary`, and `ExecLinkedBinaryResource` |

### Cold Triple-Kernel Verification of `NobleModelMigrations.lean`
- **Lean 4.35.0:** PASS in `8,746 ms` (`0` errors, `0` warnings). All **20/20** exported theorems audited via `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0 Lean.ofReduceBool`).
- **`leanexport` (all 20 exported theorem roots):** `40,356,114 B` (`2,869 ms`, `SHA-256: 943d3f94d4e6e38deee2cc3178916c8f1c00dcf55330b12f10224676da28941e`).
- **`nanoda_bin` @ strict 8 MiB stack (`ulimit -s 8192`, `stack_size_bytes: 8388608`, `unpermitted_axiom_hard_error: true`):** **`Checked 5298 declarations with no typechecker errors`** (`4,076 ms`, `69.4 MiB` peak RSS).
- **`con-ron --verified --jobs=1`:** **`con-ron: accepted 4684 declarations (--verified)`** (`4,707 ms`, `170.9 MiB` peak RSS).
- **`leanchecker-paranoid --fresh --verbose NobleModelMigrations`:** **PASS** (`338,042 ms`, `replaying NobleModelMigrations with --fresh`).
- **CI & Hygiene Gates:** `noble-ci-gates lean-core-uniqueness` **PASS** (`192` `.lean` files, `0` violations); `./scripts/check-tcb-hygiene.sh` **12/12 PASS** (`0` stray `.olean`s).

---

## 2. Matched Cost Comparison #1 — Byte Levenshtein / Myers Across 3 Routes

**Matched task:** Same functional specification (`NobleByteEdit` / `NobleByteLevenshtein` / `NobleMyersModel`, `1,601` shared spec lines), same caller ABI and region contract (`NobleByteLevRegions.lean`, `208` lines), same end-to-end native-byte soundness theorem (`valid_run`) across three proof architectures — including **two routes (`NobleMyersComplete` vs `NobleSupMyersComplete`) proving the exact same `1,917 B` superopt x86-64 binary**.

### Line-Count Breakdown (Exact `wc -l` at Current `HEAD`)

| Route & Root Theorem | Binary Size | Hand-Written Artifact-Specific Proof Lines | Generated Artifact Lines | Shared Source Proof (Amortized Once per `.nssa`) | Shared Framework Infrastructure (Amortized Across All Kernels) |
|---|---:|---:|---:|---:|---:|
| **Route A1 — Machine-Level Hand Proof (Blocks)** `NobleBlocksComplete.lean` (`NobleByteLev.Blocks.Native.valid_run`) | `3,660 B` | **`13,531`** (`19` files: `Machine` 315, `PackedLev` 384, `Levenshtein` 361, `Row` 187, `Sum` 860, `Effects` 554, `Execution` 526, `Cuts` 671, `Memory` 556, `Entry` 659, `Profiles` 616, `Build` 1,004, `Tiny` 1,288, `Short` 1,246, `Double` 1,250, `Seed` 880, `Interior` 728, `Long` 554, `Finish` 567, `Complete` 325) | `435` (`NobleBlocksBytes`) | `0` (fused into machine proof) | `1,232` (`X86_64ScalarSuperoptSem` 279 + `NobleNativeMachine` 372 + `NobleNativeMemory` 362 + `NobleNativeBlocksBridge` 219) |
| **Route A2 — Machine-Level Hand Proof (Myers Superopt)** `NobleMyersComplete.lean` (`NobleByteLev.Myers.Native.valid_run`) | **`1,917 B`** | **`4,172`** (`8` files: `Frame` 192, `Edges` 581, `Clear` 603, `Single` 551, `Table` 481, `Double` 678, `Long` 1,002, `Complete` 84) | `3,675` (`Bytes` 357 + `Steps` 3,318) | `0` (fused into machine proof; note Vault 37 cited `4,937` = `4,172` + `765` `NobleMyersModel`) | `1,013` (`X86_64ScalarSuperoptSem` + `NobleNativeMachine` + `NobleNativeMemory`) |
| **Route B — Validator + Regalloc Myers** `NobleRegMyersComplete.lean` (`NobleByteLev.Myers.Reg.valid_run`) | `2,195 B` (`176 B` frame, `128 B` locals) | **`136`** (`57` pre-Step-3A; +79 for Step 3A `ImageBound`, `execRegionInsns`, `insnBound`, `FinalMem`) | `1,190` (`Bytes` 373 + `Source` 817) | **`2,847`** (`NobleRegMyersSrc*`, 8 files — proved ONCE across all lowerings of `levenshtein.nssa`) | `11,818` (`NobleRegionMachine` 855 + `NobleNativeSym` 1,117 + `NobleBoundedBreakSem` 5,475 + `NobleNativeRefine*` 4,012 + `NobleNativeSrc` 359) |
| **Route C — Validator + Superopt Myers** `NobleSupMyersComplete.lean` (`NobleByteLev.Myers.Sup.valid_run`) | **`1,917 B`** *(same binary as A2!)* | **`55`** (`41` pre-Step-3A; **`0` lines** of new source or bound proof!) | `1,174` (`Bytes` 357 + `Source` 817) | **`0` new** (reuses `NobleRegMyersSrc*` verbatim via `same_source : source = Reg.source := rfl`) | `11,818` (same shared validator) |

### Live Checker Cost Comparison (Lean 4.35, `nanoda_bin` @ 8 MiB Stack, `con-ron --verified --jobs=1`)

| Route & Root Theorem | Artifact-Specific Lean 4.35 Compile | Shared Source Proof Compile | `leanexport` Size (Time) | `nanoda_bin` (8 MiB) Decls / Time / Peak RSS | `con-ron --verified --jobs=1` Decls / Time / Peak RSS |
|---|---:|---:|---:|---:|---:|
| **A1 — Blocks Hand Proof** (`NobleBlocksComplete`) | **`394,507 ms`** (`394.5 s`) | — | `51,988,414 B` (`1,883 ms`) | `7,075` / **`170,322 ms`** / `347.5 MiB` | `6,525` / **`166,647 ms`** / `587.9 MiB` |
| **A2 — Myers Hand Proof** (`NobleMyersComplete`, `1,917 B`) | **`141,907 ms`** (`141.9 s`; `Steps` alone `96.6 s`) | — | `36,731,123 B` (`2,024 ms`) | `6,071` / **`69,051 ms`** / `200.2 MiB` | `5,611` / **`62,739 ms`** / `388.8 MiB` |
| **B — Validator Regalloc Myers** (`NobleRegMyersComplete`, `2,195 B`) | **`17,071 ms`** (`17.1 s`) | `15,488 ms` (`15.5 s`, once) | `57,077,429 B` (`3,407 ms`) | `7,141` / **`12,204 ms`** / `735.6 MiB` | `6,512` / **`17,644 ms`** / `1,575.7 MiB` |
| **C — Validator Superopt Myers** (`NobleSupMyersComplete`, `1,917 B`) | **`13,845 ms`** (`13.8 s`) | **`0 ms`** (reused verbatim) | `57,074,874 B` (`3,045 ms`) | `7,162` / **`12,848 ms`** / `720.4 MiB` | `6,533` / **`15,148 ms`** / `1,704.7 MiB` |

### Key Takeaways (Matched A2 vs C on the Exact Same `1,917 B` Binary)
1. **75.9x reduction in hand-written artifact-specific proof:** `4,172` lines (`NobleMyers*`) → **`55` lines** (`NobleSupMyersComplete`; `41` lines pre-Step-3A = `101.8x`), with **`0` lines** of new source or bound proof when adding a second lowering (superopt after regalloc). Generated proof drops **3.13x** (`3,675` → `1,174` lines, eliminating the `3,318`-line generated `NobleMyersSteps.lean` trace).
2. **10.2x faster Lean compile & 4.1x–5.4x faster independent checking:** Artifact-specific Lean 4.35 compile drops from `141.9 s` → `13.8 s` (`28.5x` faster than `NobleBlocks*`'s `394.5 s`). `nanoda_bin` @ 8 MiB drops **5.4x** (`69.1 s` → `12.8 s`; `13.3x` faster than `NobleBlocks*`) and `con-ron --verified --jobs=1` drops **4.1x** (`62.7 s` → `15.1 s`; `11.0x` faster than `NobleBlocks*`).
3. **Honest memory & export-size trade-off:** Symbolic validator replay (`decide +kernel`) increases peak checker RSS (`720.4 MiB` vs `200.2 MiB` in `nanoda_bin`; `1,704.7 MiB` vs `388.8 MiB` in `con-ron`) and export size (`57.1 MiB` vs `36.7 MiB`) because kernel reduction traverses the validator closure over the decoded CFG. Strict 8 MiB `nanoda_bin` stack (`ulimit -s 8192`) passes cleanly across all four routes with zero stack overflows.

---

## 3. Matched Cost Comparison #2 — Writable-Output `mem_fill` & `break_if` `literal_find`

| Kernel & Route | Image Size | Legacy `regalloc_linked` Coverage Status | Hand-Written Artifact Lines | Generated Artifact Lines | `leanexport` Size (Time) | `nanoda_bin` (8 MiB) Decls / Time / Peak RSS | `con-ron --verified --jobs=1` Decls / Time / Peak RSS |
|---|---:|---|---:|---:|---:|---:|---:|
| **`mem_fill` — Validator Only** (`NobleMemFillComplete.lean`, `NoblePilot.MemFill.mem_fill_run`) | `47 B` | Writable-output pilot (explicit `FinalMem` + `memFramePreserved` + 6 negative controls) | `447` (spec + measure bound + `mem_fill_run` + 6 negative controls) | `71` (`Bytes` 31 + `Source` 40) | `33,333,981 B` (`2,109 ms`) | `5,606` / **`2,417 ms`** / `62.1 MiB` | `5,029` / **`3,652 ms`** / `152.8 MiB` |
| **`mem_fill` — Bridge Promotion to `X86_64RegAllocLinkedSem`** (`NobleRegionBridge.lean`, `bridge_promote_mem_fill`) | `47 B` | Promoted directly into admitted `ExecRALinkedStrictFlags` + `ExecRALinked` with `ImageBound` + exact `insns ≤ insnBound` | `+110` promotion lemma (amortized bridge: `4,078` L) | `71` (reused) | `48,974,911 B` (`4,123 ms`) | `6,495` / **`7,939 ms`** / `74.4 MiB` | `5,868` / **`6,402 ms`** / `181.3 MiB` |
| **`literal_find` — Validator** (`NobleLitFindComplete.lean`, `NobleSearch.LiteralFind.find_run`) | `1,026 B` | **REFUSED** by `regalloc_linked` (`E_PCC_REGALLOC_UNSUPPORTED_OP` on `break_if`) — **ACCEPTED & VERIFIED** by validator! | `74` completion + `491` `NobleLitFindSrc.lean` | `523` (`Bytes` 174 + `Source` 349) | `36,591,403 B` (`2,605 ms`) | `5,800` / **`4,310 ms`** / `349.5 MiB` | `5,217` / **`7,071 ms`** / `895.2 MiB` |

**Findings:**
- **Bridge promotion overhead (`mem_fill`):** Lifting a validator-verified writable-output kernel (`NoblePilot.MemFill.mem_fill_run`) all the way into the admitted `X86_64RegAllocLinkedSem` target model (`bridge_promote_mem_fill`) adds only `+889` `nanoda_bin` decls (`+15.9%`), `+839` `con-ron` decls (`+16.7%`), and `+12.3 MiB` `nanoda_bin` peak RSS (`62.1 → 74.4 MiB`), while transferring `ImageBound`, exact inclusive instruction bounds, strict flag clearing, and `memFramePreserved` without re-proving any kernel-specific logic.
- **Closure of legacy `break_if` refusals (`literal_find`):** `kernels/search/literal_find.nssa` is rejected by both legacy routes (`regalloc_leaf` and `regalloc_linked`) with `E_PCC_REGALLOC_UNSUPPORTED_OP`, yet verifies cleanly through the validator route in **`8.9 s`** Lean compile (`4.3 s` `nanoda_bin` @ 8 MiB, `7.1 s` `con-ron --verified`) with a **`74`-line** completion module.

---

## 4. Complete Ledger Failure Triage (`verification/pcc-route-coverage.json`)

The ledger tracks **76 kernels** across two legacy routes (`regalloc_leaf`: `0` verified / `62` rejected / `0` skipped / `14` not compiled; `regalloc_linked`: **`45` verified / `20` rejected / `4` skipped / `7` not compiled**). Every one of the **31 non-verified kernels** on `regalloc_linked` falls into one of six exact categories:

### Category 1: `E_PCC_REGALLOC_UNSUPPORTED_OP` — `break_if` / Non-RAM Control-Flow Refusals (**4 kernels**)
All 4 compile cleanly under `regalloc_linked` (`text_len` shown) but are refused by the legacy linked checker because it lacks `break_if` support. **Two of the four (`levenshtein.nssa` and `literal_find.nssa`) ALREADY PASS the validator route (`NobleRegMyersComplete`, `NobleSupMyersComplete`, `NobleLitFindComplete`)!**

| Kernel | `regalloc_linked` `text_len` (baseline) | Current Status & Migration Path |
|---|---:|---|
| `kernels/search/levenshtein.nssa` | `4,838 B` (`7,154 B`) | **ALREADY VERIFIED by validator** (`NobleRegMyersComplete`, `NobleSupMyersComplete`; `12.2–12.8 s` `nanoda_bin` 8 MiB) |
| `kernels/search/literal_find.nssa` | `1,766 B` (`2,908 B`) | **ALREADY VERIFIED by validator** (`NobleLitFindComplete`; `4.3 s` `nanoda_bin` 8 MiB) |
| `kernels/crypto/blake3_streaming_tree.nssa` | `16,677 B` (`23,152 B`) | Uses `break_if`; ready for validator route once loop-exit hints + source proof are authored |
| `kernels/crypto/mlkem1024_acvp_codec.nssa` | `3,752 B` (`5,812 B`) | Uses `break_if`; ready for validator route once loop-exit hints + source proof are authored |

### Category 2: `E_PCC_STORE_WORLD_SAFETY_FAILED` — Abstract-Interpreter Safety-Checker Limits (**9 kernels**)
All 9 compile cleanly under `regalloc_linked`, but the legacy StoreWorld abstract-interpreter safety checker cannot prove non-aliasing/index bounds across strided polynomial/NTT/AEAD/graph loops:

| Kernel | `regalloc_linked` `text_len` (baseline) | Root Cause / Path |
|---|---:|---|
| `kernels/crypto/chacha20_poly1305_aead.nssa` | `7,471 B` (`10,996 B`) | Composite multi-buffer AEAD indexing exceeds abstract-interpreter precision |
| `kernels/crypto/ml_dsa87_ntt.nssa` | `4,395 B` (`6,390 B`) | Dynamic NTT stride/butterfly indexing |
| `kernels/crypto/ml_dsa87_ntt_fast.nssa` | `3,303 B` (`6,670 B`) | Dynamic NTT stride/butterfly indexing (unrolled/fast) |
| `kernels/crypto/mldsa87_acvp_codec.nssa` | `6,034 B` (`8,907 B`) | Bit-packed coefficient decode/encode offsets |
| `kernels/crypto/mlkem1024_ntt.nssa` | `5,024 B` (`7,171 B`) | Dynamic NTT stride/butterfly indexing |
| `kernels/crypto/mlkem1024_ntt_fast.nssa` | `3,182 B` (`6,537 B`) | Dynamic NTT stride/butterfly indexing (unrolled/fast) |
| `kernels/crypto/poly1305_mac.nssa` | `3,198 B` (`6,257 B`) | Block-loop pointer advance + tail handling |
| `kernels/graph/csr_bfs_checkfree.nssa` | `2,790 B` (`4,464 B`) | Data-dependent CSR indirection (`row_ptr[v]..row_ptr[v+1]`) |
| `kernels/search/levenshtein_scalar.nssa` | `688 B` (`1,351 B`) | Two-row DP buffer index bounds (candidate for validator + `@inv` VC-gen) |

### Category 3: `E_PCC_REGALLOC_UNSUPPORTED_CALLEE` — External / Unwired Callees (**5 kernels**)
All 5 compile cleanly (`text_len` `487–2,935 B`) but call external/builtin callees not wired into the single-kernel `regalloc_linked` harness:
- `kernels/nssa1/net_hdr_validate_2kb.nssa` (`2,935 B` / baseline `5,943 B`)
- `kernels/nssa1/scale_512b.nssa` (`487 B` / baseline `775 B`)
- `kernels/nssa1/scale_2kb.nssa` (`1,271 B` / baseline `2,375 B`)
- `kernels/nssa1/scale_4kb.nssa` (`2,471 B` / baseline `4,567 B`)
- `kernels/nssa2/counter_ring_tx.nssa` (`1,654 B` / baseline `3,046 B`)

### Category 4: `E_PCC_REGALLOC_ALLOC_MAP_INVALID` (**2 kernels — 1 MUST-REJECT Negative Control!**)
- `kernels/nssa1/depth2_mid.nssa` (`319 B` / baseline `719 B`): legacy NSSA-1.5 mid-tier call-chain fixture whose alloc map is not compatible with NSSA-2 `regalloc_linked`.
- **`kernels/nssa1/unsafe_oob_caller.nssa` (`111 B` / baseline `239 B`) — MUST-REJECT NEGATIVE CONTROL:** intentionally declares `@pre readable_const 0 16` and reads at offset `16` (1 byte past extent). **MUST remain rejected across every route and future verifier upgrade.**

### Category 5: `E_COVERAGE_RESOURCE_BUDGET` — Checker / Size Budget Skips (**4 kernels**)
All 4 compile cleanly under `regalloc_linked`, but exceed the single-kernel `pcc-route-coverage` checker resource budget due to large unrolled code size (`5.6–19.5 KiB`):
- `kernels/crypto/keccak_f1600.nssa` (`10,848 B` / baseline `14,509 B`)
- `kernels/crypto/lms_verify.nssa` (`19,453 B` / baseline `25,971 B`)
- `kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa` (`11,642 B` / baseline `21,052 B`)
- `kernels/parse/http1_req_parse.nssa` (`5,587 B` / baseline `9,061 B`)

### Category 6: `not_compiled` — Parse & Composed-Store Registration Gaps (**7 kernels**)
- **1 parse failure (`E_SW_PARSE`):** `kernels/nssa1/kv_lookup_caller.nssa` — uses legacy NSSA-1.5 `@pre readable_table ... indir_ptr=8 indir_len=16` syntax not accepted by the StoreWorld parser.
- **1 unregistered NSSA-1.5 callee (`E_CALL_UNKNOWN_HASH`):** `kernels/nssa1/depth3_top.nssa` — calls `depth2_mid` by content hash without a pre-populated link store.
- **5 composed multi-layer callers (`E_SW_CALLEE_UNKNOWN_HASH`):** require pre-registered callee artifacts in the StoreWorld link store rather than single-file compilation:
  - `kernels/nssa2/kv_batch_apply.nssa`
  - `kernels/nssa2/kv_batch_outer.nssa`
  - `kernels/os/os_pure_kernel.nssa`
  - `kernels/os/os_step_root_composed.nssa`
  - `kernels/os/os_step_root_nvme_auth_v2.nssa`

### Accounting Reconciliation
`45` verified + `4` (`E_PCC_REGALLOC_UNSUPPORTED_OP`, of which `2` already pass validator) + `9` (`E_PCC_STORE_WORLD_SAFETY_FAILED`) + `5` (`E_PCC_REGALLOC_UNSUPPORTED_CALLEE`) + `2` (`E_PCC_REGALLOC_ALLOC_MAP_INVALID`, incl. `1` MUST-REJECT negative control) + `4` (`E_COVERAGE_RESOURCE_BUDGET`) + `7` (`not_compiled`: `1` `E_SW_PARSE` + `1` `E_CALL_UNKNOWN_HASH` + `5` `E_SW_CALLEE_UNKNOWN_HASH`) = **`76 / 76` kernels** (`0` unaccounted).

---

Upstream Friction: none
